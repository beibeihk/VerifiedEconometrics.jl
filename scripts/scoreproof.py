"""Replay a VE1 contract from integer columns and emit a fresh Lean program.
Only the standard library is required. Never load proof code from a certificate.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
from math import lcm
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from orthogonal import solve_iv, solve_dml

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = {
    "did": "y id time cohort events controls composition scale cluster correction",
    "iv": "y d z x intercept cluster correction",
    "dml": "y d x fold lambda cluster correction",
}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def integer(s):
    need(re.fullmatch(r"0|-?[1-9][0-9]{0,18}", s), "expected canonical integer")
    x = int(s)
    need(-(2**63) <= x < 2**63, "outside signed 64-bit input")
    return x


def parse(line):
    words = line.split(" ")
    kind = words[0]
    need(kind in SCHEMA and len(line) <= 4096, "unknown plan")
    keys = SCHEMA[kind].split()
    need(len(words) == 1 + len(keys), "field count")
    o = {}
    for key, word in zip(keys, words[1:]):
        k, sep, v = word.partition("=")
        need(sep and k == key and v, "expected " + key)
        o[k] = v
    columns = []
    for role in {"iv":"y d z x", "dml":"y d x fold", "did":"y id time cohort"}[kind].split():
        if kind == "iv" and role == "x" and o[role] == "-":
            continue
        names = o[role].split(",")
        need(len(names) == 1 or role == "x" or (kind == "iv" and role in ("d","z")),
             "multiple names in a scalar role")
        columns.extend(names)
    if kind != "did" or o["cluster"] != o["id"]:
        columns.append(o["cluster"])
    need(len(columns) == len(set(columns)) and
         all(re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,62}", c) for c in columns), "column roles")
    need(o["correction"] in ("cr0", "cr1"), "correction")
    if kind == "did":
        events = list(map(integer, o["events"].split(",")))
        need(len(set(events)) == len(events) and any(e != -1 for e in events), "event window")
        need(o["controls"] in ("never","notyet") and o["composition"] in ("available","common")
             and integer(o["scale"]) > 0, "DID policy")
        terms = ["event:" + str(e) for e in events if e != -1]
    elif kind == "iv":
        need(o["intercept"] in ("0","1"), "intercept")
        terms = ["d:" + v for v in o["d"].split(",")]
        if o["intercept"] == "1":
            terms.append("const")
        if o["x"] != "-":
            terms.extend("x:" + v for v in o["x"].split(","))
    else:
        need(integer(o["lambda"]) >= 0, "penalty")
        terms = ["d:" + o["d"]]
    return kind, o, columns, terms


def solve_did(o, data, eq, links):
    y, cohort, cluster = {}, {}, {}
    times = set()
    for i,t,g,v,c in zip(*(data[o[r]] for r in ("id","time","cohort","y","cluster"))):
        need(t > 0 and g >= 0 and (i,t) not in y, "invalid panel")
        need(cohort.setdefault(i,g) == g and cluster.setdefault(i,c) == c, "unstable unit labels")
        y[i,t] = v
        times.add(t)
    need(max(times)-min(times)+1 == len(times) and len(y) == len(times)*len(cohort), "unbalanced")
    events = [int(x) for x in o["events"].split(",") if x != "-1"]
    scale = int(o["scale"])
    groups = sorted(set(cohort.values()) & times)
    cells = {}
    for e in events:
        for g in groups:
            if g+e not in times or g-1 not in times:
                continue
            tr = [i for i,h in cohort.items() if h == g]
            ct = [i for i,h in cohort.items() if h == 0 or
                  (h != g and o["controls"] == "notyet" and h > max(g+e,g-1))]
            if ct:
                cells[e,g] = tr,ct
    points, scores = [], defaultdict(lambda: [F(0)]*len(events))
    for j,e in enumerate(events):
        included = [g for g in groups if (e,g) in cells and
                    (o["composition"] == "available" or all((s,g) in cells for s in events))]
        total = sum(len(cells[e,g][0]) for g in included)
        need(total, "unsupported event")
        coeff, change, design = [], [], []
        parts = defaultdict(list)
        for g in included:
            tr,ct = cells[e,g]
            for members, sign in ((tr,1),(ct,-1)):
                delta = [y[i,g+e]-y[i,g-1] for i in members]
                center = F(sum(delta),len(members))
                eq(delta,[F(1,len(members))]*len(members),center)
                weight = F(sign*len(tr),total*len(members))
                for i,d in zip(members,delta):
                    coeff.append(weight)
                    change.append(F(d,scale))
                    design.append(int(sign == 1))
                    parts[cluster[i]].append((weight,(d-center)/scale))
        need(len(parts) >= 2, "fewer than two participating clusters")
        for label, pairs in parts.items():
            val = sum(a*b for a,b in pairs)
            links[label,j] = tuple(zip(*pairs))
            scores[label][j] = val
        beta = sum(a*b for a,b in zip(coeff,change))
        points.append((coeff,change,design,beta))
    G = len(scores)
    return points, dict(scores), F(G,G-1) if o["correction"] == "cr1" else F(1)


def qstr(v):
    return f"{v.numerator}/{v.denominator}"


def verify(payload, expect=None):
    header, sep, body = payload.partition(b"\n--\n")
    need(sep and body.endswith(b"\n"), "missing evidence")
    raw = header + b"\n"
    key = digest(raw)
    need(expect is None or expect == key, "contract/data digest mismatch")
    lines = header.decode("ascii").split("\n")
    need(len(lines) >= 4 and lines[0] == "VE1", "VE1 input")
    kind,o,cols,terms = parse(lines[1])
    need(lines[2] == ",".join(cols), "column order")
    data = {c:[] for c in cols}
    for line in lines[3:]:
        row = line.split(",")
        need(len(row) == len(cols), "row width")
        for c,v in zip(cols,row):
            data[c].append(integer(v))

    equations = []
    def eq(left,right,target):
        left, right = list(left), list(right)
        need(len(left) == len(right) > 0 and sum(a*b for a,b in zip(left,right)) == target,
             "normal equation or influence mismatch")
        equations.append((left,right,target))

    links = {}
    points,U,factor = {"did":solve_did,"iv":solve_iv,"dml":solve_dml}[kind](o,data,eq,links)
    labels = sorted(U)
    k = len(terms)
    need(k == len(points) and len(labels) > 1 and factor > 0 and equations, "empty audit")
    for j,(w,y,x,b) in enumerate(points):
        need(len(w) == len(y) == len(x) > 0 and all(len(u)==k for u in U.values()),"shape")
        den = sum(i*t for i,t in zip(w,x))
        need(den > 0 and b*den == sum(i*t for i,t in zip(w,y)), "point equation")
        need(sum(u[j] for u in U.values()) == 0,"uncentered")
    for label in labels:
        for j in range(k):
            # An inactive group at one DID horizon has exactly zero contribution.
            if kind == "did" and (label,j) not in links:
                links[label,j] = ([0],[0])
            a,b = links[label,j]
            need(len(a)==len(b)>0 and sum(x*y for x,y in zip(a,b))==U[label][j],"bad cluster expansion")
    V = [[factor*sum(u[i]*u[j] for u in U.values()) for j in range(k)] for i in range(k)]
    beta = [qstr(p[3]) for p in points]
    expected = ["terms,"+",".join(terms), "beta,"+",".join(beta), "factor,"+qstr(factor)]
    expected.extend(f"cluster,{c},"+",".join(map(qstr,U[c])) for c in labels)
    expected.extend("cov,"+",".join(map(qstr,row)) for row in V)
    actual = body.decode("ascii").split("\n")[:-1]
    need(len(actual) == len(expected), "missing or extra result")
    for a,b in zip(actual,expected):
        need(a == b, "independent replay disagrees on " + b.split(",")[0])
    folds = list(zip(data[o["cluster"]],data[o["fold"]])) if kind == "dml" else None
    report = dict(method=kind,n=len(lines)-3,terms=terms,beta=beta,
                  variances=[qstr(V[j][j]) for j in range(k)],clusters=len(labels),
                  binding="external" if expect is not None else "internal-only",
                  input_id=key,evidence_sha256=digest(payload),equations=len(equations),
                  replay="checked",lean="not run")
    rule = ".raw" if o["correction"] == "cr0" else (f".iv {len(lines)-3}" if kind=="iv" else ".groups")
    report.update(cluster_equations=k*len(labels))
    return report, (labels, factor, equations, points, U, V, folds, links, rule)


def scaled(values):
    unit = lcm(*(v.denominator for v in values))
    return [int(unit*v) for v in values],unit


def render(witness, challenges=False):
    # All inserted values are integers. The source-language identifiers, text and
    # paths never enter Lean. Only generate arithmetic from independently checked data.
    labels, factor, equations, points, U, V, folds, links, rule = witness
    def seq(it):
        return "[" + ",".join(map(str,it)) + "]"
    def record(*it):
        return "⟨" + ",".join(map(str,it)) + "⟩"
    def q(v):
        return record(v.numerator,v.denominator)
    def pairs(xs,ys):
        return seq(f"({x},{y})" for x,y in zip(xs,ys))
    def equation(a,b,c):
        xs,s = scaled(a)
        ys,t = scaled(b)
        # c also has an exact representation with denominator s*t.
        rhs = c*s*t
        need(rhs.denominator == 1, "nonintegral lowering")
        return record(pairs(xs,ys),rhs.numerator)
    def contribution(a,b):
        x,s = scaled(a)
        y,t = scaled(b)
        return record(pairs(x,y),s*t)
    def column(j,p):
        w,y,x,b = p
        ws,_ = scaled(w)
        both,_ = scaled([*y,*x])
        us,t = scaled([U[g][j] for g in labels])
        return record(q(b),pairs(ws,both[:len(ws)]),pairs(ws,both[len(ws):]),t,seq(us),
                      seq(contribution(*links[g,j]) for g in labels))

    code = ["import ScoreIR"]
    if folds:
        code.append("import FoldGuard")
    code += ["namespace Witness", "open ScoreIR", "set_option maxRecDepth 6000",
             "set_option maxHeartbeats 4000000",
             "def program : Program := " + record(seq(labels),q(factor),rule,
                seq(equation(*e) for e in equations),seq(column(j,p) for j,p in enumerate(points)),
                seq(seq(map(q,row)) for row in V)),
             "theorem accepted : accepts program = true := by decide +kernel",
             "theorem certified : Ensures program := sound program accepted",
             "#print axioms accepted", "#print axioms certified"]
    if folds:
        code += ["def splitRows : List (Int × Int) := " + pairs(*zip(*folds)),
                 "theorem splitOK : FoldGuard.accepts splitRows = true := by decide +kernel",
                 "theorem separate (k g : Int) : ¬ (g ∈ (FoldGuard.train splitRows k).map Prod.fst ∧",
                 "    g ∈ (FoldGuard.holdout splitRows k).map Prod.fst) := FoldGuard.noLeak splitOK k g",
                 "#print axioms splitOK", "#print axioms separate"]
    if challenges:
        code += [
            "def wrongBeta (x : Column) : Column := { x with beta := ⟨x.beta.num+1,x.beta.den⟩ }",
            "def wrongMoment (e : Equation) : Equation := {e with rhs := e.rhs+1}",
            "def wrongScale (x : Column) : Column := { x with score := x.score.map (fun v => -v) }",
            "def wrongCov (v : Q) : Q := ⟨v.num+1, v.den⟩",
            "example : accepts { program with columns := program.columns.map wrongBeta } = false := by decide +kernel",
            "example : accepts { program with equations := program.equations.map wrongMoment } = false := by decide +kernel",
            "example : accepts { program with covariance := program.covariance.map (List.map wrongCov) } = false := by decide +kernel",
            "example : accepts { program with factor := ⟨1,17⟩ } = false := by decide +kernel",
            "example : accepts { program with columns := program.columns.map wrongScale } = false := by decide +kernel",
            "example : accepts { program with covariance := program.covariance.tail } = false := by decide +kernel",
        ]
        if folds:
            g,k = folds[0]
            code.append(f"example : FoldGuard.accepts (({g},{2 if k==1 else 1}) :: splitRows) = false := by decide +kernel")
    return "\n".join(code+["end Witness",""])


def check_kernel(sources):
    command = os.environ.get("VE_LEAN") or shutil.which("lean")
    if not command:
        raise ValueError("set VE_LEAN to Lean 4.24.0 or put lean on PATH")
    with tempfile.TemporaryDirectory(prefix="ve1-kernel-") as tmp:
        wd = Path(tmp)
        env = dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS="1")
        def run(args):
            p = subprocess.run([command,*args],cwd=wd,env=env,timeout=100,
                               encoding="utf8",errors="replace",capture_output=True)
            output = p.stdout+p.stderr
            need(p.returncode == 0 and not any(s in output for s in
                 ("sorryAx","warning:","error:","ofReduceBool")),output[-1600:] or "Lean exited without output")
            return output.strip()
        version = run(["--version"])
        need("version 4.24.0" in version,"expected Lean 4.24.0")
        modules = ["ScoreIR"]
        if any("import FoldGuard" in text for text in sources.values()):
            modules.append("FoldGuard")
        logs = {}
        for name in [*modules,*sources]:
            need(re.fullmatch("[A-Z][A-Za-z0-9]*",name) and name not in logs,"module name")
            file = wd/(name+".lean")
            local = name in modules
            body = (ROOT/"proofs"/file.name).read_bytes() if local else sources[name].encode("utf8")
            expected = re.findall(rb"^#print axioms (\w+)",body,re.M)
            need(expected and not re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b",body),
                 "unsupported proof shortcut")
            file.write_bytes(body)
            cmd = ["-j1"] + (["-o",name+".olean"] if local else []) + [file.name]
            output = run(cmd)
            printed = re.findall(r"'([\w.]+)' (?:depends on axioms:|does not depend on any axioms)",output)
            need([s.split(".")[-1].encode() for s in printed] == expected, "incomplete Lean check")
            deps = {v.strip() for line in re.findall(r"depends on axioms:\s*\[([^\]]+)\]",output,re.S)
                    for v in line.split(",")}
            need(deps <= {"propext","Classical.choice","Quot.sound"}, "unexpected assumptions")
            if not local:
                need("'Witness.accepted' does not depend on any axioms" in output,"instance not axiom-free")
                if "Witness.splitOK" in output:
                    need("'Witness.splitOK' does not depend on any axioms" in output,"split not axiom-free")
            logs[name] = output
    return version, logs


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("file",type=Path)
    ap.add_argument("--expect",help="pre-estimation planid, supplied independently")
    ap.add_argument("--lean",action="store_true",help="kernel-check small instances")
    ap.add_argument("--out",type=Path,help="new directory for generated program and receipt")
    args = ap.parse_args()
    report,witness = verify(args.file.read_bytes(),args.expect)
    if args.out or args.lean:
        source = render(witness)
        report["program_sha256"] = digest(source.encode())
    if args.lean:
        version,logs = check_kernel({"Audit":source})
        report.update(lean="checked",lean_version=version)
    summary = json.dumps(report,indent=2)+"\n"
    if args.out:
        args.out.mkdir()
        (args.out/"Audit.lean").write_bytes(source.encode())
        if args.lean:
            (args.out/"kernel.log").write_bytes(("\n".join(logs.values())+"\n").encode())
        (args.out/"receipt.json").write_bytes(summary.encode())
    print(summary,end="")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError, ArithmeticError) as exc:
        raise SystemExit(f"Rejected: {exc}")
