"""Check normalized inputs, all contrasts, support policy and sparse outcome weights.
Lean proof generation is optional. No input code is loaded from the evidence folder."""
import argparse, csv, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from eventcheck import verify as verify_tables

ROOT=Path(__file__).resolve().parents[1]
FILES=("panel.csv","design.csv","policy.csv","cells.csv","effects.csv","weights.csv")
STATES=("ok","reference","no_base","outside","no_controls","unsupported")

def ensure(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def binding(blobs):
    return sha(("VE-DID-1\n"+"\n".join(sha(blobs[f]) for f in FILES[:3])+"\n").encode())

def load(folder,expected):
    blobs={name:(folder/name).read_bytes() for name in FILES}
    key=binding(blobs)
    if expected is not None:
        ensure(key==expected,"requires.input: normalized rows or contract changed")
    counts=verify_tables(blobs)
    raw=blobs['policy.csv']
    match=re.fullmatch(rb"min_treated,min_controls,require_supported\n([1-9][0-9]{0,18}),([1-9][0-9]{0,18}),([01])\n",raw)
    ensure(match,"requires.policy: malformed policy")
    mt,mc,full=map(int,match.groups())
    ensure(max(mt,mc)<1<<63,"requires.policy: group minimum outside Int64")
    def rows(name):
        return list(csv.DictReader(blobs[name].decode('ascii').splitlines()))
    paths={}
    for row in rows("panel.csv"):
        i,t,h,y=map(int,row.values())
        paths.setdefault(i,(h,{}))[1][t]=y
    design=rows('design.csv')
    cells=rows('cells.csv')
    effects=rows('effects.csv')
    plan=design[0]
    scale=int(plan['scale'])
    weights=["event,id,time,num,den\n"]
    for z in effects:
        e=int(z['event'])
        ensure(not full or z['status']!='unsupported',f'ensures.support: event={e}')
        if z['status']!='ok':
            continue
        w=defaultdict(Fraction)
        W=int(z['weight'])
        for c in cells:
            if c['event']!=z['event'] or c['used']!='1':
                continue
            nt,nc=int(c['nt']),int(c['nc'])
            g,t,base=int(c['g']),int(c['t']),int(c['base'])
            ensure(nt>=mt and nc>=mc,f"ensures.minimum: event={e} cohort={g}")
            for i,(h,_) in paths.items():
                if g==h:
                    q=Fraction(1,W)
                elif h==0 or (plan['controls']=='notyet' and h>max(t,base)):
                    q=-Fraction(nt,W*nc)
                else:
                    continue
                w[i,t]+=q
                w[i,base]-=q
        units=defaultdict(Fraction)
        dates=defaultdict(Fraction)
        value=Fraction()
        for (i,t),q in sorted(w.items()):
            if q:
                units[i]+=q
                dates[t]+=q
                value+=q*paths[i][1][t]/scale
                weights.append(f"{e},{i},{t},{q.numerator},{q.denominator}\n")
        ensure(not any(units.values()) and not any(dates.values()),"ensures.orthogonality")
        ensure(value==Fraction(int(z['num']),int(z['den'])),"ensures.response")
    ensure(blobs['weights.csv']==''.join(weights).encode('ascii'),"ensures.weights: changed signed weight or order")
    result=dict(status='verified',binding='external' if expected else 'internal-only',input_id=key,
                units=len(paths),rows=sum(len(p[1]) for p in paths.values()),
                cells=counts['cells'],effects=counts['effects'],weights=len(weights)-1,
                composition=plan['composition'],controls=plan['controls'],
                supported=sum(z['status']=='ok' for z in effects),
                evidence={name:sha(data) for name,data in blobs.items()})
    return result,(paths,design,cells,effects,mt,mc,full)

def render(data):
    # Only typed integers and booleans enter the trusted, fixed Lean template.
    paths,design,cells,effects,mt,mc,full=data
    def boolean(x): return "true" if x else "false"
    def num(n): return str(0 if n=='NA' else int(n))
    def leaf(*xs): return "⟨"+", ".join(xs)+"⟩"
    def group(seq): return "["+", ".join(seq)+"]"
    p=design[0]
    dates=next(iter(paths.values()))[1]
    terms=leaf(num(min(dates)),num(max(dates)),group(num(z['event']) for z in design),
               boolean(p['controls']=='notyet'),boolean(p['composition']=='common'),
               num(p['scale']),num(mt),num(mc),boolean(full))
    histories=group(leaf(num(i),num(h),group(map(num,series.values()))) for i,(h,series) in paths.items())
    steps=group(leaf(num(c['g']),num(c['event']),num(STATES.index(c['status'])),
                     *(num(c[k]) for k in ('nt','nc','a','b','num','den')),boolean(c['used']=='1')) for c in cells)
    outputs=group(leaf(num(z['event']),num(STATES.index(z['status'])),num(z['num']),num(z['den']),
                       num(z['weight']),group(map(num,z['cohorts'].split('|'))) if z['cohorts']!='-' else "[]")
                  for z in effects)
    return f"""import EventProgram
namespace Witness
open EventProgram
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
def plan : Plan := {terms}
def panel : List History := {histories}
def steps : List Step := {steps}
def outputs : List Effect := {outputs}

theorem accepted : accepts plan panel steps outputs = true := by decide +kernel
theorem certified : Ensures plan panel steps outputs :=
  sound plan panel steps outputs accepted
#print axioms accepted
#print axioms certified
end Witness
"""

def run_kernel(sources):
    # Compile only the two event modules once per invocation, with no global cache changes.
    command=os.environ.get("VE_LEAN") or shutil.which("lean")
    if not command:
        raise ValueError("set VE_LEAN to Lean 4.24.0 or put lean on PATH")
    version=subprocess.run([command,"--version"],text=True,capture_output=True,timeout=15,check=True).stdout.strip()
    ensure("version 4.24.0" in version,"expected Lean 4.24.0")
    logs={}
    with tempfile.TemporaryDirectory(prefix="ve-event-") as tmp:
        wd=Path(tmp)
        env=dict(os.environ,LEAN_PATH=tmp)
        for stem in ("EventKernel","EventProgram",*sources):
            ensure(re.fullmatch(r"[A-Z][A-Za-z0-9]*",stem),"invalid module name")
            file=wd/(stem+".lean")
            local=stem in ("EventKernel","EventProgram")
            body=(ROOT/"proofs"/file.name).read_bytes() if local else sources[stem].encode("utf8")
            file.write_bytes(body)
            expected=re.findall(rb"^#print axioms (\w+)",body,re.M)
            ensure(expected and not re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe)\b",body),
                   f"{stem}: proof shortcut")
            extra=["-o",stem+".olean"] if local else []
            p=subprocess.run([command,"-j1",*extra,file.name],cwd=wd,env=env,timeout=90,
                             encoding="utf8",errors="replace",capture_output=True)
            output=p.stdout+p.stderr
            ensure(p.returncode==0 and not any(w in output for w in
                   ("sorryAx","warning:","error:","ofReduceBool")),f"{stem}: {output[:600]}")
            printed=re.findall(r"'([\w.]+)' (?:depends on axioms:|does not depend on any axioms)",output)
            ensure([k.split(".")[-1].encode() for k in printed]==expected,f"{stem}: incomplete audit")
            deps={v.strip() for line in re.findall(r"depends on axioms:\s*\[([^\]]+)\]",output,re.S)
                  for v in line.split(",")}
            ensure(deps<={"propext","Classical.choice","Quot.sound"},f"{stem}: unexpected assumptions")
            if not local:
                ensure("'Witness.accepted' does not depend on any axioms" in output,"instance not axiom-free")
            logs[stem]=output.strip()+"\n"
    return version,logs

def publish(out,result,src,evidence):
    ensure(not out.exists(),"choose an unused output path")
    with tempfile.TemporaryDirectory(dir=out.parent,prefix="ve-") as tmp:
        dest=Path(tmp)/'receipt'
        dest.mkdir()
        if src:
            (dest/"EventWitness.lean").write_bytes(src.encode("utf8"))
            result["proof_sha256"]=sha(src.encode("utf8"))
        if evidence:
            (dest/"kernel.log").write_bytes(evidence.encode("utf8"))
        (dest/"receipt.json").write_bytes((json.dumps(result,indent=2)+"\n").encode("utf8"))
        dest.rename(out)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("folder",type=Path)
    ap.add_argument("--expect",help="eventid independently saved from the planned input")
    ap.add_argument("--out",type=Path,help="new folder for receipt and generated Lean source")
    ap.add_argument("--lean",action="store_true",help="run the kernel on small contracts")
    args=ap.parse_args()
    if args.out and args.out.exists():
        ap.error("choose an unused output path")
    result,data=load(args.folder,args.expect)
    src=render(data) if args.out or args.lean else None
    result["lean"]="not run"
    evidence=None
    if args.lean:
        ver,logs=run_kernel({"EventWitness":src})
        result.update(lean="checked",version=ver)
        evidence="".join(logs.values())
    if args.out:
        publish(args.out,result,src,evidence)
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    try: main()
    except (ValueError,OSError,subprocess.SubprocessError) as err:
        print(json.dumps(dict(status="rejected",reason=str(err)),ensure_ascii=True))
        sys.exit(1)
