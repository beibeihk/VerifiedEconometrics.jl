"""Tiny offline v0.5 acceptance. No package installation, estimator or paper data."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, json, os, re, shutil, subprocess, sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"scripts"))
from eventproof import FILES, ensure, load, render, run_kernel, sha

KEYS={"available":"5560f3d7f47c598e11d99245bde3011474d61f9e6094c410eca3645ce668d3cd",
      "common":"bed8f075871fd9626cca013e28a40910c8468cca71662422c87f9b2e030b678a"}

def run(command,folder):
    env=dict(os.environ,VE_EVENT_TEST_OUTPUT=str(folder),JULIA_NUM_PRECOMPILE_TASKS="1",
             JULIA_PKG_OFFLINE="true",JULIA_PKG_PRECOMPILE_AUTO="0",OPENBLAS_NUM_THREADS="1")
    p=subprocess.run(command,cwd=ROOT,env=env,timeout=100,encoding="utf8",errors="replace",capture_output=True)
    ensure(p.returncode==0,(p.stdout+p.stderr)[-1800:])
    return p.stdout+p.stderr

def negative(tmp):
    changed=tmp/"changed"
    base=tmp/"available"
    shutil.copytree(base,changed)
    results={}
    def reject(label,name,old,new,key=KEYS["available"]):
        file=changed/name
        original=file.read_bytes()
        ensure(old in original,"missing fixture: "+label)
        file.write_bytes(original.replace(old,new,1))
        try:
            load(changed,key)
        except ValueError as exc:
            results[label]=str(exc)
        else:
            raise ValueError("bad input accepted: "+label)
        finally:
            file.write_bytes(original)
    reject("outcome","panel.csv",b"110\n",b"111\n")
    reject("changed design","design.csv",b"notyet",b"never")
    reject("cohort tag","effects.csv",b"3|5",b"5|3")
    reject("wrong estimate","effects.csv",b"0,ok,4,1",b"0,ok,5,1")
    reject("claimed baseline","effects.csv",b"reference,NA,NA",b"reference,0,1")
    reject("control count","cells.csv",b"ok,2,3,60",b"ok,2,2,60")
    reject("signed weight","weights.csv",b"1,1,1,3\n",b"1,1,2,3\n")
    reject("minimum","policy.csv",b"1,1,1\n",b"1,4,1\n",None)
    reject("different policy","policy.csv",b"1,1,1\n",b"1,1,0\n")
    return results

def challenges(src):
    # Bypass the Python guard. Each claim below asks the Lean kernel to
    # establish that a particular corrupted trace is rejected.
    return src.replace("end Witness", """
theorem wrongValue : accepts plan panel steps
    (outputs.map (fun z => if z.e = 0 then {z with num := z.num+1} else z)) = false := by decide +kernel
theorem referenceIsNotZero : accepts plan panel steps
    (outputs.map (fun z => if z.e = -1 then {z with den := 1} else z)) = false := by decide +kernel
theorem missingCohort : accepts plan panel (steps.drop 1) outputs = false := by decide +kernel
theorem switchedMix : accepts {plan with common := !plan.common} panel steps outputs = false := by decide +kernel
theorem controlsChanged : accepts {plan with later := false} panel steps outputs = false := by decide +kernel
theorem supportChanged : accepts {plan with minC := 4} panel steps outputs = false := by decide +kernel
#print axioms wrongValue
#print axioms referenceIsNotZero
#print axioms missingCohort
#print axioms switchedMix
#print axioms controlsChanged
#print axioms supportChanged
end Witness""")

def check(folder,with_lean):
    folder.mkdir()
    julia=os.environ.get("VE_JULIA") or shutil.which("julia")
    ensure(julia,"Julia executable required")
    jl=[julia,"--startup-file=no","--history-file=no","-t1","--compile=min","-O0"]
    julia_tests=run(jl+["-e",'include("test/eventdesign.jl");include("test/contract.jl")'],folder)
    print(julia_tests,flush=True)
    python_tests=run([sys.executable,"-B","-S","-X","utf8","test/eventcheck.py"],folder)
    print(python_tests,flush=True)
    report={"status":"checked","scope":"v0.5 synthetic five-unit contract, two compositions",
            "contracts":{},"python_rejections":negative(folder),"lean":"not run"}
    sources={}
    for mode,key in KEYS.items():
        summary,data=load(folder/mode,key)
        report["contracts"][mode]=summary
        source=render(data)
        if mode=="available":
            source=challenges(source)
        stem=mode.capitalize()
        sources[stem]=source
        (folder/(stem+'.lean')).write_bytes(source.encode())
    if with_lean:
        version,logs=run_kernel(sources)
        report.update(lean="checked",lean_version=version,lean_rejections=6)
        (folder/"kernel.log").write_bytes("".join(logs.values()).encode())
    (folder/"test.log").write_bytes((julia_tests+python_tests).encode("utf8"))
    files=["src/EventDesign.jl","src/EventContract.jl","src/VerifiedEvents.jl","src/VerifiedEconometrics.jl",
           "proofs/EventProgram.lean","proofs/EventKernel.lean","scripts/eventproof.py","scripts/eventcheck.py",
           "test/eventdesign.jl","test/contract.jl","test/eventcheck.py","test/proof_events.py","examples/event_contract.jl",
           "Project.toml","lean-toolchain"]
    report["sources"]={s:sha((ROOT/s).read_bytes()) for s in files}
    report["outputs"]={p.name:sha(p.read_bytes()) for p in sorted(folder.iterdir()) if p.is_file()}
    (folder/"receipt.json").write_bytes((json.dumps(report,indent=2)+"\n").encode())
    shutil.rmtree(folder/"changed")
    print("PASS | v0.5 contracts | Lean",report["lean"])

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean",action="store_true")
    ap.add_argument("--out",type=Path,help="optional new directory; default temporary")
    args=ap.parse_args()
    if args.out:
        ensure(not args.out.exists(),"choose an unused output path")
    with TemporaryDirectory(prefix="ve-tests-") as tmp:
        folder=Path(tmp)/"test"
        check(folder,args.lean)
        if args.out:
            shutil.copytree(folder,args.out)
