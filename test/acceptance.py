"""Offline acceptance for VE1. All fixtures are synthetic (6 through 25 rows).
No Pkg.test, performance suite, Stata, external data or model calls.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from scoreproof import verify, render, check_kernel, digest, need

LOCKS = {
    "did": "6dd35813038b9dd5392b90def35fafa44d7e915da68b81eab68de1bbf246873b",
    "did_common": "8417a9b9218a33652ddc7cf3a32c59f75499c7d35f133eaec44c9c4f0c7afd2e",
    "iv": "0ce7ccc68f37d7928162aeceba5d0680380acc3be3252ec85d472ae7a02a80b6",
    "iv_multi": "2ad7a6a29789ce57fdefccf084532c019e4d942b0c063f34dc0f939ac476bb48",
    "dml": "f653a6a76ff86399f539d5922e2c017ce18b97c1fde9104d89397e23aca7ee4c",
    "dml_ridge": "4ad4101ecc7854c2495f3eb949cd4b0488833be9dd6ebad79710dc27fd8cbcb2",
}


def negative(payloads):
    rejected = {}
    def reject(method,label,old,new,match,pin=False):
        original = payloads[method]
        need(old in original, "invalid mutation")
        try:
            verify(original.replace(old,new,1),LOCKS[method] if pin else None)
        except ValueError as exc:
            need(match in str(exc), "unexpected error for "+label+": "+str(exc))
            rejected[label] = str(exc)
            return
        raise ValueError("accepted "+label)

    reject("did","changed cohort rule even with identical estimates",b"notyet",b"never","digest",True)
    reject("did","modified raw measurement",b"5,1,3,2",b"6,1,3,2","digest",True)
    reject("did","repeated unit-period",b"5,1,3,2",b"5,1,2,2","panel")
    reject("did","time-varying cluster",b"5,1,3,2,-22",b"5,1,3,2,91","unstable")
    reject("did","dropped record",b"5,1,3,2,-22\n",b"","unbalanced")
    reject("did","wrong contrast",b"event:1",b"event:-1","terms")
    reject("did","duplicated reference",b"-1,0,1",b"-1,-1,1","window")
    reject("did","off-diagonal only",b"cov,1/1,3/1",b"cov,1/1,1/1","cov")
    reject("did","no baselines",b"-1,0,1",b"-1,0,9","unsupported")
    reject("iv","changed coefficient",b"beta,5/2",b"beta,6/2","beta")
    reject("iv","altered correction",b"factor,15/8",b"factor,16/8","factor")
    reject("iv","deleted score",b"cluster,4,-1/4,2/3\n",b"","missing")
    reject("iv","duplicate column",b"z=z",b"z=d","roles")
    reject("iv","extraneous agent output",b"correction=cr1",b"correction=cr1 code=foo","count")
    reject("iv","noncanonical integer",b"3,1,0,4",b"03,1,0,4","integer")
    reject("iv","singular instruments",b",0,4\n4,2,0,5\n8,3,0,6",b",1,4\n4,2,1,5\n8,3,1,6","singular")
    reject("dml","leak across folds",b"2,1,0,1,11",b"2,1,0,2,11","split")
    reject("dml","unknown penalty",b"lambda=0",b"lambda=-1","penalty")
    reject("dml","fitted with other penalty",b"lambda=0",b"lambda=1","beta")
    reject("dml","changed influence",b"39/400",b"40/400","cluster")
    reject("dml","wrong variance",b"2211/10000",b"2212/10000","cov")
    reject("dml","trailing data",b"2211/10000\n",b"2211/10000\n0\n","extra")
    reject("dml","noninteger outcome",b"2,1,0,1,11",b"2.5,1,0,1,11","integer")
    return rejected


def julia(folder,install=False,lean=False):
    cmd = [os.environ.get("VE_JULIA","julia"),"-t1","--startup-file=no","--history-file=no",
           "--compile=min","-O0"]
    if install:
        cmd.extend(["--compiled-modules=existing","--pkgimages=existing","test/install.jl",str(folder)])
    else:
        cmd.append("test/small.jl")
    env = dict(os.environ,VE_PLAN_TEST_OUTPUT=str(folder),VE_PYTHON=sys.executable,
               VE_TEST_LEAN=str(int(lean)),JULIA_PKG_OFFLINE="true",JULIA_PKG_PRECOMPILE_AUTO="0",
               JULIA_NUM_PRECOMPILE_TASKS="1",OPENBLAS_NUM_THREADS="1",JULIA_LOAD_PATH=os.pathsep.join(("@","@stdlib")))
    p = subprocess.run(cmd,cwd=ROOT,timeout=240,env=env,capture_output=True,encoding="utf8",errors="replace")
    need(p.returncode == 0,(p.stdout+p.stderr)[-1800:])
    return p.stdout


def check(folder,lean,install):
    folder.mkdir()
    logs = julia(folder)
    counts = re.findall(r"\|\s+(\d+)\s+(\d+)\s+[\d.]+s",logs)
    need(len(counts)==12 and all(a==b for a,b in counts),"incomplete Julia tests")
    total = sum(int(a) for a,_ in counts)
    print("Julia assertions",total,flush=True)
    (folder/"julia.log").write_bytes(logs.encode())
    payloads = {k:(folder/(k+".ve1")).read_bytes() for k in LOCKS}
    programs,results = {},{}
    for name,key in LOCKS.items():
        report,witness = verify(payloads[name],key)
        stem = name.title().replace("_","")
        src = render(witness,challenges=True)
        programs[stem] = src
        report["program"] = stem+".lean"
        results[name] = report
        (folder/(stem+".lean")).write_bytes(src.encode())
    errors = negative(payloads)
    print("Independent exact replays",len(results),"rejections",len(errors),flush=True)
    receipt = dict(status="checked",scope="VE1 synthetic inputs only, single-thread",version="1.0.0",
                   julia_assertions=total,python_rejections=errors,contracts=results,lean="not run",
                   installation="not run",python=sys.version.split()[0])
    if lean:
        version,kernel = check_kernel(programs)
        for report in results.values():
            report["lean"]="checked"
        receipt.update(lean="checked",lean_version=version,lean_rejections=sum(
            s.count("= false := by decide +kernel") for s in programs.values()))
        (folder/"kernel.log").write_bytes(("\n".join(k+"\n"+v for k,v in kernel.items())+"\n").encode())
        print("Lean checked",len(programs),"programs, rejected",receipt["lean_rejections"],flush=True)
    if install:
        install_log = julia(folder,install=True,lean=lean)
        need("Pkg.develop + proveplan passed" in install_log,"installation check")
        (folder/"install.log").write_bytes(install_log.encode())
        receipt.update(installation="checked in temporary Julia project with existing depot")
        print(install_log.strip(),flush=True)
    names = ["Project.toml","lean-toolchain","proofs/ScoreIR.lean","proofs/FoldGuard.lean",
             "scripts/scoreproof.py","scripts/orthogonal.py","examples/research.jl","examples/synthetic.jl",
             "test/acceptance.py","test/small.jl","test/install.jl","test/event_inference.jl","test/iv.jl",
             "test/crossfit.jl","test/plans.jl"]
    names += [p.relative_to(ROOT).as_posix() for pat in ("src/*.jl","examples/proposals/*.plan")
              for p in sorted(ROOT.glob(pat))]
    receipt["sources"] = {p:digest((ROOT/p).read_bytes()) for p in names}
    receipt["outputs"] = {p.name:digest(p.read_bytes()) for p in sorted(folder.iterdir()) if p.is_file()}
    (folder/"receipt.json").write_bytes((json.dumps(receipt,indent=2)+"\n").encode())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true",help="check generated sources with Lean 4.24.0")
    parser.add_argument("--install",action="store_true",help="also use offline Pkg.develop in a temporary environment")
    parser.add_argument("--out",type=Path,help="new directory for evidence; default temporary")
    args = parser.parse_args()
    if args.out:
        need(not args.out.exists(),"use a fresh directory")
    with TemporaryDirectory(prefix="ve-acceptance-") as tmp:
        out = Path(tmp)/"results"
        check(out,args.lean,args.install)
        if args.out:
            shutil.copytree(out,args.out)
    print("PASS VE1")
