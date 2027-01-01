# From an estimate to an independently checked result

The [audit example](../examples/audit.jl) runs on synthetic data. For estimation, install the package as shown in the [README](../README.md). The installed package uses [CondaPkg](https://github.com/JuliaPy/CondaPkg.jl) to provision Python on first replay. The first run can download a Python environment. To use an existing Python 3.11+ interpreter, set `ENV["VE_PYTHON"]` to its executable or pass `python="/path/to/python"` to `proveplan`. An explicit keyword takes precedence. The replay script only imports the standard library and the bundled helper. Julia estimation does not invoke Python.

These instructions describe the current source. The archived v1.0.0-rc.1 snapshot expects a local Python executable and defaults to kernel checking. Use an explicit `lean=false` with that snapshot to run only independent replay.

For formal checks, install [Lean](https://lean-lang.org/install/) with toolchain `leanprover/lean4:v4.24.0`. If your default toolchain differs, set `VE_LEAN` to the absolute path of the 4.24.0 executable. The checker uses a temporary directory. To find the executable with elan, run `elan which lean` from the checkout containing [lean-toolchain](../lean-toolchain).

## Bind the inputs

```julia
using VerifiedEconometrics
data = (y=[3,4,8,4,10,16], d=[1,2,3,2,4,6],
        z=[0,0,0,1,1,1], c=[4,5,6,4,5,6])
spec = ResearchPlan("iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1")
key = planid(spec, data)
fit = runplan(spec, data; expect=key)
@assert fit.fit.coef[1] == 5//2
```

The identifier binds the exact plan, selected column names and integer rows in their original order. Save it independently **before** estimating. The identifier alone does not certify who chose the data or when.

Each plan has fixed field order and explicit options. See the [model guide](models.md) for statistical definitions.

```text
did y=y id=id time=t cohort=g events=-1,0,1 controls=notyet composition=available scale=1 cluster=c correction=cr1
iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1
dml y=y d=d x=x fold=f lambda=0 cluster=c correction=cr1
```

Supply a named tuple of equal-length integer vectors that fit Int64. The plan parser accepts ASCII column identifiers and rejects missing values, duplicate roles and unknown fields. DID permits clustering by unit. IV supports comma-separated endogenous variables, instruments and controls. Use `x=-` for no IV controls. The DML plan accepts a list of controls and a nonnegative integer penalty.

## Replay and inspect

With Python and Lean installed, rerun the estimate, perform independent replay and check the generated Lean proof in one call.

```julia
proof = proveplan(spec, data; expect=key, lean=true)
println(proof.receipt)
```

The default `lean=false` generates the proof without checking it. The receipt will say `"lean": "not run"`. To save all files, add `out="audit-iv"` and choose a directory that does not exist. The evidence contains **raw selected values**, and the proof can also disclose them. Keep both in an approved research environment.

An auditor with a separate checkout can verify the saved evidence against the previously retained key. This example uses the identifier for the six synthetic rows above.

```sh
python -B -S scripts/scoreproof.py audit-iv/input.ve1 --expect 0ce7ccc68f37d7928162aeceba5d0680380acc3be3252ec85d472ae7a02a80b6 --lean
```

The checker regenerates the Lean source from the evidence. It does not execute a supplied proof file. Omitting `--expect` verifies only internal consistency.

## Scope of the checks

| Layer | What is checked | What still requires judgment or trust |
| --- | --- | --- |
| [Julia](../src/ResearchPlan.jl) | Plan schema and dimensions, estimator-specific conditions and cluster covariance consistency | Research question, source data and variable roles |
| [Python](../scripts/scoreproof.py) | Independent exact replay of coefficients, correction factors, individual cluster contributions and the full covariance matrix | Parsing, estimator-to-equation translation and runtime |
| [Lean](../proofs/ScoreIR.lean) | Integer inner products, positive denominators, coefficient equations, cluster sums, corrections and covariance in the translated program | Correspondence of that program to source data and the Julia implementation |
| [FoldGuard](../proofs/FoldGuard.lean) | Fold coverage and separation of each cluster between training and evaluation for the supplied labels | Construction of features and selection of tuning parameters |

The verification scope excludes compiled machine code, causal identification, distributional assumptions and the quality of small-sample approximations. Verification is most useful on small cases where exact rational arithmetic is practical.

## Optional AI proposals

`planprompt(request, keys(data))` builds a prompt from your request and column names. To supply a trusted model callback, use `proposeplan(agent, request, keys(data))`. The callback receives text and returns one line. The reply is parsed as a plan and never evaluated as source code. Check the proposed variable roles, corrections and assumptions before computing the identifier. No model account or API key is required for ordinary estimation or replay.
