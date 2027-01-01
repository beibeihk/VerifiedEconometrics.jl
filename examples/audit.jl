using VerifiedEconometrics

# CondaPkg manages Python unless VE_PYTHON is set. Pass --lean for a Lean 4.24.0 kernel check.
let
    data = (y=[3,4,8,4,10,16], d=[1,2,3,2,4,6],
            z=[0,0,0,1,1,1], c=[4,5,6,4,5,6])
    spec = ResearchPlan("iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1")
    key = planid(spec, data)
    @assert key == "0ce7ccc68f37d7928162aeceba5d0680380acc3be3252ec85d472ae7a02a80b6"

    # Retain the key separately before running the estimator. Both the
    # proof and the evidence may disclose row-level data.
    with_lean = "--lean" in ARGS
    proof = proveplan(spec, data; expect=key, lean=with_lean)
    @assert proof.result.fit.coef[1] == 5//2
    @assert occursin("\"replay\": \"checked\"", proof.receipt)
    @assert occursin(with_lean ? "\"lean\": \"checked\"" : "\"lean\": \"not run\"", proof.receipt)
    println(proof.receipt)
end
