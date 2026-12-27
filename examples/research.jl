# julia -t1 --startup-file=no --compile=min -O0 examples/research.jl [new-directory]
include("../src/VerifiedResearch.jl")
using .VerifiedResearch
include("synthetic.jl")

length(ARGS) <= 1 || error("expected at most one new output directory")
isempty(ARGS) || mkdir(only(ARGS))
for kind in (:did,:iv,:dml)
    plan=sampleplan(kind)
    table=synthetic(kind)
    key=planid(plan,table)
    result=runplan(plan,table; expect=key)
    println(kind,"    ",key)
    print(last(split(result.evidence,"--\n")))
    isempty(ARGS) || writeaudit(joinpath(only(ARGS),string(kind)*".ve1"),result)
end
