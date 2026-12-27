# Run using a small, temporary project and an existing Julia package cache.
# Do not switch the user's global environment, update registries or precompile.
using Pkg
Pkg.offline(true)
root = dirname(@__DIR__)
Pkg.activate(;temp=true,io=devnull)
Pkg.develop(path=root;io=devnull)
using VerifiedEconometrics
@assert pkgversion(VerifiedEconometrics) == v"1.0.0"
@assert samefile(pathof(VerifiedEconometrics),joinpath(root,"src","VerifiedEconometrics.jl"))
include("../examples/synthetic.jl")
for m in (:iv,:did,:dml)
    plan,table = sampleplan(m),synthetic(m)
    key = planid(plan,table)
    candidate = runplan(plan,table;expect=key)
    @assert candidate.evidence==read(joinpath(only(ARGS),string(m)*".ve1"),String)
    println("installed ",m," matched ",key)
end
plan=sampleplan(:dml)
table=synthetic(:dml)
proof=proveplan(plan,table;expect=planid(plan,table),lean=get(ENV,"VE_TEST_LEAN","0")=="1")
@assert occursin("\"replay\": \"checked\"",proof.receipt)
@assert occursin("theorem separate",proof.source)
@assert occursin(get(ENV,"VE_TEST_LEAN","0")=="1" ? "\"lean\": \"checked\"" : "\"lean\": \"not run\"",proof.receipt)
println("Julia ",VERSION," VerifiedEconometrics ",pkgversion(VerifiedEconometrics)," Pkg.develop + proveplan passed")
