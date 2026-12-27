# Synthetic use example. Run in a project where VerifiedEconometrics is installed.
using VerifiedEconometrics
id = repeat(1:24; inner=6)
year = repeat(2010:2015; outer=24)
policy = Int.((id .<= 12) .& (year .>= 2013))
control = mod.(id .* year, 13)
X = hcat(policy, control)
y = 10id + 2year + 5policy - 3control + mod.(id .+ 3year, 7)
options = (;fes=(id,year), cluster=id)
fast = highdimfit(y, X; options...)
exact = exactfit(y, X; options...)
@assert fast.nobs == exact.nobs == 144
@assert fast.nclusters == exact.nclusters == 24
@assert maximum(abs.(fast.coef-Float64.(exact.coef))) < 1e-10
@assert maximum(abs.(fast.se-exact.se)) < 1e-10
println("VerifiedEconometrics ", pkgversion(VerifiedEconometrics))
println("beta = ",fast.coef,"  CR1 SE = ",fast.se)
println("exact policy coefficient = ",exact.coef[1])
ci = clusterinfer(exact)
println("policy 95% interval = ",(ci.lo[1],ci.hi[1]))
