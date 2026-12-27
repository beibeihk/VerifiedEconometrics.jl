using VerifiedEconometrics

# One excluded instrument, one endogenous variable and three clusters.
# Rows are artificial. The small number of clusters is for arithmetic checks.
let
    y = [3, 4, 8, 4, 10, 16]
    d = [1, 2, 3, 2, 4, 6]
    z = [0, 0, 0, 1, 1, 1]
    c = [4, 5, 6, 4, 5, 6]

    fit = exactiv(y, d, z; cluster=c)
    @assert checkiv(fit, y, d, z; cluster=c)
    @assert fit.coef == [5//2, 0]
    @assert fit.vcov[1, 1] == 35//192
    @assert only(fit.diagnostics).f == 12//5

    # Here the 2SLS slope equals a difference in means divided by
    # the difference in first-stage means (the Wald ratio).
    wald = (sum(y[z .== 1]) - sum(y[z .== 0])) //
           (sum(d[z .== 1]) - sum(d[z .== 0]))
    @assert fit.coef[1] == wald
    println("IV slope = ", wald, ", cluster variance = ", fit.vcov[1, 1])
end
