# VerifiedEconometrics.jl

```@docs
VerifiedEconometrics
```

Use a small case with a known answer to check an estimator, its cluster
covariance and the evidence exported for independent replay.

## A calculation you can check by hand

The mean outcome rises from 5 to 10 across the two instrument groups.
Mean treatment rises from 2 to 4. With a single instrument and an intercept,
the slope is the ratio of these two changes.

```@example wald
using VerifiedEconometrics
y = [3, 4, 8, 4, 10, 16]
d = [1, 2, 3, 2, 4, 6]
z = [0, 0, 0, 1, 1, 1]
c = [4, 5, 6, 4, 5, 6]
fit = exactiv(y, d, z; cluster=c)
@assert checkiv(fit, y, d, z; cluster=c)
@assert fit.coef[1] == 5//2 && fit.vcov[1, 1] == 35//192
(slope=fit.coef[1], variance=fit.vcov[1, 1])
```

Three clusters suffice to check the arithmetic. They provide little basis
for inference. Neither this calculation nor the replay establishes the
exclusion restriction.

## Certifying a printed coefficient

This four-row panel has firm and period effects. Each outcome tick is
half an outcome unit. A slope of three ticks therefore prints as 1.50.

```@example decimal
using VerifiedEconometrics
f, t = [1, 1, 2, 2], [1, 2, 1, 2]
x = [1, -1, -1, 1]
p = FEPanel(f, t, x, 3x .+ f .+ 2t; yscale=2)
ws = VerifiedEconometrics.prepare(p)
check(k) = VerifiedEconometrics.certify(ws, k, 2).status
@assert check(150) == :certified && check(149) == :contradicted
(correct=check(150), changed=check(149))
```

The proposal step can use floating point. Certification compares the
integer data against strict rounding boundaries. An exact halfway case
is inconclusive. A slope absorbed by the fixed effects is unidentified.

See the [Public API](api.md) for all supported calls and their scope.
