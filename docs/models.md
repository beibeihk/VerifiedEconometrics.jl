# Estimators and input conventions

The examples use synthetic observations and exact expected values. All cluster covariance estimators here are one-way. Integer labels identify clusters. The returned standard errors are floating-point displays of square roots, while the variance fields in the exact estimators retain rational values.

## Staggered adoption

[Four-person walkthrough](../examples/did.jl) · [Cohort composition example](../examples/event_contract.jl)

Supply a balanced panel with unique unit-period keys, consecutive positive integer periods, and one fixed onset per unit. Treatment is absorbing. Onset zero denotes a never-treated unit. Outcomes are integer ticks, with `scale` ticks per outcome unit. No adjustment for covariates is made.

For cohort g and event time e, subtract the outcome at g−1 from the outcome at g+e for each unit. Subtract the mean change of the eligible controls from the mean change of the treated cohort. Aggregate across cohorts in proportion to treated counts.

- `controls=:never` uses never-treated units. `:notyet` also admits other cohorts untreated at both endpoints.
- `composition=:available` uses the cohorts observed at each horizon. `:common` takes their intersection across all requested nonreference horizons. Control membership may still change.
- Event −1 is the omitted reference. An unsupported comparison has a missing estimate. Set `require_supported=false` in `EventContract` to keep such rows instead of rejecting the design.

```julia
using VerifiedEconometrics
id = repeat(1:4; inner=3)
t = repeat(1:3; outer=4)
g = [2, 2, 0, 0][id]
y = [0,2,5, 0,6,7, 0,0,5, 0,2,1]
spec = EventContract(events=[-1,0,1], controls=:never)
design = runevent(spec, id, t, g, y)
q = eventinference(design; clusters=Dict(1=>10, 2=>20, 3=>10, 4=>20))
@assert q.estimates == [3,3]
@assert q.vcov == [1 3; 3 9]
@assert eventcontrast(q, 0, 1).se == 2
```

The contrast is the second estimate minus the first. Its variance is 1 + 9 − 2 × 3 = 4. The covariance term matters. The estimator holds treatment cohorts and weights fixed, centers changes separately within each side of a comparison and sums all contributions for a cluster before taking outer products. Inspect `q.diagnostics` for sparse cells. Parallel trends, anticipation and interference remain substantive assumptions.

## Instrumental variables

[Six-row walkthrough](../examples/iv.jl)

`exactiv(y, d, z; controls=nothing, intercept=true, cluster=c)` accepts integer or finite rational vectors for a single regressor or instrument and matrices for several. Rows are observations. Columns of the structural matrix are the endogenous variables, optional intercept and included controls. The instrument matrix contains the excluded instruments followed by the same exogenous terms.

The procedure projects the structural regressors X onto the instrument space to get H, solves the second-stage normal equations and uses structural residuals y − Xβ to form cluster scores. It rejects insufficient rank. `checkiv` checks the projection, moment equations, inverse matrices, covariance and diagnostics against the supplied design.

`fit.diagnostics` reports a partial R² and a homoskedastic first-stage F for each endogenous variable when defined. These do not establish instrument validity or replace weak-identification-robust inference.

## Partially linear DML2

[Two-fold walkthrough](../examples/dml.jl)

```julia
using VerifiedEconometrics
y = [2,4,0,6,2,5,4,8]
d = [1,2,0,3,1,1,2,4]
x = repeat([0,1], 4)
f = repeat([1,2]; inner=4)
c = repeat([11,12,21,22]; inner=2)
fit = dmlfit(y, d, x, f; cluster=c)
@assert fit.beta == 31//20
@assert fit.variance == 2211//10000
@assert checkdml(y, d, x, f, fit; cluster=c)
```

Provide a single treatment, an integer or rational control vector or matrix, and predefined nonempty folds numbered 1 through K. All rows of a cluster must share a fold. The learner fits the outcome and treatment separately on the other folds, adds an intercept and optionally penalizes the slopes with `lambda`. The ridge penalty is added to the training Gram matrix without division by sample size.

With out-of-fold residuals v for treatment and u for outcome, the pooled slope is Σ(vu) / Σ(v²). Cluster influences sum v(u − βv) within each cluster and divide by Σ(v²). The procedure checks supplied fold membership. It cannot detect features constructed from future data or tuning on the full sample.

## Corrections and fixed effects

Use `correction=:cr0` for the unadjusted covariance. The default `:cr1` multiplies by G/(G−1) for DID and DML. DID uses the union of participating clusters over the supported horizons. IV additionally multiplies by (N−1)/(N−K), including any intercept in K.

[Fixed-effects example](../examples/quickstart.jl) compares an iterative floating-point fit with exact projection on a small two-way panel. Its degrees-of-freedom conventions are separate from the three plans. The VE1 replay interface covers DID, IV and DML. Use exact arithmetic on small audit cases, since dense projections and rational intermediates can grow quickly.
