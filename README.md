# VerifiedEconometrics.jl

VerifiedEconometrics estimates small econometric models in Julia and lets a second implementation check the results. It uses exact fractions for coefficients and cluster covariance matrices, so you can distinguish a change in the calculation from a difference in rounding.

| Design | Julia entry point | Example |
| --- | --- | --- |
| Staggered difference-in-differences | `runevent`, `eventinference`, `eventcontrast` | [Compare two event times](examples/did.jl) |
| Instrumental variables | `exactiv`, `checkiv` | [Verify a Wald ratio and a clustered variance](examples/iv.jl) |
| Partially linear DML2 | `dmlfit`, `checkdml` | [Keep each cluster in one fold](examples/dml.jl) |
| Fixed effects | `highdimfit`, `exactfit` | [Compare floating-point and exact fits](examples/quickstart.jl) |

## Install

Use Julia 1.13 or later in the 1.x series. To install the tagged release in your active environment, run the following in Julia.

```julia
import Pkg
Pkg.add(url="https://github.com/beibeihk/VerifiedEconometrics.jl.git", rev="v1.0.0")
using VerifiedEconometrics
```

Estimation runs in Julia alone. Independent replay uses the Python standard library. Formal checks additionally require Lean 4.24.0. See the [verification guide](docs/verification.md) for setup and trust assumptions.

## Check a six-row IV calculation

```julia
using VerifiedEconometrics

y = [3, 4, 8, 4, 10, 16]
d = [1, 2, 3, 2, 4, 6]
z = [0, 0, 0, 1, 1, 1]
c = [4, 5, 6, 4, 5, 6]

fit = exactiv(y, d, z; cluster=c)
@assert checkiv(fit, y, d, z; cluster=c)
@assert fit.coef == [5//2, 0]
@assert fit.vcov[1, 1] == 35//192
```

The two instrument groups differ by 5 in mean outcome and by 2 in mean treatment. Their ratio is the slope, 5/2. The second coefficient is the intercept. The three clusters make the arithmetic easy to check but provide little basis for statistical inference.

To run another example from the installed package, use `include(joinpath(pkgdir(VerifiedEconometrics), "examples", "dml.jl"))`.

## Independent replay

A `ResearchPlan` fixes the model, column roles and variance correction. Save the input identifier separately before estimation. With Python available, the following code reuses the IV data above.

```julia
data = (; y, d, z, c)
plan = ResearchPlan("iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1")
key = planid(plan, data)
audit = proveplan(plan, data; expect=key, lean=false)
println(audit.receipt)
```

Set `lean=true` to run the kernel on the generated proof. Python independently reconstructs the estimates and cluster contributions from the supplied columns. Lean checks exact arithmetic and fold conditions in the generated representation. The translation into that representation is trusted. No check establishes causal identification.

**Privacy.** Exported evidence contains individual observations. Treat it and generated proofs as sensitive whenever the source data are sensitive.

[Model assumptions and inputs](docs/models.md) · [Audit walkthrough](docs/verification.md) · [Tests and contributions](CONTRIBUTING.md) · [MIT license](LICENSE)

## Development

Kun Huang maintains this package. OpenAI Codex and its subagents contributed substantially to the Julia estimators, Python replay, Lean proofs, synthetic tests and documentation. The library does not call an AI service. A user-supplied callback can propose a plan for review.
