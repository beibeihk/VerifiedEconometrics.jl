# VerifiedEconometrics.jl

[![Package checks](https://github.com/beibeihk/VerifiedEconometrics.jl/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/beibeihk/VerifiedEconometrics.jl/actions/workflows/ci.yml)  [**Public API**](https://beibeihk.github.io/VerifiedEconometrics.jl/api.html) · [**Model guide**](docs/models.md) · [**Verification guide**](docs/verification.md) · [**Examples**](examples) · [**Releases**](https://github.com/beibeihk/VerifiedEconometrics.jl/releases)

**Check an econometric result down to the last fraction.** Estimate treatment effects, instrumental variables models and partially linear DML models in Julia. Inspect how each cluster contributes to uncertainty, replay the calculation independently in Python, or check the resulting equations with Lean.

## Install

Use Julia 1.13 or a newer 1.x release. While General registration is pending, install the current development version from GitHub.

```julia
import Pkg
Pkg.add(url="https://github.com/beibeihk/VerifiedEconometrics.jl.git", rev="main")
using VerifiedEconometrics
```

Both estimation examples run in Julia alone. For the exact code behind the original figures, use [the archived pre-registration snapshot](https://github.com/beibeihk/VerifiedEconometrics.jl/releases/tag/v1.0.0-rc.1).

## Did the policy wear off, or did the sample change?

Five towns report outcomes for five years. Two towns adopt a policy in year 3 and gain 2 units each. One adopts in year 5 and gains 8. The last two never adopt. Each treated town keeps its gain.

![At adoption the average is 4 across three treated towns. One year later only the two early adopters remain observable, averaging 2. Restricting both estimates to those two towns gives 2 at both horizons.](docs/assets/cohort-mix.png)

Run this synthetic event study to see which part of the change comes from cohort composition.

```julia
using VerifiedEconometrics

id = repeat(1:5, inner=5)
t  = repeat(1:5, outer=5)
g  = [3, 3, 5, 0, 0][id]           # first treated year, 0 for never
gain = [2, 2, 8, 0, 0][id]
y = 10 .* id .+ t .+ gain .* (t .>= g)

function study(composition)
    plan = EventContract(events=[-1, 0, 1], controls=:notyet, composition=composition)
    runevent(plan, id, t, g, y)
end

a = eventchange(study(:available), 0, 1)
b = eventchange(study(:common), 0, 1)
@show a.total a.within a.control_mix a.cohort_mix b.total
```

```text
a.total = -2//1
a.within = 0//1
a.control_mix = 0//1
a.cohort_mix = -2//1
b.total = 0//1
```

At adoption the treated average is **(2 + 2 + 8) / 3 = 4**. A year later we would need year 6 to observe the late adopter. Only the two early adopters contribute, so the average falls to **2**. The entire decline comes from the change in cohort weights.

With `:common`, the same treated cohorts contribute at both horizons. Here both estimates equal 2. This changes the population the estimate describes. In other panels, the set of eligible controls can still change.

**Try it.** Change the third gain from 8 to 2 and rerun the block. The late adopter still drops out. Why is the composition term now zero?

## Verify a six-row IV estimate

With one binary instrument, you can check the slope by hand. The difference in mean outcomes is 5 and the difference in mean treatment is 2. Their ratio gives the same slope as two-stage least squares.

```julia
using VerifiedEconometrics

y = [3, 4, 8, 4, 10, 16]
d = [1, 2, 3, 2, 4, 6]
z = [0, 0, 0, 1, 1, 1]
c = [4, 5, 6, 4, 5, 6]             # cluster IDs

fit = exactiv(y, d, z, cluster=c)
@assert checkiv(fit, y, d, z, cluster=c)
@assert fit.coef[1] == 5//2
@assert fit.vcov[1, 1] == 35//192
```

Julia writes exact fractions with `//`. The fraction `35//192` is the **clustered variance** of the slope. Its square root is the standard error. Three clusters make the arithmetic easy to inspect but give little basis for inference.

### Replay the IV calculation independently

Reuse the four vectors above. On first replay, CondaPkg provisions Python in the project environment. To use an existing Python 3.11+ executable, set `ENV["VE_PYTHON"]` to its path. A research plan records the variable roles and the finite-sample correction. For an audit, save the plan identifier separately before fitting the model.

```julia
data = (; y, d, z, c)
plan = ResearchPlan("iv y=y d=d z=z x=- intercept=1 cluster=c correction=cr1")
key = planid(plan, data)
audit = proveplan(plan, data, expect=key, lean=false)
println(audit.receipt)
```

Look for `"replay": "checked"` in the receipt. Python recomputes the coefficients, cluster contributions and full covariance matrix from the supplied rows. With `lean=false` the receipt also says `"lean": "not run"`. To check the generated proof, [set up Lean 4.24.0](docs/verification.md) and pass `lean=true`.

**Scope and privacy.** The Lean kernel checks the translated equations. The translation, data provenance and identifying assumptions still require review. Exact arithmetic works best on small audit cases. Exported evidence contains row-level data, and proofs may reveal them.

## Explore the models

| Question | Julia functions | Runnable example |
| --- | --- | --- |
| How much does covariance matter when comparing two event times? | `eventinference`, `eventcontrast` | [Difference-in-differences](examples/did.jl) |
| Which cohorts enter each event time? | `runevent`, `eventchange` | [Cohorts and weights](examples/event_contract.jl) |
| Can I recover the Wald ratio and check the first stage? | `exactiv`, `checkiv` | [Instrumental variables](examples/iv.jl) |
| Did any cluster cross a training and evaluation boundary? | `dmlfit`, `checkdml` | [Partially linear DML2](examples/dml.jl) |
| How close is an iterative fixed-effects fit to exact projection? | `highdimfit`, `exactfit` | [Two-way fixed effects](examples/quickstart.jl) |

To run the DML example directly from the installed package, use

```julia
using VerifiedEconometrics
include(joinpath(pkgdir(VerifiedEconometrics), "examples", "dml.jl"))
```

## Tests and coverage

[![Package line coverage](https://img.shields.io/endpoint?url=https%3A%2F%2Fbeibeihk.github.io%2FVerifiedEconometrics.jl%2Fcoverage.json)](https://beibeihk.github.io/VerifiedEconometrics.jl/coverage.html)

Each [CI run](https://github.com/beibeihk/VerifiedEconometrics.jl/actions/workflows/ci.yml) records line coverage by source file and checks the synthetic proofs with Lean. The badge links to the most recent published report.

### What was tested in v1.0.0-rc.1?

![Six synthetic IV, DID and DML cases passed independent replay and Lean checks. Python rejected 23 altered inputs or results. Lean rejected 38 deliberately invalid claims.](docs/assets/verification.png)

The [snapshot test suite](https://github.com/beibeihk/VerifiedEconometrics.jl/tree/v1.0.0-rc.1/test) passed 1,261 Julia assertions. The figure summarizes a separate local run of the [verification tests](https://github.com/beibeihk/VerifiedEconometrics.jl/blob/v1.0.0-rc.1/test/acceptance.py) on synthetic cases of 6–25 rows. The common-cohort test uses a different panel from the tutorial above. The negative tests include a changed covariance entry and a cluster split across folds. These checks concern the supplied cases. They cannot establish parallel trends, instrument validity or the absence of data leakage upstream.

To reproduce the figure's checks from the [v1.0.0-rc.1 source](https://github.com/beibeihk/VerifiedEconometrics.jl/tree/v1.0.0-rc.1), follow the [toolchain setup](docs/verification.md) and run this command at the repository root.

```sh
python -B -S -X utf8 test/acceptance.py --lean
```

## Contributing

[Report a reproducible issue](https://github.com/beibeihk/VerifiedEconometrics.jl/issues) or [run the tests and contribute](CONTRIBUTING.md). Small synthetic examples with a hand calculation are especially useful. Please keep confidential observations out of public issues.

Kun Huang maintains VerifiedEconometrics.jl under the [MIT license](LICENSE). OpenAI Codex and its subagents contributed substantially to the Julia estimators, Python replay, Lean proofs, synthetic tests and documentation. The package runs locally without an AI service. An optional user-supplied callback can propose a research plan for review.
