# Public API

```@meta
CurrentModule = VerifiedEconometrics
```

The 1.x compatibility commitment covers the functions and types listed here,
their documented call forms and the result fields described in the guides.
It also covers the meaning of the estimator options, input units and audit
statuses. New fields may be added. Access results by name. Internal solvers,
workspace layouts, diagnostics text and the standalone source modules are
implementation details.

## Event studies

Choose a contrast and a comparison group before computing effects. The reference period is −1. An unsupported horizon is never a zero effect.

```@docs
EventContract
EventViolation
eventdid
runevent
checkevent
eventid
eventweights
eventchange
eventinference
eventcontrast
writeevent
```

## Instrumental variables

Supply the original outcome, endogenous regressors, instruments and cluster labels to the checker.

```@docs
exactiv
checkiv
```

## Partially linear DML

Assign all observations of each cluster to one fold. Fold labels are part of the input.

```@docs
dmlfit
checkdml
```

## Fixed effects and inference

Fit an absorbed regression and inspect a reported cell. The exact and numerical paths use different representations of the input.

```@docs
exactfit
highdimfit
balancedfit
clusterinfer
certifycell
compatible_dof
```

## Decimal certificates

Store the units separately from the integer rows. Call the four qualified functions with the module prefix.

```@docs
FEPanel
loadpanel
savepanel
VerifiedEconometrics.prepare
VerifiedEconometrics.suggest
VerifiedEconometrics.certify
VerifiedEconometrics.certify_at
writecertificate
```

## Research plans and independent replay

Keep the input identifier before estimation. Evidence exports contain observations. A checked replay and a checked Lean proof have separate receipt fields.

```@docs
ResearchPlan
planprompt
proposeplan
planid
runplan
writeaudit
proveplan
```
