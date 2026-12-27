# Testing a change

Use Julia 1.13 or a later Julia 1.x release. From a checkout, run the package tests in an isolated test environment.

```sh
julia --project=. -e 'using Pkg; Pkg.instantiate(); Pkg.test()'
```

The default suite uses synthetic fixtures. To exercise the optional long fixed-effect stress cases, set `VE_STRESS=1`. To run the contract checks separately with a single Julia thread, use Python 3.11 or newer.

```sh
python -B -S -X utf8 test/acceptance.py
python -B -S -X utf8 test/proof_events.py
```

Add `--lean` to either command to run the Lean 4.24.0 kernel. See [tool setup](docs/verification.md). Both runners support `--out` with a new directory. The acceptance runner also supports `--install` to check offline installation from an existing Julia dependency cache. Set `VE_JULIA` if the Julia executable is outside PATH.

For estimator changes, include a hand-checkable example, a rejection case and an explanation of any new assumptions. Keep synthetic examples reproducible. Never submit confidential microdata, generated audit bundles from real studies, access credentials or local paths.
