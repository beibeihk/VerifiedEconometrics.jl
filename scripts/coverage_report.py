"""Publish per-file Julia line counts to the workflow summary and docs."""
from pathlib import Path
import json
import re
import sys


def counts(source):
    # A file can be instrumented in several Julia worker processes.
    paths = list(source.parent.glob(source.name + ".*.cov"))
    plain = source.with_suffix(".jl.cov")
    if plain.exists():
        paths.append(plain)
    if not paths:
        raise SystemExit(f"Missing Julia coverage for {source}")
    measured, hit = set(), set()
    for path in paths:
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            match = re.match(r"^\s*(\d+)\s", line)
            if match:
                measured.add(i)
                if int(match[1]):
                    hit.add(i)
    return len(hit), len(measured)


root = Path(__file__).resolve().parents[1]
# The two standalone entry points are exercised by separate Python-driven tests.
sources = sorted(p for p in (root / "src").glob("*.jl")
                 if p.name not in {"VerifiedResearch.jl", "VerifiedEvents.jl"})
rows = [(p.name, *counts(p)) for p in sources]
for name, hits, total in rows:
    if hits == 0:
        raise SystemExit(f"No lines exercised in {name}")
passed = sum(row[1] for row in rows)
total = sum(row[2] for row in rows)
rate = passed / total
print("# Package line coverage\n")
print("Julia instrumented lines in the installed package. The two standalone "
      "entry points run separately and are excluded.\n")
print("| Source | Lines hit | Measured | Coverage |")
print("| --- | ---: | ---: | ---: |")
for name, hits, n in [*rows, ("Total", passed, total)]:
    print(f"| {name} | {hits} | {n} | {hits/n:.1%} |")
Path(sys.argv[1]).write_text(json.dumps(dict(
    schemaVersion=1, label="coverage", message=f"{rate:.1%}",
    color="brightgreen" if rate >= .9 else "blue")), encoding="utf-8")
