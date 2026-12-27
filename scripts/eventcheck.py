"""Independently replay a balanced-panel event-study certificate.

This checks the contrasts defined by panel.csv and design.csv. It makes no
claim about parallel trends, sample selection or identification. All sums are
Python integers and all estimates are exact fractions in the original units.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import zip_longest
import io
import json
from pathlib import Path
import re


HEADERS = {
    "panel.csv": "id,time,cohort,y",
    "design.csv": "event,controls,composition,scale",
    "cells.csv": "g,event,t,base,status,nt,nc,a,b,num,den,used",
    "effects.csv": "event,status,num,den,weight,cohorts",
}


def _rows(folder, name):
    """The wire format has literal commas, no CSV escapes and LF line ends."""
    header = HEADERS[name]
    width = header.count(",") + 1
    try:
        source = (io.StringIO(folder[name].decode("utf-8"), newline="") if isinstance(folder, dict)
                  else (folder / name).open("r", encoding="utf-8", newline=""))
        with source as stream:
            if stream.readline() != header + "\n":
                raise ValueError(f"{name}: incorrect header or line ending")
            for line, raw in enumerate(stream, 2):
                if not raw.endswith("\n") or any(c in raw for c in ('"', "\r", "\0")):
                    raise ValueError(f"{name}:{line}: malformed record")
                fields = raw[:-1].split(",")
                if len(fields) != width:
                    raise ValueError(f"{name}:{line}: wrong number of columns")
                yield fields
    except (OSError, UnicodeError) as exc:
        raise ValueError(f"{name}: cannot read UTF-8 records") from exc


def _integer(text, name, line):
    if len(text) <= 20 and re.fullmatch(r"0|-?[1-9][0-9]*", text):
        value = int(text)
        if -(1 << 63) <= value < (1 << 63):
            return value
    raise ValueError(f"{name}:{line}: expected a decimal Int64")


def _design(folder):
    events = []
    seen = set()
    design = None
    for line, (event, controls, composition, scale) in enumerate(_rows(folder, "design.csv"), 2):
        event = _integer(event, "design.csv", line)
        scale = _integer(scale, "design.csv", line)
        settings = (controls, composition, scale)
        if controls not in ("never", "notyet") or composition not in ("available", "common"):
            raise ValueError(f"design.csv:{line}: unknown estimator option")
        if scale <= 0 or (design is not None and settings != design):
            raise ValueError(f"design.csv:{line}: scale must be positive and settings constant")
        if event in seen:
            raise ValueError(f"design.csv:{line}: duplicate event")
        seen.add(event)
        events.append(event)
        design = settings
    if design is None:
        raise ValueError("design.csv: at least one event is required")
    return events, *design


def _panel(folder):
    """Check the ordered keys and accumulate one outcome vector per cohort."""
    counts, totals = Counter(), {}
    previous = first = last = unit_group = None
    for line, fields in enumerate(_rows(folder, "panel.csv"), 2):
        unit, time, group, outcome = (_integer(v, "panel.csv", line) for v in fields)
        if time <= 0 or group < 0 or (previous is not None and (unit, time) <= previous):
            raise ValueError(f"panel.csv:{line}: invalid time, cohort or key order")
        if previous is None:
            first = time
        if previous is None or unit != previous[0]:
            if previous is not None:
                if last is None:
                    last = previous[1]
                if previous[1] != last or time != first:
                    raise ValueError(f"panel.csv:{line}: unbalanced panel")
            unit_group = group
            counts[group] += 1
            if group not in totals:
                totals[group] = []
        elif time != previous[1] + 1 or group != unit_group:
            raise ValueError(f"panel.csv:{line}: nonconsecutive years or changing cohort")
        years = totals[group]
        offset = time - first
        if offset == len(years):
            years.append(outcome)
        else:
            years[offset] += outcome
        previous = (unit, time)
    if previous is None:
        raise ValueError("panel.csv: empty panel")
    if last is not None and previous[1] != last:
        raise ValueError("panel.csv: unbalanced final unit")
    return first, previous[1], counts, totals


def _controls(counts, totals, width, controls):
    # A suffix contains all strictly later adoption cohorts plus never adopters.
    # Keeping the never-only endpoint also covers a panel with no never adopters.
    positive = sorted(g for g in counts if g > 0) if controls == "notyet" else []
    suffix = [(counts[0], totals.get(0, [0] * width))]
    for g in reversed(positive):
        number, sums = suffix[-1]
        suffix.append((number + counts[g], [x + y for x, y in zip(sums, totals[g])]))
    suffix.reverse()

    def at(g, cutoff):
        n, ys = suffix[bisect_right(positive, cutoff)]
        # For leads, g itself can still be untreated at both dates.
        exclude = controls == "notyet" and g > cutoff
        return n - (counts[g] if exclude else 0), ys, exclude

    return at


def _status(event, first, last, base, target, nc):
    if event == -1:
        return "reference"
    if base < first or base > last:
        return "no_base"
    if not first <= target <= last:
        return "outside"
    return "ok" if nc else "no_controls"


def _check_table(folder, name, expected):
    columns = HEADERS[name].split(",")
    actual = _rows(folder, name)
    try:
        for line, (row, values) in enumerate(zip_longest(actual, expected), 2):
            if row is None or values is None:
                raise ValueError(f"{name}:{line}: missing or extra row")
            for column, given, value in zip(columns, row, values, strict=True):
                if given != str(value):
                    raise ValueError(f"{name}:{line}: wrong {column}, expected {value}")
    finally:
        actual.close()


def verify(folder: Path) -> dict:
    """Recompute all cells and effects or raise ValueError at the first mismatch."""
    folder = folder if isinstance(folder, dict) else Path(folder)
    events, controls, composition, scale = _design(folder)
    first, last, counts, totals = _panel(folder)
    targets = sorted(g for g in counts if first <= g <= last)
    pool = _controls(counts, totals, last - first + 1, controls)

    def support(g, event):
        base, target = g - 1, g + event
        nc, ys, exclude = pool(g, max(base, target))
        state = _status(event, first, last, base, target, nc)
        return state, nc, ys, exclude

    eligible = set(targets)
    if composition == "common":
        eligible = {g for g in targets if all(
            support(g, e)[0] == "ok" for e in events if e != -1)}

    effects = []

    def cells():
        for event in events:
            selected, weight, numerator = [], 0, Fraction(0)
            for g in targets:
                base, target, nt = g - 1, g + event, counts[g]
                state, nc, ys, exclude = support(g, event)
                row = (g, event, target, base, state, nt, nc)
                if state != "ok":
                    yield (*row, "NA", "NA", "NA", "NA", 0)
                    continue
                t, r = target - first, base - first
                a = totals[g][t] - totals[g][r]
                b = ys[t] - ys[r] - (a if exclude else 0)
                value = (Fraction(a, nt) - Fraction(b, nc)) / scale
                use = g in eligible
                if use:
                    selected.append(str(g))
                    weight += nt
                    numerator += nt * value
                yield (*row, a, b, value.numerator, value.denominator, int(use))
            if weight:
                value = numerator / weight
                effects.append((event, "ok", value.numerator, value.denominator,
                                weight, "|".join(selected)))
            else:
                state = "reference" if event == -1 else "unsupported"
                effects.append((event, state, "NA", "NA", 0, "-"))

    _check_table(folder, "cells.csv", cells())
    _check_table(folder, "effects.csv", effects)
    return {"status": "verified", "cells": len(targets) * len(events), "effects": len(events)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    try:
        print(json.dumps(verify(parser.parse_args().folder)))
    except ValueError as exc:
        parser.exit(1, f"rejected: {exc}\n")
