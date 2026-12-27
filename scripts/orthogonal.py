"""Exact, standard-library replay of the IV and PLR-DML2 VE1 plans.

The caller parses the role schema. No fitted coefficients or predictions are
read here. eq(left, right, target) receives dot-product obligations.
"""
from fractions import Fraction as Q


def _dot(a, b):
    if len(a) != len(b):
        raise ValueError("dot product dimensions")
    return sum((x * y for x, y in zip(a, b)), Q(0))


def _mv(rows, vector):
    return [_dot(row, vector) for row in rows]


def _inverse(a, eq):
    """Gauss-Jordan on a fresh augmented matrix, followed by A R = I."""
    n = len(a)
    identity = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    rows = [list(map(Q, row)) + right for row, right in zip(a, identity)]
    for i in range(n):
        pivot = next((j for j in range(i, n) if rows[j][i]), None)
        if pivot is None:
            raise ValueError("singular design")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j and rows[j][i]:
                rows[j] = [x - rows[j][i] * y for x, y in zip(rows[j], rows[i])]
    inv = [row[n:] for row in rows]
    for j, col in enumerate(zip(*inv)):
        for i, row in enumerate(a):
            eq(row, list(col), identity[i][j])
    return inv


def _sample(o, data, roles):
    if o.get("correction") not in ("cr0", "cr1"):
        raise ValueError("unknown cluster correction")
    if any(not isinstance(o.get(r), str) for r in roles):
        raise ValueError("missing field")
    names = [v for r in roles for v in o[r].split(",")
             if not (r == "x" and "z" in roles and o[r] == "-")]
    if len(set(names)) != len(names) or any(
            not isinstance(data.get(c), list) or not data[c] or
            any(type(x) is not int or not -(1 << 63) <= x < (1 << 63) for x in data[c])
            for c in names):
        raise ValueError("expected distinct nonempty integer columns")
    if len({len(data[c]) for c in names}) != 1:
        raise ValueError("ragged input")
    scalar = ("y", "d", "fold", "cluster") if "fold" in roles else ("y", "cluster")
    if any("," in o[r] or o[r] not in data for r in scalar):
        raise ValueError("expected one column per scalar role")
    y, cluster = data[o["y"]], data[o["cluster"]]
    groups = {}
    for i, g in enumerate(cluster):
        groups.setdefault(g, []).append(i)
    if len(groups) < 2:
        raise ValueError("need at least two clusters")
    return y, groups


def solve_iv(o, data, eq, links=None):
    """Return scalar moment witnesses, one influence vector per cluster and CR factor."""
    y, groups = _sample(o, data, ("y", "d", "z", "x", "cluster"))
    if o.get("intercept") not in ("1", "0"):
        raise ValueError("invalid IV intercept")
    n, G = len(y), len(groups)
    w = [[1] * n] if o["intercept"] == "1" else []
    if o["x"] != "-":
        w.extend(data[c] for c in o["x"].split(","))
    x = [data[c] for c in o["d"].split(",")] + w
    z = [data[c] for c in o["z"].split(",")] + w
    k, p = len(x), len(z)
    if not (0 < k <= p <= n and k < n):
        raise ValueError("underidentified or saturated structural design")

    # Each list in x, z and h is a column. Project onto all instruments.
    zi = _inverse([_mv(z, col) for col in z], eq)
    h = []
    for col in x:
        pi = _mv(zi, _mv(z, col))
        fitted = _mv(zip(*z), pi)
        residual = [a - b for a, b in zip(col, fitted)]
        for instrument in z:
            eq(instrument, residual, Q(0))
        h.append(fitted)
    bread = _inverse([_mv(h, col) for col in h], eq)
    beta = _mv(bread, _mv(h, y))
    u = [yi - _dot(row, beta) for yi, row in zip(y, zip(*x))]
    moments = []
    for hj, xj, bj in zip(h, x, beta):
        eq(hj, u, Q(0))
        if _dot(hj, xj) <= 0:
            raise ValueError("zero projected variation")
        partial = [ui + xi * bj for ui, xi in zip(u, xj)]
        moments.append((hj, partial, xj, bj))
    influences = {}
    for g, idx in groups.items():
        scores = [sum((hj[i] * u[i] for i in idx), Q(0)) for hj in h]
        influences[g] = _mv(bread, scores)
        if links is not None:
            for j, row in enumerate(bread):
                # Reassociate the inverse and projected rows before multiplying by u.
                links[g,j] = ([_dot(row, [col[i] for col in h]) for i in idx], [u[i] for i in idx])
    factor = Q(G * (n - 1), (G - 1) * (n - k)) if o["correction"] == "cr1" else Q(1)
    return moments, influences, factor


def solve_dml(o, data, eq, links=None):
    """Cross-fit two ridge regressions per fold. Never penalize the intercept."""
    y, groups = _sample(o, data, ("y", "d", "x", "fold", "cluster"))
    if not isinstance(o.get("lambda"), str):
        raise ValueError("missing ridge penalty")
    penalty = int(o["lambda"])
    if not 0 <= penalty < (1 << 63) or str(penalty) != o["lambda"]:
        raise ValueError("invalid ridge penalty")
    d, fold = data[o["d"]], data[o["fold"]]
    labels = sorted(set(fold))
    if len(labels) < 2 or labels != list(range(1, len(labels) + 1)):
        raise ValueError("expected consecutive nonempty folds starting at 1")
    if any(len({fold[i] for i in idx}) != 1 for idx in groups.values()):
        raise ValueError("cluster split across folds")
    n, G = len(y), len(groups)
    design = [[1] * n] + [data[c] for c in o["x"].split(",")]
    uy, ud = [Q(0)] * n, [Q(0)] * n
    for label in labels:
        train = [i for i in range(n) if fold[i] != label]
        test = [i for i in range(n) if fold[i] == label]
        cols = [[col[i] for i in train] for col in design]
        gram = [_mv(cols, col) for col in cols]
        for j in range(1, len(gram)):
            gram[j][j] += penalty
        inv = _inverse(gram, eq)
        for target, residuals in ((y, uy), (d, ud)):
            b = _mv(inv, _mv(cols, [target[i] for i in train]))
            err = [target[i] - _dot(row, b) for i, row in zip(train, zip(*cols))]
            for j, col in enumerate(cols):
                eq(col, err, penalty * b[j] if j else Q(0))
            for i in test:
                row = [col[i] for col in design]
                residuals[i] = target[i] - _dot(row, b)
                eq(row, b, target[i] - residuals[i])
    den = _dot(ud, ud)
    if den <= 0:
        raise ValueError("no residual treatment variation")
    beta = _dot(ud, uy) / den
    u = [a - beta * b for a, b in zip(uy, ud)]
    eq(ud, u, Q(0))
    influences = {g: [sum((ud[i] * u[i] for i in idx), Q(0)) / den]
                  for g, idx in groups.items()}
    if links is not None:
        for g, idx in groups.items():
            links[g,0] = ([ud[i]/den for i in idx], [u[i] for i in idx])
    factor = Q(G, G - 1) if o["correction"] == "cr1" else Q(1)
    return [(ud, uy, ud, beta)], influences, factor
