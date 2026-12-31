"""Small integer exterior algebra. A bit mask indexes an increasing monomial."""

from collections import defaultdict
from itertools import combinations
import numpy as np


def add(*terms):
    out = defaultdict(int)
    for a, x in terms:
        for k, c in x.items():
            out[k] += int(a) * c
    return {k: c for k, c in out.items() if c}


def sign(i, j):
    s = 0
    while i:
        b = i & -i
        s += (j & (b - 1)).bit_count()
        i -= b
    return (-1) ** (s % 2)


def wedge(x, y):
    out = defaultdict(int)
    for i, a in x.items():
        for j, b in y.items():
            if not i & j:
                out[i | j] += a * b * sign(i, j)
    return {k: c for k, c in out.items() if c}


def d(i, x):
    bit = 1 << i
    return {k - bit: c * sign(bit, k) for k, c in x.items() if k & bit}


def form(m):
    return {
        (1 << i) + (1 << j): int(m[i, j])
        for i, j in combinations(range(len(m)), 2)
        if m[i, j]
    }


def rank(rows, p=1009):
    """Incremental rank over a prime field. Only used for lower bounds."""
    pivots = {}
    for row in rows:
        r = {k: int(a) % p for k, a in row.items() if a % p}
        while r:
            i = min(r)
            a = r[i]
            if i not in pivots:
                z = pow(a, -1, p)
                pivots[i] = {j: v * z % p for j, v in r.items()}
                break
            for j, b in pivots[i].items():
                v = (r.get(j, 0) - a * b) % p
                if v:
                    r[j] = v
                else:
                    r.pop(j, None)
    return len(pivots)


def units(n):
    return np.eye(n, dtype=np.int64)


def clifford():
    # Cayley-Dickson multiplication in H + H ell, via signed permutations.
    e = units(4)
    left, right = [], []
    for i in range(1, 4):
        j, k = i % 3 + 1, (i + 1) % 3 + 1
        a = np.outer(e[i], e[0]) + np.outer(e[k], e[j])
        b = np.outer(e[i], e[0]) - np.outer(e[k], e[j])
        left.append(a - a.T)
        right.append(b - b.T)
    c = np.diag([1, -1, -1, -1])
    z = 0 * e
    m = [np.block([[lhs, z], [z, r]]) for lhs, r in zip(left, right)]
    m += [
        np.block([[z, -r @ c], [lhs @ c, z]]) for lhs, r in zip([e] + left, [e] + right)
    ]
    assert all(np.array_equal(a.T, -a) and np.array_equal(a @ a, -units(8)) for a in m)
    assert all(not (a @ b + b @ a).any() for a, b in combinations(m, 2))
    return m, left, right
