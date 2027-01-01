"""Index census of block-to-crossed lines. No numerical eigenvalues."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, prod
from verify_gluing import LINES, slot
from verify_matching import units, g, q, add, mul, one, scale, weil
from verify_crossed import target, relabel

if not __debug__:
    raise RuntimeError("Enable assertions")

PH = range(4)
SHIFTS = (0, 1, 2)
# Hom, Ext1, reverse Hom, reverse Ext1, count of singular differences
PIN = {
    "signed": [
        (1536, 4096, 1536, 4096, 24576),
        (566016, 1012992, 0, 0, 0),
        (25912832, 10362880, 0, 0, 12736),
    ],
    "original": [
        (0, 0, 1024, 6016, 39680),
        (513216, 853816, 0, 0, 9728),
        (23677056, 7849856, 0, 0, 19472),
    ],
}


def line_type(x, y, power):
    # Diagonal and complex upper right.
    z = g.qmul(x, g.qconj(y))
    return (
        power * g.qmul(x, g.qconj(x))[0],
        power * g.qmul(y, g.qconj(y))[0],
        power * z[0],
        power * z[1],
    )


def letter(power, exponent):
    return line_type(one, units[exponent % 4], power)


def signed(k):
    ans = []
    for i, a, b in product(PH, (-1, 1), (-1, 1)):
        j = -k - i + (2 if a != b else 0)
        ans.append((letter(a, i), letter(b, j)))
    return ans


def old(k):
    def convert(item, j):
        (a, b), c = slot(item, j, k)
        return line_type(q(*a), q(*b), c)

    return [tuple(convert(w, j) for j in (0, 1)) for w in LINES]


def character(rows):
    def char(x, j):
        a, b, u, v = x
        assert a * b == u * u + v * v
        return {
            w: c
            for w, c in [
                ((), one),
                ((j, j + 4), q(a)),
                ((j + 2, j + 6), q(b)),
                ((j, j + 6), q(u, v)),
                ((j + 2, j + 4), q(u, -v)),
            ]
            if c != g.Q0
        }

    return add(*(mul(char(s, 0), char(t, 1)) for s, t in rows))


def corner(rows, k, tau):
    return [(a, c, b, d) for (a, b), (c, d) in product(rows[k], rows[(tau - k) % 4])]


@cache
def invariants(a, b, c, d):
    # Order zX,zY,wX,wY. Off block [[-a,c],[d,-b]].
    diag = (c[0] - a[0], d[0] - b[0], d[1] - a[1], c[1] - b[1])
    edges = {(0, 2): a, (1, 3): b, (0, 3): c, (1, 2): d}

    def minors(s):
        value = 0
        for subset in combinations(PH, s):
            value += prod(diag[i] for i in subset)
            for (i, j), e in edges.items():
                if i in subset and j in subset:
                    value -= (e[2] ** 2 + e[3] ** 2) * prod(
                        diag[pos] for pos in subset if pos != i and pos != j
                    )
        return value

    def cm(x, y):
        return g.qmul(q(*x[2:]), q(*y[2:]))

    det = g.qsub(cm(a, b), cm(c, d))
    es = (1, sum(diag), minors(2), minors(3), minors(4) + det[0] ** 2 + det[1] ** 2)
    # For signed slots H is congruent to diag(-a,-b,c,d) when the
    # four covectors are independent. The sign and absolute determinant
    # here are computed without the expansion in principal minors.
    if all(x[0] == x[1] and abs(x[0]) == 1 for x in (a, b, c, d)):
        unweighted = [q(x[0] * x[2], x[0] * x[3]) for x in (a, b, c, d)]
        change = g.qsub(g.qmul(*unweighted[:2]), g.qmul(*unweighted[2:]))
        degree = change[0] ** 2 + change[1] ** 2
        signs = (-a[0], -b[0], c[0], d[0])
        assert es[4] == prod(signs) * degree
        if degree:
            assert inertia(es, 0) == (signs.count(-1), 4, degree)
    return es


@cache
def inertia(es, t):
    # e_s(H+tI) by translating the degree-four characteristic polynomial.
    shifted = [
        sum(comb(4 - j, i - j) * t ** (i - j) * es[j] for j in range(i + 1))
        for i in range(5)
    ]
    signs = [v > 0 for v in shifted if v]
    index = sum(u != v for u, v in zip(signs, signs[1:]))
    rank = max(i for i, v in enumerate(shifted) if v)
    assert rank >= 2
    return index, rank, abs(shifted[4])


def local_counts(blocks, crossed):
    table = Counter()
    for u, v, w, x in blocks:
        for a, b, c, d in crossed:
            table[invariants(u, v, a, b), invariants(w, x, c, d)] += 1
    assert sum(table.values()) == 256**2
    return table


def census(table, t):
    dims = [0] * 9
    degenerate = 0
    for (a, b), count in table.items():
        x, r, m = inertia(a, t)
        y, s, n = inertia(b, t)
        if r + s != 8:
            degenerate += count
        dims[x + y] += m * n * count
    return tuple(dims), degenerate


def main():
    mixed = [signed(k) for k in PH]
    for kind, family, m in [
        ("signed", mixed, 8),
        ("original", [old(k) for k in PH], 1),
    ]:
        seen = {}
        chars = [character(c) for c in family]
        for k, h in enumerate(chars):
            assert h == add({(): q(16)}, scale(weil(0, k), q(m)))
        for tau in (0, 1):
            total = add(
                *(
                    mul(h, relabel(chars[(tau - i) % 4], (8, 9, 10, 11)))
                    for i, h in enumerate(chars)
                )
            )
            assert total == add({(): q(1024)}, scale(target(tau), q(2 * m * m)))
            for i, j in product(PH, repeat=2):
                table = local_counts(corner(family, i, tau), corner(mixed, j, tau))
                for t in SHIFTS:
                    dims, nulls = census(table, t)
                    assert (
                        sum((-1) ** h * n for h, n in enumerate(dims))
                        == 256**2 * t**8 + 32 * m * m * 8**2
                    )
                    val = dims[0], dims[1], dims[8], dims[7], nulls
                    assert val == PIN[kind][t]
                    seen[t] = val
        for t, row in seen.items():
            print(kind, "shift", t, "32 corner pairs", row)


if __name__ == "__main__":
    main()
