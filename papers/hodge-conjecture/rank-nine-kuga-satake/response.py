"""Exterior action in holomorphic and antiholomorphic coordinates."""

from fractions import Fraction as Q
from itertools import combinations, product, permutations
from collections import Counter
import numpy as np
from exterior import clifford, units, add, d, wedge, rank, form

m = clifford()[0]
j = np.array([[0, 1], [-1, 0]])
pairs = list(combinations(range(16), 2))
theta = {(1 << a) + (1 << (16 + a)): 1 for a in range(16)}
t2 = wedge(theta, theta)
j2 = form(np.kron(units(8), j))
h = units(120) + 2 * np.outer(
    [j2.get((1 << a) + (1 << b), 0) for a, b in pairs],
    [j2.get((1 << a) + (1 << b), 0) for a, b in pairs],
)
ia, ib = np.array(pairs).T


def quartic(h):
    return {
        (1 << a) + (1 << b) + (1 << (16 + c)) + (1 << (16 + d)): 2 * int(h[i, k])
        for i, (a, b) in enumerate(pairs)
        for k, (c, d) in enumerate(pairs)
        if h[i, k]
    }


def compound(a):
    return (
        a[ia[:, None], ia] * a[ib[:, None], ib]
        - a[ib[:, None], ia] * a[ia[:, None], ib]
    )


def spectra():
    v = h.copy()
    for q, a in enumerate(m, 1):
        v += compound(np.kron(a, units(2)))
        if q in (2, 4, 7):
            # Scalar polynomial annihilation and traces certify multiplicities.
            counts = {
                2: {-1: 28, 1: 56, 3: 35, 19: 1},
                4: {-3: 10, -1: 24, 1: 36, 3: 40, 5: 9, 21: 1},
                7: {-4: 21, 0: 35, 4: 63, 24: 1},
            }[q]
            # Python integer products, with no fixed-width overflow.
            ident = units(120).astype(object)
            poly = power = ident
            for k, b in enumerate(counts):
                assert np.trace(power) == sum(c * t**k for t, c in counts.items())
                power = power @ v
                poly = poly @ (v - b * ident)
            assert not poly.any()
            # Delete the H^2 of each elliptic factor. Every two holomorphic
            # indices still occur with two disjoint antiholomorphic indices.
            pairs_left = [(k % 65536, k >> 16) for k in quartic(v) if not k & (k >> 16)]
            assert (
                len({x for x, y in pairs_left})
                == len({y for x, y in pairs_left})
                == 120
            )
            assert len(pairs_left) == {2: 256, 4: 424, 7: 616}[q]
            print("q", q, counts, "disjoint terms", len(pairs_left))
    return v


def contract(p, x):
    return add(*[(v, d(b, d(a, x))) for a, b in pairs if (v := int(p[a, b]))])


def lower(p, x):
    return add(
        *[
            (int(p[a, b]), wedge({1 << (16 + b): 1}, d(a, x)))
            for a in range(16)
            for b in range(16)
            if p[a, b]
        ]
    )


def blocks():
    s0 = np.diag([1, 0])
    s1 = np.array([[0, 1], [1, 0]])
    s2 = np.diag([0, 1])
    u = [a @ b for a, b in combinations(m, 2)]
    z = units(8)
    z[1, 1] = -1
    z[2:, 2:] = 0
    return (
        [np.kron(a, b) for a in m for b in [s0, s1, s2]],
        [np.kron(a, b) for a in u for b in [s0, s1, s2]],
        [np.kron(z, j)],
        [np.kron(units(8), j)],
    )


def inconsistent(f, subset, mask):
    """Try i_p K = (i_p F) F for a single antiholomorphic coefficient of K."""
    basis = {}
    for p in subset:
        rhs = wedge(contract(p, f), f)
        for i, g in pairs:
            key = (1 << i) + (1 << g)
            # Transpose of contraction is exterior multiplication.
            row = wedge(form(p), {key: 1})
            const = rhs.get(key + (mask << 16), 0)
            if const:
                row[65536] = const
            while row:
                pivot = min(row)
                x = row[pivot]
                if pivot == 65536:
                    return x
                if pivot not in basis:
                    basis[pivot] = {s: Q(a, x) for s, a in row.items()}
                    break
                for s, bv in basis[pivot].items():
                    val = row.get(s, 0) - x * bv
                    if val:
                        row[s] = val
                    else:
                        row.pop(s, None)
    return 0


def invariants():
    # Trivial multiplicity via the Weyl character formula for B4.
    # Double all weights to avoid halves. Two copies of the spin module.
    rho = (7, 5, 3, 1)
    ch = [Counter() for k in range(7)]
    ch[0][(0,) * 4] = 1
    for w in list(product([-1, 1], repeat=4)) * 2:
        for k in range(6, 0, -1):
            for t, c in ch[k - 1].items():
                ch[k][tuple(x + y for x, y in zip(t, w))] += c
    counts = [0] * 7
    for perm in permutations(rho):
        inv = sum(a < b for a, b in combinations(perm, 2))
        for signs in product([-1, 1], repeat=4):
            t = tuple(r - u * s for r, u, s in zip(rho, perm, signs))
            for k in range(7):
                counts[k] += (-1) ** (inv + signs.count(-1)) * ch[k][t]
    assert counts == [1, 0, 1, 0, 2, 0, 2]
    print("B4 invariant dimensions", counts)


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    invariants()
    f = quartic(spectra())
    a, b, c, z = blocks()
    t3, tf = wedge(theta, t2), wedge(theta, f)
    assert rank([t3, tf]) == 2
    c_full = [
        np.kron(np.outer(x, y) + np.outer(y, x), j)
        for x, y in combinations(units(8), 2)
    ]
    c_full += [
        np.kron(np.diag([int(k == i) - int(k == 7) for k in range(8)]), j)
        for i in range(7)
    ]
    assert rank(map(form, a + b + c_full + z)) == 120
    for group, scale, t in zip([a, b, c_full, z], [-8, 8, 0, 48], [-4, 4, 0, 24]):
        for p in group:
            assert contract(p, f) == {
                k << 16: scale * v for k, v in form(p).items() if scale
            }
            x, y, u = lower(p, f), contract(p, t3), contract(p, tf)
            assert not add((t, y), (3, u), (-3, x))
            assert (not x and y) if group is z else rank([x, y]) == 2
    assert rank([lower(z[0], t3), lower(z[0], tf)]) == 2
    assert (
        rank(wedge({1 << (16 + b): 1}, d(a, f)) for a in range(16) for b in range(16))
        == 248
    )
    assert (
        rank(wedge({(1 << (16 + i)) + (1 << (16 + k)): 1}, f) for i, k in pairs) == 120
    )
    assert all(
        not lower(np.kron(x, j), f) and not lower(np.kron(x, j), theta) for x in m
    )
    assert rank(wedge(form(p), {1 << i: 1}) for p in b for i in range(16)) == 560
    assert all(not contract(p, add((1, f), (4, t2))) for p in b)
    residuals = [
        inconsistent(f, S, mask)
        for S, mask in [
            (b[::3], 29),
            (b[1::3] + c, 30),
            (a[::3] + c, 29),
            (a[::3] + b[1::3], 29),
            (a[1::3] + c_full, 29),
            (z + c_full, 29),
            (z + b[1::3], 30),
        ]
    ]
    assert residuals == [32, 48, Q(-80, 3), Q(-160, 3), 64, -192, 48]
    print("ordinary 248, beta 120, triples 560, contradictions", residuals)


if __name__ == "__main__":
    run()
