"""Exact opposite-pair calculation on the eightfold. No numerical rank tests."""

import sys
from itertools import product
from pathlib import Path

from verify_gluing import LINES

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_eightfold_lci as g  # noqa: E402  (RoyceKB0's Q(i) routines)

if not __debug__:
    raise RuntimeError("Enable assertions")

q = g.qi
one = g.Q1
units = [one, g.QI, q(-1), q(0, -1)]
R = 80
X, Y = 0, 8
sides = (X, Y)
coefs = {X: (6, -2), Y: (1, 3)}
# u = dz, v = (i/2) dbar(z) on all coordinates. Per factor u0..u3,v0..v3.
# A form is a sparse dictionary of increasing exterior words.


def put(a, key, val):
    z = g.qadd(a.get(key, g.Q0), val)
    if z == g.Q0:
        a.pop(key, None)
    else:
        a[key] = z


def add(*args):
    result = {}
    for a in args:
        for k, v in a.items():
            put(result, k, v)
    return result


def scale(a, t):
    return {k: g.qmul(t, v) for k, v in a.items()} if t != g.Q0 else {}


def ordered(a, word, val):
    if len(set(word)) != len(word):
        return
    parity = sum(x > y for i, x in enumerate(word) for y in word[i + 1 :]) % 2
    put(a, tuple(sorted(word)), g.qneg(val) if parity else val)


def mul(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            ordered(c, i + j, g.qmul(x, y))
    return c


def deriv(a, edge):
    i, j = edge
    swap = {i: j + 4, j: i + 4}
    out = {}
    for k, val in a.items():
        for t, h in enumerate(k):
            if h in swap:
                ordered(out, k[:t] + (swap[h],) + k[t + 1 :], val)
    return out


def theta(s):
    return {(s + i, s + 4 + i): one for i in range(4)}


def weil(s, k):
    t = units[k % 4]
    return scale(
        {(s, s + 1, s + 6, s + 7): t, (s + 2, s + 3, s + 4, s + 5): g.qconj(t)}, q(-2)
    )


def line(s, a, b, t):
    # Pullback of the origin divisor by z_a + t w_b, a=0,1 and b=2,3.
    return {
        (s + a, s + 4 + a): one,
        (s + b, s + 4 + b): one,
        (s + a, s + 4 + b): g.qconj(t),
        (s + b, s + 4 + a): t,
    }


def characters(tau):
    total = {}
    corners = []
    for k in range(4):
        factors = []
        for s, phase in ((X, k), (Y, tau - k)):
            c = coefs[s][k % 2]
            # Original 16 phase lines, coordinate copies, 16 cancelling line
            # pairs and enough trivial lines for four independent channels.
            remaining = R - len(LINES) - 4 * abs(c) - 32
            assert remaining >= 4
            f = add({(): q(len(LINES) + remaining)}, weil(s, phase))
            for i in range(4):
                f = add(f, {(): q(abs(c)), (s + i, s + 4 + i): q(c)})
            for a, b, t in product(range(2), range(2, 4), units):
                d = line(s, a, b, t)
                assert not mul(d, d)
                f = add(f, {(): q(2)}, d, scale(d, q(-1)))
            assert f == add({(): q(R)}, scale(theta(s), q(c)), weil(s, phase))
            factors.append(f)
        corners.append(mul(*factors))
        total = add(total, corners[-1])
    # Independent determinant monomials on the eightfold.
    det = {
        (0, 1, 6, 7, 8, 9, 14, 15): g.qmul(q(16), units[tau]),
        (2, 3, 4, 5, 10, 11, 12, 13): g.qmul(q(16), units[-tau]),
    }
    assert total == add(
        {(): q(4 * R * R)}, scale(add(theta(X), theta(Y)), q(8 * R)), det
    )
    for i, j in product(range(4), repeat=2):
        if i // 2 != j // 2:
            assert not deriv(total, (i, Y + j))
    return corners


def synthesize(target, s):
    """Produce actual two-arrow products matching the primitive detector.
    Return coefficients of beta on the four independent alpha channels.
    """
    packets = {}
    for word, coeff in target.items():
        # Pick the opposite-type v in the same factor as the holomorphic leg.
        (u,) = (h for h in word if s <= h < s + 4)
        v = min(
            h for h in word if s + 4 <= h < s + 8 and (h - s - 4) // 2 != (u - s) // 2
        )
        i, j = (h for h in word if h not in (u, v))
        assert i in range(4, 8) and j in range(12, 16)
        sign = {}
        ordered(sign, (u, v, i, j), one)
        value = g.qmul(coeff, sign[word])
        a, b = sorted((u - s, v - s - 4))
        for t in units:
            # Sum t*d / 4 selects u_a v_b. Conjugate for u_b v_a.
            w = t if u == s + a else g.qconj(t)
            put(
                packets.setdefault((a, b, t, i), {}),
                (j,),
                g.qdiv(g.qmul(w, value), q(4)),
            )
    return packets


def realize(packets, s, k):
    trace = {}
    first, second = {}, {}
    for (a, b, t, i), beta in packets.items():
        alpha = {(i,): one}
        ab = mul(alpha, beta)
        assert mul(beta, alpha) == scale(ab, q(-1))
        assert not mul(alpha, alpha) and not mul(beta, beta)
        trace = add(trace, ab)
        for axis in sides:
            d = line(s, a, b, t) if s == axis else {}
            normalized = add(
                d, scale(theta(axis), g.qi_norm(-coefs[axis][k % 2], 0, R))
            )
            if axis == X:
                first = add(first, mul(normalized, ab))
            else:
                second = add(second, mul(normalized, ab))
    assert not trace
    return first, second


def test_pair(corners, tau, k, edges):
    determinant = {
        word: c for word, c in add(corners[k], corners[k + 2]).items() if len(word) == 2
    }
    assert g.rank_sparse_cols_qi([deriv(determinant, e) for e in edges]) == 8
    for s, phase in ((X, k), (Y, tau - k)):
        c = coefs[s][k % 2]
        primitive, residual = [], []
        for edge in edges:
            target = scale(deriv(weil(s, phase), edge), q(-R))
            a, b = realize(synthesize(target, s), s, k)
            assert (a, b) == ((target, {}) if s == X else ({}, target))
            assert scale(deriv(weil(s, phase + 2), edge), q(R)) == target
            primitive.append(target)
            # Trace T^0 against the two corner obstructions. The opposite
            # primitive terms cancel, while the scalar-square shifts add.
            polar = scale(mul(theta(s), theta(s)), g.qi_norm(-c * c, 0, 2))
            obs = [
                deriv(add(scale(weil(s, phase + j), q(R)), polar), edge) for j in (0, 2)
            ]
            rem = add(*obs)
            assert rem == scale(deriv(mul(theta(s), theta(s)), edge), q(-c * c))
            residual.append(rem)
        # A dense coupled period. Each (side,a,b,t,i) has a separate product
        # line. Only the vertical arrow varies with the period coefficient.
        dense = add(*(scale(v, q(j + 1, j - 3)) for j, v in enumerate(primitive)))
        packets = synthesize(dense, s)
        assert packets and len(packets) <= 16 * 4
        assert realize(packets, s, k) == ((dense, {}) if s == X else ({}, dense))
        assert g.rank_sparse_cols_qi(primitive) == 8
        assert g.rank_sparse_cols_qi(residual) == 8
        # Direct separation used in the partial-character argument.
        square = mul(theta(s), theta(s))
        assert all(not mul(square, p) for p in primitive)
        assert g.rank_sparse_cols_qi([mul(square, v) for v in residual]) == 8
        assert g.rank_sparse_cols_qi(primitive + residual) == 16
    print(
        "shift",
        tau,
        "pair",
        k,
        k + 2,
        "primitive targets hit 8/8 on X and Y,",
        "residual ranks X=8 Y=8 determinant=8",
    )


def matrix_test(edges):
    # Flatten H^1(O_X) tensor H^1(O_Y) and compare with the two period blocks.
    # Include every zero-one support and one dense Gaussian rational case.
    arrays = list(product((g.Q0, one), repeat=8))
    arrays.append([q(i * i - 2, i + 1) for i in range(8)])
    ranks = set()
    for coeffs in arrays:
        coords = dict(zip(edges, coeffs))
        variation = add(*(scale(deriv(theta(X), e), v) for e, v in coords.items()))
        assert variation == {
            (x + 4, y + 4): g.qneg(v) for (x, y), v in coords.items() if v != g.Q0
        }
        cols = [
            {x: variation[x, y] for x in range(4, 8) if (x, y) in variation}
            for y in range(12, 16)
        ]
        r = g.rank_sparse_cols_qi(cols)
        block = sum(
            g.rank_dense_qi(
                [[coords[x, y] for y in range(10 - i, 12 - i)] for x in range(i, i + 2)]
            )
            for i in (0, 2)
        )
        assert r == block
        ranks.add(r)
    assert ranks == set(range(5))
    print("determinant matrix ranks 0..4, coupled periods", len(arrays))


if __name__ == "__main__":
    mixed = [(i, Y + j) for i, j in product(range(4), repeat=2) if i // 2 != j // 2]
    matrix_test(mixed)
    for shift in (0, 1):
        cs = characters(shift)
        for label in (0, 1):
            test_pair(cs, shift, label, mixed)
    print(
        "rank per corner",
        R**2,
        "total rank",
        4 * R**2,
        "nonzero mixed solutions: none",
    )
