"""Four open Hom channels in each direction. Only finite inputs to the proof."""

from fractions import Fraction
from itertools import combinations
from verify_gluing import LINES, slot
from verify_matching import add, g, mul, one, q, scale, theta, units, weil
from verify_connected import MIXED, EDGES, divisor, variation
from verify_scaled import translate, signature
from verify_strict import D, exp, part, times

if not __debug__:
    raise RuntimeError("Enable assertions")

R = 283
N = 2048
A = (30, 18) * 2
B = (-72, 120) * 2
PH = range(4)
NEG = q(-1)


def pad():
    # Entries in units of N/2. One extra negative polarization is removed.
    ds = [(-1,) * 4] * 16
    for i in PH:
        ds += [tuple(int(k != i) for k in PH)] * 8
        ds += [tuple(-int(k == i) for k in PH)] * 10
    for i, j in combinations(PH, 2):
        row = tuple(int(k == i) - int(k == j) for k in PH)
        ds += [row, tuple(-x for x in row)] * 14
    assert len(ds) == 256
    for s in range(1, 5):
        for subset in combinations(PH, s):
            values = [1] * len(ds)
            for k in subset:
                values = [v * d[k] for v, d in zip(values, ds)]
            assert sum(values) == (-2) ** s
    return [add(*(times(d, a * (N // 2)) for d, a in zip(D, row))) for row in ds]


def word(label, k):
    parts = []
    for j in (0, 1):
        (a, b), power = slot(label, j, k)
        parts.append(times(divisor({j: q(*a), j + 2: q(*b)}), power))
    return add(*parts)


def profiles():
    aux = pad()
    # The first eight flat lines supply pencil columns. Private points for
    # the remaining columns can have distinct first coordinates.
    assert N // 2 - 120 > R + 3 and R + 1 - 8 <= N
    base = add(*(exp(d) for d in aux), scale(exp(times(theta(0), -N)), NEG))
    assert base == {(): q(255)}
    ext = []
    for k in PH:
        words = [word(item, k) for item in LINES]
        for c in sorted(set(A + B)):
            sign = 1 if c in (30, 120) else -1
            # Kernel factors are duals of quotients.
            h = add(
                base,
                {(): q(8)},
                *(exp(d) for d in words),
                *(exp(times(d, c * sign)) for d in D),
            )
            assert h == add({(): q(R)}, times(theta(0), sign * c), weil(0, k))
        for d in words[6:12]:
            # Full rank index-one outgoing difference to a triple summand.
            missing = next(i for i in PH if (i, i + 4) in d)
            delta = add(
                times(add(*(D[i] for i in PH if i != missing)), N // 2), times(d, -1)
            )
            n, r, degree = signature(delta)
            assert (n, r) == (1, 4) and degree > 8
            ext.append(degree)
    print("padding 256, profile rank", R, "outgoing P index-one minimum", min(ext))


def channel_test():
    pairs = set()
    for i, j in EDGES:
        assert A[i] - A[j] == 12 and B[j] - B[i] == 192
        for axis, d in enumerate(D):
            basis = [{(a + 4,): one} for a in PH]
            assert g.rank_sparse_cols_qi([mul(d, x) for x in basis]) == 3
            assert not mul(d, basis[axis])
            for c in (A[i], A[j], B[i], B[j]):
                assert mul(exp(times(d, c)), basis[axis]) == basis[axis]
            for other in PH:
                pairs.add(tuple(mul(basis[axis], translate(basis[other]))))
    assert len(pairs) == 16
    print("four axis degrees 12 on X, 192 on Y, return span", len(pairs))


def solve(tau):
    corners = []
    for i in PH:
        x = add({(): q(R)}, times(theta(0), A[i]), weil(0, i))
        y = add({(): q(R)}, times(theta(8), B[i]), weil(8, tau - i))
        corners.append(mul(x, y))
    total = add(
        {(): q(4 * R**2)},
        times(add(theta(0), theta(8)), 96 * R),
        {
            (0, 1, 6, 7, 8, 9, 14, 15): g.qmul(q(16), units[tau]),
            (2, 3, 4, 5, 10, 11, 12, 13): g.qmul(q(16), units[-tau]),
        },
    )
    assert add(*corners) == total
    for i, c in enumerate(corners):
        cols = [variation(part(c, 2), {edge: one}) for edge in MIXED]
        for side in [0, 8]:
            # Only the pure W contraction has a holomorphic index whose
            # own paired antiholomorphic index is missing.
            projections = [
                {
                    w: v
                    for w, v in col.items()
                    if any(side <= t < side + 4 and t + 4 not in w for t in w)
                }
                for col in cols
            ]
            assert g.rank_sparse_cols_qi(projections) == 8

    for e in MIXED:
        ob = [variation(part(c, 1), {e: one}) for c in corners]
        d = variation(theta(0), {e: one})
        assert ob == [times(d, R * (A[i] - B[i])) for i in PH]
        returns = [{} for _ in PH]
        for i, j in EDGES:
            # One of the four X Hom maps on each edge paired with the
            # corresponding reverse extension. Similarly on Y.
            v = {(e[0] + 4,): one}
            w = {(e[1] + 4,): one}
            cup = mul(v, w)
            if d == times(cup, -1):
                v = times(v, -1)
            w = times(w, Fraction(R * (A[i] - B[i]), 2))
            returns[i] = add(returns[i], mul(w, v))
            returns[j] = add(returns[j], mul(v, w))
        assert all(not add(x, y) for x, y in zip(ob, returns))
    print(
        "phase",
        tau,
        "8 simultaneous determinant controls, primitive rank 8 on both sides",
    )


if __name__ == "__main__":
    profiles()
    channel_test()
    for t in (0, 1):
        solve(t)
