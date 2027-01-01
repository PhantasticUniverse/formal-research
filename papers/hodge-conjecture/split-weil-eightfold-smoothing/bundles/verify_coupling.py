"""Exact exterior tests for two or three moving splittings."""

from fractions import Fraction as F
from itertools import combinations
from verify_matching import add, deriv, mul, one, q, theta, weil
from verify_connected import variation
from verify_crossed import BLOCK, DISK, RANK, T, W, Z, relabel, target
from verify_strict import part, times

if not __debug__:
    raise RuntimeError("Enable assertions")

MIX = [e for e in DISK if e not in BLOCK]
P = range(4)
V = sorted(i + 4 for i in Z + W)
UNIT = {(): one}
RANK_ONE = {(0, 2): one, (0, 10): one}
# Rational orthogonal change on z only, clearing denominator on all coordinates.
ROT = ((3, 4), (-4, 3))


def kernel():
    for s in (1, 2):
        simple = [{w: one} for w in combinations(V, s)]
        polar = [mul(T, x) for x in simple]
        assert RANK(polar) == len(simple)
        assert all(not deriv(x, e) for x in polar for e in DISK)
        all_forms = [
            mul({(u,): one}, {w: one}) for u in Z + W for w in combinations(V, s + 1)
        ]
        rows = [
            {(e, w): z for e in DISK for w, z in deriv(x, e).items()} for x in all_forms
        ]
        rk = RANK(rows)
        assert len(rows) - rk == len(simple)
        print(
            "degree",
            s,
            "domain",
            len(rows),
            "joint rank",
            rk,
            "polar kernel",
            len(simple),
        )


def change(h):
    # Pullback along the isogeny. Conjugates transform by the same real matrix.
    out = {}
    for w, c in h.items():
        term = {(): c}
        for a in w:
            row = ROT[a // 8] if a % 4 < 2 else ((5, 0) if a < 8 else (0, 5))
            factor = {(a % 8 + 8 * pos,): q(b) for pos, b in enumerate(row) if b}
            term = mul(term, factor)
        out = add(out, term)
    return out


def directions():
    aa = [{e: one} for e in BLOCK]
    bb = [{e: one} for e in MIX]
    cc = [
        {(z + 8 * pos, w): q(c) for pos, c in enumerate(ROT[w // 8])}
        for z in (0, 1)
        for w in W
    ]
    for a, b in combinations((aa, bb, cc), 2):
        assert RANK(a + b) == 16
    assert change(T) == times(T, 25)
    return aa, bb, cc


def jets(h):
    # Second variation in each pair of tangent coordinates.
    h2 = part(h, 2)
    return [
        {(e, w): v for e in DISK for w, v in deriv(deriv(h2, d), e).items()}
        for d in DISK
    ]


def exp(d):
    h = UNIT
    term = UNIT
    for j in range(1, 9):
        term = times(mul(term, d), F(1, j))
        h = add(h, term)
    return h


def waves(tau):
    ans = []
    for k in P:
        x = add({(): q(16)}, times(weil(0, k), 8))
        y = add({(): q(16)}, times(weil(0, tau - k), 8))
        a = mul(x, relabel(y, (8, 9, 10, 11)))
        b = mul(relabel(x, (0, 1, 10, 11)), relabel(y, (8, 9, 2, 3)))
        ans.append((a, b, change(a)))
    out = list(zip(*ans))
    total = add({(): q(1024)}, times(target(tau), 128))
    assert add(*out[0]) == add(*out[1]) == total
    assert add(*out[2]) == add({(): q(1024)}, times(target(tau), 128 * 5**8))
    return out


def protected(tau):
    # Q_i factors after one subline of slope -2 on each fourfold.
    # The slope is symbolic in the proof. Here it probes nonzero polar terms.
    xx = exp(times(theta(0), -2))
    yy = exp(times(theta(8), -2))
    for k in P:
        a = add({(): q(16)}, times(weil(0, k), 8))
        b = add({(): q(16)}, times(weil(8, tau - k), 8))
        u, v = add(a, times(xx, -1)), add(b, times(yy, -1))
        assert mul(add(u, xx), add(v, yy)) == mul(a, b)
        det = jets(mul(u, v))
        # Restrict the first derivative to the mixed directions.
        assert RANK([det[DISK.index(e)] for e in MIX]) == 8


def balance(families, weights, twists):
    endpoints = []
    for i, h in enumerate(families[:2]):
        polar = exp(times(T, twists[i]))
        ms = [times(variation(mul(c, polar), RANK_ONE), weights[i]) for c in h]
        assert all(ms) and not add(*ms)
        endpoints.append(ms)
    a, b = endpoints
    # Free flow in the whole exterior algebra, before enforcing naturality.
    edges = [[times(add(x, times(y, -1)), F(1, 4)) for y in b] for x in a]
    assert all(add(*edges[i]) == a[i] for i in P)
    assert all(not add(b[j], *(edges[i][j] for i in P)) for j in P)
    assert all(any(deriv(part(h, 2), e) for e in DISK) for h in a + b)


def extreme():
    # Relative sign extremes give all 64 positive and all 64 negative lines.
    from itertools import product
    from verify_connected import divisor
    from verify_crossed import PAIRS, columns
    from verify_matching import units

    for tau in (0, 1):
        results = []
        for slots in ([(z, w) for z, w in zip(Z, (2, 3, 10, 11))], PAIRS):
            ds = [
                add(
                    *(
                        divisor({z: one, w: units[t]})
                        for (z, w), t in zip(slots, powers)
                    )
                )
                for powers in product(P, repeat=4)
                if (sum(powers) + tau) % 4 == 0
            ]
            assert len(ds) == 64
            assert RANK(columns(ds, DISK)) == 12
            results.append(ds)
        combined = results[0] + [times(d, -1) for d in results[1]]
        assert RANK(columns(combined, DISK)) == 16
    print("persistent extreme ranks 12,12 combined 16")


def main():
    kernel()
    extreme()
    dirs = directions()
    for tau in (0, 1):
        wave = waves(tau)
        first = []
        for family, space in zip(wave, dirs):
            for h in family:
                assert all(not variation(h, d) for d in space)
                m = jets(h)
                assert RANK(m) == 8
            first.append(jets(family[0]))
        for x, y in combinations(first, 2):
            joint = [
                {
                    **{(0, k): v for k, v in a.items()},
                    **{(1, k): v for k, v in b.items()},
                }
                for a, b in zip(x, y)
            ]
            assert RANK(joint) == 16
        for weight, twist in [((1, 1), (0, 0)), ((1, 2), (0, 0)), ((2, 3), (-1, 1))]:
            balance(wave, weight, twist)
        protected(tau)
        print(
            "phase",
            tau,
            "3 complementary disks, Hessian ranks 8, pair ranks 16, 3 free flows, protected rank 8",
        )


if __name__ == "__main__":
    main()
