"""Signed graph lines, crossed fourfolds and relative non-product tests."""

from itertools import product
from verify_matching import add, g, mul, one, q, scale, theta, units, weil
from verify_connected import MIXED, divisor, variation
from verify_strict import part

if not __debug__:
    raise RuntimeError("Enable assertions")

# Holomorphic z,w. The antiholomorphic index is four higher.
Z = (0, 1, 8, 9)
W = (10, 11, 2, 3)
PAIRS = list(zip(Z, W))
DISK = list(product(Z, W))
BLOCK = [edge for edge in DISK if tuple(sorted(edge)) not in MIXED]
T = add(theta(0), theta(8))
RANK = g.rank_sparse_cols_qi


def target(tau):
    return {
        (0, 1, 6, 7, 8, 9, 14, 15): g.qmul(q(8), units[tau]),
        (2, 3, 4, 5, 10, 11, 12, 13): g.qmul(q(8), units[-tau]),
    }


def columns(ds, edges):
    return [
        {
            (i,) + w: c
            for i, d in enumerate(ds)
            for w, c in variation(d, {e: one}).items()
        }
        for e in edges
    ]


def poincare(x):
    # Auxiliary parameter t has indices 16,20.
    return {(16, x + 4): one, (x, 20): one}


def signed(tau):
    terms = []
    plus = []
    n = 0
    for exps in product(range(4), repeat=4):
        weight = units[(sum(exps) + tau) % 4][0]
        if not weight:
            continue
        ds = [divisor({i: one, j: units[k]}) for (i, j), k in zip(PAIRS, exps)]
        for d in ds:
            assert not mul(d, d)
        # Expand the eight sign choices first in the square-free slot ring.
        masks = [0] * 16
        for signs in product((-1, 1), repeat=4):
            a, b, c, d = signs
            if a * b * c * d != weight:
                continue
            n += 1
            if min(signs) == 1:
                plus.append(add(*ds))
            for mask in range(16):
                coeff = 1
                for i in range(4):
                    if mask >> i & 1:
                        coeff *= signs[i]
                masks[mask] += coeff
        assert masks == [8] + [0] * 14 + [8 * weight]
        terms.append(scale(mul(mul(ds[0], ds[1]), mul(ds[2], ds[3])), q(masks[-1])))
    assert (n, len(plus)) == (1024, 64)
    assert add(*terms) == scale(target(tau), q(128))
    assert not mul(T, target(tau))
    assert RANK(columns(plus, DISK)) == 12
    all_slots = [divisor({i: one, j: t}) for i, j in PAIRS for t in units]
    assert RANK(columns(all_slots, PAIRS)) == 0
    assert RANK(columns(plus, BLOCK)) == 8 and len(PAIRS) == 4
    # Restrict the first all-positive term to t and y=w_0^Y.
    probe = mul(plus[0], poincare(1))
    assert probe.get((4, 5, 10, 16)) in units
    print(
        "phase",
        tau,
        "1024 lines, 64 persistent, 4 mixed parameters, relative H20 detected",
    )


def relabel(form, base):
    # Recompute the permutation sign, including cross-factor changes.
    from verify_matching import ordered

    answer = {}
    for w, z in form.items():
        ordered(answer, tuple(base[h % 4] + 4 * (h // 4) for h in w), z)
    return answer


def moving(tau):
    xs = [relabel(weil(0, k), (0, 1, 10, 11)) for k in range(4)]
    ys = [relabel(weil(0, tau - k), (8, 9, 2, 3)) for k in range(4)]
    assert not add(*xs) and not add(*ys)
    assert add(*(mul(x, y) for x, y in zip(xs, ys))) == scale(target(tau), q(2))
    assert RANK(columns(xs + ys, MIXED)) == 0
    assert RANK(columns([add(xs[0], ys[0])], BLOCK)) == 8
    # The variable flat twist of corner zero over t, y=z_0^Y,z_1^Y.
    h = part(mul(add(xs[0], ys[0]), poincare(0)), 3)
    key = (4, 6, 7, 8, 9, 16)
    assert h.get(key) == g.qmul(q(2), units[tau])
    print("phase", tau, "crossed product, 8 mixed parameters, relative H30 detected")


if __name__ == "__main__":
    for phase in (0, 1):
        signed(phase)
        moving(phase)
