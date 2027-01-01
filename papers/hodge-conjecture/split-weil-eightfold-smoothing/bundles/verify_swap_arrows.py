"""One-swap signed line tests including nonzero primitive trace returns."""

from collections import Counter
from pathlib import Path
import json
from functools import cache
from itertools import product, combinations
from verify_matching import add, mul, one, g, scale, units, q
from verify_connected import divisor, variation
from verify_coupling import RANK, UNIT, times
from verify_overlap import P, corner, L, mon, columns
from verify_pairs import letter, invariants, inertia

if not __debug__:
    raise RuntimeError("Enable assertions")

BITS = range(2)
WEIGHTS = (10, 8)
SLOTS = (((0, 2), (1, 3), (8, 10), (9, 11)), ((0, 2), (1, 11), (8, 10), (9, 3)))
PERIOD = {(1, 3): one, (1, 11): one}
KEY = (5, 7)
GROUP = [(1, 3), (9, 11), (1, 11), (9, 3)]


def types():
    # If a total difference has rank two, both unchanged slots vanish.
    # Exact local equality after a shift preserves the signed phase there.
    for i, j, a, b in product(P, P, BITS, BITS):
        u = letter((-1) ** a, i)
        v = letter((-1) ** b, j)
        if u[2:] == v[2:]:
            assert (i + 2 * a - j - 2 * b) % 4 == 0
            assert v[0] - u[0] in (-2, 0, 2)
    count = Counter()
    for phases in product(P, repeat=4):
        for bits in product(BITS, repeat=4):
            es = invariants(*(letter((-1) ** a, i) for a, i in zip(bits, phases)))
            i, j, h, n = phases
            rel = (i + j - h - n + 2 * sum(bits)) % 4
            for shift in (-2, 0, 2):
                neg, rank, _ = inertia(es, shift)
                assert rank >= 2
                if (neg, rank) == (1, 2):
                    assert rel == 0
                    count[shift] += 1
    assert count == {-2: 64, 0: 384, 2: 64}
    print("swapped index (1,1), uncompensated only", sorted(count.items()))


@cache
def linef(word, s):
    return add(
        *(
            times(divisor({z: one, w: units[k]}), e)
            for ((z, w), (k, e)) in zip(SLOTS[s], word)
        )
    )


@cache
def row_cup(items):
    rows = [{(j,): v for (i, j), v in items if i == u} for u in (1, 9, 3, 11)]
    assert RANK(rows) == 2
    raw = next(term for a, b in combinations(rows, 2) if (term := mul(a, b)))
    return scale(raw, g.qdiv(one, raw[KEY]))


def phase(pair):
    (i, u), (j, v) = pair
    return (-i - j + 2 * (u != v)) % 4


def packet(k, h, a, b, s, tau):
    total = {}
    used = []
    for i, j, r, p in product(P, P, BITS, BITS):
        u = ((-k - i + 2 * (r + a)) % 4, (-1) ** r)
        v = ((k - tau - j + 2 * (p + b)) % 4, (-1) ** p)
        x = (i, (-1) ** a)
        y = (j, (-1) ** b)
        left = (u, x, v, y)
        right = (
            u,
            ((i + k - h + 2 * s) % 4, (1 - 2 * s) * x[1]),
            v,
            ((j + h - k + 2 * s) % 4, (1 - 2 * s) * y[1]),
        )
        for word, label in ((left, k), (right, h)):
            assert (phase(word[:2]), phase(word[2:])) == (label, (tau - label) % 4)
        f, t = linef(left, 0), linef(right, 1)
        delta = add(t, times(f, -1))
        assert not sum(delta.get((d, d + 4), g.Q0)[0] for d in (1, 9, 3, 11))
        cup = row_cup(tuple(sorted(delta.items())))
        assert not mul(delta, cup)
        total = add(total, mul(add(UNIT, f), cup))
        used.append((left, right))
    # The two endpoint traces of yx and xy have opposite signs.
    return {
        (i,) + w: g.qmul(t, v)
        for i, t in ((k, one), (4 + h, q(-1)))
        for w, v in total.items()
    }, used


def solve(matrix, target):
    pivots = {}

    def reduce(v, coeff):
        while v and min(v) in pivots:
            h = min(v)
            col, aux = pivots[h]
            c = g.qneg(v[h])
            v = add(v, scale(col, c))
            coeff = add(coeff, scale(aux, c))
        return v, coeff

    for i, col in enumerate(matrix):
        rem, coeff = reduce(col, {i: one})
        if rem:
            h = min(rem)
            c = g.qdiv(one, rem[h])
            pivots[h] = (scale(rem, c), scale(coeff, c))
    assert len(pivots) == 39
    residual, negative = reduce(target, {})
    assert not residual
    return times(negative, -1)


def residual(tau, words, coeff):
    # Full exp(T) product on the return line. Opposite endpoint follows
    # by naturality since the difference annihilates its cup.
    out = [{} for _ in range(8)]
    for i, z in coeff.items():
        for left, right in words[i]:
            # Average over the two independent signs in the unchanged
            # slots. Both the cup and the label pair stay fixed.
            if left[0][1] != 1 or left[2][1] != 1:
                continue
            f = linef(left, 0)
            delta = add(linef(right, 1), times(f, -1))
            term = scale(row_cup(tuple(sorted(delta.items()))), g.qmul(q(4), z))
            k, h = phase(left[:2]), 4 + phase(right[:2])
            for j in (1, 3, 0, 2):
                a, b = SLOTS[0][j]
                power, sign = left[j]
                div = times(divisor({a: one, b: units[power]}), sign)
                if j in (0, 2):
                    div = {w: v for w, v in div.items() if w[1] != w[0] + 4}
                term = add(term, mul(div, term))
            out[k] = add(out[k], term)
            out[h] = add(out[h], times(term, -1))
    for i, trace in enumerate(out):
        side, k = divmod(i, 4)
        high = mul(*corner(side, k, tau, compensate=False))
        out[i] = add(
            trace,
            times(variation(high, PERIOD), 64 * WEIGHTS[side]),
            times(
                variation(add(*corner(side, k, tau, compensate=False)), PERIOD),
                128 * WEIGHTS[side],
            ),
        )
    assert all(Counter(len(w) for w in v) == {6: 4, 8: 4} for v in out)
    assert all(g.qnorm2(c) == 2560**2 for col in out[:4] for c in col.values())


def example(tau):
    matrix = []
    labels = []
    words = []
    for k, h, a, b, s in product(P, P, BITS, BITS, BITS):
        if a == b and s:
            continue
        col, slots = packet(k, h, a, b, s, tau)
        matrix.append(col)
        labels.append([k, h, a, b, s])
        words.append(slots)
    assert len(matrix) == 96
    # Each derivative has rank coefficient 16 and Weil coefficient 8.
    goal = {}
    for side, n in enumerate(WEIGHTS):
        for k in P:
            pair = corner(side, k, tau, compensate=False)
            v = variation(add(*pair), PERIOD)
            assert len(v) == 2
            goal.update({(4 * side + k,) + w: c for w, c in times(v, -128 * n).items()})
    assert len(goal) == 16
    coeff = solve(matrix, goal)
    assert len(coeff) == 36
    certificate = [[*labels[i], *value] for i, value in sorted(coeff.items())]

    assert add(*(scale(matrix[i], v) for i, v in coeff.items())) == goal
    residual(tau, words, coeff)
    # Fresh copy of each line for every incidence, so no off-diagonal path.
    for side, n in enumerate(WEIGHTS):
        loads = Counter(pair[side] for i in coeff for pair in words[i])
        assert max(loads.values()) <= n
    print(
        "phase",
        tau,
        "96 columns rank 39, determinant and 8 primitive traces, disjoint pairs",
        len(coeff) * 64,
    )

    return certificate


def cut():
    # On one group average all positive phase pairs with product fixed.
    for phase in P:
        tests = []
        for matching in [[(1, 3), (9, 11)], [(1, 11), (9, 3)]]:
            (z, w), (u, v) = matching
            total = add(
                *(
                    mul(
                        divisor({z: one, w: units[i]}),
                        divisor({u: one, v: units[(phase - i) % 4]}),
                    )
                    for i in P
                )
            )
            polar = times(
                mul(
                    add(mon(z, z + 4), mon(w, w + 4)), add(mon(u, u + 4), mon(v, v + 4))
                ),
                4,
            )
            assert columns([total], GROUP) == columns([polar], GROUP)
            tests.append(total)
        # Separate the two sets of off-diagonal directions.
        first, second = tests
        assert not any(columns([first], GROUP[:2]) + columns([second], GROUP[2:]))
        assert (
            RANK(
                columns(
                    [add(times(first, WEIGHTS[0]), times(second, WEIGHTS[1]))], GROUP
                )
            )
            == 4
        )
    assert len(L[0] & L[1]) == 4
    print(
        "positive-sign selection forces all 4 period entries of the changed group to vanish"
    )


if __name__ == "__main__":
    types()
    rows = [example(tau) for tau in (0, 1)]
    assert rows == json.loads(Path(__file__).with_name("swap_weights.json").read_text())
    cut()
