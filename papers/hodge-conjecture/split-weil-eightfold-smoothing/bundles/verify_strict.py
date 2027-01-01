"""Exact finite curvature moments. Atoms are algebraic data, not connections."""

from fractions import Fraction as F
from itertools import combinations
from verify_matching import add, g, mul, one, q, scale, theta, units, weil

if not __debug__:
    raise RuntimeError("Enable assertions")

TOP = tuple(range(8))
T = theta(0)
D = [{(i, i + 4): one} for i in range(4)]
PAIRS = list(combinations(range(4), 2))
SAMPLES = [(16, 1), (283, 3)]


def times(x, a):
    return scale(x, q(a))


def exp(d):
    term = {(): one}
    h = term
    for j in range(1, 5):
        term = times(mul(term, d), F(1, j))
        h = add(h, term)
    return h


def part(h, k):
    return {key: x for key, x in h.items() if len(key) == 2 * k}


def coefficient(h, key):
    a, b, n = h.get(key, g.Q0)
    assert b == 0
    return F(a, n)


def cross(phase, swap, p):
    # C is unitary of determinant i^phase.
    result = {}
    for row, z in enumerate((p, g.qmul(units[phase], g.qconj(p)))):
        col = 2 + (row ^ swap)
        if swap and row:
            z = g.qneg(z)
        result[row, col + 4] = z
        result[col, row + 4] = g.qconj(z)
    return result


def diag(entries):
    return add(*(times(d, a) for d, a in zip(D, entries)))


def model(r, a, k):
    target = add({(): q(r)}, times(T, a), weil(0, k))
    center = mul(target, exp(times(T, F(-a, r))))
    assert not part(center, 1)
    assert coefficient(center, TOP) == F(-3 * a**4, r**3)
    square = mul(part(center, 2), part(center, 2))
    assert coefficient(square, TOP) == 8 + 6 * F(a**4, r**2)
    rho = F(a * a, r)
    assert rho > 1
    mass = F(0)
    result = {}
    squares = {}

    def atom(h, weights, prob):
        nonlocal mass, result, squares
        assert 0 < prob <= 1 and sum(weights) == 0 and len(weights) <= r
        assert sum(coefficient(h, (i, i + 4)) for i in range(4)) == 0
        assert all(h.get((j - 4, i + 4)) == g.qconj(z) for (i, j), z in h.items())
        # Pad with zero eigenforms. Only positive character degrees enter.
        val = add(*(exp(times(h, n)) for n in weights))
        val.pop(())
        mass += prob
        result = add(result, times(val, prob))
        c2 = part(val, 2)
        squares = add(squares, times(mul(c2, c2), prob))

    for swap in (0, 1):
        for p in units[:2]:
            atom(cross(k, swap, p), (2, -2), F(1, 16))
    assert part(result, 2) == add(
        weil(0, k), *(times(mul(D[i], D[j]), -1) for i in (0, 1) for j in (2, 3))
    )
    assert coefficient(result, TOP) == 8 and coefficient(squares, TOP) == 96
    big = 256
    for indices in combinations(range(4), 3):
        h = add(D[indices[0]], D[indices[1]], times(D[indices[2]], -2))
        z = big if a > 0 else -big
        atom(h, (z, z, -2 * z), F(abs(a) ** 3, 6 * r**2 * big**3))
    assert part(result, 3) == part(center, 3)

    u = coefficient(center, TOP) - coefficient(result, TOP)
    v = coefficient(square, TOP) - coefficient(squares, TOP)
    for m, share in [(1, 2 * u - v / 12), (2, v / 12 - u)]:
        if share:
            det = 1 if share > 0 else -3
            h = diag((1, 1, -1, -1) if share > 0 else (1, 1, 1, -3))
            atom(h, (big, -big) * m, share / (2 * m * det * big**4))
    assert squares == square
    assert part(result, 4) == part(center, 4)

    for i, j in PAIRS:
        key = (i, j, 4 + i, 4 + j)
        deficit = coefficient(center, key) - coefficient(result, key)
        assert deficit > 0
        atom(add(D[i], times(D[j], -1)), (big, -big), deficit / (2 * big**2))
    assert 0 < mass < F(1, 2)
    assert add(result, {(): q(r)}) == center
    assert mul(center, exp(times(T, F(a, r)))) == target
    assert squares == square


def main():
    for r, factor in SAMPLES:
        for a in (10, 6, -24, 40):
            for k in range(4):
                model(r, factor * a, k)
        print(
            "strict moments rank",
            r,
            "scale",
            factor,
            "16 profiles, ch2, ch3, ch4, ch2^2",
        )


if __name__ == "__main__":
    main()
