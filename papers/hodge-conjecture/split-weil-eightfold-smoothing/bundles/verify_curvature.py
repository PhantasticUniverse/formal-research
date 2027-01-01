"""Fourfold curvature and integral tests for opposite phases."""

from itertools import combinations, product

from verify_matching import R, add, coefs, g, mul, one, q, theta, units, weil

if not __debug__:
    raise RuntimeError("Enable assertions")

VOL = tuple(range(8))
Z = {(0, 4): one, (1, 5): one}
W = {(2, 6): one, (3, 7): one}
CROSS = mul(Z, W)


def top(f):
    return f.get(VOL, g.Q0)


def norm(z):
    return g.qmul(z, g.qconj(z))


def hermitian_basis():
    for i in range(4):
        yield {(i, 4 + i): one}
    for i, j in combinations(range(4), 2):
        for t in units[:2]:
            yield {(i, 4 + j): t, (j, 4 + i): g.qconj(t)}


def test_h(h):
    # Test general Hermitian H, retaining the approximate-Einstein error.
    def entry(a, b):
        return h.get((a, 4 + b), g.Q0)

    z = g.qadd(entry(0, 0), entry(1, 1))
    w = g.qadd(entry(2, 2), entry(3, 3))
    a, b, c, d = (entry(i, j) for i, j in product((0, 1), (2, 3)))
    det = g.qsub(g.qmul(a, d), g.qmul(b, c))
    size = g.Q0
    for t in (a, b, c, d):
        size = g.qadd(size, norm(t))
    sq = mul(h, h)
    assert top(mul(sq, CROSS)) == g.qmul(q(2), g.qsub(g.qmul(z, w), size))
    for k, t in enumerate(units):
        zeta = g.qmul(t, g.qconj(det))
        assert top(mul(sq, weil(0, k))) == g.qmul(q(4), g.qadd(zeta, g.qconj(zeta)))
    # Frobenius inequality as a sum of two nonnegative squares for phases.
    for t in units:
        x = g.qsub(a, g.qmul(t, g.qconj(d)))
        y = g.qadd(b, g.qmul(t, g.qconj(c)))
        projected = g.qmul(g.qconj(t), det)
        assert g.qadd(norm(x), norm(y)) == g.qsub(
            size, g.qadd(projected, g.qconj(projected))
        )


def identities():
    assert theta(0) == add(Z, W)
    t2 = mul(theta(0), theta(0))
    assert top(mul(t2, CROSS)) == q(8)
    assert top(mul(t2, t2)) == q(24)
    for i, j in product(range(4), repeat=2):
        assert top(mul(weil(0, i), weil(0, j))) == q(8 * units[(i - j) % 4][0])
        assert not mul(weil(0, i), CROSS)
    basis = list(hermitian_basis())
    tests = basis + [add(a, b) for a, b in combinations(basis, 2)]
    assert len(tests) == 136
    for h in tests:
        test_h(h)
    print("Hermitian quadratic identities: all 136 polarizations")
    squares = [n * n for side in coefs.values() for n in side]
    assert all(s < R for s in squares)
    print("first Chern coefficient squares", squares, "required at least", R)


def ranks():
    # Independent finite exhaustion using the rank floor, the curvature
    # bound on X and the four integer equations. Positive a,c,b, negative d.
    total, first = 4 * R * R // 2, 8 * R // 2
    splits = eligible = 0
    for t in range(4, first + 1):
        for a in range(1, first // t + 1):
            rest = first - a * t
            for u in range(4, rest + 1):
                if rest % u:
                    continue
                c = rest // u
                splits += 1
                if a * a * t + c * c * u < total:
                    continue
                for r in range(4, min(a * a, total // t) + 1):
                    rem = total - r * t
                    if rem % u:
                        continue
                    s = rem // u
                    if not 4 <= s <= c * c:
                        continue
                    eligible += 1
                    # b r + d s = first,  a b + c d = 0
                    denom = c * r - a * s
                    if denom <= 0:
                        continue
                    assert (c * first) % denom or (a * first) % denom
    assert eligible > 0
    print(
        "rank scan: positive first-moment splits",
        splits,
        "rank-feasible ordered tuples",
        eligible,
        "integral completions 0",
    )


if __name__ == "__main__":
    identities()
    ranks()
