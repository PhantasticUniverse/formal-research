"""All monomial pencils of alpha1. No bound on the pencil exponents."""

from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")
alpha = (1, 25, 43, 57, 102)
e = (0, 0, 0, 2, 0)
p = (3, 1, 2, 0, 0)
q = (0, 1, 5, 0, 1)
r = (1, 5, 0, 0, 1)
s = (0, 6, 0, 0, 3)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def bad(weights, strict=False):
    # Enumerate precisely the violating normals. Normalize by min(n)=0.
    def walk(n, left):
        if len(n) == 5:
            if any(n) and min(n) == 0 and dot(n, alpha) % 114 == 0:
                yield n
            return
        w = weights[len(n)]
        for a in range(left // w + 1):
            yield from walk(n + (a,), left - a * w)

    return set(walk((), sum(weights) - 1 + int(strict)))


def direction(u, v):
    # Solve sum d_i = d_3 = u.d = v.d = 0 using the cross product.
    a, b, c = [u[i] - u[4] for i in range(3)]
    x, y, z = [v[i] - v[4] for i in range(3)]
    h = (b * z - c * y, c * x - a * z, a * y - b * x)
    g = gcd(*h)
    assert g
    if next(j for j in h if j) < 0:
        g = -g
    return tuple(j // g for j in (*h, 0, -sum(h)))


def main():
    from itertools import combinations

    for word, expected in (
        (alpha, (26, 44, 1, 46, 11, 25, 13, 43, 31, 45)),
        ((39, 63, 68, 80, 92), (45, 50, 5, 17, 17, 29, 41, 34, 46, 1)),
    ):
        assert tuple((a + b) % 57 for a, b in combinations(word, 2)) == expected
        assert all(expected)
    print("Support filter: both pair-sum lists verified.")
    assert bad((1, 1, 1, 1, 1), strict=True) == {e, tuple(2 * i for i in e)}
    assert bad((1, 1, 1, 4, 1)) == {p, q, r}
    tests = [
        (p, (3, 1, 3, 8, 1), {r, s}),
        (q, (1, 1, 2, 6, 2), {p, r}),
        (r, (1, 2, 1, 5, 1), {p, q}),
    ]
    fallback = {
        (3, -1, -4, 0, 2): (8, 4, 1, 15, 2),
        (4, -14, 1, 0, 9): (3, 1, 3, 8, 1),
        (16, 1, 4, 0, -21): (1, 6, 5, 19, 7),
    }
    used = set()
    for u, weights, exceptions in tests:
        assert bad(weights) == exceptions
        for v in sorted(exceptions):
            d = direction(u, v)
            used.add(d)
            print("normals", u, v, "force direction", d)
            assert all(dot(n, d) for n in bad(fallback[d]))
    assert used == set(fallback)
    print("All directions covered. Strict inequalities for d_3 nonzero.")


if __name__ == "__main__":
    main()
