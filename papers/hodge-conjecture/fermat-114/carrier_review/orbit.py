"""Independent signed profile tests via full cyclic Laurent coordinates."""

from collections import Counter
from math import gcd

n = 114
units = [k for k in range(n) if gcd(k, n) == 1]
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
rho = (23, 41, 64, 66, 71, 77)


def vec(words):
    c = Counter()
    for w, values in words:
        for a in values:
            c[a % n] += w
            c[-a % n] -= w
    return tuple(c[i] for i in range(n))


def standard(a):
    return [a + 6 * j for j in range(19)] + [-19 * a]


def twist(xs):
    return vec([(1 if u % 3 == 1 else -1, [u * t for t in xs]) for u in units])


def orbit(xs):
    return {tuple(sorted(u * t % n for t in xs)): u for u in units}


target = vec([(8, standard(1)), (2, standard(2))])
assert len(units) == 36
for i, r in enumerate(reps):
    orb = orbit(r)
    assert len(orb) == 36
    assert orb.get(rho) == (71 if i == 0 else None)
    assert twist(r) == target
assert twist(rho) == tuple(-x for x in target)
assert 71 * 53 % n == 1
assert all(2 * (1 + 3 * j) == standard(2)[j] for j in range(19))
chars = ((5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103))
assert all(gcd(a, b, n) == 1 and (a + b + c) % n == 0 for a, b, c in chars)
assert all(sum(u * x % n for tri in chars for x in tri) == 6 * n for u in units)
beta = sum(chars, ())
terms = [
    (2, 1, 1),
    (2, 25, 1),
    (2, 39, 1),
    (2, 43, 2),
    (2, 37, 1),
    (2, 11, -1),
    (2, 23, -1),
    (2, 41, -1),
    (3, 4, 1),
    (3, 8, -1),
    (3, 10, 1),
    (3, 14, 1),
    (3, 26, -1),
    (3, 32, 1),
    (19, 2, 1),
]
assert vec([(1, beta), (-1, rho)]) == vec(
    [(c, [a + j * n // p for j in range(p)] + [-p * a]) for p, a, c in terms]
)
for p, a, c in terms:
    g = gcd(a, n)
    assert (n // g) % p == 0 and (a // g) % p != 0 and n // g // p >= 3
print(
    "Three orbit sums, rho multiplier and sign, tensor Hodge condition, 15-term relation confirmed."
)

for t in range(1, n):
    if t not in units:
        assert any(
            any(t * x % n == 0 for x in tri) or sum(t * x % n for x in tri) != n
            for tri in chars
        )
print("Nonunit control passed.")
