"""Check both projective quotient formulas and the second transverse slice."""

from math import gcd
from sympy import Poly, resultant, symbols, expand

if not __debug__:
    raise RuntimeError("Enable assertions")

d = 114
a = (1, 25, 43, 57, 102)
b = (39, 63, 68, 80, 92)
B = tuple((13 * i) % d for i in b)
assert B == (51, 21, 86, 14, 56)
assert gcd(13, d) == 1
for j in range(1, d):
    if gcd(j, d) == 1:
        assert sorted(sum(x * j % d for x in word) // d for word in (a, b)) == [2, 3]


def check(word, matrix, root, degrees, bound):
    assert gcd(d, *word) == 1 and sum(word) == 2 * d
    assert len(matrix) == len(word) == 5
    assert all(len(r) == len(root) == len(degrees) for r in matrix)
    assert all(sum(x * y for x, y in zip(r, degrees)) <= bound for r in matrix)
    heights = []
    for k in range(1, d):
        residues = [x * k % d for x in word]
        height, rem = divmod(sum(residues), d)
        assert rem == 0 and 1 <= height <= 3
        heights.append(height)
        powers = []
        for y, col in zip(root, zip(*matrix)):
            exponent = k * y - sum(x * k // d * z for x, z in zip(word, col))
            assert exponent >= 0
            assert d * exponent == sum(x * z for x, z in zip(residues, col))
            powers.append(exponent)
        assert sum(x * y for x, y in zip(degrees, powers)) <= height * bound
    print(
        "word",
        word,
        "height counts",
        [heights.count(i) for i in range(1, 4)],
        "projective degree before cancellation",
        3 * bound,
    )


check(
    a,
    (
        (3, 0, 1, 0, 0),
        (1, 1, 5, 0, 0),
        (2, 5, 0, 0, 0),
        (0, 0, 0, 2, 0),
        (0, 1, 1, 0, 95),
    ),
    (1, 3, 2, 1, 85),
    (133, 38, 57, 228, 1),
    456,
)
check(
    B,
    ((0, 0, 1, 2), (0, 0, 3, 0), (1, 2, 0, 0), (2, 0, 0, 1), (0, 1, 0, 2)),
    (1, 2, 1, 2),
    (3, 3, 3, 3),
    9,
)
p, q, h, t = symbols("p q h t")
r, s, z = [1 + t * x for x in (p, q, h)]
poly = Poly(z + z**3 + r * s**2 + r**2 - 4 * s, t)
L, Q, C = (poly.nth(i) for i in (1, 2, 3))
assert not poly.nth(0) and L == 3 * p - 2 * q + 4 * h
Q, C = [expand(4 * f.subs(q, (3 * p + 4 * h) / 2)) for f in (Q, C)]
assert expand(Q - (5 * p + 4 * h) ** 2 - 12 * h**2) == 0
assert expand(C - p * (3 * p + 4 * h) ** 2 - 4 * h**3) == 0
assert Q.subs(h, 0) == 25 * p**2
assert Poly(Q.subs(h, 1), p).discriminant() != 0
assert Q.subs({p: -2, h: 3}) != 0
res = resultant(Q.subs(h, 1), C.subs(h, 1), p)
assert res == 678352
print("Second family: transverse simple roots, resultant", res)
print("Both ages complementary on all 36 unit translates")
