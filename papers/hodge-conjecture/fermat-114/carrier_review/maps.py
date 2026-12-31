"""An independently reconstructed point configuration using exact rational functions."""

from sympy import Poly, QQ, symbols, prod
from math import gcd

t = symbols("t")


def P(v):
    return Poly(v, t, domain=QQ)


A = P(t**20 + 2)
B = P(t**16 + 3)
C = P(t**19 + 4)
D = P(t**19 + 5)
R = (A**2 * B.invert(C)).rem(C) + C * P(2 * t**5 + 1)
F = (B * R - A**2).exquo(C)
G = 2 * C - D
M = 2 * F * A * B - G**3
H = 2 * A * R**3 - M * B * G
x = (F, A, R, H, M, B, C, G, D)
assert [p.degree() for p in x] == [21, 20, 24, 92, 57, 16, 19, 19, 19]
maps = [
    (2 * C, D, G),
    (2 * A * R**3, M * B * G, H),
    (B * R, A**2, C * F),
    (2 * F * A * B, G**3, M),
]
for (p, q, s), n in zip(maps, (19, 92, 40, 57)):
    assert p - q == s and p.degree() == q.degree() == s.degree() == n


def check_mod():
    for prime in [1009]:
        fs = [p.clear_denoms(convert=True)[1].set_modulus(prime) for p in x]
        a = prod(fs)
        if a.degree() == 287 and a.gcd(a.diff()).degree() == 0:
            return prime
    raise ValueError("try another auxiliary prime")


print("squarefree joint divisor mod", check_mod())
chars = ((5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103))
degrees = (19, 92, 40, 57)
points = [p.degree() for p in x]
edges = set()
weights = []
for r in x:
    weight = 0
    atoms = []
    free = []
    for i, ((p, q, s), ch) in enumerate(zip(maps, chars), 1):
        v = []
        for g in (p, s, q):
            times = 0
            while g.rem(r).is_zero:
                times += 1
                g = g.exquo(r)
            v.append(times)
        assert sum(bool(a) for a in v) <= 1
        if sum(v) > 0:
            atoms.append(i)
        if v[1]:
            free.extend([i] * v[1])
        weight += sum(u * v1 for u, v1 in zip(ch, v))
    assert len(free) <= 1
    edges |= {(i, j) for i in free for j in atoms if i != j}
    weights.append(weight)
assert weights == [152, 228, 114, 57, 114, 114, 114, 342, 108]
assert edges == {(3, 1), (3, 4), (1, 4), (1, 2), (4, 2)}
assert gcd(114, *weights) == 1
assert sum(n * gcd(114, w) for n, w in zip(points, weights)) == 23826
print(points, weights, sorted(edges))
print("bound", 114 * sum(degrees) - 23826)
