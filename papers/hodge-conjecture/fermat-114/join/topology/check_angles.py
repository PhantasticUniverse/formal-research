"""Angle counts in units of pi/(2d) for the localized Pham join."""

from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")


def angles(d):
    def sign(t):
        t %= 4 * d
        assert t not in (0, 2 * d)
        return 1 if t < 2 * d else -1

    # theta*r - E*t = h, E = epsilon*zeta^k.
    # r=det(h,E)/det(theta,E), t=-det(theta,h)/det(theta,E)
    counts = []
    for theta, weight in ((0, 1), (4, -1)):
        hits = []
        for k in range(d):
            E = 2 + 4 * k
            orientation = sign(E - theta)
            if sign(E - 1) == orientation == -sign(1 - theta):
                hits.append(k)
                assert weight * orientation == -1
        expected = range(d // 2, d) if theta == 0 else range(1, d // 2)
        assert hits == list(expected)
        counts.append(len(hits))
    return counts


for d in range(2, 116, 2):
    counts = angles(d)
print("d=114, ordered ray counts:", counts)

a, b = (1, 25, 43, 57, 102), (39, 63, 68, 80, 92)
p = sorted(range(10), key=(a + b).__getitem__)
assert p[0] == 0 and sum(i > j for i, j in combinations(p, 2)) == 7
beta = (1, 25, 39, 43, 57, 63, 68, 80, 92, 102)
for u in range(1, 114):
    if gcd(u, 114) == 1:
        assert tuple(u * (a + b)[j] % 114 for j in p) == tuple(
            u * j % 114 for j in beta
        )
        assert u * b[0] % 114
print("sorting parity odd, fixed for all unit translates")
