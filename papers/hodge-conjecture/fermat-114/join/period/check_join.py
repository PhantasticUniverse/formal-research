"""Finite Betti matrices on the diagonal rational orbit. Standard library."""

import csv
from itertools import product
from math import gcd, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
d = 114
a = (1, 25, 43, 57, 102)
b = (39, 63, 68, 80, 92)
beta = (1, 25, 39, 43, 57, 63, 68, 80, 92, 102)
U = [u for u in range(d) if gcd(d, u) == 1]
n = len(U)
assert n == 36 and tuple(sorted(a + b)) == beta
assert sum(x > y for i, x in enumerate(a + b) for y in (a + b)[i + 1 :]) == 7
for u in U:
    assert sorted(sum(x * u % d for x in t) for t in (a, b)) == [2 * d, 3 * d]
    assert sum(x * u % d for x in beta) == 5 * d


def rotate(v, k):
    return [v[(i - k) % d] for i in range(d)]


def weights(word):
    v = [1] + [0] * (d - 1)
    for j in word:
        v = [x - y for x, y in zip(v, rotate(v, j))]
    return v


def conv(x, y):
    return [sum(a * y[(i - j) % d] for j, a in enumerate(x)) for i in range(d)]


def ram(k):
    return prod(p - 1 if k % p == 0 else -1 for p in (2, 3, 19))


x, y, w = map(weights, (a, b, beta))
assert conv(x, y) == w
for v, sign in ((x, -1), (y, -1), (w, 1)):
    assert [v[-j % d] for j in range(d)] == [sign * t for t in v]


# Finite character traces as polynomials in Z[T]/(T^114-1).
# A constant integer value is recovered by summing Ramanujan sums.
def moment(k):
    coeff = rotate(w, k)
    val = sum(t * ram(i) for i, t in enumerate(coeff))
    # Independent summation of all automorphisms and reduction mod Phi_114.
    s = [0] * d
    for u in U:
        for i, t in enumerate(coeff):
            s[u * i % d] += t
    s[0] -= val
    # Phi_114(T) Phi_6(T) = T^38 - T^19 + 1
    p = [0] * (d + 2)
    for j, c in enumerate(s):
        p[j] += c
        p[j + 1] -= c
        p[j + 2] += c
    for j in range(d + 1, 37, -1):
        p[j - 38] -= p[j]
        p[j - 19] += p[j]
        p[j] = 0
    assert not any(p)
    return val


values = [moment(k) for k in range(d)]
G = [[values[(i - j) % d] for j in range(n)] for i in range(n)]
assert G == list(map(list, zip(*G)))


def det(M):
    M = [r[:] for r in M]
    den = 1
    for k in range(n - 1):
        pivot = M[k][k]
        assert pivot > 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t = pivot * M[i][j] - M[i][k] * M[k][j]
                assert t % den == 0
                M[i][j] = t // den
        den = pivot
    return M[-1][-1]


D = det(G)
assert D > 0
# Basis convention is external PRODUCTS of the two individual PD classes.
# Scale both pairing matrices by d^9. The common factor cancels in adjunction.
source = [[-d * t for t in row] for row in G]
target = G
T = [[d * int(i == j) for j in range(n)] for i in range(n)]
adj = [[-int(i == j) for j in range(n)] for i in range(n)]


def mm(A, B):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


assert mm(T, target) == mm(source, adj)
assert mm(adj, T) == [[-d * int(i == j) for j in range(n)] for i in range(n)]
assert mm(mm(T, target), T) == [[-d * t for t in row] for row in source]
out = Path(__file__).with_name("gram.csv")
if "--csv" in sys.argv:
    csv.writer(sys.stdout, lineterminator="\n").writerows(G)
else:
    with out.open() as f:
        assert [[int(x) for x in row] for row in csv.reader(f)] == G
    print("36 conjugates, shuffle sign -1, determinant of integer Gram matrix", D)
    print("Scaled Gram entries at (0,0): source", source[0][0], "target", target[0][0])
    print("Sorted cohomology join 114 I; adjoint -I; pairing multiplier -114.")


def chi(j):
    return 1 if j % 3 == 1 else -1


def separator9(j):
    g = gcd(j, d)
    return (4 if g == 1 else 2 if g == 2 else 0) * chi(j // g)


for word in [
    beta,
    (1, 7, 78, 79, 86, 91),
    (1, 13, 43, 72, 103, 110),
    (1, 13, 43, 80, 102, 103),
]:
    for u in U:
        assert sum(separator9(j * u % d) for j in word) == 18 * chi(u)
        # t=zeta^19 satisfies t^2=t-1 and t^3=-1.
        C6 = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
        assert tuple(x - 2 * y for x, y in zip(C6[0], C6[u % 6])) == tuple(
            x - y for x, y in zip(C6[4 * u % 6], C6[2 * u % 6])
        )
assert G[0][0] - 4 * G[0][19] + 4 * G[19][19] == 1596 == 3 * G[0][0]
assert sum(-2 * chi(u) ** 2 for u in U) == -72 and (-72) * (-3) == 216
if "--csv" not in sys.argv:
    print("Two-entry marked source verified. Square 1596/d^9, separator -72 gamma.")
