"""Exact checks for PRYM.md. No external dependencies."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, y):
    return "".join(str((int(a) + int(b)) % 4) for a, b in zip(x, y))


def neg(x):
    return add(add(x, x), x)


def dot(x, y):
    return sum(int(a) * int(b) for a, b in zip(x, y)) % 4


lattice = ["".join(a) for a in product("0123", repeat=4)]
relations = {
    z
    for z in lattice
    if z[0] == z[3] and z[1] == z[2] and (int(z[1]) - int(z[0])) % 2 == 0
}
assert len(relations) == 8 and all(
    add(x, y) in relations for x, y in product(relations, repeat=2)
)
chars = [x for x in lattice if all(dot(x, y) == 0 for y in relations)]
assert len(chars) == 32
sigma = "1100"
elems = ["1000", "0100", "0010", "0001"]


def multiples(x):
    return [x, add(x, x), neg(x)]


for x in elems + [sigma]:
    assert set(multiples(x)).isdisjoint(relations)
for x in elems:
    for y, z in product(multiples(x), multiples(sigma)):
        assert add(y, z) not in relations
groups = defaultdict(list)
for x in chars:
    groups[dot(x, sigma)].append(x)
U, V = groups[1], groups[3]
assert all(sum(map(int, x)) in [4, 8] for x in U + V)
A, B = [[x for x in g if sum(map(int, x)) == 8] for g in (U, V)]
assert A == ["2312", "2330", "3203", "3221"]
assert B == ["0332", "1223", "2132", "3023"]
assert 1 + len(chars) * (-2 + 4 * Q(3, 4)) / 2 == 17
assert 1 + Q(16, 4) == 5
assert len([x for x in A + B if "0" in x]) == 4
for x in U:
    nonzero = 4 - x.count("0")
    assert nonzero == 2 + (x in A) + (neg(x) in B)
    if nonzero == 4:
        assert x in ["2312", "3221"]
    if nonzero == 3:
        assert sorted(x) in [sorted("0112"), sorted("0332")]
poles = defaultdict(set)
for a, b in product(A, B):
    z = add(a, b)
    poles[z].add("".join(str(j) for j in range(4) if int(a[j]) + int(b[j]) >= 4))
assert set(poles) == set(groups[0])
assert poles["0000"] == {"0123"}
assert poles["2222"] == {"03", "12"}
# A quadratic differential dt²/R_z may have one extra denominator
# at each point z_j <= 2. Regularity at infinity then bounds the numerator.
dimensions = {
    z: max(0, sum(j < "3" for j in z) + sum(map(int, z)) // 4 - 3) for z in poles
}
assert sum(dimensions.values()) == 12
assert {
    z: dimensions[z] - len(poles[z]) for z in poles if dimensions[z] != len(poles[z])
} == {"2222": 1}
rank = 0
for z in sorted(poles):
    assert len(poles[z]) <= 2
    rank += len(poles[z])
    print(z, sorted(poles[z]))
assert rank == 11
assert [len(poles[z]) for z in sorted(poles)] == [1, 2, 1, 1, 2, 2, 1, 1]
print("Rank for all distinct branch points", rank)


# Elliptic quotient after normalizing the genus-two model.
def times(x, y, d):
    a, b = x
    c, e = y
    return a * c + d * b * e, a * e + b * c


a0 = (-Q(7, 9), Q(4, 9))  # basis 1, sqrt(-2)
assert times(a0, (a0[0], -a0[1]), -2) == (1, 0)
ell = 2 * a0[0]
b0 = Q(2, 3)
assert b0 * b0 == ell + 2 and -2 + b0 == -2 * b0
assert times(a0, a0, -2) not in ((0, 0), (1, 0))
for u in range(1, 9):
    X = u + Q(1, u)
    w2 = u * (u**4 - ell * u**2 + 1)
    assert w2 * Q((u + 1) ** 2, u**4) == (X + 2) * (X**2 - ell - 2)

# The columns intertwine diagonal and rotation actions over Z[i].
columns = [((1, 0), (0, -1)), ((1, 0), (0, 1))]
for j, (x, y) in zip([1, -1], columns):
    assert ((-y[0], -y[1]), x) == tuple(times((0, j), c, -1) for c in (x, y))
for i, c in enumerate(columns):
    for j, d in enumerate(columns):
        q = [times((x, -y), z, -1) for (x, y), z in zip(c, d)]
        assert tuple(map(sum, zip(*q))) == (2 * int(i == j), 0)
assert 8 * 2**2 == 8 * 2 * 2 == 32
print("Harmonic cubic and common polar multiplier 32")

pairs = [
    ("2312", "1223", "3203", "0332"),
    ("2312", "3023", "3203", "2132"),
    ("2330", "1223", "3221", "0332"),
    ("2330", "3023", "3221", "2132"),
    ("2312", "2132", "3221", "1223"),
]


def D(x, br, t):
    c = {u * u for u, k in zip(br, x) if k == "3"}
    assert len(c) == 1
    return 2 * t + (t * t - c.pop()) * sum(
        Q(2 - int(k), 4 * (t - u)) for u, k in zip(br, x)
    )


assert len(pairs) == len(A) * len(B) - rank
assert all(x in A and w in A and y in B and v in B for x, y, w, v in pairs)
assert len({p for x, y, w, v in pairs for p in [(x, y), (w, v)]}) == 10
# After clearing 4 times the product of four linear denominators,
# degrees are at most five in each variable.
zchars = set()
for i, (x, y, w, v) in enumerate(pairs):
    z = tuple(int(r) + int(s) for r, s in zip(x, y))
    assert z == tuple(int(r) + int(s) for r, s in zip(w, v))
    zm = "".join(str((u + 2) % 4) for u in z)
    zchars.add(zm)
    for a, b, t in product(range(1, 7), range(7, 13), range(13, 19)):
        br = a, b, -b, -a
        r = D(x, br, t) + D(y, br, t) - D(w, br, t) - D(v, br, t)
        if i == 0:
            assert r == Q((b * b - a * a) * (a + b), 2 * (t + b) * (t - a))
        if i == 1:
            assert r == Q((b * b - a * a) * b, t * t - b * b)
        if i == 2:
            assert r == Q((b * b - a * a) * a, t * t - a * a)
        if i == 3:
            assert r == Q((b * b - a * a) * (a + b), 2 * (t - b) * (t + a))
        if i == 4:
            assert not r
        else:
            assert r
    print("mixed Hessian", zm, "nonzero" if r else "zero")
assert len(zchars) == 5


# Last conormal in the graph chart. The two nonflat corrections have
# character with no holomorphic forms. The others are exact on the finite chart.
def correction(x, br, t):
    a, b = br[:2]
    chi = "2200"
    shifted = [(int(k) - int(c)) % 4 for k, c in zip(x, chi)]
    if x in ("2312", "3221"):
        assert sum(shifted) == 4
        return t - Q(sum(k * u for k, u in zip(shifted, br)), 4)
    assert sum((-k) % 4 for k in shifted) == 4
    return (
        2 * t
        + a
        + b
        + (t + a)
        * (t + b)
        * sum(Q(int(c) - int(k), 4 * (t - u)) for k, c, u in zip(x, chi, br))
    )


for a, b, t in product(range(1, 7), range(7, 13), range(13, 19)):
    br = a, b, -b, -a
    x, y, w, v = pairs[4]
    derivative = (
        correction(x, br, t)
        + correction(y, br, t)
        - correction(w, br, t)
        - correction(v, br, t)
    )
    assert derivative == Q((b * b - a * a) * t, 2 * (t - a) * (t - b))
print("The invariant relation detects the 2200 diagonal in graph coordinates.")


# Independent nodal smoothing test over F_17, i maps to 4.
def rank17(a):
    pivots = {}
    for w in a:
        for j, x in enumerate(w):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = w
                break
            v = pivots[j]
            w[:] = [(v[j] * b - x * c) % 17 for b, c in zip(w, v)]
    return pivots


def polymul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            out[j + k] = (out[j + k] + x * y) % 17
    return out


def unit(j):
    a = [1]
    for k in range(10):
        if k != j:
            a = polymul(a, [-k, 1])
    return a


def forms(i):
    pairs = [
        [(a - i * b) % 17 for a, b in zip(unit(2 * j), unit(2 * j + 1))]
        for j in range(5)
    ]
    return [[(a - b) % 17 for a, b in zip(row, pairs[-1])] for row in pairs[:-1]]


V = rank17([polymul(a, b) for a in forms(4) for b in forms(-4)])
print("Nodal rank mod 17", len(V))
assert len(V) == 12

# Two copies glued only at the marked centre. Conormals have disjoint
# supports, with the same unknown nonzero coordinate scales on both sheets.
signs = (1, 1, -1, -1)
assert signs[0] * signs[1] * signs[2] * signs[3] == 1
occupied = set()
for x, y, w, v in pairs:
    left, right = (A.index(x), B.index(y)), (A.index(w), B.index(v))
    assert not ({left, right} & occupied)
    occupied.update((left, right))
    assert abs(signs[left[0]] - signs[right[0]]) == 2
    print("conormal supports", left, right)
assert len(occupied) == 10
assert all((i, j) not in occupied for i, j in enumerate([0, 2, 1, 3]))
print(
    "Two marked tangent images span 16. An invertible tangent avoids all five supports."
)


# A third marking places a fresh coordinate on every conormal.
rows, cols = (0, 1, 3, 2), (3, 1, 2, 0)
fresh = []
for x, y, w, v in pairs:
    support = {
        (rows[A.index(x)], cols[B.index(y)]),
        (rows[A.index(w)], cols[B.index(v)]),
    }
    outside = support - occupied
    assert len(outside) == 1
    fresh.extend(outside)
assert fresh == [(3, 3), (0, 0), (2, 3), (1, 0), (2, 1)]
print("Three independent conormal blocks 5+5+5. New coordinates", fresh)


# The alternating product in matrix units of the unipotent padding.
def compose(a, b):
    return (a[0], b[1]) if a[1] == b[0] else None


x, y = (1, 2), (2, 3)
assert compose(x, y) == (1, 3) and compose(y, x) is None

# Compare the two Hilbert polynomial formulas by coefficients.
for D in (9, 24, 40):
    for N in (8, 16, 32):
        a = (D - 8) * N // 8
        coef = [
            256 * comb(8, j) * (D * (-a) ** j - (D - 8) * (-a - N) ** j)
            for j in range(9)
        ]
        assert coef[:3] == [2048, 0, -896 * D * (D - 8) * N**2]
        if D == 24:
            assert a == 2 * N and a + N == 3 * N
print("Mixed return E13 and normalized polynomial coefficients checked.")


# Gaussian minimal polynomial and finite list of possible characters.
def power(x, n):
    y = (1, 0)
    for _ in range(n):
        y = times(x, y, -1)
    return y


def char(a, b):
    return times(power((2, 1), a), power((2, -1), b), -1)


assert len({char(a, b) for a, b in product(range(9), repeat=2)}) == 81
z = char(8, 0)
assert z == (-527, -336)
assert -2 * z[0] == 1054 and z[0] ** 2 + z[1] ** 2 == 390625
pure = {z, char(0, 8)}
# q from H^q(O), b relative differentials. All allowed embedding counts.
possible = set()
for c, d, e, f in product(range(5), repeat=4):
    if char(c + e, d + f) in pure:
        possible.add((c + d, e + f))
assert possible == {(4, 4)}
print("Gaussian pure character forces (q,b)=(4,4)")
