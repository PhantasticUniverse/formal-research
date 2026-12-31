"""Recompute the degree-114 profile quotient from its defining equations.

Based on TBI's signed profile convention in theblobinc/Witness-State-Theory,
labs/wst-hodge-lab/src/fermat114_{rank38_37,carrier_seed_test}.py, b7173a0afa.
Independent arithmetic. No stored separator or bridge witness is an input.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd
from sympy import Matrix, Rational, zeros
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def exact(A):
    # Use sparse elimination over QQ explicitly for SymPy 1.12 as well.
    return DomainMatrix.from_Matrix(A).to_field()


M = 114
U = [u for u in range(1, M) if gcd(M, u) == 1]
S = Matrix([[2 * (u * i % M) - M for i in range(1, 57)] for u in U])


def profile(xs):
    c = Counter(x % M for x in xs)
    return Matrix([c[i] - c[M - i] for i in range(1, 57)])


def standard(p, a):
    return profile([a + k * (114 // p) for k in range(p)] + [-a * p])


# Split the sorted four entries as a positive and a negative pair. Vanishing
# of their signed sum under S is equality of the two vectors of residues.
groups = {}
diff = set()
for x, y in combinations_with_replacement(range(1, 114), 2):
    key = tuple((u * x % M) + (u * y % M) for u in U)
    a, b = groups.setdefault(key, (x, y))
    if (a, b) != (x, y):
        diff.add(tuple(profile([x, y, -a, -b])))
Q = Matrix(sorted(diff))
rq, rs = exact(Q).rank(), exact(S).rank()
assert rq == 37 and rs == 18 and (S * Q.T).is_zero_matrix
basis = exact(S.col_join(Q)).nullspace().to_Matrix()
assert basis.shape == (1, 56)
z = basis.T
assert (S.col_join(Q) * z).is_zero_matrix
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
z = z * 2 / z.dot(profile(reps[0]))
assert z.dot(z) == Rational(40, 9)
print("ranks S,Q", rs, rq, "norm squared", z.dot(z))
carriers = []
for p in (2, 3, 19):
    vals = {}
    for a in range(1, 114):
        g = gcd(a, 114)
        if (114 // g) % p == 0 and (a // g) % p and 114 // g >= 3 * p:
            s = standard(p, a)
            assert (S * s).is_zero_matrix
            vals[a] = s.dot(z)
            carriers.append(s)
    print(p, len(vals), sorted(Counter(vals.values()).items()))
    if p == 19:
        assert len(vals) == 72 and all(
            t == {1: 8, 2: 4, 4: -4, 5: -8}[a % 6] for a, t in vals.items()
        )
        assert len({tuple(standard(p, a)) for a in vals}) == 4
    else:
        assert all(t == 0 for t in vals.values())
assert len(carriers) == 200
A = Matrix.hstack(*carriers)
B = hermite_normal_form(A)
assert B.cols == 38
print("profile rank of 200 carriers", B.cols)


def coordinates(v):
    reduced, pivots = exact(B.row_join(v)).rref()
    assert pivots == tuple(range(B.cols))
    c = reduced.to_Matrix()[:B.cols, -1]
    assert B * c == v
    return c


for rep in reps:
    w = profile(rep)
    assert w.dot(z) == 2
    assert (S * w).is_zero_matrix
    coeff = coordinates(w)
    assert any(c.q > 1 for c in coeff)
    rows = [profile(u * x for x in rep) for u in U]
    assert sum(rows, zeros(56, 1)).is_zero_matrix
    for u, row in zip(U, rows):
        assert row.dot(z) == 2 * (1 if u % 3 == 1 else -1)
    V = sum((row if u % 3 == 1 else -row for u, row in zip(U, rows)), zeros(56, 1))
    assert V.dot(z) == 72
    assert V.dot(z) / z.dot(z) == Rational(81, 5)
    print(
        rep,
        "single class coordinate denominators",
        sorted(set(c.q for c in coeff)),
        "twisted pairing",
        V.dot(z),
        "marked pairing after gamma^2=-3",
        3 * V.dot(z),
    )
    assert {c.q for c in coeff} == {1, 2}
    assert V == 8 * standard(19, 1) + 2 * standard(19, 2)
    assert 9 * z == 4 * standard(19, 1) + 2 * standard(19, 2)
    assert V - 18 * standard(19, 2) == 8 * (standard(19, 1) - 2 * standard(19, 2))
    assert exact(Q.col_join((V - 18 * standard(19, 2)).T)).rank() == 37
    assert all(sum(u * x % 114 for x in rep) == 342 for u in U)
    widths = []
    for i in range(1, 6):
        tests = [
            min(sum(u * x % 114 for x in s) for u in U) for s in combinations(rep, i)
        ]
        widths.append((min(tests), max(tests)))
    assert widths[2][1] < 114 and 114 < widths[3][0] <= widths[3][1] < 228
    assert widths[4][0] >= 228
    print("Width range by block size", widths)

rho = (23, 41, 64, 66, 71, 77)
matches = [
    (i, u)
    for i, w in enumerate(reps)
    for u in U
    if sorted(x * u % 114 for x in w) == list(rho)
]
assert matches == [(0, 71)]
assert [71 * x % 114 for x in reps[0]] == [71, 41, 66, 23, 64, 77]
assert (71 * 53) % 114 == 1 and 71 % 3 == 2
twisted = sum(
    ((1 if u % 3 == 1 else -1) * profile(u * x for x in rho) for u in U), zeros(56, 1)
)
assert twisted == -V and profile(rho).dot(z) == -2
print("MMRV rho = sort(71*rep0), inverse 53, sign -1.")
print("V for each rep = 8*s19(1)+2*s19(2). 9*z=4*s19(1)+2*s19(2).")
