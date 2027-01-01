"""Boundary cotangent certificate. R consists of twice E8 roots. P=101, i maps to 10."""

import sys
from fractions import Fraction
from itertools import product, combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify_eightfold_lci as g  # noqa: E402  (RoyceKB0's exact Gaussian arithmetic)

if not __debug__:
    raise RuntimeError("Enable assertions")

P = 101
SQRT_MINUS_ONE = 10


def rankker(A):
    M = [[a % P for a in row] for row in A]
    n = len(A[0])
    r = 0
    piv = []
    for j in range(n):
        for k in range(r, len(A)):
            if M[k][j]:
                break
        else:
            continue
        M[r], M[k] = M[k], M[r]
        M[r] = [a * pow(M[r][j], -1, P) % P for a in M[r]]
        for k in range(len(A)):
            if k != r:
                M[k] = [(a - M[k][j] * b) % P for a, b in zip(M[k], M[r])]
        piv.append(j)
        r += 1
    ker = []
    for j in range(n):
        if j in piv:
            continue
        x = [0] * n
        x[j] = 1
        for k, col in enumerate(piv):
            x[col] = -M[k][j] % P
        ker.append(x)
    return r, ker, piv


def J(a):
    return tuple(-x for x in a[4:]) + tuple(a[:4])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


roots = list(a for a in product([1, -1], repeat=8) if a[0] == 1 and sum(a) % 4 == 0)
for i, j in combinations(range(8), 2):
    for s in [2, -2]:
        a = [0] * 8
        a[i] = 2
        a[j] = s
        roots.append(tuple(a))


def laurent(R, t):
    X = []
    for s in [SQRT_MINUS_ONE, -SQRT_MINUS_ONE]:
        r, x, _ = rankker([[a[k] - s * a[k + 4] for a in R] for k in range(4)])
        assert r == 4
        X.append(x)
    T = []
    for x, y in product(*X):
        row = [x[j] * y[j] * dot(a, a) for j, a in enumerate(R)]
        for j, a in enumerate(R):
            sm = 0
            for k, c in enumerate(R):
                if j == k:
                    continue
                s = dot(a, c) * pow(t[j] - t[k], -1, P)
                q = SQRT_MINUS_ONE * dot(a, J(c)) * pow(t[j] + t[k], -1, P)
                sm += (s - q) * x[j] * y[k] + (s + q) * x[k] * y[j]
            row.append(sm % P)
        assert sum(row[8 + j] * t[j] + row[j] for j in range(8)) % P == 0
        T.append(row)
    r, _, piv = rankker(T)
    assert r == 15
    (relation,) = rankker(list(zip(*T)))[1]
    matrix = [relation[k : k + 4] for k in range(0, 16, 4)]
    print("Conormal line generator as a 4-by-4 matrix:", matrix)
    assert rankker(matrix)[0] == 4
    return r, piv


R = [
    (1, 1, -1, 1, 1, 1, -1, 1),
    (2, 0, 0, 0, 0, 2, 0, 0),
    (0, 0, 0, 0, 2, 2, 0, 0),
    (0, 0, 0, 2, 0, 2, 0, 0),
    (0, 0, 2, 0, 0, 0, -2, 0),
    (1, 1, 1, -1, 1, 1, 1, -1),
    (1, -1, 1, 1, 1, 1, 1, -1),
    (1, 1, 1, -1, -1, -1, -1, 1),
]


def inverse_transpose(roots):
    # Columns are the eight roots. Solve over Q, separately from rankker.
    M = [
        [Fraction(x) for x in row] + [Fraction(j == k) for k in range(8)]
        for j, row in enumerate(zip(*roots))
    ]
    for j in range(8):
        k = next(k for k in range(j, 8) if M[k][j])
        M[j], M[k] = M[k], M[j]
        M[j] = [v / M[j][j] for v in M[j]]
        for k in range(8):
            if k != j:
                M[k] = [x - M[k][j] * y for x, y in zip(M[k], M[j])]
    return [row[8:] for row in M]


def total(terms):
    z = g.Q0
    for v in terms:
        z = g.qadd(z, v)
    return z


def evaluate(B, sign, u):
    values = []
    for j in range(4):
        # Total first residues (s e_j, e_j), s = sign*i.
        x = [g.qi(row[j + 4], sign * row[j]) for row in B]
        for k in range(8):
            residue = total(g.qmul(v, g.qi(a[k], sign * J(a)[k])) for a, v in zip(R, x))
            assert residue == g.Q0
        values.append(
            [
                total(
                    g.qmul(
                        v, g.qi(Fraction(a[k], u - h), Fraction(sign * J(a)[k], u + h))
                    )
                    for h, (a, v) in enumerate(zip(R, x), 1)
                )
                for k in range(8)
            ]
        )
    return values


def evaluations():
    B = inverse_transpose(R)
    M = [
        [
            total(g.qmul(x, y) for x, y in zip(a, b))
            for a, b in product(evaluate(B, 1, u), evaluate(B, -1, u))
        ]
        for u in range(9, 24)
    ]
    assert g.rank_dense_qi([row[1:] for row in M]) == 15
    # Normalize the first coefficient to one, solve for the other 15.
    A = [row[1:] + [g.qneg(row[0])] for row in M]
    for j in range(15):
        k = next(k for k in range(j, 15) if A[k][j] != g.Q0)
        A[j], A[k] = A[k], A[j]
        A[j] = [g.qdiv(x, A[j][j]) for x in A[j]]
        for k in range(15):
            if j != k:
                A[k] = [g.qsub(x, g.qmul(A[k][j], y)) for x, y in zip(A[k], A[j])]
    v = [g.Q1] + [row[-1] for row in A]
    assert all(total(g.qmul(x, y) for x, y in zip(v, row)) == g.Q0 for row in M)
    assert g.rank_dense_qi([v[k : k + 4] for k in range(0, 16, 4)]) == 4
    print("Independent Q(i) evaluation at u=9..23 gives rank 15 and conormal rank 4.")


if __name__ == "__main__":
    assert SQRT_MINUS_ONE * SQRT_MINUS_ONE % P == P - 1
    assert rankker(R)[0] == 8
    reached = {R[0]}
    for _ in range(7):
        reached |= {a for a in R if any(dot(a, b) for b in reached)}
    assert len(reached) == 8
    allroots = set(roots) | {tuple(-x for x in a) for a in roots}
    assert len(allroots) == 240 and set(R) <= allroots
    assert {J(a) for a in allroots} == allroots
    for a in allroots:
        for b in R:
            d = dot(a, b)
            assert (
                d % 4 == 0 and tuple(x - d * y // 4 for x, y in zip(a, b)) in allroots
            )
    print("Connected spanning roots. J and chosen reflections preserve the 240 roots.")
    r, piv = laurent(R, range(1, 9))
    print("Rank on coefficients of products over F_101:", r, "pivot columns", piv)
    assert piv == list(range(15))
    evaluations()
