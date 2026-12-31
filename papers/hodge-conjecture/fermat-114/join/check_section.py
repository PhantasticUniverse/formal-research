"""Rational tensor before lifting to the supports. Synthetic section control."""

from math import prod, lcm
from pathlib import Path
import csv
import sys
from sympy import Matrix, eye, ZZ
from sympy.matrices.normalforms import smith_normal_form

if not __debug__:
    raise RuntimeError("Enable assertions")
d = 114
n = 36


def tr(j):
    return prod((p - 1 if j % p == 0 else -1) for p in (2, 3, 19))


def gram(word):
    shifts = {0: 1}
    for k in word:
        # Use a new dict for every factor, including coincident exponents.
        new = shifts.copy()
        for j, x in shifts.items():
            new[j + k] = new.get(j + k, 0) - x
        shifts = new
    vals = {j: sum(x * tr(j + k) for k, x in shifts.items()) for j in range(1 - n, n)}
    G = Matrix(n, n, lambda i, j: vals[int(i - j)])
    assert G.T == -G and G.det(method="domain-ge") != 0
    return G


def lift(Q, m):
    # The source consists of two copies with identical polarization.  This
    # is a control on section and transpose conventions, not geometric data.
    H = Matrix.diag(Q, Q)
    F = eye(n).row_join(m * eye(n))
    adj = F.T
    assert H * adj == F.T * Q
    S = adj * (F * adj).inv()
    assert F * S == eye(n) and S == (eye(n).col_join(m * eye(n))) / (1 + m * m)
    return F, S


def main():
    A = Matrix(n, n, lambda i, j: tr(int(i + j)))
    M = Matrix(n, n, lambda i, j: tr(int(i + j)) - 2 * tr(int(i + j) + 19))
    B = A.inv(method="GE")
    C = B * M * B / d
    assert C == C.T and A * C * A == M / d
    # The square of the multiplication operator for -gamma is -3.
    assert (B * M) ** 2 == -3 * eye(n)
    X = gram((1, 25, 43, 57, 102))
    Y = gram((39, 63, 68, 80, 92))
    contracted = (C.T * X * C * Y.T).trace()
    assert contracted * d * d == 1596
    F, S = lift(X, 2)
    G, T = lift(Y, -3)
    lifted = S * C * T.T
    assert F * lifted * G.T == C
    scale = lcm(*(int(x.q) for x in C))
    rows = [[int(x * scale) for x in row] for row in C.tolist()]
    assert Matrix(rows) == scale * C and scale == 2166
    assert Matrix(rows).det(method="domain-ge") == 361
    factors = smith_normal_form(Matrix(rows), domain=ZZ).diagonal()
    assert [abs(x) for x in factors] == [1] * 34 + [19, 19]
    if sys.argv[1:] == ["--csv"]:
        csv.writer(sys.stdout, lineterminator="\n").writerows(rows)
        return
    assert not sys.argv[1:]
    with Path(__file__).with_name("tensor.csv").open() as f:
        assert [[int(x) for x in row] for row in csv.reader(f)] == rows
    print(
        "Pre-lift tensor rank",
        n,
        "common denominator",
        scale,
        "nonzero entries",
        sum(x != 0 for row in rows for x in row),
    )
    print("Integer tensor determinant 361. Smith factors 34 ones and two 19s.")
    print("Source square -1596/d^10. Sorted target square 1596/d^9.")
    print(
        "Two redundant model surjections recover all 1296 entries. No actual support matrices used."
    )


if __name__ == "__main__":
    main()
