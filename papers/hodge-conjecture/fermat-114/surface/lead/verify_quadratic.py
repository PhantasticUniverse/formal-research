"""Exact coordinate changes from Q(sqrt(57)) to the three real twists."""

import csv
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")

N = 114**5
A = (-14, 22, 22)
B = (-54, -6, -18)
SCALE = (
    (12, 60, -72, -48, -30, 60, 78, 42, -156, 18, -42, 12, 72, -24, -54, 48, -18, 114),
    (3, -12, 4, -2, -1, 0, 4, 8, 2, -4, 5, 2, 11, -14, 0, -10, -5, 13),
    (12, -21, 15, -24, 39, -12, -12, -9, 3, 27, 9, -21, 6, -3, 27, -15, 12, -24),
)


def term(j, c=1):
    return {j % 228: c}


def add(x, y, scale=1):
    v = x.copy()
    for j, c in y.items():
        v[j] = v.get(j, 0) + scale * c
    return {k: c for k, c in v.items() if c}


def mul(x, y):
    v = [0] * 228
    for j, c in x.items():
        for k, b in y.items():
            v[(j + k) % 228] += c * b
    return {k: c for k, c in enumerate(v) if c}


def power(x, n):
    assert n >= 0
    a = term(0)
    while n:
        if n & 1:
            a = mul(x, a)
        n >>= 1
        if n:
            x = mul(x, x)
    return a


def is_zero(x):
    # Phi_228(X) Phi_6(X^2) = X^76-X^38+1.
    w = [0] * 232
    for j, c in x.items():
        w[j] += c
        w[j + 2] -= c
        w[j + 4] += c
    for j in range(len(w) - 1, 75, -1):
        w[j - 76] -= w[j]
        w[j - 38] += w[j]
        w[j] = 0
    return not any(w)


def sine(j):
    return add(term(j - 57), term(-j - 57), -1)


def basis(vec):
    w = term(0, vec[0])
    for j, c in enumerate(vec[1:], 1):
        w = add(w, add(term(2 * j), term(-2 * j)), c)
    return w


def certify_sign(coeffs):
    # Alternating bounds in Machin's formula, then Taylor's formula.
    def atan(lo, n):
        return sum(
            Fraction((-1) ** j, (2 * j + 1) * lo ** (2 * j + 1)) for j in range(n)
        )

    low = 16 * atan(5, 10) - 4 * atan(239, 11)
    high = 16 * atan(5, 11) - 4 * atan(239, 10)
    result = Fraction(coeffs[0])
    err = Fraction(0)
    for j, c in enumerate(coeffs[1:], 1):
        x = low * j / 57
        assert 0 < x < high * j / 57 < 1
        result += (
            2 * c * sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(8))
        )
        err += 2 * abs(c) * ((high - low) * j / 57 + Fraction(1, factorial(16)))
    assert result - err > 0


def check(path):
    radical = sine(38)
    for j in range(6, 55, 6):
        radical = mul(radical, sine(j))
    assert is_zero(add(power(radical, 2), term(0, -57)))
    twice = add(radical, term(0, -3))
    assert is_zero(add(add(power(twice, 2), twice, 6), term(0, -48)))
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert [r["orbit"] for r in rows] == ["0", "1", "2"]
    for i, r in enumerate(rows):
        certify_sign(SCALE[i])
        left = term(0, (76 * N) ** 114 * 2**57)
        right = mul(power(basis(SCALE[i]), 114), power(twice, 57))
        for k in list(r)[1:]:
            x = sine(int(k[1:])) if k[0] == "s" else term(0, int(k))
            e = int(r[k]) - {"2": A[i], "3": B[i], "19": 38}.get(k, 0)
            if e > 0:
                left = mul(left, power(x, e))
            elif e < 0:
                right = mul(right, power(x, -e))
        assert is_zero(add(left, right, -1))
        print(
            "packet",
            i,
            "quadratic twist verified, A =",
            A[i],
            "B =",
            B[i],
            "positive scale",
        )
    print("All three degree-18 changes of variables certified in Z[epsilon].")


if __name__ == "__main__":
    check(
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parents[2] / "twists.csv"
    )
