"""Integral curve tensor and Pham predictions, conditional on the geometric maps."""

import csv
from math import factorial, gcd, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

d = 114
a = (1, 25, 43, 57, 102)
b = (39, 63, 68, 80, 92)
assert sum(i * j for i, j in zip(b, (3, 0, 1, 0, -2))) % d == 1
A, B, C, Y = (-35, -10, -15, -60)
assert all(
    i % 19 == 0 for i in (3 * A - B, A + 4 * C, 2 * A + 4 * B - C, 2 * Y - B - C)
)
assert (A + B + Y) % 19 == 85 % 19 == 9 and 9 * 17 % 19 == 1
assert (19 * 1 - 15) * 4 - 15 == 1


# Taylor coefficient u_j has weight j. The weighted Bezout bound
# uses 24 equations with weight at most 1 through 24, respectively.
orders = (7, 2, 3, 12)
bound = factorial(sum(orders)) // prod(factorial(i) for i in orders)
assert bound * prod(factorial(i) for i in orders) == factorial(24)
print("Generic degree upper bound on the weight-one slice:", bound)


def support(word):
    return [k for k in range(d) if all(k * i % d for i in word)]


K, L = support(a), support(b)
U = [k for k in range(d) if gcd(k, d) == 1]
assert K == [k for k in range(d) if k % 2 and k % 19]
assert L == [k for k in range(d) if k not in (0, 38, 57, 76)]
assert all(sum(9 * k % 19 == i for k in K) == 3 for i in range(1, 19))
# Order-three difference after the geometric sum imposes k=l.
assert [k for k in K if k in L and (76 * k - 38 * k) % d] == U
for k in U:
    assert sorted(sum(i * k % d for i in word) for word in (a, b)) == [228, 342]
print("First quotient: 54 lines, 3 per nontrivial order-19 character.")
print("Second quotient: 110 lines. Coupled difference: 36 unit lines of type (3,3).")


def expand(word):
    out = [1] + [0] * (d - 1)
    for i in word:
        out = [v - out[(j - i) % d] for j, v in enumerate(out)]
    return out


x, y, z = map(expand, (a, b, a + b))
assert all(t[(-k) % d] == -t[k] for t in (x, y) for k in range(d))
# Calculate pairings with U_p x V_0, per unit of the generic degree m.
# Product of two odd-degree forms contributes -1.
T = [
    -6 * sum((x[(p - j - 76) % d] - x[(p - j - 38) % d]) * y[j] for j in range(d))
    for p in range(d)
]
assert T == [-6 * (z[(p - 76) % d] - z[(p - 38) % d]) for p in range(d)]


def tr(n):
    return prod(p - 1 if n % p == 0 else -1 for p in (2, 3, 19))


# An independent trace calculation on the primitive characters only.
G = [sum(u * tr(i + j) for j, u in enumerate(z)) for i in range(d)]
assert all(d * T[p] == 6 * (G[(38 - p) % d] - G[(76 - p) % d]) for p in range(d))
assert T[0] == 0 and T[38] == 42 and T[76] == -42 and gcd(*T) == 6
gram = [
    [int(e) for e in row]
    for row in csv.reader(
        (Path(__file__).resolve().parents[1] / "join/period/gram.csv")
        .read_text()
        .splitlines()
    )
]
assert len(gram) == 36 and all(len(row) == 36 for row in gram)
for i, row in enumerate(gram):
    for j, val in enumerate(row):
        assert val == G[(i - j) % d]
        assert d * (T[(76 + i - j) % d] - T[(38 + i - j) % d]) == -18 * val
assert -18 * gram[0][0] == -9576
scale = 6 * d**8
assert 9576 * 6 * d**6 * d**8 == 1596 * d**2 * (6 * d**6) ** 2
assert scale**2 * 1596 == d**10 * 9576 * 6 * d**6
print("Predicted pairings divided by m, indexed by p+q mod 114")
print(*T)
print("36 by 36 Gram = -18 m G. Square = -9576 m.")
print("Sorted marked image multiplier =", scale, "times m.")
print("These are predictions. No resolved curve or measured period is an input.")
