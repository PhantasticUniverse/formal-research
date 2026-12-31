"""Field obstruction from the projective periods. Exact integer arithmetic only."""
import csv
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
data = Path(__file__).resolve().parent / "audit/period/radicals.csv"
with data.open(encoding="utf8") as f:
    rows = [r for r in csv.DictReader(f) if r["unit"] == "1"]
assert [r["orbit"] for r in rows] == ["0", "1", "2"]

# B(zeta)^2 = -57 * product(T_j). Test in the group ring, using
# X^114=1 and the relations X^38-X^19+1=0, X^57+1=0 as applicable.
# Final divisibility uses exactly Phi_114, not a numerical embedding.
B = [5, 7, 13, 4, -4, -8, -1, 5, 10, 7, -3, -10, -9, -3, 8, 8, 0, -13,
     -11, -14, -7, -9, -7, -5, -10, -8, -9, -12, -10, -7, -6, -4, -5, -14, -9, -7]
J = [5, 11, 17, 23, 31, 32, 34, 37, 40, 43, 44, 46, 49, 50, 52, 55, 56]
assert sum(j % 2 == 0 for j in J) == 8


def shift(v, n):
    return [v[(i - n) % 114] for i in range(114)]


def difference(x, y):
    return [a - b for a, b in zip(x, y)]


v = [-57] + [0] * 113
for j in J:
    v = shift(difference(shift(v, j), v), -(j + 57 * (j % 2)) // 2)
for j, b in enumerate(B):
    for k, c in enumerate(B):
        v[j+k] -= b*c
# Divisibility by Phi_114 iff multiplying by Phi_6 gives
# divisibility by Phi_6(X^19) = X^38-X^19+1.
w = [0] * 116
for j, c in enumerate(v):
    w[j] += c
    w[j+1] -= c
    w[j+2] += c
for j in range(115, 37, -1):
    w[j-38] -= w[j]
    w[j-19] += w[j]
    w[j] = 0
assert not any(w)
print("Shared square root verified in Q(zeta_114).")


for r in rows:
    a = list(map(int, r["word"].split()))
    s = {j: Q(r["s" + str(j)]) for j in range(1, 57)}
    e = {p: Q(r[str(p)]) for p in (2, 3, 19)}
    assert all((x*228).denominator == 1 for x in (*s.values(), *e.values()))
    assert [j for j, x in s.items() if x*228 % 2] == J
    assert [p for p, x in e.items() if x*228 % 2] == [3, 19]
    assert sum(int(x*228)//2 for j, x in s.items() if j % 2 == 0) % 2 == 1

    def valuation(j, p):
        return Q(1, p-1) if 114//gcd(j, 114) == p else 0

    h = [e[p]+sum(x * valuation(j, p) for j, x in s.items()) for p in (2, 3)]
    assert all(valuation(j, p) == 0 for p in (2, 3) for j in a)
    # Valuations of D_a/(2*pi*i)^2 = -i*w_a*H_a/(2*d^5).
    val = [h[0]-6, h[1]-5]
    ram = [(x*(p-1)).denominator for p, x in zip((2, 3), val)]
    assert ram == [57, 38] and lcm(*ram) == 114
    assert val[0].denominator == 57
    assert all((val[1]+Q(k, 2)).denominator == 76 for k in [0, 1])
    assert lcm(57, 76) == 228
    print("packet", r["orbit"], "v2(H),v3(H)", *map(str, h), "relative indices", *ram)
print("All three fields have degree 114 over K. Required absolute degree multiple 228.")
