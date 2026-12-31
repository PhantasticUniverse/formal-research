"""Export the diagonal twists and certify the degree of each marked period."""
import csv
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
d = 114
N = d**5
p, g = 2282281, 111191
assert all(p % x for x in range(2, isqrt(p) + 1))
assert pow(g, 228, p) == 1 and all(pow(g, 228 // q, p) != 1 for q in (2, 3, 19))
units = [u for u in range(1, 57) if gcd(u, d) == 1]
assert len(units) == 18
labels = ["2", "3", "19"] + [f"s{j}" for j in range(1, 57)]
path = Path(__file__).resolve().parent / "audit/period/radicals.csv"
with path.open() as f:
    rows = [r for r in csv.DictReader(f) if r["unit"] == "1"]
assert [r["orbit"] for r in rows] == ["0", "1", "2"]


def fold(j):
    k = min(j, d-j)
    assert 1 <= k <= 56
    return "s" + str(k)


def exponents(row, a):
    # t^114 = 3^57 * (w_a / (2N))^114 * H_a^114.
    # Fold sqrt(57) into a product of ten even-indexed sines.
    r = {k: d * Q(row[k]) for k in labels}
    for key, v in zip(labels[:3], (6, 5, 5)):
        r[key] -= d * v
    r["3"] += 57 - Q(1, 2)
    r["19"] -= Q(1, 2)
    for j in [38] + list(range(6, 55, 6)):
        r[fold(j)] += 1
    for j in a:
        r[fold(j)] += d
    batches = [(2, (2, 3, 5, 7, 8, 10, 11, 12, 14, 16, 17, 20, 21, 22, 23, 27, 28)),
               (3, (2, 3, 4, 7, 8, 9))]
    for q, indices in batches:
        for j in indices:
            r[fold(q*j)] -= Q(1, 2)
            for k in range(q):
                r[fold(j + k*d//q)] += Q(1, 2)
    assert all(v.denominator == 1 for v in r.values())
    assert sum(r["s"+str(j)] for j in range(2, 57, 2)) % 2 == 0
    return {k: int(v) for k, v in r.items()}


def verify(row, a, r):
    values = []
    for u in units:
        y = pow(g, u, p)

        def sine(j):
            return (pow(y, j, p) - pow(y, -j, p)) * pow(y, -57, p) % p

        factors = {k: sine(int(k[1:])) if k.startswith("s") else int(k) for k in labels}
        assert all(factors.values())
        h228 = 1
        for k in labels:
            e = Q(row[k]) * 228
            assert e.denominator == 1
            h228 = h228 * pow(factors[k], int(e), p) % p
        w = prod(1 - pow(y, 2*j, p) for j in a) % p
        assert w == prod(sine(j) for j in a) % p
        # Two expressions for (2*N*t)^228.
        lhs = pow(3*w*w, d, p) * h228 % p
        kappa = prod(pow(factors[k], r[k], p) for k in labels) % p
        assert lhs == pow(2*N, 228, p) * kappa**2 % p
        values.append(lhs)
    assert len(set(values)) == 18
    return values


out = csv.writer(sys.stdout, lineterminator="\n") if "--csv" in sys.argv else None
if out:
    out.writerow(["orbit"] + labels)
for row in rows:
    a = list(map(int, row["word"].split()))
    r = exponents(row, a)
    values = verify(row, a, r)
    if out:
        out.writerow([row["orbit"]] + [r[k] for k in labels])
    else:
        print("packet", row["orbit"], "18 distinct residues", values)
if not out:
    print("All twists verified. Degrees over Q: 18 for t^114 and 2052 for t.")
