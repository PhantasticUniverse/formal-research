"""Apply the same sine identity to all 108 rows of radicals.csv."""

import csv
from fractions import Fraction as Q
from math import gcd
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
starts = {
    2: (2, 3, 5, 7, 8, 10, 11, 12, 14, 16, 17, 20, 21, 22, 23, 27, 28),
    3: (2, 3, 4, 7, 8, 9),
}
# Product of sine multiplication identities, with exponents halved.
correction = [Q(0)] * 58
for p, batch in starts.items():
    for a in batch:
        assert 0 < p * a < 114
        for k in range(p):
            m = a + (114 // p) * k
            correction[min(m, 114 - m)] += Q(1, 2)
        correction[min(p * a, 114 - p * a)] -= Q(1, 2)
assert correction[57] == 0

seen = set()
with Path(__file__).with_name("radicals.csv").open(newline="") as stream:
    for row in csv.DictReader(stream):
        index, u = int(row["orbit"]), int(row["unit"])
        assert index in range(3) and 0 < u < 114 and gcd(114, u) == 1
        assert (index, u) not in seen
        seen.add((index, u))
        a, b, c = [Q(row[str(p)]) for p in (2, 3, 19)]
        v2 = a
        v3 = b + Q(row["s38"]) / 2
        assert (v2.denominator, v3.denominator) == (57, 76)
        if u == 1:
            assert v2 == Q((50, 11, 11)[index], 57)
            assert v3 == Q((59, 15, 45)[index], 76)
            print(f"a{index}: v2={v2}, v3={v3}, s38 exponent={row['s38']}")
        assert (114 * a) % 1 == 0
        assert (114 * b) % 1 == (114 * c) % 1 == Q(1, 2)
        e = [114 * Q(row[f"s{j}"]) + correction[j] for j in range(1, 57)]
        assert all(v.denominator == 1 for v in e)
        assert sum(e[1::2]) % 2 == 0
assert len(seen) == 108
print("All 108 rows verified. The 114th powers lie in K. Denominators 57 and 76.")
