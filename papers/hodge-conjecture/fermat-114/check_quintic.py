"""Rational character-projector scales for planes on the Fermat quintic fourfold.
Uses the clean intersection calculation in TBI_NOTE.md. Python standard library.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import csv
import sys


def matchings(slots):
    if not slots:
        yield ()
        return
    a, *rest = slots
    for b in rest:
        for m in matchings([i for i in rest if i != b]):
            yield ((a, b),) + m


def balanced(a):
    return all(sum(t * x % 5 for x in a) == 15 for t in range(1, 5))


def orbit(a):
    return tuple(tuple(t * x % 5 for x in a) for t in range(1, 5))


def supports(a, m):
    return all((a[i] + a[j]) % 5 == 0 for i, j in m)


def scale(b):
    # dot(P_b L_0,P_{-b} L_0); 5 times primitive pairing is integral.
    poly = Counter()
    for u in product(range(5), repeat=3):
        k = u.count(0)
        phase = sum(s * t for s, t in zip(b, u)) % 5
        poly[phase] += 5 * (0, 1, -3, 13)[k] - 1
    assert len({poly[j] for j in range(1, 5)}) == 1
    return Fraction(poly[0] - poly[1], 5 * 125)


def run():
    if not __debug__:
        raise RuntimeError("Assertions required")
    allplanes = list(matchings(range(6)))
    assert len(set(allplanes)) == 15
    census = {a for a in product(range(1, 5), repeat=6) if balanced(a)}
    possible = {
        a
        for a in product(range(1, 5), repeat=6)
        if any(supports(a, m) for m in allplanes)
    }
    assert possible == census and len(census) == 400
    scales = {b: scale(b) for b in product(range(5), repeat=3)}
    assert all(q == (0 if 0 in b else Fraction(1, 5)) for b, q in scales.items())
    assert sum(scales.values()) == Fraction(64, 5)
    sectors = sorted({min(orbit(a)) for a in census})
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "representative",
            "matching_0_based",
            "phase",
            "q_projector",
            "det_projector",
            "q_sum",
            "det_sum",
        ]
    )
    assert len(sectors) == 100
    seen = set()
    for a in sectors:
        m = next(m for m in allplanes if supports(a, m))
        b = tuple(a[i] for i, j in m)
        block = orbit(a)
        assert len(set(block)) == 4 and not seen.intersection(block)
        seen.update(block)
        assert all(
            supports(x, m) and scales[tuple(x[i] for i, j in m)] == Fraction(1, 5)
            for x in block
        )
        invol = [block.index(tuple(5 - i for i in x)) for x in block]
        assert invol == [3, 2, 1, 0]
        q = scales[b]
        raw = q * 125**2
        assert q**4 == Fraction(1, 625) and raw == 3125
        out.writerow([a, m, b, q, q**4, raw, raw**4])
    assert seen == census


if __name__ == "__main__":
    run()
