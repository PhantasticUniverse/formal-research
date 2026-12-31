"""Verify explicit degree-114 relabelings using only points and surfaces.

The carrier is lelong_ridge's T_114 in rStation 184. The literal identities here
were found separately. This checker uses no optimization or geometric oracle.
"""

from collections import Counter
from math import gcd

M = 114
units = tuple(x for x in range(1, M) if gcd(M, x) == 1)
curves = ((5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103))
beta = sum(curves, ())
reps = ((1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103))
D = (3, 57, 60, 108)
E = (25, 39, 63, 101)


def check_word(word):
    assert len(word) % 2 == 0 and all(0 < x < M for x in word)
    for u in units:
        assert sum(x * u % M for x in word) == M * (len(word) // 2)


def check():
    assert __debug__ and len(units) == 36
    assert all(gcd(x, y, M) == 1 and (x + y + z) % M == 0 for x, y, z in curves)
    check_word(beta)
    common = [(-1, (5, 109)), (-1, (32, 82))]
    moves = [
        (
            103,
            [
                (1, (3, 37, 75, 113)),
                (-1, (1, 113)),
                (-1, (39, 75)),
                (1, (54, 60)),
                (-1, D),
            ],
        ),
        (
            1,
            [
                (1, (13, 101)),
                (1, (51, 63)),
                (-1, E),
                (1, (12, 34, 72, 110)),
                (-1, (34, 80)),
                (-1, (12, 51, 57, 108)),
            ],
        ),
        (1, [(1, (3, 60, 63, 102)), (-1, D), (1, (13, 101)), (-1, E)]),
    ]
    all_orbits = set()
    for i, (rep, (u, steps)) in enumerate(zip(reps, moves)):
        assert u in units
        w = list(beta)
        lengths = [len(w)]
        for op, b in common + steps:
            assert op in (-1, 1) and len(b) in (2, 4)
            check_word(b)
            if op == 1:
                w.extend(b)
            else:
                assert Counter(b) <= Counter(w)
                for x in b:
                    w.remove(x)
            check_word(w)
            lengths.append(len(w))
            assert 2 <= len(w) <= 12
        assert sorted(w) == sorted(x * u % M for x in rep)
        orbit = {tuple(sorted(x * v % M for x in rep)) for v in units}
        assert len(orbit) == 36 and orbit.isdisjoint(all_orbits)
        all_orbits.update(orbit)
        print(i, "lengths", lengths, "unit", u, "target", sorted(w))
    assert len(all_orbits) == 108
    print("108 multisets. Maximum length 12, auxiliaries of length 2 or 4 only.")

    # Independently check the older literal form of the rStation 184 congruence.
    def s(p, a):
        return (
            [(a + M * j // p) % M for j in range(p)]
            + [(-p * a) % M]
            + ([57] if p == 2 else [])
        )

    def pairs(xs):
        return [y for x in xs for y in (x, 114 - x)]

    pos = (
        [s(2, a) for a in (1, 25, 39, 43, 43, 37)]
        + [s(3, a) for a in (4, 10, 14, 32)]
        + [s(19, 2)]
    )
    neg = [s(2, a) for a in (11, 23, 41)] + [s(3, a) for a in (8, 26)]
    for w in pos + neg:
        check_word(w)
    rho = [23, 41, 64, 66, 71, 77]
    left = (
        list(beta)
        + sum(neg, [])
        + pairs(
            (
                2,
                4,
                10,
                14,
                14,
                18,
                20,
                28,
                28,
                37,
                38,
                40,
                42,
                43,
                44,
                48,
                50,
                52,
                56,
                57,
            )
        )
    )
    right = rho + sum(pos, []) + pairs((5, 11, 46))
    assert len(left) == 72 and sorted(left) == sorted(right)
    print("Alternate 72-entry lift also checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    check()
