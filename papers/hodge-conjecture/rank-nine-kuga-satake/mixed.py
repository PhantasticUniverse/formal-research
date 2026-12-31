"""Additional checks for the calibrated K3 product."""

from collections import Counter
from itertools import combinations, permutations, product
from exterior import add, d, rank, units, wedge
from response import blocks, contract, quartic, spectra, m
import numpy as np


def spin_ten():
    rho = (8, 6, 4, 2, 0)
    ch = [Counter() for _ in range(9)]
    ch[0][(0,) * 5] = 1
    for w in list(product([-1, 1], repeat=5)) * 2:
        if w.count(-1) % 2:
            continue
        for k in reversed(range(1, 9)):
            for t, c in ch[k - 1].items():
                ch[k][tuple(x + y for x, y in zip(t, w))] += c
    values = []
    for highest in [(0,) * 5, (2, 0, 0, 0, 0)]:
        counts = [0] * 5
        for perm in permutations(rho):
            inv = sum(a < b for a, b in combinations(perm, 2))
            for signs in product([-1, 1], repeat=5):
                if signs.count(-1) % 2:
                    continue
                t = tuple(
                    h + r - u * s for h, r, u, s in zip(highest, rho, perm, signs)
                )
                for k in range(5):
                    counts[k] += (-1) ** inv * ch[2 * k][t]
        values.append(counts)
    assert values == [[1, 0, 1, 0, 1], [0, 1, 0, 1, 0]]
    print("D5 scalar and vector", values)


def middle():
    # Require the change of each (1,1) matrix to have zero (0,2) part.
    matrices = [units(16)] + [np.kron(a, units(2)) for a in m]

    def columns():
        for i, j in product(range(16), repeat=2):
            v = {}
            for k, a in enumerate(matrices):
                for t in range(16):
                    if a[i, t] and t != j:
                        v[k, min(t, j), max(t, j)] = int(a[i, t]) * (1 if j < t else -1)
            yield v

    assert rank(columns()) == 256
    print("middle test 256")


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    middle()
    spin_ten()
    f = quartic(spectra())
    for group, expected in zip(blocks(), [2, 2, 1, 1]):
        p = group[0]
        direct = wedge(contract(p, f), f)
        cross = add(
            *[
                (int(p[i, j]), wedge(d(i, f), d(j, f)))
                for i, j in combinations(range(16), 2)
                if p[i, j]
            ]
        )
        full = add((2, direct), (-2, cross))
        print("two contraction maps", len(full), len(direct), rank([direct, full]))
        assert rank([direct, full]) == expected and full


if __name__ == "__main__":
    run()
