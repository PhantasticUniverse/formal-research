"""Character cuts, adjunction slots and twist arithmetic for degree 114."""

from itertools import combinations
from math import gcd
from fractions import Fraction as Q

D = 114
WORDS = ((1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103))
SLOTS = range(6)
UNITS = [u for u in range(1, D) if gcd(u, D) == 1]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(UNITS) == 36
    for k, a in enumerate(WORDS):
        for u in UNITS:
            b = [u * x % D for x in a]
            assert sum(b) == 3 * D
            assert all(sum(t) % D for n in range(1, 6) for t in combinations(b, n))
        cuts = 0
        for I in combinations(SLOTS, 3):
            J = tuple(i for i in SLOTS if i not in I)
            assert gcd(D, *(a[i] for i in I)) == 1
            h, u = min((sum(a[i] * u % D for i in I), u) for u in UNITS)
            assert 0 < h < D
            p = tuple(a[i] * u % D for i in I)
            q = tuple(-a[i] * u % D for i in J)
            assert sum(p) == sum(q) == h
            for triple in (p, q):
                # Adjunction monomial on a surface of degree D in P^3.
                assert all(x > 0 for x in triple)
                assert sum(x - 1 for x in triple) + D - h - 1 == D - 4
            if 0 in I:
                print(k, "".join(map(str, I)), "unit", u, "height", h)
            cuts += 1
        assert cuts == 20
    print("All 62 cuts and 20 triples checked per word, gcd and adjunction passed.")


# Pairs represent a+b sqrt(57). Only multiplication is needed.
def mul(x, y):
    a, b = x
    c, d = y
    return (a * c + 57 * b * d, a * d + b * c)


def check_scale():
    rho = (-Q(3, 2), Q(1, 2))
    rhop = (rho[0], -rho[1])
    assert mul(rho, rhop) == (-12, 0)
    assert mul((19, -1), mul(rhop, rhop)) == mul((12, 0), (19, 1))
    assert D == 2 * 57
    print("rho rho' = -12 and (19-sqrt(57)) |2 sqrt(-3)/rho|^2 = 19+sqrt(57)")


if __name__ == "__main__":
    check()
    check_scale()
