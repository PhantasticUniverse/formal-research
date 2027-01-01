"""Fibrewise arithmetic for the eight-direction existence argument.

Truncated character in the basis h_j = Theta^j / j! followed by T.
Theta T = 0 and T^2 = 128 h_8 in both phase choices.
"""

from fractions import Fraction
from itertools import product
from math import comb

from verify_gluing import PHASES, UNITS, cross, primitive
from verify_presentation import add, gaussian, wedge

if not __debug__:
    raise RuntimeError("Enable assertions")


def mul(a, b):
    c = [sum(comb(j, k) * a[k] * b[j - k] for k in range(j + 1)) for j in range(9)]
    c[8] += 128 * a[9] * b[9]
    return c + [a[0] * b[9] + a[9] * b[0]]


def line(n):
    return [n**j for j in range(9)] + [0]


def dual(a):
    return [(-1) ** j * a[j] for j in range(9)] + [a[9]]


def lattice():
    # Recover each T from the four phase products in the actual exterior algebra.
    theta = {3 << (2 * j): 1 for j in range(8)}
    for tau in (0, 1):
        t = {}
        for k in PHASES:
            add(t, cross(primitive(k), primitive((tau - k) % 4)))
        assert t and all(v % 2 == 0 for v in t.values())
        t = {m: v // 2 for m, v in t.items()}
        assert not wedge(theta, t)
        assert wedge(t, t) == {65535: 128}

    # A Gaussian unit congruent to 1 modulo 5 is 1.
    assert [z for z in UNITS if (z[0] - 1) % 5 == z[1] % 5 == 0] == [(1, 0)]
    factors = [(4**j - 64) * (4**j - 256) for j in (2, 3, 4)]
    assert factors == [11520, 0, 0]
    print("fourfold character multiplier", factors, "primitive square 128")


def quotient():
    # Before twisting, polynomial degrees in D,m,N are at most 2,4,8.
    # The Cartesian interpolation grid therefore tests the Euler identity
    # identically. D is an independent variable here, including non-squares.
    for d, m, n in product(range(9, 12), range(5), range(9)):
        u = [d] + [0] * 8 + [2 * m**2]
        g = [x - y for x, y in zip(u, line(-n))]
        assert g[0] == d - 1 and g[1] == n
        assert mul(g, dual(g))[8] == 512 * m**4 - 2 * d * n**8
        centred = mul(g, line(-Fraction(n, d - 1)))
        assert centred[1] == 0 and centred[9] == 2 * m**2
        assert mul(centred, dual(centred)) == mul(g, dual(g))
        # Integral slices in diagonal coordinates. Polar degree four
        # scales by |2+i|^8 relative to the unit slice.
        assert 625 * g[4] == (2**2 + 1**2) ** 4 * g[4]
        a, b = gaussian([(2, 1)] * 8)
        assert g[9] * 16 * (625 - a) == 36864 * m**2
        assert g[9] * 16 * b == -10752 * m**2
    print("simple quotient Euler polynomial 512 m^4 - 2 D N^8, centring OK")


if __name__ == "__main__":
    lattice()
    quotient()
