"""Exact arithmetic of full quotient lifts and their projection degrees.

Run with python3 -IB check_bound.py. Pass a positive integer to print the
allowed lattice coordinates up to that bound on the product of the degrees.
"""

from math import gcd, isqrt, prod
from pathlib import Path
import sys
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

if not __debug__:
    raise RuntimeError("Assertions required")
# Run the coordinate-change certificate separately. Only read the constant
# vectors here, using an explicit file import compatible with isolated mode.
from importlib.util import module_from_spec, spec_from_file_location

spec = spec_from_file_location(
    "quadratic", Path(__file__).with_name("verify_quadratic.py")
)
data = module_from_spec(spec)
spec.loader.exec_module(data)
d = 114
N = d**5
words = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
units = [j for j in range(1, d) if gcd(j, d) == 1]
X = sp.Symbol("X")
phi = sp.Poly(sp.cyclotomic_poly(d, X), X, domain=sp.QQ)
powers = [sp.Poly(X**j, X, domain=sp.QQ) % phi for j in range(d)]
one = powers[0]


def z(j):
    return powers[j % d]


def tr(x):
    return sum(
        c * prod(p - 1 if i % p == 0 else -1 for p in (2, 3, 19))
        for (i,), c in (x % phi).terms()
    )


def sig(x, u):
    return sum((c * z(i * u) for (i,), c in (x % phi).terms()), 0 * one)


def times(seq):
    r = one
    for b in seq:
        r = r * b % phi
    return r


gamma = z(38) - z(76)
root = -times(z(-j // 2) - z(j // 2) for j in [38] + list(range(6, 55, 6)))
assert root * root % phi == 57 * one and gamma * gamma % phi == -3 * one
rho = (root - 3) * sp.Rational(1, 2)
assert sig(root, 11) == -root
assert len([u for u in units if sig(root, u) == root]) == 18
assert len(units) == phi.degree() == 36
assert phi.discriminant() == 3**18 * 19**34
assert 12 * 19**2 * 3 == d**2
assert 47 < 12 * (4 - sp.Rational(22, 7) ** 2 / 19**2) < 48
assert 45**2 < 36 * 57 < 46**2


def ceiling(x, y, sign):
    # C = (114 + sign*6*sqrt(57)) * (x + y*(sqrt(57)-sign*3)/4)^2
    a = 4 * x - sign * 3 * y
    h = a * a + 57 * y * y
    main = 114 * h + sign * 6 * 57 * 2 * a * y
    radical = sign * 6 * h + 114 * 2 * a * y
    assert main == 16 * 114 * (x * x + 3 * y * y)
    return (main + isqrt(57 * radical**2) + 15 + bool(radical)) // 16


def candidates(L, sign):
    pairs = []
    for y in range(-isqrt(L // 342), isqrt(L // 342) + 1):
        for x in range(0, isqrt(L // 114) + 1):
            if not x and y <= 0:
                continue
            b = ceiling(x, y, sign)
            if b <= L:
                pairs.append((b, x, y))
    return sorted(pairs)


def check(i, a, cs):
    assert all(
        0 in [k * x % d for x in a]
        or any(sum(u * k * x % d for x in a) != 3 * d for u in units)
        for k in range(d)
        if gcd(k, d) != 1
    )
    assert [gcd(x, d) for x in sorted(a, key=lambda x: gcd(x, d))] == [1, 1, 1, 1, 2, 6]
    m = 13 if i == 0 else 1
    for j in (m, 11 * m % d):
        assert sum(sorted(x * j % d for x in a)[:3]) == 57
        assert [x * j % d < 57 for x in a] == [x * m % d < 57 for x in a]
    assert sig(root, m) == -sig(root, 11 * m)
    num = sum((c * (z(j) + z(-j)) for j, c in enumerate(cs) if j), cs[0] * one)
    w = times(one - z(j) for j in a)
    assert w == sig(w, -1)
    assert sp.resultant(phi.as_expr(), w.as_expr(), X) == 19**2
    inv = sp.invert(num, phi)
    v = -76 * gamma * inv * w % phi
    M = sp.Matrix([[tr(v * z(k)), tr(v * rho * z(k))] for k in range(36)])
    den = sp.ilcm(*[e.q for e in M])
    dual = hermite_normal_form((den * M).T.applyfunc(int)) / den
    # q = b*(x+s*y), y and x integral.
    sign = 1 if i < 2 else -1
    b = (
        ((rho + 3) * sp.Rational(1, (38, 228)[i]))
        if i < 2
        else one * sp.Rational(1, 38)
    )
    s = (root - 3 * sign) * sp.Rational(1, 4)
    c = 3 * (76 * d) ** 2 * w * inv**2 % phi
    assert c == (722 * (19 * one - root) * (1, 36, 12)[i]) % phi
    assert c * b * b % phi == 114 * one + 6 * sign * root
    assert sig(c, 25) == c
    assert len({pow(25, j, d) for j in range(9)}) == 9
    # Each of the claimed columns lies in the dual of the row lattice,
    # and the resulting 36-by-2 matrix has unit elementary divisors.
    cols = sp.Matrix([[tr(v * z(k) * b), tr(v * z(k) * b * s)] for k in range(36)])
    assert all(e.is_Integer for e in cols)
    assert hermite_normal_form(cols.T) == sp.eye(2)
    assert cols.extract([(2, 6), (1, 4), (2, 3)][i], [0, 1]).det() in (-1, 1)
    assert dual.det() > 0
    assert candidates(159, sign) == []
    assert candidates(341, sign) == [(160, 1, 0)]
    assert ceiling(1, 0, sign) == 160
    print(
        "packet",
        i,
        "dual row basis",
        dual.tolist(),
        "sign",
        sign,
        "minimum product bound",
        ceiling(1, 0, sign),
    )
    if len(sys.argv) > 1:
        print(
            "necessary (bound,x,y) up to overall sign",
            candidates(int(sys.argv[1]), sign),
        )


if __name__ == "__main__":
    for i, (word, vector) in enumerate(zip(words, data.SCALE)):
        check(i, word, vector)
    print("All three lattices verified. Bounds 48 over C and 160 over Q(sqrt(57)).")
