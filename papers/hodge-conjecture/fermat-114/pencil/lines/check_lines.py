"""Exact equations of the 27-line cover over the alpha_2 model."""

from math import gcd
import sympy as sp


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    v, x, q, z, a, b, S, u = sp.symbols("v x q z a b S u")
    P = v**3 + 9 * v**2 + 6 * v + 1
    Q = 3 * v**2 + 6 * v + 2
    D = -(2 * v + 1) * (v**2 - 2 * v - 1)
    assert sp.expand(P - v * Q - D) == 0
    R = -x * z**3 * S + b * u
    T = z * S + a * u
    f = T * u**2 + x * T**3 + R * S**2 + R**2 * u / x + S * u**2
    coeff = sp.Poly(f, S, u)
    assert coeff.total_degree() == 3
    assert coeff.coeff_monomial(S**3) == 0
    assert (
        sp.expand(coeff.coeff_monomial(S**2 * u) - (b + 3 * x * z**2 * a + x * z**6))
        == 0
    )
    assert (
        sp.expand(
            coeff.coeff_monomial(S * u**2) - (z + 1 + 3 * x * z * a**2 - 2 * z**3 * b)
        )
        == 0
    )
    assert sp.expand(coeff.coeff_monomial(u**3) - (a + x * a**3 + b**2 / x)) == 0
    reduced = f.subs({a: z**4 * v, b: -x * z**6 * (3 * v + 1)})
    assert (
        sp.expand(
            reduced
            - (z + 1 + x * z**9 * Q) * S * u**2
            - z**4 * (v + x * z**8 * P) * u**3
        )
        == 0
    )
    F = -v * D**8 / P**9
    assert sp.cancel((v + x * z**8 * P).subs({x: F, z: -P / D})) == 0
    assert sp.cancel((z + 1 + x * z**9 * Q).subs({x: F, z: -P / D})) == 0
    w, k = sp.symbols("w k")
    plane = (
        (T + k * w) * u**2
        + x * (T + k * w) ** 3
        + (R + w) * S**2
        + (R + w) ** 2 * u / x
        + S * u**2
    )
    conic = (
        S**2
        + 2 * R * u / x
        + k * (u**2 + 3 * x * T**2)
        + w * (u / x + 3 * x * k**2 * T)
        + x * k**3 * w**2
    )
    assert sp.expand(plane - f - w * conic) == 0
    print("line equations, elimination and residual conic verified")

    H = 4 * v**6 - 156 * v**5 - 291 * v**4 - 256 * v**3 - 102 * v**2 - 12 * v + 1
    assert sp.cancel(sp.diff(F, v) + D**7 * H / P**10) == 0
    assert sp.degree(v * D**8, v) == 25 and sp.degree(P**9, v) == 27
    N = sp.Poly(-(3**15) * v * D**8 + 2**18 * P**9, v)
    L = N.exquo(sp.Poly(H**2, v))
    assert L.degree() == 15
    full = sp.Poly(v * P * D * H * L.as_expr(), v)
    assert full.degree() == 28 and full.is_sqf
    print("degree 27 over x; branch partitions (8,8,8,2,1), (9,9,9), (2^6,1^15)")
    # The affine singularity equations force r=-s**2/2, s**3=1,
    # t=-9*s/8, c=-1/(3*t**2).
    assert sp.Rational(-64, 243) ** 3 == -sp.Rational(2**18, 3**15)
    orders = [1, 8, 8, 8, 2, -9, -9, -9]
    assert sum(orders) == 0
    for d, genus in ((3, 3), (114, 334)):
        assert -2 * d + sum(d - gcd(d, n) for n in orders) == 2 * genus - 2
    assert 3 * (8 - 1) + (2 - 1) + 3 * (9 - 1) + 6 == 2 * 27 - 2
    assert -2 * 27 + 6 * (4 - 1) + 9 * (3 - 1) + 114 * 6 == 2 * 334 - 2
    print("genera for c and q pullbacks: 3 and 334")

    X = sp.symbols("X0:5")
    h = (-9, 3, -4, 2, 8)
    A = (51, 21, 86, 14, 56)
    assert tuple(13 * j % 114 for j in (39, 63, 68, 80, 92)) == A
    assert tuple(7 * j % 114 for j in h) == A
    x0 = sp.prod(t**j for t, j in zip(X, h))
    lam = X[2] ** 2 * X[0] ** 3 / (X[4] ** 4 * X[1] * X[3])
    T0, S0, R0 = lam * X[0], lam * X[4], X[2] / (lam * X[4] ** 2)
    terms = (T0, x0 * T0**3, R0 * S0**2, R0**2 / x0, S0)
    assert all(sp.cancel(term - lam * Xi) == 0 for term, Xi in zip(terms, X))
    assert (
        sp.cancel(
            x0**7 * (R0 * T0) ** 114 - sp.prod((X[i] / X[4]) ** A[i] for i in range(4))
        )
        == 0
    )
    assert 7 * 49 - 3 * 114 == 1
    assert sp.cancel((q**7) ** 49 / (q**114) ** 3 - q) == 0
    print("Kummer model, projective normalization and inverse verified")


if __name__ == "__main__":
    check()
