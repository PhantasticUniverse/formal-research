"""Exact finite checks for CUBIC.md. Run with Python 3.10+ and SymPy."""

from math import gcd
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

p = (1, 13, 43)
targets = ((23, 12, 22), (42, 11, 4), (34, 12, 11))


def hol(t, r):
    terms = [i * r % 114 for i in t]
    return min(terms) > 0 and sum(terms) == 57


def characters():
    assert 41 * 3 % 114 == 9 and gcd(41, 114) == 1
    for j, q in enumerate(targets):
        assert all(hol(q, r) for r in (1, 11))
        assert all(not hol(q, r) for r in (9, 19, 27))
        assert hol(q, 3) == (j == 1)
    w, a, t = sp.symbols("w a t")
    x, y = w**-8 * a * t**3, w**-10 * a * t**4

    def f(r):
        return w**r / (a ** (13 * r // 114) * t ** (43 * r // 114))

    for r, ratio in zip(
        (27, 19, 11, 3, 9, 1), (1 / x, 1, x, x**2, y, x * y), strict=True
    ):
        assert hol(p, r) and f(r) / f(19) == ratio
    print("holomorphic characters and six monomials verified")


def algebra():
    X, N, H, A, C, D, b, c, x, g = sp.symbols("X N H A C D b c x g")
    u = (A / H, X**12 * N / H, X**3 * N**5 / H)
    w2 = X**5 * N**4 / H
    assert sp.prod(v**i for v, i in zip(u, p)) == A * w2**57
    assert u[1] * u[2] ** 3 / w2**4 == X
    assert u[1] * u[2] ** 4 / w2**5 == N / X
    # coefficient of X^2 modulo h gives Tr(r/h')
    h = X**3 - b * X - c
    for poly, want in ((1, 0), (X, 0), (X**2, 1), (X**3, 0), (X * (C * X + D), C)):
        assert sp.rem(poly, h, X).coeff(X, 2) == want
    # Independent exterior derivative check in the basis dA/A, P, Q.
    hp = 3 * X**2 - b
    dA = sp.Matrix([1, 0, 0])
    dX = sp.Matrix([0, 1, 0]) / hp
    dN = C * dX + sp.Matrix([0, 0, 1])
    r, s = (sp.cancel(v / u[2]) for v in u[:2])

    def dlog(v):
        return (A * v.diff(A) * dA + v.diff(X) * dX + v.diff(N) * dN) / v

    actual = hp * X * N * dlog(r).cross(dlog(s))
    expected = sp.Matrix([57, 4 * X * hp, 9 * N - 4 * C * X])
    assert all(sp.cancel(z) == 0 for z in actual - expected)
    # Compare the three coefficients in x for the monomial case.
    I, L = sp.symbols("I L")
    P = 9 * c * C**-1 * D**-2  # specialize tau=1, scaling the LHS
    B, E = c**3 / D**4, A / (c * D**5)
    left = (D * x / C) * (3 * c * D * (I + x * L)) ** 2 / (c * D**5)
    right = (A + c * D**5 * (1 + x) ** 5 + c**4 * D * (1 + x)) / (c * D**5)
    terms = (
        P * g * L**2 - 1 - 10 * g - B - E,
        P * I**2 - 5 - 5 * g - B,
        2 * P * I * L - 10 - g,
    )
    assert (
        sp.cancel(
            sp.rem(left - right, x**3 - g, x)
            - sum(t * x**j for j, t in enumerate(terms))
        )
        == 0
    )
    first = c * (D**5 + 10 * c * C**3 * D**2 + c**3 * D) + A - 9 * c**3 * C**4 * L**2
    second = (
        36 * c * C * L**2 * (5 * D**4 + 5 * c * C**3 * D + c**3)
        - (10 * D**3 + c * C**3) ** 2
    )
    g0 = c * C**3 / D**3
    assert sp.cancel(first + c * D**5 * terms[0].subs({g: g0, L: C * L})) == 0
    eq = 4 * P * C**2 * L**2 * (5 + 5 * g0 + B) - (10 + g0) ** 2
    assert sp.cancel(second - D**6 * eq) == 0
    print("Kummer, cubic, Jacobian and elimination identities verified")
    return sp.Poly(sp.resultant(first, second, D), c, C, A, L).monoms()


def valuations(terms):
    assert len(terms) == 55
    assert [t for t in terms if not t[0]] == [(0, 0, 6, 0)]
    for m, want in [(1, -3), (2, 0)]:
        values = [i * m - r for i, j, k, r in terms]
        assert min(values) == want and values.count(want) == 1
    for q, want in zip(
        targets, [[5, 2, 4, -12], [9, 2, 1, -12], [7, 2, 2, -12]], strict=True
    ):
        bounds = []
        for a, t, lo in zip(
            (*q, -57), (*(11 * x // 114 for x in q), -5), (0, 0, 0, -1), strict=True
        ):
            bounds.append(
                max((6 * a - j * t - k * a - r * lo) // i for i, j, k, r in terms if i)
            )
        assert bounds == want and sum(bounds) <= 0
        print(q, "orders bounded by", bounds)
    for ord_l in (0, 1):
        values = [9 * i + 4 * j + 42 * k + r * ord_l for i, j, k, r in terms]
        assert values.count(min(values)) == 1
        print("packet 1, ord(l)", ord_l, "unique minimum", min(values))


if __name__ == "__main__":
    characters()
    valuations(algebra())
