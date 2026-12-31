"""Generic trace for the two planes of TRACE.md, using exact SymPy expressions.

Run this file for controls. Example in Python, with a paired test word:

    from evaluate_trace import evaluate, z, v1, v2
    t = evaluate(z**2-v1, z**2, v2, 1, p=(1,13,43), q=(1,13,43), kappa=-1)
    assert t == 2  # degree-two parametrization of a single plane downstairs

Supply a monic squarefree h in z over Q(sqrt(57))(v1,v2), then u1,u2,W.
Use Python integers and SymPy expressions, never strings or floats. The trace
counts every sheet, including repeated parametrization degrees. For a full
lift the period in the given slot order is -t/228. Apply the permutation
sign separately. A returned zero means the sum has zero trace. Individual
components of a reducible h may have nonzero traces. No irreducibility test.
The input field is exact. Expressions simplified before calling this function
are interpreted as supplied, so keep any required denominators visible.
"""

from math import gcd

import sympy as sp

z, v1, v2 = sp.symbols("z v1 v2")
v0 = 1 - v1 - v2
K = sp.QQ.algebraic_field(sp.sqrt(57))
F = K.frac_field(v1, v2)
PACKETS = (
    ((13, 1, 43), (23, 12, 22)),  # 13*a0, slots 035124, sign -1
    ((1, 13, 43), (42, 11, 4)),
    ((1, 13, 43), (34, 12, 11)),
)


def _exact(x, variables):
    if type(x) is int:
        x = sp.Integer(x)
    if not isinstance(x, sp.Expr) or x.has(sp.Float) or x.free_symbols - variables:
        raise ValueError("expected an exact expression in the indicated variables")
    return x


def evaluate(h, u1, u2, W, *, p, q, kappa):
    """Return T, rejecting invalid maps and maps degenerate on any sheet."""
    for word in (p, q):
        if (
            len(word) != 3
            or not all(type(i) is int and i > 0 for i in word)
            or sum(word) != 57
            or gcd(*word, 114) != 1
        ):
            raise ValueError(
                "p and q must be primitive triples of positive integers summing to 57"
            )
    kappa = K.to_sympy(K.from_sympy(_exact(kappa, set())))
    if kappa == 0:
        raise ValueError("zero kappa")

    def poly(x):
        return sp.Poly(x, z, domain=F)

    h = poly(_exact(h, {v1, v2, z}))
    one = poly(1)
    if h.degree() < 1 or h.LC() != 1:
        raise ValueError("h must be monic of positive degree")

    def mul(a, b):
        return (a * b).rem(h)

    def inv(a, label):
        # Verify the Bezout inverse directly, including on reducible h.
        if not a.is_zero:
            s, _, g = a.gcdex(h)
            if g.degree() == 0 and (mul(a, s) - one).is_zero:
                return s.rem(h)
        raise ValueError(label + " is not a unit modulo h")

    def power(a, n):
        out = one
        while n:
            if n & 1:
                out = mul(out, a)
            n >>= 1
            if n:
                a = mul(a, a)
        return out

    hz = h.diff()
    iz = inv(hz, "h_z (squarefreeness)")

    def element(x):
        x = _exact(x, {v1, v2, z})
        # Reject visible zero divisors even if combining fractions cancels one.
        for term in x.atoms(sp.Pow):
            if term.exp.is_Integer and term.exp < 0 and term.base.has(z):
                inv(poly(term.base.as_numer_denom()[0]).rem(h), "input denominator")
        num, den = x.as_numer_denom()
        return mul(poly(num).rem(h), inv(poly(den).rem(h), "denominator"))

    a, b, w = map(element, (u1, u2, W))
    u = (one - a - b, a, b)
    v = tuple(map(poly, (v0, v1, v2)))
    iu = inv(mul(mul(u[0], a), b), "u0*u1*u2")
    inv(w, "W")
    # W^114*kappa^p0*v^q + u^p = 0 in the quotient algebra.
    lhs = mul(power(w, 114), poly(kappa ** p[0]))
    rhs = one
    for x, y, i, j in zip(u, v, p, q):
        lhs = mul(lhs, power(y, j))
        rhs = mul(rhs, power(x, i))
    if not (lhs + rhs).is_zero:
        raise ValueError("Kummer equation failed")

    def partials(t):
        dz = mul(-poly(h.as_expr().diff(t)), iz)
        return tuple(
            poly(c.as_expr().diff(t)).rem(h) + mul(c.diff(), dz) for c in (a, b)
        )

    a1, b1 = partials(v1)
    a2, b2 = partials(v2)
    jac = mul(a1, b2) - mul(a2, b1)
    inv(jac, "Jacobian")
    value = mul(mul(w, jac), mul(iu, poly(v0 * v1 * v2)))
    trace = mul(hz, value).nth(h.degree() - 1)
    if trace.free_symbols:
        raise ArithmeticError("nonconstant trace")
    return K.to_sympy(K.from_sympy(trace))


def _tests():
    pair = (1, 13, 43)
    args = dict(p=pair, q=pair, kappa=-1)

    def expect(value, *xs, **kw):
        actual = evaluate(*xs, **{**args, **kw})
        if actual != value:
            raise AssertionError((actual, value))
        print("trace", actual)

    expect(1, z, v1, v2, 1)
    expect(sp.sqrt(57), z, v1, v2, sp.sqrt(57), kappa=-sp.Rational(1, 57**57))
    # This parametrization needs denominator inversion and reduction.
    expect(2, z**2 - v1, v1**2 / z**2, v2, 1)
    # Genuine two-valued u over v. Its two sheets have opposite Jacobians.
    r = (1, 1, 55)
    c = sp.sqrt(57)
    expect(0, z**2 - (1 - v2) * z + c * v0 * v1, z, v2, 1, p=r, q=r, kappa=-c)
    # Kummer holds here, but the u projection has dimension one.
    try:
        evaluate(
            z**114 - (1 - v2) ** 2 / (4 * v0 * v1),
            (1 - v2) / 2,
            v2,
            z,
            p=r,
            q=r,
            kappa=-1,
        )
    except ValueError as err:
        if "Jacobian" not in str(err):
            raise
    else:
        raise AssertionError("failed to reject degenerate u projection")
    # Two components, the second exchanges v1 and v2 and negates W.
    r = (1, 28, 28)
    a = (v1 + v2 + z * (v1 - v2)) / 2
    expect(2, z**2 - 1, a, v1 + v2 - a, z, p=r, q=r)

    for xs, reason in [
        ((z**2, v1, v2, 1), "h_z"),
        ((2 * z, v1, v2, 1), "monic"),
        ((z**2 - 1, 1 / (z + 1), v2, 1), "denominator"),
        ((z, v1, v2, 2), "Kummer"),
        ((z, 0, v2, 1), "u0*u1*u2"),
        ((z, v1, v2, 0), "W"),
        ((z, v1, v2, 1.0), "exact"),
        ((z, v1, v2, "1"), "exact"),
    ]:
        try:
            evaluate(*xs, **args)
        except ValueError as err:
            if reason not in str(err):
                raise
        else:
            raise AssertionError("failed to reject " + reason)
    print("negative controls passed")


if __name__ == "__main__":
    _tests()
