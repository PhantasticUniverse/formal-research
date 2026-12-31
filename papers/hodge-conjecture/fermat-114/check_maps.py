"""Cross-check using a geometric series modulo t^19+4 instead of Bézout inversion."""

from math import gcd
from sympy import Poly, QQ, symbols, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

t = symbols("t")


def derivative_gcd(factors, p):
    """Euclidean algorithm mod p with coefficients in increasing order.

    Specialize integer coefficients before multiplying. This avoids a
    version-dependent finite-field polynomial operation in SymPy 1.12.
    """
    def trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    a = [1]
    for g in factors:
        integer = g.clear_denoms(convert=True)[1]
        b = [int(c) % p for c in reversed(integer.all_coeffs())]
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] += x*y
        a = trim([x % p for x in out])
        assert a
    degree = len(a)-1
    b = trim([(i*a[i]) % p for i in range(1, len(a))])
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            offset = len(a)-len(b)
            lead = a[-1]*inv % p
            for j, c in enumerate(b):
                a[offset+j] = (a[offset+j] - lead*c) % p
            trim(a)
        a, b = b, a
    return degree, len(a)-1


def poly(x):
    return Poly(x, t, domain=QQ)


C = poly(t**19 + 4)
D = C + 1
B = poly(t**16 + 3)
A = poly(t**20 + 2)
inv = poly(
    sum((-(t**16)) ** k * 3 ** (18 - k) for k in range(19)) / (3**19 + 4**16)
).rem(C)
assert (B * inv).rem(C) == poly(1)
R = (A * A * inv).rem(C) + C * poly(2 * t**5 + 1)
F = (B * R - A * A).exquo(C)
G = 2 * C - D
M = 2 * F * A * B - G**3
H = 2 * A * R**3 - M * B * G
factors = (F, A, R, H, M, B, C, G, D)
assert [g.degree() for g in factors] == [21, 20, 24, 92, 57, 16, 19, 19, 19]
for prime in [1009, 1013, 1019, 1021, 1031, 1033]:
    degree, deg = derivative_gcd(factors, prime)
    assert degree == 287 and deg == int(prime in [1019, 1031])
    print(
        "mod", prime, "degree", degree, "common derivative divisor degree", deg
    )
nd = [(2 * C, D), (2 * A * R**3, M * B * G), (B * R, A * A), (2 * F * A * B, G**3)]
orders = [
    ({6: 1}, {7: 1}, {8: 1}),
    ({1: 1, 2: 3}, {3: 1}, {4: 1, 5: 1, 7: 1}),
    ({2: 1, 5: 1}, {0: 1, 6: 1}, {1: 2}),
    ({0: 1, 1: 1, 5: 1}, {4: 1}, {7: 3}),
]
W = [0] * 9
for (n, d), row, deg, (a, b) in zip(
    nd, orders, [19, 92, 40, 57], [(5, 1), (25, 57), (39, 109), (43, 82)]
):
    for f, recipe, w in zip((n, n - d, d), row, (a, b, -a - b)):
        assert f.degree() == deg
        assert f.monic() == prod(factors[i] ** k for i, k in recipe.items()).monic()
        for i, k in recipe.items():
            W[i] += k * w
assert sum(f.degree() * w for f, w in zip(factors, W)) == 0
assert gcd(114, *W) == 1
bound = 114 * 208 - sum(f.degree() * gcd(w, 114) for f, w in zip(factors, W))
assert bound == -114
print("orders", W, "bound", bound)
