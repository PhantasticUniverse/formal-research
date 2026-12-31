"""Exact finite checks for the relative 27-line cylinder. Python 3.10+ with SymPy."""

from itertools import combinations
from math import gcd
import sympy as S

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
d = 114
alpha = [39, 63, 68, 80, 92]
h = [-9, 3, -4, 2, 8]
A = [51, 21, 86, 14, 56]
assert all((x + 17 * y) % d == 0 for x, y in zip(alpha, h))
assert all((x - 7 * y) % d == 0 for x, y in zip(A, h))
assert all((x - 13 * y) % d == 0 for x, y in zip(A, alpha))
assert gcd(d, *A) == 1
R = S.Matrix([[0, -1, 1, 0], [0, -1, 3, 38], [1, 1, 0, 0], [2, -1, 0, 0], [1, 0, 1, 7]])
assert R[:4, :].det() == -d
assert S.Matrix([A[:4] + [-d]]) * R == S.zeros(1, 4)
assert S.Matrix([h[:4]]) * R[:4, :] == S.Matrix([[0, 0, 0, d]])
x0, x1, x2, x3, w = [S.eye(5).row(i) for i in range(5)]
q = 49 * (w - x0 - x2) - 3 * S.Matrix([h[:4] + [0]])
s = 2 * x2 + 38 * q + 3 * x0 - x3 - x1
t, r = x0 + s, x2 - s
assert S.Matrix.vstack(r, s, t, q) * R == S.eye(4)
assert all(
    v % d == expected
    for v, expected in zip(R * S.Matrix([-38, 38, 38, 1]), [0, 0, 0, 0, 7])
)
missing = [k for k in range(d) if any(k * a % d == 0 for a in A)]
assert missing == [0, 38, 57, 76]
print("Torus isomorphism verified. Invariant dimension", d - len(missing))

r, s, t, u, c = S.symbols("r s t u c")
F = t * u**2 + c * t**3 + r * s**2 + r**2 * u + s * u**2
p = {r: -(s**2) / 2, t: -9 * s / 8, u: 1, c: -64 * s / 243}
for f in [F] + [F.diff(j) for j in (r, s, t, u)]:
    assert S.rem(S.expand(f.subs(p)), s**3 - 1, s) == 0
det = S.hessian(F, (r, s, t)).det()
assert S.rem(S.expand(det.subs(p)), s**3 - 1, s) == -S.Rational(32, 3) * s
assert S.rem(p[c] ** 3, s**3 - 1, s) == -S.Rational(2**18, 3**15)
a, b, e = S.symbols("a b e")
on_line = F.subs({t: a * s + b * u, r: -c * a**3 * s + e * u})
eq = [
    e + 3 * c * a * a * b + c * c * a**6,
    a + 1 + 3 * c * a * b**2 - 2 * c * a**3 * e,
    b + c * b**3 + e**2,
]
assert S.expand(on_line - s**2 * u * eq[0] - s * u**2 * eq[1] - u**3 * eq[2]) == 0
print("Nodal parameter and line equations verified.")

I = S.eye(7)
H = I[:, 0]
E = [I[:, j] for j in range(1, 7)]
B = S.diag(1, -1, -1, -1, -1, -1, -1)
K = 3 * H - sum(E, S.zeros(7, 1))
lines = E + [H - v - w for v, w in combinations(E, 2)] + [K - H + v for v in E]
L = S.Matrix.hstack(*lines)
G = L.T * B * L
assert G.rank() == 7 and G.diagonal() == -S.ones(1, 27)
assert all(sorted(row) == [-1] + 16 * [0] + 10 * [1] for row in G.tolist())
assert G * (G - 9 * S.eye(27)) * (G + 6 * S.eye(27)) == S.zeros(27)
assert L.T * B * K == S.ones(27, 1) and (K.T * B * K)[0] == 3
assert L * L.T * B == -6 * I + 5 * K * K.T * B
assert (G + 6 * S.eye(27)) * L.T * B * (3 * I - K * K.T * B) == S.zeros(27, 7)
print("27 lines, 10 neighbours each. Fibre scalars 9 and -6.")
print("Quotient degree", d**3, "invariant cylinder scalar", -6 * d**3)
