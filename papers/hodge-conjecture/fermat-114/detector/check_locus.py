"""Exact identities for the two swept power surfaces. Python 3.10+."""
import csv
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "centres"))
from differential import coefficients, jac, seed, inverse, matvec, moddet, rows, residual

mark = [r[:] for r in seed]
assert all(a % 5 == 0 for a in residual(mark))
J = jac(mark)
assert moddet(J) == 4
rhs = [0] * 25
for e in rows:
    if e[1]:
        b = list(e)
        b[1] -= 1
        rhs = [(r - e[1]*v) % 5 for r, v in zip(rhs, coefficients(mark, b))]
sol = matvec(inverse(J), rhs)
assert all((v-r) % 5 == 0 for v, r in zip(matvec(J, sol), rhs))
powers = [coefficients(mark, e)[0] % 5 for e in rows]
assert powers == [4, 4, 1, 4, 2] and (powers[1] + powers[3]) % 5
du = [a[1] if len(a) > 1 else 0 for a in mark]
db = [sol[0], 1, sol[8], sol[12], 0]
cols = []
for w in (du, db):
    log = [i*pow(a[0], -1, 5) % 5 for i, a in zip(w, mark)]
    g = matvec(rows, log)
    cols.append([(g[i]-g[4]) % 5 for i in (0, 2)])
assert cols == [[1, 4], [4, 0]] and moddet(cols) == 4
print("First surface mod 5, det J", moddet(J), "powers", powers)
print("dlog columns", cols, "det", moddet(cols))

with (here / "sweep.csv").open() as f:
    table = csv.reader(f)
    assert next(table) == ["U", "V", "W", "I", "coefficient"]
    terms = [tuple(map(int, row)) for row in table]
assert len({e[:4] for e in terms}) == len(terms) == 141
assert all(len(e) == 5 and min(e[:4]) >= 0 and sum(e[:4]) == 11 and e[4]
           for e in terms)
assert (0, 2, 0, 9, 1) in terms


def H(U, V, W, I):
    a, b, c, h = [[z**n for n in range(12)] for z in (U, V, W, I)]
    return sum(t*a[i]*b[j]*c[k]*h[l] for i, j, k, l, t in terms)


for v in range(45):
    P = v**3 + 9*v**2 + 6*v + 1
    D = -(2*v+1)*(v**2-2*v-1)
    for s in range(45):
        U = P*(s+v)
        V = -v*(s+v)**3
        W = v*(s+3*v+1)*s**2
        I = -v*(s+3*v+1)**2
        assert U+V+W+I-D*s == 0
        assert H(U, V, W, I) == 0
print("Second surface, degree 11, 141 terms, 2025 exact integer evaluations")
for Z in range(12):
    assert H(0, -1, -Z, 1+Z) == -Z**3*(1+Z)**6
print("H(0,-Y,-Z,Y+Z) = -Y^2 Z^3 (Y+Z)^6 by homogeneous interpolation")
