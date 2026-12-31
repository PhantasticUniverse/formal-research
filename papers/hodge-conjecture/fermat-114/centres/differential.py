"""Evaluate the local Cech residue on the marked germ, independently at three lifts."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from curve_jets import rows, seed, labels, ex, solve, inverse, matvec, moddet

if not __debug__:
    raise RuntimeError("turn on assertions")


def mul(f, g):
    h = [0]*(len(f)+len(g)-1)
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            h[j+k] += a*b
    return h


def coefficients(x, powers):
    f = [1]
    for p, r in zip(x, powers, strict=True):
        for _ in range(r):
            f = mul(f, p)
    assert len(f) <= 25
    return f + [0]*(25-len(f))


def jac(x):
    cols = []
    for j in (0,2,3):
        grad = [0]*25
        for e in rows:
            if e[j]:
                a = list(e)
                a[j] -= 1
                grad = [u+e[j]*v for u,v in zip(grad,coefficients(x,a))]
        for i in range(len(x[j])):
            cols.append(([0]*i + grad)[:25])
    return list(zip(*cols))


def dot(row, vec):
    return sum(a*b for a,b in zip(row,vec,strict=True))


def lift(mat, rhs, modulus):
    assert all(r % modulus == 0 for r in rhs)
    return matvec(mat, [r//modulus for r in rhs])


def residual(x):
    return [sum(row) for row in zip(*(coefficients(x,e) for e in rows))]


def value(x, k, m, inv):
    M = coefficients(x,ex(k))
    assert M[-1] == 0
    rhs = [0] + M[:-1]
    J = jac(x)
    sol = [0]*25
    p = 1
    while p < m:
        corr = lift(inv, [r-dot(row,sol) for r,row in zip(rhs,J)], p)
        sol = [s+p*c for s,c in zip(sol,corr)]
        p *= 5
    assert all((dot(r,sol)-v) % m == 0 for r,v in zip(J,rhs))
    # The B coordinate is fixed. At u=0 the three-by-three determinant
    # requires only the constant coefficients of the A,C variations.
    return (sol[0]*x[2][1]-sol[8]*x[0][1])*pow(2*x[3][0],-1,m) % m


if __name__ == "__main__":
    x = [a[:] for a in seed]
    x[1][0] = -1
    assert moddet(jac(x)) == 4
    inv = inverse(jac(x))
    expected = solve(1)[0]
    m = 1
    for _ in range(3):
        delta = iter(lift(inv, [-v for v in residual(x)], m))
        for j in (0,2,3):
            x[j] = [v+m*next(delta) for v in x[j]]
        m *= 5
        assert all(v % m == 0 for v in residual(x))
        values = [value(x,k,m,inv) for k in labels]
        assert values[0] % 5
        assert all((v-values[0]*a) % 5 == 0 for v,a in zip(values,expected))
        print("modulus",m,"first Cech coefficient",values[0],"all 27 ratios agree mod 5")
