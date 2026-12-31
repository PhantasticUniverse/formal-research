"""Exact adjacency on the holomorphic forms of the second line curve."""

from math import gcd, lcm
import sympy as s

if not __debug__:
    raise RuntimeError("Enable assertions")
w = s.Symbol("w")


def poly(f):
    return s.Poly(f, w, domain=s.QQ)


P = poly(w**3 + 9 * w**2 + 6 * w + 1)
D = poly(-(2 * w + 1) * (w**2 - 2 * w - 1))
N = -poly(w) * D**8
M = P**9
der = N.diff() * M - N * M.diff()


def at(v):
    # The graph matrices (r,t) in terms of (s,u), cancelling powers of c.
    z = -P.eval(v) / D.eval(v)
    l2 = -(P**6) * poly(3 * w + 1) + z**6 * (3 * v + 1) * D**6
    l3 = -P - z * D
    l4 = P**4 * poly(w) - z**4 * v * D**4
    # (-z^3)_w - (-z^3)_v equals (P^3+z(v)^3 D^3)/D^3
    l1 = P**3 + z**3 * D**3
    eq = N * M.eval(v) - M * N.eval(v)
    assert eq.degree() == 27 and eq.gcd(eq.diff()).degree() == 0
    adj = eq.exquo(poly(w - v)).gcd(l1 * l4 - l2 * l3).monic()
    assert adj.degree() == 10
    pw = [10]
    a = adj.all_coeffs()
    for k in range(1, 10):
        pw.append(-sum(a[i] * pw[k - i] for i in range(1, k)) - k * a[k])
    # derivative of w on an incidence branch at v
    mult = ((M**2) * der.invert(adj) * (der.eval(v) / M.eval(v) ** 2)).rem(adj)
    pi = P.invert(adj)

    def row(j, r):
        z = mult
        for _ in range(8 * j // 114):
            z = (z * D).rem(adj)
        for _ in range(-((-9 * j) // 114)):
            z = (z * pi).rem(adj)
        entries = []
        for _ in range(r):
            entries.append(sum(pw[i] * z.nth(i) for i in range(10)))
            z = (z * poly(w)).rem(adj)
        return [
            x * P.eval(v) ** (-((-9 * j) // 114)) / D.eval(v) ** (8 * j // 114)
            for x in entries
        ]

    return row


if __name__ == "__main__":
    rows = [at(v) for v in range(1, 8)]
    total = hit = primitive = 0
    print("j,dimension,rank,polynomial_in_ascending_order,projector_by_rows")
    for j in range(1, 114):

        r = sum(k * j % 114 for k in (1, 8, 8, 8, -9, -9, -9, 2)) // 114 - 1
        table = s.Matrix([f(j, r) for f in rows])
        A = s.Matrix([[x**i for i in range(r)] for x in range(1, 8)])
        B = A[:r, :].inv() * table[:r, :]
        E = s.eye(r)
        assert A * B == table
        assert (B - E) * (B + 5 * E) == s.zeros(r)
        rank = (E - B).rank()
        assert rank == int(
            j == 38
            or (
                j not in (38, 57, 76)
                and sum((-j * k) % 114 for k in (-9, 3, -4, 2, 8)) == 228
            )
        ), (j, r, B)
        total += r
        hit += rank
        primitive += rank * int(gcd(j, 114) == 1)
        T = (E - B) / 6
        assert T * T == T
        vec = []
        if rank:
            vec = list(T.columnspace()[0])
            denom = lcm(*(int(x.q) for x in vec))
            vec = [int(x * denom) for x in vec]
            scale = gcd(*vec) * (1 if next(x for x in vec if x) > 0 else -1)
            vec = [x // scale for x in vec]
            assert T * s.Matrix(vec) == s.Matrix(vec)
        if j == 97:
            assert vec == [1, 0, -3, 4]
        print(j, r, rank, " ".join(map(str, vec)), " ".join(map(str, T)), sep=",")
    assert (total, hit, primitive) == (334, 56, 18)
