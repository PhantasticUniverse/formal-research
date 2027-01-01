"""At the half-period, test whether two sheets can differ at order t.

Compute the four columns by two expansions over F_1009. The rank witness
concerns the specific coefficient dictionaries produced by verify_escape.
"""

from itertools import combinations_with_replacement, permutations
from math import factorial, prod

import verify_blocks as A
import verify_crossing as C
import verify_escape as E

P, points = A.sample()
edges = E.edges
pairs = list(combinations_with_replacement(edges, 2))


def field(u):
    return (u.numerator * pow(u.denominator, -1, P)) % P


def ev(a, point):
    x, y = point
    return pow(x, a[0], P) * pow(y, a[1], P) % P


def two_orders(c, q):
    return tuple(A.val(a, 1)[0] for a in c[q])


def matrix(q, free, B, f1, f2):
    z = points[:4]
    w = list(z)
    w[free] = points[4]
    pt = z, w
    diag = (q, q)

    def factor(c, axis=None):
        value = prod(A.val(a, 1)[1] for a in c[q])
        for i, t in enumerate(c):
            if i == q:
                continue
            for k, a in enumerate(t):
                point = pt[k][i]
                if axis == (k, i):
                    value *= sum(ev(b, point) * n for b, n in A.deriv(a, 5).items())
                else:
                    value *= ev(a, point)
        return value % P

    # Direct heat expansion with the collapsed coordinate monomials.
    # At other slots at most one derivative can enter these coefficients.
    def piece(c, ops):
        degrees = []
        v = 1
        for side, a in enumerate(c[q]):
            n = sum(e[side] == q for e in ops)
            r, sgn = A.val(a, 1)
            if n > r:
                return None, 0
            degrees.append(r - n)
            v *= sgn * 2**n * factorial(r) // factorial(r - n)
        if sum(degrees) not in (1, 2):
            return None, 0
        for side in (0, 1):
            for j in range(4):
                if j == q:
                    continue
                n = sum(e[side] == j for e in ops)
                a = c[j][side]
                v *= sum(ev(b, pt[side][j]) * coef for b, coef in C.jet(a, n).items())
        return tuple(degrees), v * prod(-B[e] for e in ops) % P

    M = []
    for s, f in enumerate(E.S[:8]):
        central = [0, 0]
        linear = [0, 0]
        for c, a in f.items():
            i = two_orders(c, q).index(3)
            central[i] += a * factor(c)
            for j in range(4):
                if j == q:
                    continue
                edge = (q, j) if i == 0 else (j, q)
                linear[i] += 48 * B[diag] * B[edge] * a * factor(c, (1 - i, j))
        for e in edges:
            for c, a in f1[s, e].items():
                deg = two_orders(c, q)
                if sum(deg) == 3 and min(deg) == 1:
                    linear[deg.index(2)] -= 8 * B[diag] * B[e] * field(a) * factor(c)
        for e, h in pairs:
            for c, a in f2[s, (e, h)].items():
                deg = two_orders(c, q)
                if sum(deg) == 1:
                    linear[deg.index(1)] += (
                        field(a) * pow(1 + (e == h), -1, P) * B[e] * B[h] * factor(c)
                    )
        row = [v % P for v in central + linear]

        # Independently expand the exponential, retaining degree 2 at
        # order one and degree 1 at order two, with tau=lambda*t.
        v = [0] * 4

        def take(c, ops, weight, stage):
            deg, value = piece(c, ops)
            if not value or sum(deg) != 3 - stage:
                return
            assert 0 in deg
            i = deg.index(max(deg))
            v[2 * (stage - 1) + i] += weight * value

        for c, a in f.items():
            for e in edges:
                take(c, [e], a, 1)
                for h in edges:
                    take(c, [e, h], a * pow(2, -1, P), 2)
        for e in edges:
            for c, a in f1[s, e].items():
                for h in edges:
                    take(c, [h], field(a) * B[e], 2)
        for e, h in pairs:
            for c, a in f2[s, (e, h)].items():
                take(c, [], field(a) * B[e] * B[h] * pow(1 + (e == h), -1, P), 2)
        assert [x % P for x in v] == [
            x * (-12 * B[diag] if i < 2 else 1) % P for i, x in enumerate(row)
        ]
        M.append([x % P for x in v])
    return M


def run():
    A.DEG = C.D = 5
    f1, f2 = E.test()
    B = {e: i * i + 5 * i + 9 for i, e in enumerate(edges)}
    assert all((y * y - x**3 + x) % P == 0 for x, y in points)
    for q, free in permutations(range(4), 2):
        m = matrix(q, free, B, f1, f2)
        assert A.modrank(m, P) == 4
        print("h, collapsed/free", q, free, "rank 4")
    print("all 12 hybrid matrices agree in both expansions")


if __name__ == "__main__":
    run()
