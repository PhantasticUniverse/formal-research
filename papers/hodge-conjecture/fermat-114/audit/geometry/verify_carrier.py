"""Independent check of the degree-114 carrier. Python 3.9+, no dependencies."""
from math import gcd, isqrt

N = 114
TRIPLES = [(5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103)]


def check(ok):
    if not ok:
        raise ValueError("carrier certificate mismatch")


def verify(p):
    check(p > 2 and all(p % i for i in range(2, isqrt(p) + 1)))

    # Polynomials are low-first lists of canonical residues, with [] for zero.
    def trim(f):
        while f and not f[-1]:
            f.pop()
        return f

    def sub(f, g):
        z = f[:] + [0] * max(len(g) - len(f), 0)
        for i, v in enumerate(g):
            z[i] = (z[i] - v) % p
        return trim(z)

    def mul(*args):
        z = [1]
        for g in args:
            h = [0] * (len(z) + len(g) - 1)
            for i, u in enumerate(z):
                for j, v in enumerate(g):
                    h[i + j] += u * v
            z = trim([u % p for u in h])
        return z

    def divide(f, g):
        r = f[:]
        q = [0] * (len(r) - len(g) + 1)
        inverse = pow(g[-1], -1, p)
        while len(r) >= len(g):
            k = len(r) - len(g)
            q[k] = r[-1] * inverse % p
            r = sub(r, [0] * k + mul([q[k]], g))
        return q, r

    # Solve B*S = A^2 mod C in the basis 1,t,...,t^18 by Gauss-Jordan.
    # The invertible reduction makes the unique rational solution p-integral.
    A, B, C, D = [[c] + [0] * (d - 1) + [1] for c, d in
                  ((2, 20), (3, 16), (4, 19), (5, 19))]
    columns = [[0] * i + B for i in range(19)] + [mul(A, A)]
    reduced = [(divide(f, C)[1] + [0] * 19)[:19] for f in columns]
    mat = [list(r) for r in zip(*reduced)]
    for i in range(19):
        k = next(j for j in range(i, 19) if mat[j][i])
        mat[i], mat[k] = mat[k], mat[i]
        inv = pow(mat[i][i], -1, p)
        mat[i] = [v * inv % p for v in mat[i]]
        for j in range(19):
            if i != j:
                a = mat[j][i]
                mat[j] = [(v - a * u) % p for v, u in zip(mat[j], mat[i])]
    S = trim([r[-1] for r in mat])
    R = sub(S, mul([p - 1, 0, 0, 0, 0, p - 2], C))
    F, rem = divide(sub(mul(B, R), mul(A, A)), C)
    check(not rem)
    G = sub(mul([2], C), D)
    M = sub(mul([2], F, A, B), mul(G, G, G))
    H = sub(mul([2], A, R, R, R), mul(M, B, G))
    groups = [F, A, R, H, M, B, C, G, D]
    sizes = [len(f) - 1 for f in groups]
    check(sizes == [21, 20, 24, 92, 57, 16, 19, 19, 19])
    joint = mul(*groups)
    check(len(joint) == 288)
    a, b = joint, trim([i * joint[i] % p for i in range(1, len(joint))])
    while b:
        a, b = b, divide(a, b)[1]
    common = len(a) - 1
    print("prime", p, "degree", len(joint) - 1, "derivative gcd degree", common)
    if common:
        return common

    pairs = [(mul([2], C), D), (mul([2], A, R, R, R), mul(M, B, G)),
             (mul(B, R), mul(A, A)), (mul([2], F, A, B), mul(G, G, G))]
    # Recover the complete table by division of the twelve fibres.
    table = [[] for _ in groups]
    degrees, scalars = [], []
    for n, d in pairs:
        degrees.append(len(n) - 1)
        scalars.append(n[-1] * pow(d[-1], -1, p) % p)
        for f in (n, sub(n, d), d):
            check(len(f) == len(n))
            for row, g in zip(table, groups):
                k = 0
                while True:
                    q, rem = divide(f, g)
                    if rem:
                        break
                    k += 1
                    f = q
                row.append(k)
            check(len(f) == 1)
    check(degrees == [19, 92, 40, 57] and scalars == [2, 16, 2, 2])
    def symbol(v):
        return "".join(symbol*k for symbol,k in zip("ZOP", v)) or "-"

    incidence = [" ".join(symbol(r[i:i+3]) for i in range(0, 12, 3)) for r in table]
    check(incidence == ["- - O Z", "- Z PP Z", "- ZZZ Z -", "- O - -",
                        "- P - O", "- P Z Z", "Z - O -", "O P - PPP", "P - - -"])
    edges, orders, free = set(), [], []
    for name, row in zip("FARHMBCGD", table):
        active = set()
        m = 0
        for i, (a, b, c) in enumerate(TRIPLES):
            z, o, pole = row[3*i:3*i+3]
            check(sum(bool(k) for k in (z, o, pole)) <= 1)
            if z + o + pole:
                active.add(i+1)
            m += a*z + b*o - (a+b)*pole
        orders.append(m)
        check(sum(row[1::3]) <= 1)
        if 1 in row[1::3]:
            source = row[1::3].index(1) + 1
            edges.update((source, j) for j in active - {source})
        else:
            free.append(name)
    check(edges == {(3, 1), (3, 4), (1, 4), (1, 2), (4, 2)})
    check(free == list("ARBD"))
    check(orders == [152, -228, 114, 57, 0, 0, 114, -456, -6])
    check(gcd(N, *orders) == 1 and sum(s*m for s,m in zip(sizes,orders)) == 0)
    total = sum(s*gcd(N, m) for s,m in zip(sizes,orders))
    bound = N*sum(degrees) - total
    check(total == 23826 and bound == -114)
    print("  f(infinity)", scalars, "orders", orders, "points", total, "bound", bound)
    return common


if __name__ == "__main__":
    for prime in (997, 1009, 1013, 1019, 1021, 1031, 1033):
        check(verify(prime) == int(prime in (1019, 1031)))
    units = [u for u in range(N) if gcd(u,N) == 1]
    check(len(units) == 36)
    for a,b,c in TRIPLES:
        check(gcd(a,b,N) == 1 and (a+b+c) % N == 0 and 0 < min(a,b,c) <= max(a,b,c) < N)
    for u in units:
        check(sorted(sum(u*x % N for x in t) for t in TRIPLES) == [N,N,2*N,2*N])
    print(len(units), "unit translates, each of type (2,2)")
