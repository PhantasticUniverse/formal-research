"""Check both polynomial identities and primitive period coefficients.
Monomials have four x-exponents followed by the exponents of C and i.
C^57 = 2 in type 2, C^38 = -3 in type 3. No irreducibility assumption.
"""
from collections import Counter
from itertools import product, permutations
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
d = 114
U = [j for j in range(d) if gcd(j, d) == 1]
curves = ((5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103))
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]


def factorization(p):
    n = d // p
    power = 2 if p == 2 else -3
    X, Y, Z, T, C, I = [tuple(int(i == j) for i in range(6)) for j in range(6)]

    def times(*terms):
        return tuple(map(sum, zip(*terms)))

    def exp(term, k):
        return tuple(j * k for j in term)

    x, y, z, t = [exp(v, n) for v in (X, Y, Z, T)]
    if p == 2:
        f = {x: 1, y: 1, times(t, I): -1}
        g = {x: 1, y: 1, times(t, I): 1}
        a, b = exp(Z, 2), times(C, X, Y)
    else:
        f = {x: 1, y: 1, z: 1}
        g = {exp(m, 2): 1 for m in (x, y, z)}
        for r, s in [(x, y), (y, z), (z, x)]:
            g[times(r, s)] = -1
        a, b = exp(T, 3), times(C, X, Y, Z)
    h = {a: 1, b: -1}
    k = {times(exp(a, n-1-j), exp(b, j)): 1 for j in range(n)}

    def reduce_term(v, coeff):
        key = v[:4] + (v[4] % n, v[5] % 2)
        return key, coeff * power**(v[4] // n) * (-1)**(v[5] // 2)

    identity = Counter()
    for r, s in [(f, g), (h, k)]:
        for (u, m), (v, l) in product(r.items(), s.items()):
            key, coeff = reduce_term(times(u, v), m * l)
            identity[key] += coeff
    assert identity == Counter(exp(u, d) for u in (X, Y, Z, T))

    # det of derivatives = det(exponents) * product / (x0*x1*x2*x3).
    perms = [(a, (-1)**sum(a[i] > a[j] for i in range(4) for j in range(i+1, 4)))
             for a in permutations(range(4))]
    jac = Counter()
    for row in product(f.items(), g.items(), h.items(), k.items()):
        exps, coeffs = zip(*row)
        v = times(*exps)
        if not all(1 <= j < d for j in v[:4]):
            continue
        det = sum(s * prod(exps[i][a[i]] for i in range(4)) for a, s in perms)
        key, coeff = reduce_term(v, prod(coeffs) * det)
        jac[key] += coeff
    return {m: c for m, c in jac.items() if c}


def block(p, a):
    return tuple((a + j * (d // p)) % d for j in range(p)) + ((-p * a) % d,) + ((57,) if p == 2 else ())


def check():
    jac = {p: factorization(p) for p in (2, 3)}
    for p, a in [(3, 37), (2, 3), (3, 13), (3, 34), (2, 51)]:
        b = block(p, a)
        coeffs = {}
        for u in U:
            v = tuple(u * x % d for x in b)
            assert min(v) and sum(v) == 2 * d
            terms = [(m[4], m[5], c) for m, c in jac[p].items()
                     if m[:4] == tuple(d - j for j in v)]
            assert len(terms) == 1 and terms[0][2] != 0
            coeffs[u] = terms[0]
            if u == 1:
                e, j, c = terms[0]
                print(f"p={p} a={a} b={b} coefficient {c} * C^{e} * i^{j}")
        for u in U:
            e, j, c = coeffs[u]
            other_e, other_j, other_c = coeffs[d-u]
            assert e + other_e == d//p and (j + other_j) % 2 == 0
            paired = c*other_c * (2 if p == 2 else -3) * (-1)**((j+other_j)//2)
            assert -paired == -(d//p) * d**5
        print("  inverse-character intersection", -(d//p))
    first = [(-1, (5, 109)), (-1, (32, 82))]
    other = [(1, block(3, 13)), (-1, (25, 89)), (-1, (39, 75))]
    steps = [
        [(1, block(3, 37)), (-1, (1, 113)), (-1, (39, 75)), (1, (54, 60)), (-1, block(2, 3))],
        other + [(1, block(3, 34)), (-1, (34, 80)), (-1, block(2, 51))],
        other + [(1, (12, 102)), (-1, block(2, 51))],
    ]
    for i, (rep, u, ops) in enumerate(zip(reps, (103, 1, 1), steps)):
        word = list(sum(curves, ()))
        for sign, b in first + ops:
            if len(b) == 2:
                assert sum(b) == d and min(b) > 0
            if sign > 0:
                word.extend(b)
            else:
                for x in b:
                    word.remove(x)
            assert 2 <= len(word) <= 12
            assert all(sum(v * x % d for x in word) * 2 == len(word) * d for v in U)
        target = [u * x % d for x in rep]
        assert sorted(word) == sorted(target) and len(set(word)) == 6
        print("packet", i, "unit", u, "slots", [1 + word.index(j) for j in target])
    print("180 auxiliary socle tests and three transfers passed.")


if __name__ == "__main__":
    check()
