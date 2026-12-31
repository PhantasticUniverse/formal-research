"""Packet selection and intersection multipliers. No value of m supplied."""
from fractions import Fraction
from math import gcd, prod

if not __debug__:
    raise RuntimeError("assertions required")
d = 114
a = (1, 13, 43, 80, 102, 103)
A = (1, 25, 43, 57, 102)
B = (39, 63, 68, 80, 92)
L = (25, 63, 101, 39)
N = (11, 68, 92, 57)
units = [u for u in range(d) if gcd(u, d) == 1]


def mul(v, k):
    return tuple(x*k % d for x in v)


def blocks(k, l, p, q):
    word = mul(A, k) + mul(B, l) + (p, -p % d, q, -q % d)
    slots = dict(zip(A+B+(11, 103, 13, 101), word, strict=True))
    return [tuple(slots[i] for i in v) for v in (a, L, N)]


n_before = 0
for u in units:
    assert sum(mul(a, u)) == 3*d
    # Slots 1,103,13 of X already fix k,p,q.
    k, p, q = u, 11*u % d, 13*u % d
    choices = []
    for l in range(d):
        X, left, right = blocks(k, l, p, q)
        if min(mul(B, l)) == 0 or X != mul(a, u):
            continue
        n_before += 1
        if (3*(left[0] - left[1])) % d:
            continue
        choices.append(l)
        assert left == mul(L, u) and right == mul(N, u)
    assert choices == [u]
    qs = [j for j in range(d) if sum(blocks(u, u, 0, j)[1]) % d == 0]
    ps = [j for j in range(d) if sum(blocks(u, u, j, 0)[2]) % d == 0]
    assert (ps, qs) == ([p], [q])
    assert blocks(u, u, p, q)[0] == mul(a, u)
assert n_before == 72 and len(units) == 36
print("72 matches on the target slots, 36 after type-three symmetry")
print("Auxiliary block sums force both point modes for all 36 translates")


def diff(v, s):
    return [v[j] - v[(j-s) % d] for j in range(d)]


def ram(j):
    return prod((p-1 if j % p == 0 else -1) for p in (2, 3, 19))


D = [1] + [0]*(d-1)
for s in (57, 38, 6):
    D = diff(D, s)
assert all(sum(x*ram(j-i) for i, x in enumerate(D)) == d*D[j] for j in range(d))
trace = D
for s in (-57, -38, -6, 1, -1):
    trace = diff(trace, s)
den = 1
for k in a:
    # At primitive frequencies, inverse of 1-z^k is -sum j*z^(kj)/ord(z^k).
    order = d // gcd(k, d)
    v = [-sum(j*trace[(i-k*j) % d] for j in range(order)) for i in range(d)]
    assert diff(v, k) == [order*c for c in trace]
    trace = v
    den *= order
gram = Fraction(d**3 * sum(c*ram(i) for i, c in enumerate(trace)), den)
assert gram == 7431424704
read_c = D[76]-D[75]-D[38]+D[37]
assert read_c == 1
print("B squared", gram, "B paired with the normalized Betti target", read_c)
tt = (-d)**5 * (-d**3) * (-6*d**3) * (-38) * (-57) * Fraction(1, d**2)
assert tt == -d**11
assert -tt*gram == 314069271049071064094762745593856
print("Gamma Gamma^t per m", tt, "B paired with -Gamma Gamma^t B per m", -tt*gram)
print("Packet diagonal trace per m", -tt*len(units))
for b in (1, 2, 8):
    for n in range(b+1):
        y = 1 - prod(1 - Fraction(n, j) for j in range(1, b+1))
        assert y == int(n != 0)
print("Small interpolation controls through 8. No enumeration of geometric degrees.")
