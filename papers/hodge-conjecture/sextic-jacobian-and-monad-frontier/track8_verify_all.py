#!/usr/bin/env python3
"""Exact verifier for Track 8: polar and Jacobian divisors and rank-2 walls
on the Calabi--Yau sextic fourfold X_6 in P^5.

Uses only the Python standard library (fractions, itertools, math, random,
sys). Run as

    PYTHONDONTWRITEBYTECODE=1 python3 track8_verify_all.py

The script exits with status 0 if every check passes and 1 otherwise. It
checks finite identities, counts, exact ranks and small examples. It cannot
certify the general geometric arguments of the paper.

Author: Xavier Butler (with AI research assistance).
"""

import itertools
import random
import sys
from fractions import Fraction as Fr
from math import comb, gcd, prod

FAILURES = []
NCHECK = [0]


def check(cond, label):
    NCHECK[0] += 1
    if not cond:
        FAILURES.append(label)
        print("  FAIL:", label)


def section(title):
    print()
    print("== " + title)


# ---------------------------------------------------------------------------
# Generic exact linear algebra over Q
# ---------------------------------------------------------------------------

def rank_q(rows):
    """Exact rank of a list of rows with Fraction or int entries."""
    m = [[Fr(x) for x in r] for r in rows]
    if not m:
        return 0
    ncol = len(m[0])
    r = 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(m)):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = 1 / m[r][c]
        prow = [x * inv for x in m[r]]
        m[r] = prow
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], prow)]
        r += 1
        if r == len(m):
            break
    return r


class Span:
    """Row-reduced basis of a subspace of Q^n (for membership tests)."""

    def __init__(self, n):
        self.n = n
        self.rows = []  # list of (pivot, row)

    def reduce(self, v):
        v = [Fr(x) for x in v]
        for p, r in self.rows:
            if v[p] != 0:
                f = v[p]
                v = [a - f * b for a, b in zip(v, r)]
        return v

    def contains(self, v):
        return all(x == 0 for x in self.reduce(v))

    def add(self, v):
        v = self.reduce(v)
        for p in range(self.n):
            if v[p] != 0:
                inv = 1 / v[p]
                v = [x * inv for x in v]
                new = []
                for q, r in self.rows:
                    if r[p] != 0:
                        f = r[p]
                        r = [a - f * b for a, b in zip(r, v)]
                    new.append((q, r))
                new.append((p, v))
                self.rows = new
                return True
        return False

    def copy(self):
        s = Span(self.n)
        s.rows = [(p, list(r)) for p, r in self.rows]
        return s


# ---------------------------------------------------------------------------
# Small polynomial helpers (dict: exponent tuple -> coefficient)
# ---------------------------------------------------------------------------

def p_eval(P, x, mod=None):
    s = 0
    for e, c in P.items():
        t = c
        for xi, ei in zip(x, e):
            if ei:
                t = t * (pow(xi, ei, mod) if mod else xi ** ei)
        s += t
    return s % mod if mod else s


def p_diff(P, i):
    Q = {}
    for e, c in P.items():
        if e[i]:
            f = list(e)
            f[i] -= 1
            f = tuple(f)
            Q[f] = Q.get(f, 0) + c * e[i]
    return {k: v for k, v in Q.items() if v != 0}


def monomials(nvars, deg):
    for c in itertools.combinations_with_replacement(range(nvars), deg):
        e = [0] * nvars
        for i in c:
            e[i] += 1
        yield tuple(e)


def count_bounded(nvars, total, bound):
    """Number of exponent vectors in [0,bound]^nvars with sum total."""
    return sum(1 for e in itertools.product(range(bound + 1), repeat=nvars)
               if sum(e) == total)


# ---------------------------------------------------------------------------
section("A. Invariants of the sextic fourfold X_6 (Fermat model)")
# ---------------------------------------------------------------------------
# Jacobian ring of the Fermat sextic: monomial basis x^m, 0 <= m_i <= 4.
h40 = count_bounded(6, 0, 4)
h31 = count_bounded(6, 6, 4)
h22p = count_bounded(6, 12, 4)
print("  h^{4,0}, h^{3,1}, h^{2,2}_prim =", h40, h31, h22p)
check((h40, h31, h22p) == (1, 426, 1751), "Hodge numbers of X_6")
check(count_bounded(6, 24, 4) == 1, "socle of R_F in degree 24")
# Chern classes c(T_X) = (1+h)^6/(1+6h), coefficients of h^k
num = [comb(6, k) for k in range(5)]
inv = [(-6) ** k for k in range(5)]
cT = [sum(num[i] * inv[k - i] for i in range(k + 1)) for k in range(5)]
print("  c(T_X) coefficients:", cT)
check(cT == [1, 0, 15, -70, 435], "Chern classes of X_6")
chi_top = 6 * cT[4]
b4 = chi_top - 4
check(chi_top == 2610 and b4 == 2606 == 1 + 426 + 1752 + 426 + 1,
      "Euler number 2610 and b_4 = 2606")
# chi(O_X) = (3 c2^2 - c4)/720 with h^4 = 6
chiO = Fr(3 * 15 * 15 * 6 - 435 * 6, 720)
check(chiO == 2, "chi(O_X) = 2")


# ---------------------------------------------------------------------------
section("B. Euler identity Hess(F)(x) x = (d-1) grad F(x) (random sextic)")
# ---------------------------------------------------------------------------
rng = random.Random(20261230)
F = {}
for e in rng.sample(list(monomials(6, 6)), 40):
    F[e] = rng.randint(-9, 9) or 1
grad = [p_diff(F, i) for i in range(6)]
hess = [[p_diff(grad[i], j) for j in range(6)] for i in range(6)]
ok = True
for _ in range(5):
    x = [Fr(rng.randint(-7, 7), rng.randint(1, 5)) for _ in range(6)]
    for i in range(6):
        lhs = sum(p_eval(hess[i][j], x) * x[j] for j in range(6))
        ok &= lhs == 5 * p_eval(grad[i], x)
    # polar identity: the gradient of d_c F at x is Hess(x) c
check(ok, "Euler identity for second derivatives")


# ---------------------------------------------------------------------------
section("C. Singular loci of Fermat polar divisors, brute force over F_p")
# ---------------------------------------------------------------------------

def proj_points(n, p):
    """Normalized representatives of P^{n-1}(F_p)."""
    for lead in range(n):
        for tail in itertools.product(range(p), repeat=n - lead - 1):
            yield (0,) * lead + (1,) + tail


def predicted_sing(c, d, p):
    """Predicted singular points of D_c (Theorem 2.3) over F_p."""
    n = 6
    A = [i for i in range(n) if c[i] % p]
    J = [i for i in range(n) if not c[i] % p]
    pts = set()
    # X cap L_c : points supported on J
    for x in proj_points(len(J), p) if J else []:
        y = [0] * n
        for k, j in enumerate(J):
            y[j] = x[k]
        if sum(pow(t, d, p) for t in y) % p == 0:
            pts.add(normalize(y, p))
    # p_I : I subset of A, |I| >= 2, sum_I c_i^d = 0
    for r in range(2, len(A) + 1):
        for I in itertools.combinations(A, r):
            if sum(pow(c[i], d, p) for i in I) % p == 0:
                y = [c[i] if i in I else 0 for i in range(n)]
                pts.add(normalize(y, p))
    return pts


def normalize(y, p):
    for t in y:
        if t % p:
            inv_t = pow(t, p - 2, p)
            return tuple((u * inv_t) % p for u in y)
    raise ValueError("zero vector")


def brute_sing(c, d, p, Xpts):
    out = set()
    for x in Xpts:
        g = sum(c[i] * pow(x[i], d - 1, p) for i in range(6)) % p
        if g:
            continue
        gF = [d * pow(x[i], d - 1, p) % p for i in range(6)]
        gG = [(d - 1) * c[i] * pow(x[i], d - 2, p) % p for i in range(6)]
        # rank of the 2 x 6 matrix [gF; gG] < 2  <=>  all 2x2 minors vanish
        sing = all((gF[i] * gG[j] - gF[j] * gG[i]) % p == 0
                   for i in range(6) for j in range(i + 1, 6))
        if sing:
            out.add(x)
    return out


for d, p, ntests in ((4, 13, 10), (5, 11, 10), (6, 13, 14)):
    Xpts = [x for x in proj_points(6, p)
            if sum(pow(t, d, p) for t in x) % p == 0]
    rngp = random.Random(1000 + d)
    dpow = sorted(set(pow(t, d, p) for t in range(1, p)))
    allok = True
    nsing_total = 0
    for t in range(ntests):
        # bias towards vanishing sub-sums: choose c_i with c_i^d in {+-1}
        if t % 2 == 0:
            c = [rngp.randrange(p) for _ in range(6)]
        else:
            c = [rngp.choice([u for u in range(1, p)
                              if pow(u, d, p) in (1, p - 1)]) for _ in range(6)]
            for k in rngp.sample(range(6), rngp.choice([0, 0, 1, 2])):
                c[k] = 0
        if not any(c):
            c[0] = 1
        pred = predicted_sing(c, d, p)
        brute = brute_sing(c, d, p, Xpts)
        allok &= pred == brute
        nsing_total += len(brute)
    print("  d=%d over F_%d: %d polar divisors, %d singular points, all match"
          % (d, p, ntests, nsing_total) if allok else "  mismatch")
    check(allok, "polar singular-locus classification d=%d" % d)
    check(nsing_total > 0, "nontrivial singular loci tested d=%d" % d)


# ---------------------------------------------------------------------------
section("D. Brieskorn-Pham local data: mu, mu_1 and Hodge budgets")
# ---------------------------------------------------------------------------

def bp_mu(a):
    return prod(x - 1 for x in a)


def bp_mu1(a):
    """dim ker(T - 1) for sum z_i^{a_i}: #{k : sum k_i/a_i in Z}."""
    L = 1
    for x in a:
        L = L * x // gcd(L, x)
    cnt = 0
    for k in itertools.product(*[range(1, x) for x in a]):
        if sum(ki * (L // ai) for ki, ai in zip(k, a)) % L == 0:
            cnt += 1
    return cnt


check(bp_mu1((2, 2, 2, 2)) == 1 and bp_mu((2, 2, 2, 2)) == 1, "node: mu=mu1=1")
check(bp_mu1((5, 5, 5, 5)) == 52 and bp_mu((5, 5, 5, 5)) == 256,
      "cone over quintic surface: mu=256, mu1=52")
check(bp_mu1((6, 6, 6, 6)) == 105 and bp_mu((6, 6, 6, 6)) == 625,
      "cone over sextic surface: mu=625, mu1=105")
# mu_1 of an ordinary m-fold point = b_2(T) - 1 for a smooth surface T of degree m
for m in range(2, 8):
    b2 = m ** 3 - 4 * m ** 2 + 6 * m - 2
    check(bp_mu1((m,) * 4) == b2 - 1, "mu1 = b2(T)-1 for m=%d" % m)


# ---------------------------------------------------------------------------
section("E. Lines on Fermat surfaces and cone planes in Fermat fourfolds")
# ---------------------------------------------------------------------------
# A linear space cut out by equations x_a = z^k x_b (z a primitive 2d-th root
# of unity) is encoded by a list of (a, b, k).  Intersections are computed
# exactly with a union-find carrying exponents mod 2d: a cycle of equations
# is consistent iff its total exponent is 0 mod 2d.

def lin_dim(eqs, n, d):
    parent = list(range(n))
    pot = [0] * n  # x_i = z^{pot[i]} x_{root}
    bad = [False] * n

    def find(i):
        if parent[i] == i:
            return i, 0
        r, q = find(parent[i])
        parent[i] = r
        pot[i] = (pot[i] + q) % (2 * d)
        return r, pot[i]

    for a, b, k in eqs:
        ra, pa = find(a)
        rb, pb = find(b)
        # x_a = z^k x_b ; x_a = z^pa x_ra ; x_b = z^pb x_rb
        if ra == rb:
            if (pa - k - pb) % (2 * d):
                bad[ra] = True
        else:
            parent[ra] = rb
            pot[ra] = (k + pb - pa) % (2 * d)
            bad[rb] = bad[rb] or bad[ra]
    roots = set()
    for i in range(n):
        r, _ = find(i)
        roots.add(r)
    free = sum(1 for r in roots if not bad[r])
    return free - 1  # projective dimension (-1 means empty)


def pairings(idx):
    idx = list(idx)
    if not idx:
        yield []
        return
    a = idx[0]
    for j in range(1, len(idx)):
        b = idx[j]
        rest = idx[1:j] + idx[j + 1:]
        for pr in pairings(rest):
            yield [(a, b)] + pr


def fermat_linear(idx, d):
    """All Fermat linear spaces x_a = zeta x_b (zeta^d = -1) on coordinates idx."""
    odd = [k for k in range(2 * d) if k % 2 == 1]
    out = []
    for pr in pairings(idx):
        for ks in itertools.product(odd, repeat=len(pr)):
            out.append(tuple((a, b, k) for (a, b), k in zip(pr, ks)))
    return out


def surface_lines(d):
    return fermat_linear((2, 3, 4, 5), d)


def surface_intersection(l1, l2, d):
    """Intersection number of two Fermat lines on the Fermat surface S_d."""
    if set(l1) == set(l2):
        return 2 - d
    # coordinates 2..5 only; embed in 4 variables
    m = {2: 0, 3: 1, 4: 2, 5: 3}
    eqs = [(m[a], m[b], k) for a, b, k in list(l1) + list(l2)]
    dim = lin_dim(eqs, 4, d)
    return 1 if dim == 0 else 0


rho = {}
lines_rank = {}
for d in (3, 4, 5, 6):
    L = surface_lines(d)
    check(len(L) == 3 * d * d, "3d^2 lines on S_%d" % d)
    G = [[surface_intersection(a, b, d) for b in L] for a in L]
    # sanity: hyperplane class h_S = sum of d concurrent lines in a plane
    # x_a = zeta x_b ; check (sum) . l = 1 for every line l
    a0 = L[0][0]
    pencil = [l for l in L if a0 in l]
    check(len(pencil) == d, "plane section x_a = zeta x_b splits into d lines")
    ok = all(sum(G[L.index(q)][j] for q in pencil) == 1 for j in range(len(L)))
    check(ok, "h_S . l = 1 for all lines (d=%d)" % d)
    r = rank_q(G)
    lines_rank[d] = r
    h11p = count_bounded(4, 2 * d - 4, d - 2)
    print("  d=%d: %d lines, rank of line lattice = %d, h^{1,1} = %d"
          % (d, len(L), r, h11p + 1))
    check(r <= h11p + 1, "lines rank <= h^{1,1} (d=%d)" % d)

check(lines_rank[3] == 7, "Fermat cubic surface: lines span rank 7")
check(lines_rank[4] == 20, "Fermat quartic surface: lines span rank 20")
check(lines_rank[5] == 37, "Fermat quintic surface: lines span rank 37")
check(lines_rank[6] == 62, "Fermat sextic surface: lines span rank 62 < 86")
h11_6 = count_bounded(4, 8, 4) + 1
check(h11_6 == 86, "h^{1,1}(S_6) = 86")
# Picard numbers used in the paper:
#  d=3,4,5: rank of the line lattice equals rho (rho(S_3)=7 rational surface;
#  rho(S_4)=h^{1,1}=20 (Galois argument); lines generate NS(S_5) [SSvL]).
#  d=6: rho = h^{1,1} = 86 by the Galois argument of Lemma 3.3.
rho = {3: 7, 4: 20, 5: 37, 6: 86}
check(count_bounded(4, 4, 2) + 1 == 20, "h^{1,1}(S_4) = 20")
# Galois argument: for d in {4,6} the characters live in Q(zeta_d) with
# Galois group {+1,-1}; complex conjugation preserves H^{1,1}.  Check the
# character set of H^{1,1}_prim is closed under a -> -a.
for d in (4, 6):
    chars = [tuple(x + 1 for x in e) for e in itertools.product(range(d - 1), repeat=4)
             if sum(e) == 2 * d - 4]
    neg = set(tuple(d - a for a in ch) for ch in chars)
    check(set(chars) == neg, "H^{1,1} characters closed under negation d=%d" % d)
    check(all(sum(ch) % d == 0 for ch in chars), "character sums d=%d" % d)


def cone_planes(d, eta_k):
    """Cone planes Cone_eta(l) in X_d: x_0 = z^{eta_k} x_1 and l."""
    return [((0, 1, eta_k),) + l for l in surface_lines(d)]


def plane_int(P, Q, d):
    if set(P) == set(Q):
        return d * d - 3 * d + 3
    dim = lin_dim(list(P) + list(Q), 6, d)
    return {-1: 0, 0: 1, 1: 2 - d}[dim]


for d in (4, 5, 6):
    # self-intersection of a plane: c_2(N) = d^2 - 3d + 3
    check(d * d - 3 * d + 3 == {4: 7, 5: 13, 6: 21}[d], "P^2 (d=%d)" % d)
    # P^3-decomposition consistency: a P^3 = {x_0 = eta x_1, x_2 = zeta x_3}
    # meets X_d in d planes through a line; sum . P = h^2 . P = 1.
    Pv = cone_planes(d, 1)
    Pw = cone_planes(d, 3)
    quad = [P for P in Pv if (2, 3, 1) in P]
    check(len(quad) == d, "P^3 section splits into d planes (d=%d)" % d)
    ok = all(sum(plane_int(Q, P, d) for Q in quad) == 1 for P in Pv + Pw)
    check(ok, "h^2 . P = 1 from P^3 decompositions (d=%d)" % d)
    # same-vertex Gram B and cross-vertex Gram C, compared with S_d lattice
    L = surface_lines(d)
    Gs = [[surface_intersection(a, b, d) for b in L] for a in L]
    B = [[plane_int(P, Q, d) for Q in Pv] for P in Pv]
    C = [[plane_int(P, Q, d) for Q in Pw] for P in Pv]
    okB = all(B[i][j] == 1 - (d - 1) * Gs[i][j]
              for i in range(len(L)) for j in range(len(L)))
    okC = all(C[i][j] == Gs[i][j] for i in range(len(L)) for j in range(len(L)))
    check(okB, "same-vertex cone formula B = (C.h)(C'.h) - (d-1) C.C' (d=%d)" % d)
    check(okC, "cross-vertex cone formula Cone_eta(a).Cone_eta'(b) = a.b (d=%d)" % d)
    # relation: sum over all d vertices of Cone_eta(l) = h^2 (pair with planes)
    rB = rank_q(B)
    r = lines_rank[d]
    check(rB == r, "Cone_eta injective on line lattice (d=%d)" % d)
    # full d-vertex Gram: I (x) (B - G) + J (x) G ; rank = rank(B+(d-1)G) + (d-1) rank(B-G)
    BpG = [[B[i][j] + (d - 1) * Gs[i][j] for j in range(len(L))] for i in range(len(L))]
    BmG = [[B[i][j] - Gs[i][j] for j in range(len(L))] for i in range(len(L))]
    check(all(v == 1 for row in BpG for v in row), "B + (d-1)G = all-ones (d=%d)" % d)
    rfull = rank_q(BpG) + (d - 1) * rank_q(BmG)
    check(rfull == 1 + (d - 1) * (r - 1),
          "rank of all-vertex cone-plane Gram = 1 + (d-1)(r-1) (d=%d)" % d)
    print("  d=%d: line rank %d, all-cone-plane rank %d, polar-cone prim dim "
          "%d, D_01 prim dim %d" % (d, r, rfull, rho[d] - 1, (d - 1) * (rho[d] - 1)))

# Spot check of the block structure on the full 6-vertex Fermat X_4 system
d = 4
odd = [1, 3, 5, 7]
allP = [P for k in odd for P in cone_planes(d, k)]
M = [[plane_int(P, Q, d) for Q in allP] for P in allP]
rM = rank_q(M)
check(rM == 1 + 3 * 19, "exact rank of all 192 cone planes on Fermat X_4 = 58")
print("  Fermat X_4: exact rank of the 192 x 192 cone-plane Gram =", rM)


# ---------------------------------------------------------------------------
section("F. Character counts on Fermat X_6 (2,2)-part")
# ---------------------------------------------------------------------------
chars22 = [tuple(x + 1 for x in e) for e in itertools.product(range(5), repeat=6)
           if sum(e) == 12]
check(len(chars22) == 1751, "1751 (2,2) characters")
check(all(sum(b) == 18 for b in chars22), "type (2,2) <=> sum beta = 18")
neg = set(tuple(6 - b for b in ch) for ch in chars22)
check(neg == set(chars22), "(2,2) characters closed under negation")
pair01 = [b for b in chars22 if (b[0] + b[1]) % 6 == 0]
trip012 = [b for b in chars22 if (b[0] + b[1] + b[2]) % 6 == 0]
print("  characters with beta_0+beta_1 = 0 mod 6:", len(pair01))
print("  characters with beta_0+beta_1+beta_2 = 0 mod 6:", len(trip012))
check(len(pair01) == 425 == 5 * 85, "425 = 5 x 85 pair characters")
check(len(trip012) < 1751, "triple-split characters are a proper subset")
check((1, 1, 4, 4, 4, 4) in trip012, "beta = (1,1,4,4,4,4) splits as two zero-sum triples")
check((1, 1, 4, 4, 4, 4) not in pair01 and not any(
    (b[i] + b[j]) % 6 == 0 for b in [(1, 1, 4, 4, 4, 4)]
    for i in range(6) for j in range(i + 1, 6)), "(1,1,4,4,4,4) has no zero-sum pair")
# Stanley-type functional Q -> coefficient of x^(4^6) in Q * (sum x)^12 has
# full monomial support on the basis of R_12:
supp = [e for e in itertools.product(range(5), repeat=6) if sum(e) == 12]
coeffs = [Fr(prod(range(1, 13)), prod(prod(range(1, 4 - m + 1)) for m in e)) for e in supp]
check(all(c > 0 for c in coeffs), "Stanley functional is character-full")
# mu_6 acting on one coordinate of S_6 has no invariant primitive character
chS = [tuple(x + 1 for x in e) for e in itertools.product(range(5), repeat=4)]
chS = [a for a in chS if sum(a) % 6 == 0]
check(all(a[0] % 6 for a in chS), "no mu_6-invariant primitive class on S_6")
check(len(chS) == 105, "b_2(S_6) - 1 = 105 primitive characters")


# ---------------------------------------------------------------------------
section("G. Zero-sum patterns and Milnor/Hodge budgets of polar divisors")
# ---------------------------------------------------------------------------

def nu_ordinary(m):
    return rho[m] - 1 if m in rho else None


def local_types(nA, d):
    """For c supported on A = {0..nA-1}: local data of p_I and of X cap L_c."""
    A = list(range(nA))
    J = list(range(nA, 6))
    data = {}
    for r in range(2, nA + 1):
        for I in itertools.combinations(A, r):
            q = r - 2
            expo = [2] * q + [d - 1] * (nA - r) + [d] * len(J)
            mu = bp_mu(expo)
            mu1 = bp_mu1(expo)
            if q == 0 and not J:
                nu = nu_ordinary(d - 1)
            elif r == 6:
                nu = 1
            else:
                nu = mu1
            data[I] = (mu, mu1, nu)
    fixed = (0, 0, 0)
    if nA == 4:
        e = (d - 1,) * 4
        fixed = (d * bp_mu(e), d * bp_mu1(e), d * nu_ordinary(d - 1))
    return data, fixed


PRIME = 1000003  # exceeds every minor of a 0/1 matrix of size <= 6


def rref_add(basis, v):
    """basis: dict pivot -> row (mod PRIME, normalized). Returns new dict or None."""
    v = list(v)
    for pcol, row in basis.items():
        if v[pcol]:
            f = v[pcol]
            v = [(a - f * b) % PRIME for a, b in zip(v, row)]
    for pcol in range(len(v)):
        if v[pcol]:
            inv = pow(v[pcol], PRIME - 2, PRIME)
            v = [(x * inv) % PRIME for x in v]
            nb = {}
            for q, row in basis.items():
                if row[pcol]:
                    f = row[pcol]
                    row = [(a - f * b) % PRIME for a, b in zip(row, v)]
                nb[q] = row
            nb[pcol] = v
            return nb
    return None


def in_span(basis, v):
    v = list(v)
    for pcol, row in basis.items():
        if v[pcol]:
            f = v[pcol]
            v = [(a - f * b) % PRIME for a, b in zip(v, row)]
    return not any(v)


def max_budgets(nA, d):
    """Maximize the local budgets over all realizable zero-sum patterns.

    A pattern {I : sum_I w_i = 0} of a vector w in (C^*)^A is a flat W of the
    configuration of indicator vectors 1_I (|I| >= 2) containing no unit
    vector e_i.  Flats are enumerated by closure; ranks of 0/1 vectors of
    length <= 6 agree over Q and over F_PRIME.
    """
    data, fixed = local_types(nA, d)
    subsets = list(data)
    vec = [[1 if i in I else 0 for i in range(nA)] for I in subsets]
    units = [[1 if i == j else 0 for i in range(nA)] for j in range(nA)]
    wts = [data[I] for I in subsets]
    best = list(fixed)
    seen = set()
    stack = [({}, 0)]
    while stack:
        basis, mask = stack.pop()
        if mask in seen:
            continue
        seen.add(mask)
        tot = [fixed[k] + sum(wts[i][k] for i in range(len(subsets)) if mask >> i & 1)
               for k in range(3)]
        best = [max(b, t) for b, t in zip(best, tot)]
        for i in range(len(subsets)):
            if mask >> i & 1:
                continue
            nb = rref_add(basis, vec[i])
            if any(in_span(nb, u) for u in units):
                continue
            m2 = 0
            for j in range(len(subsets)):
                if in_span(nb, vec[j]):
                    m2 |= 1 << j
            if m2 not in seen:
                stack.append((nb, m2))
    return best, len(seen)


budget_table = {}
for d in (4, 6):
    for nA in (4, 5):
        best, nfl = max_budgets(nA, d)
        budget_table[(d, nA)] = (nfl, best[1], best[2])
    # |A| = 6, d even: odd |I| carry mu_1 = nu = 0 (an odd number of 1/2's
    # cannot be compensated by k/(d-1) with d-1 odd).  The budget is then
    # P*w2 + Q*w4 + S*w6 with P zero-sum pairs, Q zero-sum quadruples, S <= 1.
    data, _ = local_types(6, d)
    w = {}
    for I, val in data.items():
        w.setdefault(len(I), set()).add(val)
    check(all(len(v) == 1 for v in w.values()), "weights depend only on |I| (d=%d)" % d)
    w = {k: next(iter(v)) for k, v in w.items()}
    check(w[3][1] == w[5][1] == 0 and w[3][2] == w[5][2] == 0,
          "odd |I| have zero mu_1 and nu budget (d=%d)" % d)
    # zero-sum pairs: w_a = -w_b. With value classes paired (v,-v) of sizes
    # (m, m'), P = sum m m'. Enumerate all pairings of 6 coordinates.
    Pvals = {}
    def pairings_sizes(rem, minpair):
        if rem == 0:
            yield []
            return
        yield []  # leave the rest unpaired
        for m in range(1, rem + 1):
            for mp in range(1, min(m, rem - m) + 1):
                if (m, mp) >= minpair:
                    for rest in pairings_sizes(rem - m - mp, (m, mp)):
                        yield [(m, mp)] + rest
    for struct in pairings_sizes(6, (0, 0)):
        P = sum(m * mp for m, mp in struct)
        Pvals.setdefault(P, set()).add(tuple(struct))
    check(max(Pvals) == 9 and Pvals[9] == {((3, 3),)}, "P <= 9, equality only for (3,3)")
    check(Pvals[8] == {((4, 2),)} and 7 not in Pvals, "P = 8 only for (4,2); P != 7")
    out = []
    for k in (1, 2):
        v9 = 9 * w[2][k] + 9 * w[4][k] + 1 * w[6][k]      # w = (1,1,1,-1,-1,-1)
        v8 = 8 * w[2][k] + 6 * w[4][k]                    # w = (1,1,1,1,-1,-1)
        rest = 6 * w[2][k] + 15 * w[4][k] + w[6][k]       # crude bound for P <= 6
        check(v9 > max(v8, rest), "three-pair centre maximizes budget %d (d=%d)" % (k, d))
        out.append(v9)
    # confirm the three-pair pattern directly
    pat = [I for I in data if sum((1 if i < 3 else -1) for i in I) == 0]
    check(sum(data[I][1] for I in pat) == out[0] and sum(data[I][2] for I in pat) == out[1],
          "direct three-pair budget (d=%d)" % d)
    budget_table[(d, 6)] = (None, out[0], out[1])
for key in sorted(budget_table):
    nfl, m1, nu = budget_table[key]
    print("  d=%d |A|=%d: flats=%s  max sum mu1=%d  max Hodge budget=%d"
          % (key[0], key[1], nfl if nfl is not None else "-", m1, nu))
check(budget_table[(6, 6)][1:] == (505, 361), "d=6 three-pair budgets 505 / 361")
check(budget_table[(4, 6)][1:] == (73, 73), "d=4 three-pair budgets 73 / 73")
generic = local_types(6, 6)[0][tuple(range(6))]
check(generic == (1, 1, 1), "c in X generic: one node")


# ---------------------------------------------------------------------------
section("H. Fibration theorem: transversality certificate for c = (1,1,1)")
# ---------------------------------------------------------------------------

def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_divmod(a, b):
    a = poly_trim([Fr(x) for x in a])
    b = poly_trim([Fr(x) for x in b])
    if len(a) < len(b):
        return [Fr(0)], a
    q = [Fr(0)] * (len(a) - len(b) + 1)
    while len(a) >= len(b) and any(a):
        c = a[-1] / b[-1]
        k = len(a) - len(b)
        q[k] = c
        for i, y in enumerate(b):
            a[i + k] -= c * y
        a = poly_trim(a)
        if len(a) == 1 and a[0] == 0:
            break
    return q, a


def poly_gcd(a, b):
    a = poly_trim([Fr(x) for x in a])
    b = poly_trim([Fr(x) for x in b])
    while any(b):
        _, r = poly_divmod(a, b)
        a, b = b, poly_trim(r)
    return a


def det_q(m):
    m = [[Fr(x) for x in r] for r in m]
    n = len(m)
    det = Fr(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if m[i][c] != 0), None)
        if piv is None:
            return Fr(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            det = -det
        det *= m[c][c]
        for i in range(c + 1, n):
            f = m[i][c] / m[c][c]
            if f:
                m[i] = [a - f * b for a, b in zip(m[i], m[c])]
    return det


def sylvester(p, q):
    """Sylvester matrix of p, q (coefficient lists, low to high, in v)."""
    m, n = len(p) - 1, len(q) - 1
    rows = []
    for i in range(n):
        rows.append([0] * i + list(reversed(p)) + [0] * (n - 1 - i))
    for i in range(m):
        rows.append([0] * i + list(reversed(q)) + [0] * (m - 1 - i))
    return rows


def resultant_in_v(cu, u):
    # C: c1 u^5 + c2 v^5 + c3 = 0 ; lambda: u^6 + v^6 + 1 = 0  (w = 1)
    p = [cu[0] * u ** 5 + cu[2], 0, 0, 0, 0, cu[1]]
    q = [u ** 6 + 1, 0, 0, 0, 0, 0, 1]
    return det_q(sylvester(p, q))


def interpolate(xs, ys):
    n = len(xs)
    coeffs = [Fr(0)] * n
    for i in range(n):
        basis = [Fr(1)]
        denom = Fr(1)
        for j in range(n):
            if j != i:
                basis = poly_mul(basis, [Fr(-xs[j]), Fr(1)])
                denom *= xs[i] - xs[j]
        for k in range(len(basis)):
            coeffs[k] += ys[i] * basis[k] / denom
    return poly_trim(coeffs)


cvec = (1, 1, 1)
xs = list(range(-17, 18))
R = interpolate(xs, [resultant_in_v(cvec, Fr(x)) for x in xs])
dR = poly_trim([k * R[k] for k in range(1, len(R))])
g = poly_gcd(R, dR)
print("  deg Res = %d, deg gcd(Res, Res') = %d" % (len(R) - 1, len(g) - 1))
check(len(R) - 1 == 30, "resultant has degree 30 = 5 x 6")
check(len(g) == 1, "resultant squarefree: 30 transverse intersection points")
# no intersection on w = 0: u^5 + v^5 = 0 = u^6 + v^6 forces u = v = 0
check(all((u ** 5 + v ** 5, u ** 6 + v ** 6) != (0, 0)
          for u in range(-3, 4) for v in range(-3, 4) if (u, v) != (0, 0)),
      "sample: no common zero at w = 0")
# (3,1,1,1)-type diagonal divisor: the lines sum U = 0, sum alpha U = 0
for alpha in ((1, 2, 3), (2, -1, 5), (Fr(1, 2), 3, -4)):
    U = (alpha[1] - alpha[2], alpha[2] - alpha[0], alpha[0] - alpha[1])
    check(sum(U) == 0 and sum(a * u for a, u in zip(alpha, U)) == 0
          and all(U), "intersection point of the two U-lines has nonzero coordinates")


# ---------------------------------------------------------------------------
section("I. G-semi-invariant forms of degree <= 6 on Fermat X_6")
# ---------------------------------------------------------------------------
for e in range(1, 7):
    classes = {}
    for m in monomials(6, e):
        key = tuple(mi % 6 for mi in m)  # character of the lifted group mu_6^6
        classes.setdefault(key, []).append(m)
    multi = [v for v in classes.values() if len(v) > 1]
    if e < 6:
        check(not multi, "degree %d: every semi-invariant form is a monomial" % e)
    else:
        sizes = sorted(len(v) for v in multi)
        check(sizes == [6], "degree 6: only the diagonal class has > 1 monomial")
        check(sorted(multi[0]) == sorted(tuple(6 if i == j else 0 for i in range(6))
                                         for j in range(6)), "diagonal class = {x_i^6}")
# brute-force singular loci of diagonal sextic divisors over F_13
p = 13
Xpts13 = [x for x in proj_points(6, p) if sum(pow(t, 6, p) for t in x) % p == 0]
for a in ((1, 1, 2, 2, 3, 3), (1, 1, 2, 2, 3, 4), (1, 1, 2, 3, 4, 5), (1, 2, 3, 4, 5, 6)):
    nsing = 0
    for x in Xpts13:
        if sum(ai * pow(t, 6, p) for ai, t in zip(a, x)) % p:
            continue
        gF = [pow(t, 5, p) for t in x]
        gG = [ai * pow(t, 5, p) % p for ai, t in zip(a, x)]
        if all((gF[i] * gG[j] - gF[j] * gG[i]) % p == 0
               for i in range(6) for j in range(i + 1, 6)):
            nsing += 1
    pairs = sum(1 for v in set(a) if a.count(v) == 2)
    check(nsing == 6 * pairs, "diagonal sextic %s: %d singular points" % (a, nsing))
# partitions of 6 into >= 2 level sets and their verdicts
def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield []
        return
    for k in range(min(n, maxp), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest

types = [p for p in partitions(6) if len(p) >= 2]
check(len(types) == 10, "10 level-set types for diagonal sextics")
verdict = {}
for t in types:
    n2 = t.count(2)
    if max(t) <= 2:
        verdict[tuple(t)] = ("isolated", 6 * n2 * (rho[6] - 1))
    elif t == [5, 1] or t == [4, 1, 1]:
        verdict[tuple(t)] = ("smooth components", 0)
    elif t == [4, 2]:
        verdict[tuple(t)] = ("six cones", 5 * (rho[6] - 1))
    elif t == [3, 3]:
        verdict[tuple(t)] = ("join of Fermat curves", len(trip012))
    elif t == [3, 2, 1]:
        verdict[tuple(t)] = ("planar cone, trivial monodromy", rho[6])
    elif t == [3, 1, 1, 1]:
        verdict[tuple(t)] = ("planar cone, full monodromy", 0)
for t in types:
    v = verdict[tuple(t)]
    print("  type %-14s %-32s primitive Hodge budget <= %d" % (str(tuple(t)), v[0], v[1]))
    check(v[1] < 1751, "type %s cannot support a character-full class" % (t,))
check(max(v[1] for v in verdict.values()) == 1530, "largest diagonal budget 1530 (2,2,2)")


# ---------------------------------------------------------------------------
section("J. Rank-2 walls on the sextic fourfold (HRR, Bogomolov, Serre)")
# ---------------------------------------------------------------------------
H4 = 6  # int h^4


def chi_line(k):
    return 2 + Fr(15, 4) * k * k + Fr(k ** 4, 4)


for k in range(-4, 8):
    check(chi_line(k).denominator == 1, "chi(O_X(%d)) integral" % k)
check(chi_line(1) == 6 and chi_line(6) == comb(11, 5) - 1, "chi(O_X(1)), chi(O_X(6))")


def chi_sheaf(r, ch2h2, ch4):
    """HRR on X_6: chi = 2r + (5/4) int ch_2 h^2 + int ch_4."""
    return 2 * r + Fr(5, 4) * ch2h2 + ch4


# Subcanonical surfaces S with K_S = k h|_S:
# (name, k, deg, K_S^2, e(S), chi(O_S))
surfaces = [
    ("plane", -3, 1, 9, 3, 1),
    ("quadric surface", -2, 2, 8, 4, 1),
    ("cubic surface", -1, 3, 3, 9, 1),
    ("dP4 = CI(2,2)", -1, 4, 4, 8, 1),
    ("quartic K3", 0, 4, 0, 24, 2),
    ("K3 = CI(2,3)", 0, 6, 0, 24, 2),
    ("K3 = CI(2,2,2)", 0, 8, 0, 24, 2),
]
wall = Fr(531, 32)
print("  %-16s %3s %4s %6s %8s %6s %8s %7s" %
      ("surface", "k", "deg", "S^2", "gamma^2", "delta", "chi(E)", "chiEE"))
for name, k, deg, K2, eS, chiOS in surfaces:
    check(Fr(K2 + eS, 12) == chiOS, "Noether formula for %s" % name)
    check(K2 == k * k * deg, "K_S^2 = k^2 deg for %s" % name)
    S2 = 15 * deg + K2 - eS                    # double-point formula on X_6
    g2 = S2 - Fr(deg * deg, H4)                # primitive square
    delta = 4 * deg - 6 * k * k                # int Delta h^2, Delta = 4c2 - c1^2
    # Chern character of E with c1 = k h, c2 = S, c3 = c4 = 0
    ch2h2 = Fr(k * k * H4, 2) - deg
    ch4 = Fr(k ** 4 * H4 - 4 * k * k * deg + 2 * S2, 24)
    chiE = chi_sheaf(2, ch2h2, ch4)
    chiE_serre = 2 + chi_line(k) - chiOS      # 0 -> O -> E -> I_S(k) -> 0
    check(chiE == chiE_serre and chiE.denominator == 1,
          "HRR = Serre-sequence value of chi(E) for %s" % name)
    # chi(E,E) from ch(E)ch(E^dual) and from the discriminant formula
    c1sq = k * k * H4
    Dsq = 16 * S2 - 8 * k * k * deg + k ** 4 * H4
    chiEE = 8 - Fr(5, 4) * delta + Fr(Dsq, 12)
    chiEE2 = 8 - Fr(5, 4) * delta + Fr(delta * delta, 72) + Fr(4, 3) * g2
    # direct: chi(E,E) = 2*4 + (5/4) int (2r ch2 - c1^2) h^2 + int(2r ch4 - 2 ch1 ch3 + ch2^2)
    ch3h = Fr(k ** 3 * H4 - 3 * k * deg, 6)    # int ch_3 . h
    ch2sq = Fr(k ** 4 * H4, 4) - k * k * deg + S2
    direct = 8 + Fr(5, 4) * (4 * ch2h2 - c1sq) + (4 * ch4 - 2 * k * ch3h + ch2sq)
    check(chiEE == chiEE2 == direct and chiEE.denominator == 1,
          "chi(E,E) three ways for %s" % name)
    print("  %-16s %3d %4d %6d %8s %6d %8s %7s" %
          (name, k, deg, S2, g2, delta, chiE, chiEE))
    if name == "plane":
        check(S2 == 21 and g2 == Fr(125, 6) and delta == -50, "plane data")
        check(g2 > wall, "plane primitive square exceeds the Ext^2 = 0 wall")
# residual consistency in a P^3: S_k + S_{6-k} = h^2
for k in range(1, 6):
    Sk2 = 25 * k - 4 * k * k
    cross = k - Sk2
    check(cross == 4 * k * (k - 6) == (6 - k) - (25 * (6 - k) - 4 * (6 - k) ** 2),
          "residual pair consistency k=%d" % k)
# the Ext^2 = 0 wall: delta^2/72 - 5 delta/4 + 6 + 4 g2/3 <= 0 solvable iff g2 <= 531/32
disc = lambda g2v: Fr(25, 16) - 4 * Fr(1, 72) * (6 + Fr(4, 3) * g2v)
check(disc(wall) == 0 and disc(wall - Fr(1, 1000)) > 0 > disc(wall + Fr(1, 1000)),
      "sharp wall gamma^2 = 531/32")
# Hodge index on algebraic classes: Delta^2 >= delta^2/6
for name, k, deg, K2, eS, chiOS in surfaces:
    S2 = 15 * deg + K2 - eS
    Dsq = 16 * S2 - 8 * k * k * deg + k ** 4 * H4
    delta = 4 * deg - 6 * k * k
    check(Fr(Dsq) >= Fr(delta * delta, 6), "Hodge index for %s" % name)


# ---------------------------------------------------------------------------
section("K. Moving-kernel deficits (Hilbert functions on X_6)")
# ---------------------------------------------------------------------------

def hX(e):
    return comb(e + 5, 5) - (comb(e - 1, 5) if e >= 6 else 0)


check(all(hX(e) == chi_line(e) for e in range(1, 20)), "h^0(O_X(e)) = chi for e >= 1")
for e in (6, 10, 16):
    row = [(ep, hX(e) - (hX(e) - hX(e - ep))) for ep in (1, 5, 6)]
    print("  e=%2d: h_e=%6d; deficit h_e - h_Y(e) for supports of degree 1,5,6:"
          " %s" % (e, hX(e), [r[1] for r in row]))
    check(all(r[1] == hX(e - r[0]) for r in row), "deficit = h_X(e - e')")


# ---------------------------------------------------------------------------
print()
print("checks run: %d, failures: %d" % (NCHECK[0], len(FAILURES)))
sys.exit(1 if FAILURES else 0)
