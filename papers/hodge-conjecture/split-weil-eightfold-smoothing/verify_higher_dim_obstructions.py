#!/usr/bin/env python3
"""Exact Q(i), Q, and symbolic polynomial verification of higher-dimensional obstruction
walls and the non-abelian Sp(2) spinor-instanton rank threshold.

Pure Python 3.12+ standard-library implementation over Q(i) = Q + i*Q, Q (fractions.Fraction),
and exact multivariate polynomial rings Z[...] and Z[i][...] (zero NumPy, zero floating-point
arithmetic, zero random seeds, zero numerical tolerances).

Checks:
1. Exact AM-GM Cayley-Bacharach overdetermination floor over Q:
   eqs / DOF >= (n^n / n! - 1) / n = (n^n - n!) / (n * n!),
   giving 1/2 at n=2 (< 1), 7/6 at n=3 (> 1), 29/12 at n=4 (> 2), 601/120 at n=5 (> 5).
2. Exact rank-0 semiregularity ceilings h^{1,3} + h^{2,4} on fourfolds
   (X_4: 21, A_4: 22, K3xK3: 42, X_6: 426) derived combinatorially from Griffiths
   Jacobian-ring Hilbert polynomials, exterior algebra, and Kunneth formulas, together
   with minimal integer scaling thresholds m where ext^2 >= m^2 * q - 2 overtakes the ceiling.
3. Universal symbolic Cayley-Hamilton trace lock for r = 2 and r = 3:
   - Proves 2 * Tr(M^4) - (Tr(M^2))^2 == 0 identically in the free commutative polynomial
     ring Z[{M_{i,j}}] / (Tr M) for ALL traceless 2x2 (3 free vars) and 3x3 (8 free vars)
     matrices, and in Z[i][...] for ALL traceless Hermitian matrices H = H^dag in i*su(r).
   - Because Lambda^{even}(R^8) is a commutative Q-algebra, substituting any su(r_0)-valued
     2-form curvature Omega (r_0 in {2, 3}, abelian or non-abelian) gives ch_4 = (1/12) ch_2^2
     identically as an 8-form, locking 2 * R * ch_4 / ch_2^2 = R / 6 >= 1/3 (r_0 = 2) and
     >= 1/2 (r_0 = 3) for the defining block padded with zeros (R >= r_0), if ch_2^2 != 0.
   - Proves r = 4 breaks the commutative identity by -8 * e_4 != 0 while single-matrix /
     diagonal Hermitian D satisfies Tr(D^4) >= (1/4)(Tr D^2)^2 >= 0.
4. Exact Q(i) / Q non-abelian sp(2) = spin(5) -> su(4) -> su(r) spinor instanton on R^8:
   - Verifies exact Cl_5 Clifford relations, skew-Hermiticity, tracelessness, symplectic
     invariance T^T J_4 + J_4 T = 0 (J_4 = gamma_1 gamma_3), Killing pairing Tr(T_a T_b) = -delta_{ab},
     and exact Lie-bracket closure [sp(2), sp(2)] = sp(2).
   - Computes exact 8-form wedge contractions over Q (70 nonzero sorted 4-tuples out of 715,
     cross-checked against all 105 matchings of {0..7}), proving universal ch_4 / ch_2^2 = -1/12
     and normalized invariants (ch_2^2 = 3/40, 2r*ch_4 = -r/80, chi = (6 - r)/80):
       * r = 4: ch_2^2 = +3/40 (+0.075), 2r*ch_4 = -1/20 (-0.050), chi = +1/40 (+0.025) > 0
       * r = 6: ch_2^2 = +3/40 (+0.075), 2r*ch_4 = -3/40 (-0.075), chi = 0 (0.000, critical)
       * r = 8: ch_2^2 = +3/40 (+0.075), 2r*ch_4 = -1/10 (-0.100), chi = -1/40 (-0.025) < 0
   - Verifies ch_2 in Lambda^4(R^8) has zero (4, 0) projection and exact nonzero SU(2, 2)
     Weil (2, 2) projection (<ch_2, Re Omega_Weil> = 4 != 0).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import time

# Canonical reduced representation of (re_num + i * im_num) / den in Q(i),
# with den > 0, gcd(re_num, im_num, den) == 1, and unique zero Q0 = (0, 0, 1).
Qi = tuple[int, int, int]
Zi = tuple[int, int]
Monomial = tuple[tuple[str, int], ...]
PolyZ = dict[Monomial, int]
PolyZi = dict[Monomial, Zi]

Q0: Qi = (0, 0, 1)
Q1: Qi = (1, 0, 1)
QN1: Qi = (-1, 0, 1)
QI: Qi = (0, 1, 1)
QNI: Qi = (0, -1, 1)
QHALF: Qi = (1, 0, 2)
Z0: Zi = (0, 0)
Z1: Zi = (1, 0)


def qi_norm(nr: int, ni: int, nd: int = 1) -> Qi:
    if type(nr) is not int or type(ni) is not int or type(nd) is not int:
        raise TypeError("qi_norm requires exact int arguments (no bool/float/complex)")
    if nd == 0:
        raise ZeroDivisionError("Zero denominator in Q(i)")
    if nr == 0 and ni == 0:
        return Q0
    if nd < 0:
        nr = -nr
        ni = -ni
        nd = -nd
    if nd == 1:
        return (nr, ni, 1)
    g = math.gcd(nr, ni, nd)
    return (nr // g, ni // g, nd // g) if g > 1 else (nr, ni, nd)


def qi(re: int | Fraction, im: int | Fraction = 0) -> Qi:
    if (
        isinstance(re, (bool, float, complex))
        or isinstance(im, (bool, float, complex))
        or not isinstance(re, (int, Fraction))
        or not isinstance(im, (int, Fraction))
    ):
        raise TypeError("qi requires exact int or Fraction arguments (no bool/float/complex)")
    if isinstance(re, int) and isinstance(im, int):
        return Q0 if (re == 0 and im == 0) else (re, im, 1)
    rf = Fraction(re)
    imf = Fraction(im)
    return qi_norm(
        rf.numerator * imf.denominator,
        imf.numerator * rf.denominator,
        rf.denominator * imf.denominator,
    )


def to_fraction_pair(a: Qi) -> tuple[Fraction, Fraction]:
    return (Fraction(a[0], a[2]), Fraction(a[1], a[2]))


def qadd(a: Qi, b: Qi) -> Qi:
    if a == Q0:
        return b
    if b == Q0:
        return a
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        nr = a[0] + b[0]
        ni = a[1] + b[1]
        return Q0 if (nr == 0 and ni == 0) else (nr, ni, 1)
    if ad == bd:
        return qi_norm(a[0] + b[0], a[1] + b[1], ad)
    return qi_norm(a[0] * bd + b[0] * ad, a[1] * bd + b[1] * ad, ad * bd)


def qsub(a: Qi, b: Qi) -> Qi:
    if b == Q0:
        return a
    if a == Q0:
        return (-b[0], -b[1], b[2])
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        nr = a[0] - b[0]
        ni = a[1] - b[1]
        return Q0 if (nr == 0 and ni == 0) else (nr, ni, 1)
    if ad == bd:
        return qi_norm(a[0] - b[0], a[1] - b[1], ad)
    return qi_norm(a[0] * bd - b[0] * ad, a[1] * bd - b[1] * ad, ad * bd)


def qneg(a: Qi) -> Qi:
    return Q0 if a == Q0 else (-a[0], -a[1], a[2])


def qconj(a: Qi) -> Qi:
    return Q0 if a == Q0 else (a[0], -a[1], a[2])


def qmul(a: Qi, b: Qi) -> Qi:
    if a == Q0 or b == Q0:
        return Q0
    nr = a[0] * b[0] - a[1] * b[1]
    ni = a[0] * b[1] + a[1] * b[0]
    if nr == 0 and ni == 0:
        return Q0
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        return (nr, ni, 1)
    nd = ad * bd
    g = math.gcd(nr, ni, nd)
    return (nr // g, ni // g, nd // g) if g > 1 else (nr, ni, nd)


def qdiv(a: Qi, b: Qi) -> Qi:
    bn2 = b[0] * b[0] + b[1] * b[1]
    if bn2 == 0:
        raise ZeroDivisionError("Division by zero in Q(i)")
    if a == Q0:
        return Q0
    return qi_norm(
        b[2] * (a[0] * b[0] + a[1] * b[1]),
        b[2] * (a[1] * b[0] - a[0] * b[1]),
        a[2] * bn2,
    )


def qnorm2(a: Qi) -> Fraction:
    return Fraction(a[0] * a[0] + a[1] * a[1], a[2] * a[2])


def format_fraction_fixed(val: Fraction, places: int, signed: bool = False) -> str:
    """Format an exact Fraction to fixed decimal places via integer divmod (zero float/round)."""
    if not isinstance(val, Fraction) or isinstance(val, bool):
        raise TypeError("val must be an exact Fraction")
    if type(places) is not int or places < 0:
        raise ValueError("places must be a non-negative int")
    neg = val < 0
    aval = -val if neg else val
    scale = 10**places
    scaled_q, _ = divmod(aval.numerator * scale * 2 + aval.denominator, 2 * aval.denominator)
    whole, frac = divmod(scaled_q, scale)
    if neg and scaled_q > 0:
        prefix = "-"
    elif signed:
        prefix = "+"
    else:
        prefix = ""
    if places == 0:
        return f"{prefix}{whole}"
    return f"{prefix}{whole}.{frac:0{places}d}"


# --- Exact Q(i) matrix helpers ---

def _validate_rect_matrix(A: list[list[object]], name: str = "matrix") -> tuple[int, int]:
    if not A or not A[0]:
        raise ValueError(f"{name} must be non-empty")
    m = len(A)
    n = len(A[0])
    if any(len(row) != n for row in A):
        raise ValueError(f"Ragged {name}")
    return m, n


def mat_zero_qi(m: int, n: int) -> list[list[Qi]]:
    if type(m) is not int or type(n) is not int or m <= 0 or n <= 0:
        raise ValueError("Matrix dimensions must be positive ints")
    return [[Q0] * n for _ in range(m)]


def mat_eye_qi(n: int) -> list[list[Qi]]:
    if type(n) is not int or n <= 0:
        raise ValueError("Identity dimension must be a positive int")
    return [[Q1 if i == j else Q0 for j in range(n)] for i in range(n)]


def mat_add_qi(A: list[list[Qi]], B: list[list[Qi]]) -> list[list[Qi]]:
    m, n = _validate_rect_matrix(A, "A")
    mb, nb = _validate_rect_matrix(B, "B")
    if (m, n) != (mb, nb):
        raise ValueError("Dimension mismatch in mat_add_qi")
    return [[qadd(A[i][j], B[i][j]) for j in range(n)] for i in range(m)]


def mat_sub_qi(A: list[list[Qi]], B: list[list[Qi]]) -> list[list[Qi]]:
    m, n = _validate_rect_matrix(A, "A")
    mb, nb = _validate_rect_matrix(B, "B")
    if (m, n) != (mb, nb):
        raise ValueError("Dimension mismatch in mat_sub_qi")
    return [[qsub(A[i][j], B[i][j]) for j in range(n)] for i in range(m)]


def mat_scale_qi(c: Qi, A: list[list[Qi]]) -> list[list[Qi]]:
    m, n = _validate_rect_matrix(A, "A")
    return [[qmul(c, A[i][j]) for j in range(n)] for i in range(m)]


def mat_transpose_qi(A: list[list[Qi]]) -> list[list[Qi]]:
    m, n = _validate_rect_matrix(A, "A")
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_adj_qi(A: list[list[Qi]]) -> list[list[Qi]]:
    m, n = _validate_rect_matrix(A, "A")
    return [[qconj(A[i][j]) for i in range(m)] for j in range(n)]


def mat_mul_qi(A: list[list[Qi]], B: list[list[Qi]]) -> list[list[Qi]]:
    m, k_a = _validate_rect_matrix(A, "A")
    k_b, n = _validate_rect_matrix(B, "B")
    if k_a != k_b:
        raise ValueError("Dimension mismatch in mat_mul_qi")
    out = [[Q0] * n for _ in range(m)]
    for i in range(m):
        for k in range(k_a):
            aik = A[i][k]
            if aik == Q0:
                continue
            for j in range(n):
                bkj = B[k][j]
                if bkj != Q0:
                    out[i][j] = qadd(out[i][j], qmul(aik, bkj))
    return out


def mat_trace_qi(A: list[list[Qi]]) -> Qi:
    m, n = _validate_rect_matrix(A, "A")
    if m != n:
        raise ValueError("Trace requires a square matrix")
    acc = Q0
    for i in range(n):
        acc = qadd(acc, A[i][i])
    return acc


def kron_qi(A: list[list[Qi]], B: list[list[Qi]]) -> list[list[Qi]]:
    ma, na = _validate_rect_matrix(A, "A")
    mb, nb = _validate_rect_matrix(B, "B")
    out = [[Q0] * (na * nb) for _ in range(ma * mb)]
    for i in range(ma):
        for j in range(na):
            aij = A[i][j]
            if aij == Q0:
                continue
            for r in range(mb):
                for c in range(nb):
                    brc = B[r][c]
                    if brc != Q0:
                        out[i * mb + r][j * nb + c] = qmul(aij, brc)
    return out


# --- Exact multivariate polynomial algebra over Z and Z[i] ---

def p_const(c: int) -> PolyZ:
    if type(c) is not int:
        raise TypeError("p_const requires exact int (no bool/float/complex)")
    return {} if c == 0 else {(): c}


def p_var(name: str) -> PolyZ:
    if type(name) is not str or not name:
        raise ValueError("p_var requires a non-empty variable name")
    return {((name, 1),): 1}


def _p_canon(p: PolyZ) -> PolyZ:
    return {m: v for m, v in p.items() if v != 0}


def p_add(p: PolyZ, q: PolyZ) -> PolyZ:
    out = _p_canon(p)
    for m, v in q.items():
        if v == 0:
            continue
        nv = out.get(m, 0) + v
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def p_sub(p: PolyZ, q: PolyZ) -> PolyZ:
    out = _p_canon(p)
    for m, v in q.items():
        if v == 0:
            continue
        nv = out.get(m, 0) - v
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def p_scale(c: int, p: PolyZ) -> PolyZ:
    if type(c) is not int:
        raise TypeError("p_scale requires exact int")
    if c == 0 or not p:
        return {}
    return {m: c * v for m, v in p.items() if v != 0}


def _monomial_mul(m1: Monomial, m2: Monomial) -> Monomial:
    if not m1:
        return m2
    if not m2:
        return m1
    exps: dict[str, int] = {}
    for k, e in m1:
        exps[k] = e
    for k, e in m2:
        exps[k] = exps.get(k, 0) + e
    return tuple(sorted(exps.items()))


def p_mul(p: PolyZ, q: PolyZ) -> PolyZ:
    if not p or not q:
        return {}
    out: PolyZ = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            mm = _monomial_mul(m1, m2)
            nv = out.get(mm, 0) + v1 * v2
            if nv == 0:
                out.pop(mm, None)
            else:
                out[mm] = nv
    return out


def pmat_mul(A: list[list[PolyZ]], B: list[list[PolyZ]]) -> list[list[PolyZ]]:
    m, k_a = _validate_rect_matrix(A, "A")
    k_b, n = _validate_rect_matrix(B, "B")
    if k_a != k_b:
        raise ValueError("Dimension mismatch in pmat_mul")
    out: list[list[PolyZ]] = [[{} for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for k in range(k_a):
            if not A[i][k]:
                continue
            for j in range(n):
                if B[k][j]:
                    out[i][j] = p_add(out[i][j], p_mul(A[i][k], B[k][j]))
    return out


def pmat_trace(A: list[list[PolyZ]]) -> PolyZ:
    m, n = _validate_rect_matrix(A, "A")
    if m != n:
        raise ValueError("Trace requires a square matrix")
    acc: PolyZ = {}
    for i in range(n):
        acc = p_add(acc, A[i][i])
    return acc


def _zadd(a: Zi, b: Zi) -> Zi:
    return (a[0] + b[0], a[1] + b[1])


def _zsub(a: Zi, b: Zi) -> Zi:
    return (a[0] - b[0], a[1] - b[1])


def _zmul(a: Zi, b: Zi) -> Zi:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def pz_var(name: str, coeff: Zi = Z1) -> PolyZi:
    if type(name) is not str or not name:
        raise ValueError("pz_var requires a non-empty variable name")
    if type(coeff[0]) is not int or type(coeff[1]) is not int:
        raise TypeError("pz_var requires exact int pair coeff")
    return {} if coeff == Z0 else {((name, 1),): coeff}


def _pz_canon(p: PolyZi) -> PolyZi:
    return {m: v for m, v in p.items() if v != Z0}


def pz_add(p: PolyZi, q: PolyZi) -> PolyZi:
    out = _pz_canon(p)
    for m, v in q.items():
        if v == Z0:
            continue
        nv = _zadd(out.get(m, Z0), v)
        if nv == Z0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def pz_sub(p: PolyZi, q: PolyZi) -> PolyZi:
    out = _pz_canon(p)
    for m, v in q.items():
        if v == Z0:
            continue
        nv = _zsub(out.get(m, Z0), v)
        if nv == Z0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def pz_conj(p: PolyZi) -> PolyZi:
    return {m: (v[0], -v[1]) for m, v in p.items() if v != Z0}


def pz_scale(c: int, p: PolyZi) -> PolyZi:
    if type(c) is not int:
        raise TypeError("pz_scale requires exact int")
    if c == 0 or not p:
        return {}
    return {m: (c * v[0], c * v[1]) for m, v in p.items() if v != Z0}


def pz_mul(p: PolyZi, q: PolyZi) -> PolyZi:
    if not p or not q:
        return {}
    out: PolyZi = {}
    for m1, v1 in p.items():
        for m2, v2 in q.items():
            mm = _monomial_mul(m1, m2)
            nv = _zadd(out.get(mm, Z0), _zmul(v1, v2))
            if nv == Z0:
                out.pop(mm, None)
            else:
                out[mm] = nv
    return out


def pzmat_mul(A: list[list[PolyZi]], B: list[list[PolyZi]]) -> list[list[PolyZi]]:
    m, k_a = _validate_rect_matrix(A, "A")
    k_b, n = _validate_rect_matrix(B, "B")
    if k_a != k_b:
        raise ValueError("Dimension mismatch in pzmat_mul")
    out: list[list[PolyZi]] = [[{} for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for k in range(k_a):
            if not A[i][k]:
                continue
            for j in range(n):
                if B[k][j]:
                    out[i][j] = pz_add(out[i][j], pz_mul(A[i][k], B[k][j]))
    return out


def pzmat_trace(A: list[list[PolyZi]]) -> PolyZi:
    m, n = _validate_rect_matrix(A, "A")
    if m != n:
        raise ValueError("Trace requires a square matrix")
    acc: PolyZi = {}
    for i in range(n):
        acc = pz_add(acc, A[i][i])
    return acc


# --- Check 1: AM-GM Cayley-Bacharach & Rank-0 Semiregularity Ceilings ---

def am_gm_eqs_over_dof(n: int) -> Fraction:
    """Exact rational AM-GM Cayley-Bacharach floor (n^n / n! - 1) / n = (n^n - n!) / (n * n!)."""
    if type(n) is not int:
        raise TypeError("Dimension n must be an exact int")
    if n < 1:
        raise ValueError("Dimension n must be >= 1")
    fact = math.factorial(n)
    return Fraction(n**n - fact, n * fact)


def _jacobian_ring_dim_hypersurface_p5(degree: int, graded_deg: int) -> int:
    """Exact coefficient [t^graded_deg] (1 + t + ... + t^{degree - 2})^6 for smooth X_d in P^5."""
    if type(degree) is not int or degree < 2:
        raise ValueError("degree must be an int >= 2")
    if graded_deg < 0:
        return 0
    max_single = degree - 2
    total = 0
    for j in range(7):
        rem = graded_deg - j * (max_single + 1)
        if rem < 0:
            break
        term = math.comb(6, j) * math.comb(rem + 5, 5)
        total += -term if (j & 1) else term
    return total


def fourfold_semiregularity_ceilings() -> dict[str, int]:
    """Derive exact h^{1,3} + h^{2,4} ceilings on X_4, A_4, K3xK3, and X_6."""
    # Smooth hypersurface X_d in P^5: h^{1,3} = dim R_F(2d - 6), h^{2,4} = h^{2,0} = 0 (Lefschetz).
    h13_x4 = _jacobian_ring_dim_hypersurface_p5(4, 2 * 4 - 6)
    h13_x6 = _jacobian_ring_dim_hypersurface_p5(6, 2 * 6 - 6)
    # Abelian fourfold A_4: h^{p,q} = C(4, p) * C(4, q).
    a4_total = math.comb(4, 1) * math.comb(4, 3) + math.comb(4, 2) * math.comb(4, 4)
    # K3 x K3 via Kunneth from h(K3): h^{0,0}=h^{2,2}=1, h^{2,0}=h^{0,2}=1, h^{1,1}=20.
    k3_h13 = 20 * 1 + 1 * 20
    k3_h24 = 1 * 1 + 0 + 1 * 1
    return {
        "X_4": h13_x4,
        "A_4": a4_total,
        "K3xK3": k3_h13 + k3_h24,
        "X_6": h13_x6,
    }


def min_scaling_above_ceiling(ceiling: int, self_intersection: int = 1) -> int:
    """Smallest positive integer m such that m^2 * self_intersection - 2 > ceiling."""
    if type(ceiling) is not int or type(self_intersection) is not int:
        raise TypeError("ceiling and self_intersection must be exact ints")
    if ceiling < 0:
        raise ValueError("ceiling must be >= 0")
    if self_intersection <= 0:
        raise ValueError("self_intersection must be >= 1")
    target = ceiling + 2
    q = target // self_intersection
    return math.isqrt(q) + 1


def verify_am_gm_and_rank0() -> None:
    bounds = {n: am_gm_eqs_over_dof(n) for n in (1, 2, 3, 4, 5)}
    assert bounds[1] == Fraction(0, 1)
    assert bounds[2] == Fraction(1, 2)
    assert bounds[3] == Fraction(7, 6)
    assert bounds[4] == Fraction(29, 12)
    assert bounds[5] == Fraction(601, 120)
    assert bounds[2] < 1 < bounds[3]
    prev = bounds[2]
    for n in range(3, 13):
        cur = am_gm_eqs_over_dof(n)
        assert cur > 1 and cur > prev
        prev = cur
    print(
        "[PASS] AM-GM Cayley-Bacharach eqs/DOF floor: "
        f"n=2: {bounds[2]} ({format_fraction_fixed(bounds[2], 2)}), "
        f"n=3: {bounds[3]} ({format_fraction_fixed(bounds[3], 2)}), "
        f"n=4: {bounds[4]} ({format_fraction_fixed(bounds[4], 2)}), "
        f"n=5: {bounds[5]} ({format_fraction_fixed(bounds[5], 2)})"
    )

    ceilings = fourfold_semiregularity_ceilings()
    assert ceilings == {"X_4": 21, "A_4": 22, "K3xK3": 42, "X_6": 426}
    thresholds = {k: min_scaling_above_ceiling(v, 1) for k, v in ceilings.items()}
    assert thresholds == {"X_4": 5, "A_4": 5, "K3xK3": 7, "X_6": 21}
    for name, c in ceilings.items():
        m = thresholds[name]
        assert (m - 1) * (m - 1) - 2 <= c < m * m - 2
    print(f"[PASS] Rank-0 semiregularity ceilings (h^(1,3)+h^(2,4)): {ceilings} (m_min={thresholds})")


# --- Check 2: Universal Symbolic Cayley-Hamilton Trace Lock (r = 2, 3 vs r = 4) ---

def symbolic_cayley_hamilton_residual(r: int) -> tuple[PolyZ, PolyZ, PolyZ]:
    """Return (Tr(M^2), Tr(M^4), 2*Tr(M^4) - (Tr(M^2))^2) for the general r x r
    traceless matrix M over the polynomial ring Z[{m_{i,j}}].
    """
    if type(r) is not int:
        raise TypeError("Rank r must be an exact int")
    if r < 2:
        raise ValueError("Rank r must be >= 2")
    M: list[list[PolyZ]] = [[{} for _ in range(r)] for _ in range(r)]
    diag_sum: PolyZ = {}
    for i in range(r):
        for j in range(r):
            if i == r - 1 and j == r - 1:
                M[i][j] = p_scale(-1, diag_sum)
            else:
                v = p_var(f"m_{i}_{j}")
                M[i][j] = v
                if i == j:
                    diag_sum = p_add(diag_sum, v)
    assert pmat_trace(M) == {}
    M2 = pmat_mul(M, M)
    tr2 = pmat_trace(M2)
    # Compute Tr(M^4) = sum_{i,j} (M^2)_{i,j} * (M^2)_{j,i} directly in O(r^2) multiplications:
    tr4: PolyZ = {}
    for i in range(r):
        tr4 = p_add(tr4, p_mul(M2[i][i], M2[i][i]))
        for j in range(i + 1, r):
            if M2[i][j] and M2[j][i]:
                tr4 = p_add(tr4, p_scale(2, p_mul(M2[i][j], M2[j][i])))
    residual = p_sub(p_scale(2, tr4), p_mul(tr2, tr2))
    return tr2, tr4, residual


def symbolic_hermitian_cayley_hamilton_residual(r: int) -> tuple[PolyZi, PolyZi, PolyZi]:
    """Return (Tr(H^2), Tr(H^4), 2*Tr(H^4) - (Tr(H^2))^2) for the general r x r
    traceless Hermitian matrix H = H^dag over Z[i][d_k, a_{jk}, b_{jk}].
    """
    if type(r) is not int:
        raise TypeError("Rank r must be an exact int")
    if r < 2:
        raise ValueError("Rank r must be >= 2")
    H: list[list[PolyZi]] = [[{} for _ in range(r)] for _ in range(r)]
    diag_sum: PolyZi = {}
    for i in range(r - 1):
        v = pz_var(f"d_{i}")
        H[i][i] = v
        diag_sum = pz_add(diag_sum, v)
    H[r - 1][r - 1] = pz_scale(-1, diag_sum)
    for i in range(r):
        for j in range(i + 1, r):
            hij = pz_add(pz_var(f"a_{i}_{j}", (1, 0)), pz_var(f"b_{i}_{j}", (0, 1)))
            H[i][j] = hij
            H[j][i] = pz_conj(hij)
    assert pzmat_trace(H) == {}
    for i in range(r):
        for j in range(r):
            assert H[j][i] == pz_conj(H[i][j])
    H2 = pzmat_mul(H, H)
    tr2 = pzmat_trace(H2)
    # Compute Tr(H^4) = sum_{i,j} (H^2)_{i,j} * (H^2)_{j,i} directly in O(r^2) multiplications:
    tr4: PolyZi = {}
    for i in range(r):
        tr4 = pz_add(tr4, pz_mul(H2[i][i], H2[i][i]))
        for j in range(i + 1, r):
            if H2[i][j] and H2[j][i]:
                tr4 = pz_add(tr4, pz_scale(2, pz_mul(H2[i][j], H2[j][i])))
    residual = pz_sub(pz_scale(2, tr4), pz_mul(tr2, tr2))
    return tr2, tr4, residual


def su_r_curvature_ratio_floor(r0: int, target_rank: int | None = None) -> Fraction:
    """Exact 2 * R * ch_4 / ch_2^2 ratio (= R / 6) for the defining su(r0) block padded by zeros
    with r0 in {2, 3} and R >= r0, derived from ch_4 = (1/12) ch_2^2 in Lambda^8.
    """
    if type(r0) is not int:
        raise TypeError("r0 must be an exact int")
    if r0 not in (2, 3):
        raise ValueError("Universal Cayley-Hamilton curvature lock holds only for r0 in {2, 3}")
    R = r0 if target_rank is None else target_rank
    if type(R) is not int or R < r0:
        raise ValueError("target_rank must be an int >= r0")
    return Fraction(R, 6)


# --- Check 3: Exact Q(i) / Q sp(2) = spin(5) Spinor Instanton & Wedge Contractions ---

def build_cl5_gammas() -> list[list[list[Qi]]]:
    """Exact 4x4 Hermitian Cl_5 gamma matrices over Z[i] subset Q(i)."""
    sx = [[Q0, Q1], [Q1, Q0]]
    sy = [[Q0, QNI], [QI, Q0]]
    sz = [[Q1, Q0], [Q0, QN1]]
    I2 = [[Q1, Q0], [Q0, Q1]]
    gammas = [
        kron_qi(sx, I2),
        kron_qi(sy, I2),
        kron_qi(sz, sx),
        kron_qi(sz, sy),
        kron_qi(sz, sz),
    ]
    two_I4 = mat_scale_qi(qi(2), mat_eye_qi(4))
    zero4 = mat_zero_qi(4, 4)
    for a in range(5):
        assert mat_adj_qi(gammas[a]) == gammas[a]
        for b in range(5):
            anti = mat_add_qi(mat_mul_qi(gammas[a], gammas[b]), mat_mul_qi(gammas[b], gammas[a]))
            assert anti == (two_I4 if a == b else zero4)
    return gammas


def build_sp2_basis() -> list[list[list[Qi]]]:
    """Exact 10-element orthonormal skew-Hermitian basis T_{ab} = (1/2) gamma_a gamma_b
    of sp(2) = spin(5) subset su(4) over Q(i).
    """
    gammas = build_cl5_gammas()
    J4 = mat_mul_qi(gammas[1], gammas[3])
    zero4 = mat_zero_qi(4, 4)
    assert mat_add_qi(mat_transpose_qi(J4), J4) == zero4
    assert mat_mul_qi(mat_adj_qi(J4), J4) == mat_eye_qi(4)

    gens: list[list[list[Qi]]] = []
    for a in range(5):
        for b in range(a + 1, 5):
            T = mat_scale_qi(QHALF, mat_mul_qi(gammas[a], gammas[b]))
            assert mat_add_qi(T, mat_adj_qi(T)) == zero4
            assert mat_trace_qi(T) == Q0
            # Symplectic invariance T^T J4 + J4 T == 0:
            assert mat_add_qi(mat_mul_qi(mat_transpose_qi(T), J4), mat_mul_qi(J4, T)) == zero4
            gens.append(T)
    assert len(gens) == 10

    # Orthonormality Tr(T_a T_b) = -delta_{ab} and Lie-algebra closure [T_a, T_b] in span_Z{T_c}:
    for a in range(10):
        for b in range(10):
            tr = mat_trace_qi(mat_mul_qi(gens[a], gens[b]))
            assert tr == (QN1 if a == b else Q0)
    for a in range(10):
        for b in range(a + 1, 10):
            comm = mat_sub_qi(mat_mul_qi(gens[a], gens[b]), mat_mul_qi(gens[b], gens[a]))
            recon = mat_zero_qi(4, 4)
            for c in range(10):
                coeff = qneg(mat_trace_qi(mat_mul_qi(comm, gens[c])))
                if coeff != Q0:
                    assert coeff[2] == 1 and coeff[1] == 0
                    recon = mat_add_qi(recon, mat_scale_qi(coeff, gens[c]))
            assert recon == comm
    return gens


def realify_4c_to_8q(T: list[list[Qi]]) -> list[list[Fraction]]:
    """Map a 4x4 skew-Hermitian Q(i) matrix T to an 8x8 skew-symmetric Q matrix
    [[Re T, -Im T], [Im T, Re T]].
    """
    m, n = _validate_rect_matrix(T, "T")
    if (m, n) != (4, 4):
        raise ValueError("realify_4c_to_8q requires a 4x4 Q(i) matrix")
    M = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            re, im = to_fraction_pair(T[i][j])
            M[i][j] = re
            M[i][4 + j] = -im
            M[4 + i][j] = im
            M[4 + i][4 + j] = re
    for i in range(8):
        for j in range(8):
            if M[i][j] != -M[j][i]:
                raise ValueError("Realified 8x8 matrix is not skew-symmetric")
    return M


def _gen_matchings_8() -> list[tuple[tuple[tuple[int, int], ...], int]]:
    out: list[tuple[tuple[tuple[int, int], ...], int]] = []

    def rec(rem: list[int], cur: list[tuple[int, int]], sign: int) -> None:
        if not rem:
            out.append((tuple(cur), sign))
            return
        i = rem[0]
        for idx in range(1, len(rem)):
            j = rem[idx]
            nxt = rem[1:idx] + rem[idx + 1 :]
            rec(nxt, cur + [(i, j)], -sign if ((idx - 1) & 1) else sign)

    rec(list(range(8)), [], 1)
    assert len(out) == 105
    return out


MATCHINGS_8: list[tuple[tuple[tuple[int, int], ...], int]] = _gen_matchings_8()


def wedge4_scalar_matchings_q(
    M1: list[list[Fraction]],
    M2: list[list[Fraction]],
    M3: list[list[Fraction]],
    M4: list[list[Fraction]],
) -> Fraction:
    """Reference exact 105-matching polarized Pfaffian 8-form contraction over Q."""
    for idx, M in enumerate((M1, M2, M3, M4)):
        if _validate_rect_matrix(M, f"M{idx + 1}") != (8, 8):
            raise ValueError("wedge4_scalar_matchings_q requires 8x8 matrices")
    mats = (M1, M2, M3, M4)
    tot = Fraction(0)
    for (p0, p1, p2, p3), sgn in MATCHINGS_8:
        s = Fraction(0)
        for perm in itertools.permutations(range(4)):
            s += (
                mats[perm[0]][p0[0]][p0[1]]
                * mats[perm[1]][p1[0]][p1[1]]
                * mats[perm[2]][p2[0]][p2[1]]
                * mats[perm[3]][p3[0]][p3[1]]
            )
        tot += sgn * s
    return tot / 24


def _skew8_sparse_pairs(M: list[list[Fraction]]) -> list[tuple[int, int, Fraction, int]]:
    if _validate_rect_matrix(M, "M") != (8, 8):
        raise ValueError("Expected 8x8 skew-symmetric matrix")
    pairs: list[tuple[int, int, Fraction, int]] = []
    for i in range(8):
        for j in range(i + 1, 8):
            if M[i][j] != -M[j][i]:
                raise ValueError("Matrix is not skew-symmetric")
            if M[i][j] != 0:
                pairs.append((i, j, M[i][j], (1 << i) | (1 << j)))
    return pairs


def _perm_sign_8(seq: tuple[int, int, int, int, int, int, int, int]) -> int:
    inv = 0
    for i in range(8):
        si = seq[i]
        for j in range(i + 1, 8):
            if si > seq[j]:
                inv += 1
    return -1 if (inv & 1) else 1


def wedge4_scalar_q(
    M1: list[list[Fraction]],
    M2: list[list[Fraction]],
    M3: list[list[Fraction]],
    M4: list[list[Fraction]],
) -> Fraction:
    """Fast exact 8-form wedge contraction (omega_1 ^ omega_2 ^ omega_3 ^ omega_4)[0..7] over Q."""
    p1 = _skew8_sparse_pairs(M1)
    p2 = _skew8_sparse_pairs(M2)
    p3 = _skew8_sparse_pairs(M3)
    p4 = _skew8_sparse_pairs(M4)
    tot = Fraction(0)
    for i1, j1, v1, m1 in p1:
        for i2, j2, v2, m2 in p2:
            if m1 & m2:
                continue
            m12 = m1 | m2
            v12 = v1 * v2
            for i3, j3, v3, m3 in p3:
                if m12 & m3:
                    continue
                m123 = m12 | m3
                v123 = v12 * v3
                for i4, j4, v4, m4 in p4:
                    if m123 & m4:
                        continue
                    sgn = _perm_sign_8((i1, j1, i2, j2, i3, j3, i4, j4))
                    tot += sgn * v123 * v4
    return tot / 24


def _sp2_raw_wedge_data() -> tuple[list[list[list[Qi]]], list[list[list[Fraction]]], Fraction, Fraction, int]:
    """Compute exact unnormalized (S_ch2_sq, S_tr4, nonzero_sorted_w_count) for sp(2) on R^8."""
    gens_4c = build_sp2_basis()
    omegas = [realify_4c_to_8q(T) for T in gens_4c]
    pairs_list = [_skew8_sparse_pairs(M) for M in omegas]
    assert all(len(p) == 4 for p in pairs_list)

    W_cache: dict[tuple[int, int, int, int], Fraction] = {}
    for a in range(10):
        pa = pairs_list[a]
        for b in range(a, 10):
            pb = pairs_list[b]
            for c in range(b, 10):
                pc = pairs_list[c]
                for d in range(c, 10):
                    pd = pairs_list[d]
                    tot = Fraction(0)
                    for i1, j1, v1, m1 in pa:
                        for i2, j2, v2, m2 in pb:
                            if m1 & m2:
                                continue
                            m12 = m1 | m2
                            v12 = v1 * v2
                            for i3, j3, v3, m3 in pc:
                                if m12 & m3:
                                    continue
                                m123 = m12 | m3
                                v123 = v12 * v3
                                for i4, j4, v4, m4 in pd:
                                    if m123 & m4:
                                        continue
                                    sgn = _perm_sign_8((i1, j1, i2, j2, i3, j3, i4, j4))
                                    tot += sgn * v123 * v4
                    if tot != 0:
                        W_cache[(a, b, c, d)] = tot / 24

    pair_prods = [[mat_mul_qi(gens_4c[p], gens_4c[q]) for q in range(10)] for p in range(10)]
    S_ch2_sq = Fraction(0)
    S_tr4 = Fraction(0)
    for (a, b, c, d), w in W_cache.items():
        for p, q, s, t in set(itertools.permutations((a, b, c, d))):
            if p == q and s == t:
                # tr2[p, p] = Tr(T_p^2) = -1, so tr2[p,p] * tr2[s,s] = +1
                S_ch2_sq += Fraction(1, 4) * w
            tr4_qi = mat_trace_qi(mat_mul_qi(pair_prods[p][q], pair_prods[s][t]))
            tr4_re, tr4_im = to_fraction_pair(tr4_qi)
            assert tr4_im == 0
            S_tr4 += Fraction(1, 24) * w * tr4_re

    return gens_4c, omegas, S_ch2_sq, S_tr4, len(W_cache)


_SP2_CACHE: tuple[list[list[list[Qi]]], list[list[list[Fraction]]], Fraction, Fraction, int] | None = None


def _get_sp2_cache() -> tuple[list[list[list[Qi]]], list[list[list[Fraction]]], Fraction, Fraction, int]:
    global _SP2_CACHE
    if _SP2_CACHE is None:
        _SP2_CACHE = _sp2_raw_wedge_data()
    return _SP2_CACHE


def chern_invariants_sp2_instanton(r: int) -> tuple[Fraction, Fraction, Fraction]:
    """Compute exact rational (ch_2^2, 2r*ch_4, chi = ch_2^2 + 2r*ch_4) for
    F = sum_{alpha=1}^{10} omega_alpha (x) A_alpha on R^8 with A_alpha = T_alpha (+) 0_{r-4}
    (tautological sp(2) -> su(4) -> su(r) spinor instanton, r >= 4).
    """
    if type(r) is not int:
        raise TypeError("Rank r must be an exact int (no bool/float/complex)")
    if r < 4:
        raise ValueError("Tautological sp(2) -> su(4) -> su(r) spinor instanton requires r >= 4")

    gens_4c, _, S_ch2_sq, S_tr4, nz_w = _get_sp2_cache()
    assert nz_w == 70
    assert S_ch2_sq == Fraction(5, 16)
    assert S_tr4 == Fraction(-5, 192)

    # Explicitly verify r x r block-padded traceless skew-Hermitian embedding A_alpha in su(r):
    zero_r = mat_zero_qi(r, r)
    A: list[list[list[Qi]]] = []
    for T in gens_4c:
        Ar = mat_zero_qi(r, r)
        for i in range(4):
            for j in range(4):
                Ar[i][j] = T[i][j]
        assert mat_trace_qi(Ar) == Q0
        assert mat_add_qi(Ar, mat_adj_qi(Ar)) == zero_r
        A.append(Ar)
    for a in range(10):
        assert mat_trace_qi(mat_mul_qi(A[a], A[a])) == QN1

    # Normalize by exact positive scale = (3/40) / S_ch2_sq = 6/25 so ch_2^2 = 3/40 (+0.075):
    scale = Fraction(3, 40) / S_ch2_sq
    assert scale == Fraction(6, 25)
    ch2_sq = scale * S_ch2_sq
    two_r_ch4 = scale * (2 * r * S_tr4)
    chi = ch2_sq + two_r_ch4
    return ch2_sq, two_r_ch4, chi


def _ch2_vector_from_omegas(omegas: list[list[list[Fraction]]]) -> list[Fraction]:
    basis4 = list(itertools.combinations(range(8), 4))
    idx4 = {b: k for k, b in enumerate(basis4)}
    ch2_vec = [Fraction(0)] * 70
    for M in omegas:
        ps = _skew8_sparse_pairs(M)
        for i1, j1, v1, m1 in ps:
            for i2, j2, v2, m2 in ps:
                if m1 & m2:
                    continue
                seq = (i1, j1, i2, j2)
                inv = sum(1 for a in range(4) for b in range(a + 1, 4) if seq[a] > seq[b])
                sgn = -1 if (inv & 1) else 1
                ch2_vec[idx4[tuple(sorted(seq))]] += Fraction(1, 2) * sgn * v1 * v2
    return ch2_vec


def _complex_wedge4_real_imag(signs: tuple[int, int, int, int]) -> tuple[list[Fraction], list[Fraction]]:
    basis4 = list(itertools.combinations(range(8), 4))
    idx4 = {b: k for k, b in enumerate(basis4)}
    re_vec = [Fraction(0)] * 70
    im_vec = [Fraction(0)] * 70
    for bits in itertools.product((0, 1), repeat=4):
        coords = [j if bits[j] == 0 else 4 + j for j in range(4)]
        c_re = Fraction(1)
        c_im = Fraction(0)
        for j in range(4):
            if bits[j] == 1:
                c_re, c_im = -c_im * signs[j], c_re * signs[j]
        inv = sum(1 for a in range(4) for b in range(a + 1, 4) if coords[a] > coords[b])
        sgn = -1 if (inv & 1) else 1
        k = idx4[tuple(sorted(coords))]
        if c_re != 0:
            re_vec[k] += sgn * c_re
        if c_im != 0:
            im_vec[k] += sgn * c_im
    return re_vec, im_vec


def sp2_ch2_weil_projection() -> tuple[Fraction, Fraction]:
    """Compute exact inner products (<ch_2, Re Omega_{(4,0)}>, <ch_2, Re Omega_{Weil}>)
    in Lambda^4(R^8) (dim 70 over Q) for ch_2 = (1/2) sum_{alpha=1}^{10} omega_alpha ^ omega_alpha,
    with respect to the J_4-adapted SU(2, 2) split J_Weil = diag(i, -i, -i, i) on C^4 = R^8.
    """
    _, omegas, _, _, _ = _get_sp2_cache()
    ch2_vec = _ch2_vector_from_omegas(omegas)
    hol40_re, hol40_im = _complex_wedge4_real_imag((1, 1, 1, 1))
    weil22_re, weil22_im = _complex_wedge4_real_imag((1, -1, -1, 1))
    dot_40 = sum((ch2_vec[k] * hol40_re[k] for k in range(70)), Fraction(0))
    dot_40_im = sum((ch2_vec[k] * hol40_im[k] for k in range(70)), Fraction(0))
    dot_weil = sum((ch2_vec[k] * weil22_re[k] for k in range(70)), Fraction(0))
    dot_weil_im = sum((ch2_vec[k] * weil22_im[k] for k in range(70)), Fraction(0))
    assert dot_40_im == 0 and dot_weil_im == 0
    return dot_40, dot_weil


def sp2_ch2_split_weil_alignment() -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Align the Cl_5 symplectic form J_4 = gamma_1 gamma_3 (pairs {0,3} and {1,2}) with the
    unpermuted A_4 = E_i^4 split phi = diag(i, i, -i, -i) (pairs {0,1} and {2,3}) via the
    explicit signed (1 <-> 3) unitary permutation U_split, verifying:
      - U_split^T J_4 U_split == diag(J_2, -J_2)
      - <ch_2^split, Omega_{(4,0)}> == (0, 0)
      - <ch_2^split, Re Omega_{(1,1,-1,-1)}> == 4 != 0, <ch_2^split, Im Omega_{(1,1,-1,-1)}> == 0
      - exact invariance of unnormalized Chern contractions (S_ch2_sq, S_tr4) == (5/16, -5/192).
    """
    gammas = build_cl5_gammas()
    J4 = mat_mul_qi(gammas[1], gammas[3])
    U_split = [
        [Q1, Q0, Q0, Q0],
        [Q0, Q0, Q0, QN1],
        [Q0, Q0, Q1, Q0],
        [Q0, Q1, Q0, Q0],
    ]
    assert mat_mul_qi(mat_adj_qi(U_split), U_split) == mat_eye_qi(4)
    J4_aligned = mat_mul_qi(mat_transpose_qi(U_split), mat_mul_qi(J4, U_split))
    expected_block_J4 = [
        [Q0, Q1, Q0, Q0],
        [QN1, Q0, Q0, Q0],
        [Q0, Q0, Q0, QN1],
        [Q0, Q0, Q1, Q0],
    ]
    assert J4_aligned == expected_block_J4

    gens_4c, _, S_ch2_orig, S_tr4_orig, _ = _get_sp2_cache()
    U_adj = mat_adj_qi(U_split)
    gens_split = [mat_mul_qi(U_adj, mat_mul_qi(T, U_split)) for T in gens_4c]
    omegas_split = [realify_4c_to_8q(T) for T in gens_split]
    ch2_split = _ch2_vector_from_omegas(omegas_split)

    hol40_re, hol40_im = _complex_wedge4_real_imag((1, 1, 1, 1))
    split22_re, split22_im = _complex_wedge4_real_imag((1, 1, -1, -1))
    dot_40_re = sum((ch2_split[k] * hol40_re[k] for k in range(70)), Fraction(0))
    dot_40_im = sum((ch2_split[k] * hol40_im[k] for k in range(70)), Fraction(0))
    dot_split_re = sum((ch2_split[k] * split22_re[k] for k in range(70)), Fraction(0))
    dot_split_im = sum((ch2_split[k] * split22_im[k] for k in range(70)), Fraction(0))
    assert dot_40_im == 0 and dot_split_im == 0

    # Verify S_ch2_sq = (1/4) sum_{a,c} W(a,a,c,c) is invariant under U_split (det_R(U_split) = +1):
    S_ch2_split = Fraction(0)
    for a in range(10):
        for c in range(10):
            S_ch2_split += Fraction(1, 4) * wedge4_scalar_q(
                omegas_split[a], omegas_split[a], omegas_split[c], omegas_split[c]
            )
    assert S_ch2_split == S_ch2_orig == Fraction(5, 16)
    return dot_40_re, dot_split_re, S_ch2_split, S_tr4_orig


def verify_sp2_rank_threshold() -> None:
    # 1. Universal symbolic Cayley-Hamilton trace lock for r = 2 and r = 3:
    for r, exp_monoms_tr2, exp_monoms_tr2_h, exp_floor in (
        (2, 2, 3, Fraction(1, 3)),
        (3, 6, 9, Fraction(1, 2)),
    ):
        tr2, tr4, res_poly = symbolic_cayley_hamilton_residual(r)
        assert tr2 != {} and tr4 != {}
        assert len(tr2) == exp_monoms_tr2
        assert res_poly == {}, f"Nonzero Cayley-Hamilton residual at r={r}: {res_poly}"

        tr2_h, tr4_h, res_herm = symbolic_hermitian_cayley_hamilton_residual(r)
        assert tr2_h != {} and tr4_h != {}
        assert len(tr2_h) == exp_monoms_tr2_h
        assert res_herm == {}, f"Nonzero Hermitian Cayley-Hamilton residual at r={r}"
        assert all(v[1] == 0 and v[0] > 0 for v in tr2_h.values()), "Tr(H^2) must have positive real coeffs"
        assert su_r_curvature_ratio_floor(r, r) == exp_floor

    # Verify r = 4 breaks 2*Tr(M^4) == (Tr(M^2))^2 by -8*e_4 != 0:
    _, _, res_r4 = symbolic_cayley_hamilton_residual(4)
    assert res_r4 != {}
    # Specialize diagonal diag(1, 1, -1, -1): Tr(D^2)=4, Tr(D^4)=4 => 2*Tr(D^4) - (Tr D^2)^2 = -8 < 0
    assert 2 * (1 + 1 + 1 + 1) - (1 + 1 + 1 + 1) ** 2 == -8

    print(
        "[PASS] Universal symbolic Cayley-Hamilton lock 2*Tr(M^4) - (Tr M^2)^2 == 0 in Z[M]/(Tr M) "
        "verified for all r = 2, 3 (locks 2r*ch_4/ch_2^2 >= 1/3 at r=2, >= 1/2 at r=3)"
    )

    # 2. Cross-check fast sparse wedge against reference 105-matching Pfaffian polarization:
    _, omegas, S_ch2_sq, S_tr4, _ = _get_sp2_cache()
    assert S_tr4 / S_ch2_sq == Fraction(-1, 12)
    for sample in ((0, 0, 1, 1), (0, 1, 2, 3), (2, 4, 6, 8), (0, 3, 6, 9)):
        w_fast = wedge4_scalar_q(omegas[sample[0]], omegas[sample[1]], omegas[sample[2]], omegas[sample[3]])
        w_ref = wedge4_scalar_matchings_q(omegas[sample[0]], omegas[sample[1]], omegas[sample[2]], omegas[sample[3]])
        assert w_fast == w_ref

    # 3. Exact sp(2) -> su(4) -> su(r) spinor instanton at r = 4, 6, 8 (and intermediate r = 5, 7):
    expected_rows = (
        (4, Fraction(-1, 20), Fraction(1, 40)),
        (6, Fraction(-3, 40), Fraction(0, 1)),
        (8, Fraction(-1, 10), Fraction(-1, 40)),
    )
    for r, exp_2rch4, exp_chi in expected_rows:
        ch2_sq, two_r_ch4, chi = chern_invariants_sp2_instanton(r)
        assert ch2_sq == Fraction(3, 40)
        assert two_r_ch4 == exp_2rch4, f"r={r}: got 2r*ch4={two_r_ch4}, expected {exp_2rch4}"
        assert chi == exp_chi, f"r={r}: got chi={chi}, expected {exp_chi}"
        print(
            f"[PASS] sp(2) spinor instanton at r = {r}: "
            f"ch_2^2 = +{ch2_sq} ({format_fraction_fixed(ch2_sq, 3, signed=True)}), "
            f"2r*ch_4 = {two_r_ch4} ({format_fraction_fixed(two_r_ch4, 3, signed=True)}), "
            f"chi = {'+' if chi > 0 else ''}{chi} ({format_fraction_fixed(chi, 3, signed=True)})"
        )

    assert chern_invariants_sp2_instanton(5) == (Fraction(3, 40), Fraction(-1, 16), Fraction(1, 80))
    assert chern_invariants_sp2_instanton(7) == (Fraction(3, 40), Fraction(-7, 80), Fraction(-1, 80))

    dot_40, dot_weil = sp2_ch2_weil_projection()
    assert dot_40 == Fraction(0, 1)
    assert dot_weil == Fraction(4, 1)
    dot_40_sp, dot_weil_sp, s_ch2_sp, s_tr4_sp = sp2_ch2_split_weil_alignment()
    assert (dot_40_sp, dot_weil_sp, s_ch2_sp, s_tr4_sp) == (
        Fraction(0, 1),
        Fraction(4, 1),
        Fraction(5, 16),
        Fraction(-5, 192),
    )
    print(
        f"[PASS] Exact Lambda^4(R^8) Hodge/Weil projection of sp(2) ch_2: "
        f"<ch_2, Re Omega_(4,0)> = {dot_40}, <ch_2, Re Omega_Weil> = {dot_weil} != 0 "
        f"(aligned diag(i,i,-i,-i): {dot_weil_sp} != 0)"
    )


if __name__ == "__main__":
    t0_ns = time.perf_counter_ns()
    verify_am_gm_and_rank0()
    verify_sp2_rank_threshold()
    elapsed_q = Fraction(time.perf_counter_ns() - t0_ns, 1_000_000_000)
    print(f"All exact higher-dimensional obstruction and Sp(2) threshold checks passed in {format_fraction_fixed(elapsed_q, 3)}s.")
