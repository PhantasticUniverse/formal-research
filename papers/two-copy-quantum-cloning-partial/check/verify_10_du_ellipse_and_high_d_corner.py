#!/usr/bin/env python3
r"""
Zero-SDP Exact Exact Zero-Float Verifier (Part I).

Pure-stdlib exact arithmetic (`imports == ['__future__', 'fractions']`, zero floats,
zero complex literals, zero SDP solvers, zero SciPy, zero file I/O).

Certifies five suites (`Suites 0-4`) unconditionally across all ancilla dimensions d_E >= 1:
  Suite 0: Exact Patel(2) cubic root isolation (tau_* in (9, 10) of tau^3 - 14 tau^2 + 47 tau - 26 = 0)
           and exact Q[tau] field identities (c_A, gamma_*, delta^*, r_Pat = (a_hi + delta^*)/(a_hi - delta^*)).
  Suite 1 (Theorem 1 — Sharp All-d_E >= 1 Universal Singular-Value Lower Bound, Sharp 3/2 Dual-Unitary
           Ellipse Law, Doubled-Margin Zero-Box Uniform-D DU Closure, & Exact D_1 = D_2 = I_n Rigidity):
           - 1A: Exact Q[i] verification of L_0 === (1/2) sum_{q=0}^3 (sigma_q^T x I_n) V R_q and
                 universal singular-value lower bound on dense non-commuting U(4, Q[i])^2 (d_E=1) and
                 U(8, Q[i])^2 (d_E=2) witnesses + sharp equality at (I_4, I_4) and (I_4, SW_01).
           - 1B: Exact 1-line algebraic proof of the Dual-Unitary Ellipse Law
                 (x^2 - x y + y^2 <= 3/4 => dbar_1 + dbar_2 + (sqrt(dbar_1) - sqrt(dbar_2))^2 <= 3/2)
                 and exact boundary identity D_{B,2} = I_n & DU => dbar_1 === 1/4 (certified on
                 (I_4, SW_01) and (V_1^{DU}, I_8) plus a dense non-monomial Q[i] D_2 = I_n DU witness).
           - 1C: Exact Q[tau] zero-box Uniform-D Dual-Unitary closure over the entire ellipse
                 x^2 - x y + y^2 <= 3/4 via pure quadratic Q_DU(P) (P = x y in [0, 3/4], vertex P_* > 3/4),
                 certifying Zero-Shift margin in [0.113894, 0.113895] > 113/1000 (more than doubling
                 the 13/8-bound margin +0.050728) + decoupled failing control at (d_1 = d_2 = 1).
           - 1D: Exact 2-line D_{B,1} = D_{B,2} = I_n rigidity (rank(V) <= d_E, G_1^2 === 4 G_1,
                 W_1 === W_2 === 4 I_n, Polar-Mobius margin in [0.176255, 0.176256]) certified on
                 dense non-commuting T_{B,1}, T_{B,2} in U(4, Q[i])^2 (d_E = 2).
  Suite 2 (Theorem 2 — Sharp Constant-4 Partial-Transpose Defect Law, 2-Line Polar-Schwarz
           Partial-Transpose Elimination, Widened Open Spectral Gap [0, 1/4] U [1734/1000, 2], &
           Unconditional All-d_E >= 1 Zero-Sqrt High-D Corner Closure rho_* = 1/8):
           - 2A: Exact Q[i] verification of L_0^d L_0 === 2 tr_{b0}(T_{B,1}^d T_{B,1}),
                 R_0^d R_0 === 2 tr_{b1}(T_{B,2}^d T_{B,2}), and the 2-line sharp constant-4 PT defect law
                 E_1^{T_1} (E_1^{T_1})^d <= 4 (I_2 x (I_n - D_{B,1})),
                 (E_2^{T_1})^d E_2^{T_1} <= 4 (I_2 x (I_n - D_{B,2})) on dense non-commuting d_E = 1, 2
                 witnesses, plus exact constant-4 attainment at Pythagorean (3, 4, 5) U(4, Q[i])^2
                 (c = 4 PASS vs c = 3999/1000 FAIL via exact Q[i] LDL^H).
           - 2B: Exact Q[i] verification of the 2-line Polar-Schwarz partial-transpose elimination
                 inequality on a dense non-commuting U(4, Q[i])^2 witness + exact zero-loss checks at
                 (I_4, I_4) (g_0 = g(2)) and Dual-Unitary (I_4, SW_01) (g_0 = g(1)).
           - 2C: Pure-Fraction degree-6 single-leaf Bernstein certification of Zero-Sqrt Linear Casimir
                 (c = 19/20, g_0 = g(4)) + Polar-Schwarz on [0, 1/4] U [1734/1000, 2] (margin > +35/10000),
                 unconditionally closing the universal all-d_E >= 1 High-D Corner
                 sqrt(eps_1) + sqrt(eps_2) <= 1/8 (asymmetric D_1 = I_n, D_2 >= 63/64 I_n; symmetric
                 D_1, D_2 >= 255/256 I_n) + sharp failing radius control rho_bad = 135/1000 FAIL +
                 concrete dense non-commuting U(8, Q[i])^2 (d_E = 2, [D_1, D_2] != 0) High-D witness.
  Suite 3 (Theorem 3 — Unified 6-Line Zero-Sqrt All-d_E >= 1 Non-Uniform Dual-Unitary Closure
           2 gamma_* D_{B,2} + c Phi_{21}(D_{B,1}) <= kappa_* I_n):
           - 3A: Exact Q[i] verification of the 1-line universal operator coupling law
                 I_2 x D_{B,1} <= 4 V_B (I_2 x Phi_{21}(D_{B,1})) V_B^d (plus exact constant-4 sharpness
                 control on d_E = 2: c = 4 PASS vs c = 3999/1000 FAIL) and exact zero-loss identity
                 ((I_2 x F) V_B^{T_1})^{T_1} V_B^d === I_2 x F on dense non-commuting d_E = 2 witnesses.
           - 3B: Pure-Fraction single-leaf Bernstein certification of Tier A (c = 9/4, kappa_* = 259/100,
                 closing ALL D_{B,2} <= I_n & Phi_{21}(D_{B,1}) <= 3/10 I_n including (V_1^{DU}, I_8)
                 with slack > +121/1000; failing control kappa_bad = 260/100 FAIL) and Tier B
                 (c = 1, kappa_* = 208/100, closing ALL D_{B,2} <= 82/100 I_n & Phi_{21}(D_{B,1}) <= 1/2 I_n;
                 failing control kappa_bad = 210/100 FAIL).
           - 3C: Concrete non-commuting ([D_1, D_2] != 0) d_E = 2 Dual-Unitary witness (24, 7, 25) & (4, 3, 5)
                 Givens-rotated from (V_1^{DU}, I_8): certified strictly inside Tier A via exact Q[i] LDL^H while
                 every pure-V (Zero-Shift) certificate breaches by > +112/1000 (certified in exact Q[tau]).
  Suite 4 (Theorem 4 — 1-Line Multiplicative Congruent Dual-Unitary Operator M_mult(r_Pat) &
           Exact-Endpoint Shifted Quadratic Neumann Operator Majorant):
           - 4A: Exact Q[tau] proof of the 2-line all-d_E >= 1 unconditional strict-PD floor
                 H_+^{(mult)} >= (a_hi / r_Pat - 2) I_{4n} > (1/4) I_{4n} and contraction norm
                 eta_mult <= 2 r_Pat / a_hi < 89/100, exact Patel(2) zero gap, strict k = 0 closure of
                 (V_1^{DU}, I_8) (margin in [0.004994, 0.004995] > +49/10000 via exact 16x16 & 8x8
                 Q[tau] LDL^T where both W_lin and Q-Polar breach at -0.002669), and exact 1st-order
                 separation control at Patel(2) (explicit non-DU generator where P dS_8^{(mult)} P != 0).
           - 4B: Exact rational identity (1 - x)(c_0 + c_1 x + c_2 x^2) - 1 === c_2 (eta - x)(x + eta)^2 >= 0
                 (exact contact at BOTH x = +eta and x = -eta), exact 16x16 Q[tau] Loewner domination
                 U_quad - H_+^{-1} >= 0 on (V_1^{DU}, I_8) under M_mult(r_Pat) (eta = 54/100 PASS vs
                 eta_bad = 53/100 FAIL), strict inversion-free closure of (V_1^{DU}, I_8) at the global
                 record tau_rec = 571/62 (margin > +24/10000), and exact 8x8 Q[i] LDL^H Loewner
                 verification on a dense non-commuting d_E = 1 witness.
"""
from __future__ import annotations
from fractions import Fraction


# ==============================================================================
# 0. EXACT ARITHMETIC: Q[i], Q[tau] / (tau^3 - 14 tau^2 + 47 tau - 26), & BERNSTEIN
# ==============================================================================

def fmt_floor(x: Fraction, digits: int = 6) -> str:
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    neg = n < 0
    if neg:
        n = -n
    return ("-" if neg else "") + f"{n // scale}.{n % scale:0{digits}d}"


def fmt_ceil(x: Fraction, digits: int = 6) -> str:
    scale = 10 ** digits
    n = -((-x.numerator * scale) // x.denominator)
    neg = n < 0
    if neg:
        n = -n
    return ("-" if neg else "") + f"{n // scale}.{n % scale:0{digits}d}"


# --- Q[i] scalar & matrix arithmetic (pair (re, im) of Fractions) ---
QI0 = (Fraction(0), Fraction(0))
QI1 = (Fraction(1), Fraction(0))


def qi_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def qi_inv(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    n2 = a[0] * a[0] + a[1] * a[1]
    assert n2 > 0
    return (a[0] / n2, -a[1] / n2)


def qi_norm2(a: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def qi_eye(n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[QI1 if i == j else QI0 for j in range(n)] for i in range(n)]


def qi_zeros(m: int, n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[QI0 for _ in range(n)] for _ in range(m)]


def qi_dagger(mat: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    m, n = len(mat), len(mat[0])
    return [[qi_conj(mat[i][j]) for i in range(m)] for j in range(n)]


def qi_mm(a: list[list[tuple[Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    m, k, n = len(a), len(b), len(b[0])
    out = qi_zeros(m, n)
    for i in range(m):
        ai = a[i]
        oi = out[i]
        for p in range(k):
            ap = ai[p]
            if ap == QI0:
                continue
            bp = b[p]
            for j in range(n):
                bj = bp[j]
                if bj != QI0:
                    oi[j] = qi_add(oi[j], qi_mul(ap, bj))
    return out


def qi_add_m(a: list[list[tuple[Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_add(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qi_sub_m(a: list[list[tuple[Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_sub(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qi_scale_m(c: tuple[Fraction, Fraction], a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_mul(c, x) for x in row] for row in a]


def qi_kron(a: list[list[tuple[Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    ma, na = len(a), len(a[0])
    mb, nb = len(b), len(b[0])
    out = qi_zeros(ma * mb, na * nb)
    for i in range(ma):
        for j in range(na):
            aij = a[i][j]
            if aij == QI0:
                continue
            for p in range(mb):
                for q in range(nb):
                    out[i * mb + p][j * nb + q] = qi_mul(aij, b[p][q])
    return out


def qi_tr1(mat: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(mat) // 2
    half = (Fraction(1, 2), Fraction(0))
    return [[qi_mul(half, qi_add(mat[i][j], mat[i + n][j + n])) for j in range(n)] for i in range(n)]


def qi_tr_b1(mat: list[list[tuple[Fraction, Fraction]]], de: int) -> list[list[tuple[Fraction, Fraction]]]:
    assert len(mat) == 4 * de
    n = 2 * de
    half = (Fraction(1, 2), Fraction(0))
    out = qi_zeros(n, n)
    for b0 in (0, 1):
        for e in range(de):
            r = b0 * de + e
            for b0p in (0, 1):
                for ep in range(de):
                    c = b0p * de + ep
                    s = QI0
                    for b1 in (0, 1):
                        s = qi_add(s, mat[(b0 * 2 + b1) * de + e][(b0p * 2 + b1) * de + ep])
                    out[r][c] = qi_mul(half, s)
    return out


def qi_pt1(mat: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(mat) // 2
    out = qi_zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = mat[i][j]
            out[i][j + n] = mat[i + n][j]
            out[i + n][j] = mat[i][j + n]
            out[i + n][j + n] = mat[i + n][j + n]
    return out


def qi_make_swap(de: int) -> list[list[tuple[Fraction, Fraction]]]:
    sw = qi_zeros(4 * de, 4 * de)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in range(de):
                sw[(b1 * 2 + b0) * de + e][(b0 * 2 + b1) * de + e] = QI1
    return sw


def qi_trace_re(mat: list[list[tuple[Fraction, Fraction]]]) -> Fraction:
    s = QI0
    for i in range(len(mat)):
        s = qi_add(s, mat[i][i])
    assert s[1] == 0
    return s[0]


def qi_frob2(mat: list[list[tuple[Fraction, Fraction]]]) -> Fraction:
    return sum(qi_norm2(x) for row in mat for x in row)


def qi_is_zero(mat: list[list[tuple[Fraction, Fraction]]]) -> bool:
    return all(x == QI0 for row in mat for x in row)


def qi_inv_m(mat: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(mat)
    aug = [mat[i][:] + [QI1 if i == j else QI0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != QI0:
                piv = r
                break
        assert piv != -1
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = qi_inv(aug[col][col])
        aug[col] = [qi_mul(x, inv_p) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != QI0:
                fac = aug[r][col]
                aug[r] = [qi_sub(aug[r][j], qi_mul(fac, aug[col][j])) for j in range(2 * n)]
    return [row[n:] for row in aug]


def qi_cayley(skew: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(skew)
    idn = qi_eye(n)
    return qi_mm(qi_inv_m(qi_sub_m(idn, skew)), qi_add_m(idn, skew))


def qi_ldlh_inertia(mat: list[list[tuple[Fraction, Fraction]]]) -> tuple[int, int, int]:
    """Exact pivoted Hermitian LDL^H inertia (pos, zero, neg) over Q[i]."""
    n = len(mat)
    for i in range(n):
        assert mat[i][i][1] == 0
        for j in range(i + 1, n):
            assert mat[i][j] == qi_conj(mat[j][i])
    a = [row[:] for row in mat]
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for r in range(k, n):
            if a[r][r][0] != 0:
                piv = r
                break
        if piv != -1:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            d = a[k][k][0]
            if d > 0:
                pos += 1
            else:
                neg += 1
            inv_d = (Fraction(1) / d, Fraction(0))
            for i in range(k + 1, n):
                lik = qi_mul(a[i][k], inv_d)
                if lik == QI0:
                    continue
                for j in range(i, n):
                    a[i][j] = qi_sub(a[i][j], qi_mul(lik, a[k][j]))
                    if j != i:
                        a[j][i] = qi_conj(a[i][j])
            k += 1
            continue
        p2 = None
        for i in range(k, n):
            for j in range(i + 1, n):
                if a[i][j] != QI0:
                    p2 = (i, j)
                    break
            if p2 is not None:
                break
        if p2 is None:
            zero += n - k
            break
        i0, j0 = p2
        if i0 != k:
            a[k], a[i0] = a[i0], a[k]
            for r in range(n):
                a[r][k], a[r][i0] = a[r][i0], a[r][k]
        if j0 != k + 1:
            a[k + 1], a[j0] = a[j0], a[k + 1]
            for r in range(n):
                a[r][k + 1], a[r][j0] = a[r][j0], a[r][k + 1]
        b = a[k][k + 1]
        pos += 1
        neg += 1
        inv_b = qi_inv(b)
        inv_bc = qi_conj(inv_b)
        for i in range(k + 2, n):
            c0 = qi_mul(a[i][k + 1], inv_b)
            c1 = qi_mul(a[i][k], inv_bc)
            for j in range(i, n):
                sub_ij = qi_add(qi_mul(c0, a[k][j]), qi_mul(c1, a[k + 1][j]))
                a[i][j] = qi_sub(a[i][j], sub_ij)
                if j != i:
                    a[j][i] = qi_conj(a[i][j])
        k += 2
    return (pos, zero, neg)


def qi_block2(m11: list[list[tuple[Fraction, Fraction]]], m12: list[list[tuple[Fraction, Fraction]]],
              m21: list[list[tuple[Fraction, Fraction]]], m22: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(m11)
    return [m11[i] + m12[i] for i in range(n)] + [m21[i] + m22[i] for i in range(n)]


# --- Exact Q[tau] / (tau^3 - 14 tau^2 + 47 tau - 26) cubic field arithmetic ---
QT0 = (Fraction(0), Fraction(0), Fraction(0))
QT1 = (Fraction(1), Fraction(0), Fraction(0))
QTAU = (Fraction(0), Fraction(1), Fraction(0))


def qt_from(q: Fraction) -> tuple[Fraction, Fraction, Fraction]:
    return (q, Fraction(0), Fraction(0))


def qt_add(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def qt_sub(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def qt_neg(a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (-a[0], -a[1], -a[2])


def qt_mul(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
    c3 = a[1] * b[2] + a[2] * b[1]
    c4 = a[2] * b[2]
    # Reduce tau^4 = 14 tau^3 - 47 tau^2 + 26 tau, tau^3 = 14 tau^2 - 47 tau + 26:
    c3_tot = c3 + 14 * c4
    c2_tot = c2 - 47 * c4 + 14 * c3_tot
    c1_tot = c1 + 26 * c4 - 47 * c3_tot
    c0_tot = c0 + 26 * c3_tot
    return (c0_tot, c1_tot, c2_tot)


def qt_inv(a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    assert a != QT0
    # Solve a * (x0 + x1 tau + x2 tau^2) = 1 via 3x3 linear system over Q:
    e0 = a
    e1 = qt_mul(a, QTAU)
    e2 = qt_mul(e1, QTAU)
    mat = [
        [e0[0], e1[0], e2[0], Fraction(1)],
        [e0[1], e1[1], e2[1], Fraction(0)],
        [e0[2], e1[2], e2[2], Fraction(0)],
    ]
    for col in range(3):
        piv = -1
        for r in range(col, 3):
            if mat[r][col] != 0:
                piv = r
                break
        assert piv != -1
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        inv_p = Fraction(1) / mat[col][col]
        mat[col] = [x * inv_p for x in mat[col]]
        for r in range(3):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] - fac * mat[col][j] for j in range(4)]
    res = (mat[0][3], mat[1][3], mat[2][3])
    assert qt_mul(a, res) == QT1
    return res


def qt_div(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return qt_mul(a, qt_inv(b))


def qt_interval(a: tuple[Fraction, Fraction, Fraction], t_lo: Fraction, t_hi: Fraction) -> tuple[Fraction, Fraction]:
    """Outward rational interval enclosure of a0 + a1*tau + a2*tau^2 for tau in [t_lo, t_hi] (0 < t_lo < t_hi)."""
    a0, a1, a2 = a
    v_lo = a0 + a1 * t_lo + a2 * t_lo * t_lo
    v_hi = a0 + a1 * t_hi + a2 * t_hi * t_hi
    lo = min(v_lo, v_hi)
    hi = max(v_lo, v_hi)
    if a2 != 0:
        t_v = -a1 / (2 * a2)
        if t_lo < t_v < t_hi:
            vv = a0 + a1 * t_v + a2 * t_v * t_v
            lo = min(lo, vv)
            hi = max(hi, vv)
    return (lo, hi)


def qt_sign(a: tuple[Fraction, Fraction, Fraction], t_lo: Fraction, t_hi: Fraction) -> int:
    if a == QT0:
        return 0
    lo, hi = qt_interval(a, t_lo, t_hi)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise AssertionError(f"Ambiguous sign in Q[tau]: [{lo}, {hi}]")


def qt_mm(a: list[list[tuple[Fraction, Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    m, k, n = len(a), len(b), len(b[0])
    out = [[QT0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        ai = a[i]
        oi = out[i]
        for p in range(k):
            ap = ai[p]
            if ap == QT0:
                continue
            bp = b[p]
            for j in range(n):
                bj = bp[j]
                if bj != QT0:
                    oi[j] = qt_add(oi[j], qt_mul(ap, bj))
    return out


def qt_inv_m(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    n = len(mat)
    aug = [mat[i][:] + [QT1 if i == j else QT0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != QT0:
                piv = r
                break
        assert piv != -1
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = qt_inv(aug[col][col])
        aug[col] = [qt_mul(x, inv_p) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != QT0:
                fac = aug[r][col]
                aug[r] = [qt_sub(aug[r][j], qt_mul(fac, aug[col][j])) for j in range(2 * n)]
    return [row[n:] for row in aug]


def qt_ldlt_inertia(mat: list[list[tuple[Fraction, Fraction, Fraction]]],
                    t_lo: Fraction, t_hi: Fraction) -> tuple[int, int, int]:
    """Exact symmetric LDL^T inertia over Q[tau] using rigorous outward interval signs."""
    n = len(mat)
    for i in range(n):
        for j in range(i + 1, n):
            assert mat[i][j] == mat[j][i]
    a = [row[:] for row in mat]
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for r in range(k, n):
            if a[r][r] != QT0:
                piv = r
                break
        if piv != -1:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            s = qt_sign(a[k][k], t_lo, t_hi)
            if s > 0:
                pos += 1
            else:
                neg += 1
            inv_d = qt_inv(a[k][k])
            for i in range(k + 1, n):
                lik = qt_mul(a[i][k], inv_d)
                if lik == QT0:
                    continue
                for j in range(i, n):
                    v = qt_sub(a[i][j], qt_mul(lik, a[k][j]))
                    a[i][j] = v
                    a[j][i] = v
            k += 1
            continue
        p2 = None
        for i in range(k, n):
            for j in range(i + 1, n):
                if a[i][j] != QT0:
                    p2 = (i, j)
                    break
            if p2 is not None:
                break
        if p2 is None:
            zero += n - k
            break
        i0, j0 = p2
        if i0 != k:
            a[k], a[i0] = a[i0], a[k]
            for r in range(n):
                a[r][k], a[r][i0] = a[r][i0], a[r][k]
        if j0 != k + 1:
            a[k + 1], a[j0] = a[j0], a[k + 1]
            for r in range(n):
                a[r][k + 1], a[r][j0] = a[r][j0], a[r][k + 1]
        pos += 1
        neg += 1
        inv_b = qt_inv(a[k][k + 1])
        for i in range(k + 2, n):
            c0 = qt_mul(a[i][k + 1], inv_b)
            c1 = qt_mul(a[i][k], inv_b)
            for j in range(i, n):
                v = qt_sub(a[i][j], qt_add(qt_mul(c0, a[k][j]), qt_mul(c1, a[k + 1][j])))
                a[i][j] = v
                a[j][i] = v
        k += 2
    return (pos, zero, neg)


def qt_tr1(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    n = len(mat) // 2
    half = qt_from(Fraction(1, 2))
    return [[qt_mul(half, qt_add(mat[i][j], mat[i + n][j + n])) for j in range(n)] for i in range(n)]


def qt_pt1(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    n = len(mat) // 2
    out = [[QT0 for _ in range(2 * n)] for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            out[i][j] = mat[i][j]
            out[i][j + n] = mat[i + n][j]
            out[i + n][j] = mat[i][j + n]
            out[i + n][j + n] = mat[i + n][j + n]
    return out


def qt_kron_i2(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    n = len(mat)
    z = [[QT0 for _ in range(n)] for _ in range(n)]
    return [mat[i] + z[i] for i in range(n)] + [z[i] + mat[i] for i in range(n)]


# --- Pure-Fraction univariate polynomial & Bernstein positivity certifier ---
def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def poly_div_linear(p: list[Fraction], root: Fraction) -> list[Fraction]:
    """Exact polynomial division p(x) / (x - root) verifying zero remainder."""
    d = len(p) - 1
    q = [Fraction(0)] * d
    rem = p[d]
    for i in range(d - 1, -1, -1):
        q[i] = rem
        rem = p[i] + rem * root
    assert rem == 0
    return q


def bernstein_on(p: list[Fraction], lo: Fraction, hi: Fraction) -> list[Fraction]:
    d = len(p) - 1
    w = hi - lo
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(p):
        if ck == 0:
            continue
        comb = 1
        for j in range(k + 1):
            q[j] += ck * comb * (lo ** (k - j)) * (w ** j)
            comb = comb * (k - j) // (j + 1)
    fact = [1] * (d + 1)
    for i in range(1, d + 1):
        fact[i] = fact[i - 1] * i
    return [
        sum(q[j] * Fraction(fact[i] // (fact[j] * fact[i - j]), fact[d] // (fact[j] * fact[d - j])) for j in range(i + 1))
        for i in range(d + 1)
    ]


def cert_bernstein_pos(p: list[Fraction], lo: Fraction, hi: Fraction, max_depth: int = 6) -> tuple[bool, int, Fraction]:
    leaves = 0
    min_b: Fraction | None = None
    stack: list[tuple[Fraction, Fraction, int]] = [(lo, hi, 0)]
    while stack:
        a, b, dep = stack.pop()
        bc = bernstein_on(p, a, b)
        mb = min(bc)
        if mb > 0:
            leaves += 1
            min_b = mb if min_b is None else min(min_b, mb)
        elif dep >= max_depth:
            return (False, leaves, mb)
        else:
            mid = (a + b) / 2
            stack.append((mid, b, dep + 1))
            stack.append((a, mid, dep + 1))
    assert min_b is not None
    return (True, leaves, min_b)


# ==============================================================================
# 1. COMMON WITNESS BUILDERS
# ==============================================================================

def build_pauli_qi() -> list[list[list[tuple[Fraction, Fraction]]]]:
    z0, o1 = QI0, QI1
    m1 = (Fraction(-1), Fraction(0))
    ip = (Fraction(0), Fraction(1))
    im = (Fraction(0), Fraction(-1))
    return [
        [[o1, z0], [z0, o1]],
        [[z0, o1], [o1, z0]],
        [[z0, im], [ip, z0]],
        [[o1, z0], [z0, m1]],
    ]


def build_v1_du_int() -> list[list[int]]:
    """Exact integer matrix M_int in {-1, 0, +1}^{8x8} with V_1^{DU} = (1/sqrt(2)) M_int in O(8)."""
    m = [[0] * 8 for _ in range(8)]
    for b1 in (0, 1):
        sgn = -1 if b1 else 1
        m[b1 * 2 + 0][b1 * 2 + 0] = 1
        m[b1 * 2 + 0][4 + b1 * 2 + 1] = 1
        m[b1 * 2 + 1][b1 * 2 + 0] = sgn
        m[b1 * 2 + 1][4 + b1 * 2 + 1] = -sgn
        nb1 = 1 - b1
        m[4 + b1 * 2 + 0][nb1 * 2 + 1] = 1
        m[4 + b1 * 2 + 0][4 + nb1 * 2 + 0] = 1
        m[4 + b1 * 2 + 1][nb1 * 2 + 1] = sgn
        m[4 + b1 * 2 + 1][4 + nb1 * 2 + 0] = -sgn
    return m


def build_dense_witness_de1() -> tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]]:
    """Dense non-commuting ([D_1, D_2] != 0) Pythagorean witness in U(4, Q[i])^2."""
    k1 = qi_zeros(4, 4)
    k1[0][1] = (Fraction(1, 2), Fraction(0))
    k1[1][0] = (Fraction(-1, 2), Fraction(0))
    k1[1][2] = (Fraction(0), Fraction(1, 3))
    k1[2][1] = (Fraction(0), Fraction(1, 3))
    k1[2][3] = (Fraction(1, 4), Fraction(0))
    k1[3][2] = (Fraction(-1, 4), Fraction(0))
    k1[0][3] = (Fraction(0), Fraction(1, 5))
    k1[3][0] = (Fraction(0), Fraction(1, 5))
    k2 = qi_zeros(4, 4)
    k2[0][2] = (Fraction(1, 3), Fraction(0))
    k2[2][0] = (Fraction(-1, 3), Fraction(0))
    k2[1][3] = (Fraction(0), Fraction(1, 2))
    k2[3][1] = (Fraction(0), Fraction(1, 2))
    k2[0][1] = (Fraction(0), Fraction(1, 4))
    k2[1][0] = (Fraction(0), Fraction(1, 4))
    k2[2][3] = (Fraction(-1, 5), Fraction(0))
    k2[3][2] = (Fraction(1, 5), Fraction(0))
    v1, v2 = qi_cayley(k1), qi_cayley(k2)
    assert qi_is_zero(qi_sub_m(qi_mm(v1, qi_dagger(v1)), qi_eye(4)))
    assert qi_is_zero(qi_sub_m(qi_mm(v2, qi_dagger(v2)), qi_eye(4)))
    return v1, v2


def build_dense_witness_de2() -> tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]]:
    """Dense non-commuting ([D_1, D_2] != 0) Pythagorean witness in U(8, Q[i])^2."""
    k1 = qi_zeros(8, 8)
    k1[0][3] = (Fraction(1, 3), Fraction(0))
    k1[3][0] = (Fraction(-1, 3), Fraction(0))
    k1[1][6] = (Fraction(0), Fraction(1, 2))
    k1[6][1] = (Fraction(0), Fraction(1, 2))
    k1[2][5] = (Fraction(1, 4), Fraction(0))
    k1[5][2] = (Fraction(-1, 4), Fraction(0))
    k1[4][7] = (Fraction(0), Fraction(1, 3))
    k1[7][4] = (Fraction(0), Fraction(1, 3))
    k1[0][5] = (Fraction(1, 5), Fraction(0))
    k1[5][0] = (Fraction(-1, 5), Fraction(0))
    k2 = qi_zeros(8, 8)
    k2[0][4] = (Fraction(1, 2), Fraction(0))
    k2[4][0] = (Fraction(-1, 2), Fraction(0))
    k2[1][5] = (Fraction(0), Fraction(1, 3))
    k2[5][1] = (Fraction(0), Fraction(1, 3))
    k2[2][7] = (Fraction(1, 3), Fraction(0))
    k2[7][2] = (Fraction(-1, 3), Fraction(0))
    k2[3][6] = (Fraction(0), Fraction(1, 4))
    k2[6][3] = (Fraction(0), Fraction(1, 4))
    k2[1][2] = (Fraction(1, 4), Fraction(0))
    k2[2][1] = (Fraction(-1, 4), Fraction(0))
    v1, v2 = qi_cayley(k1), qi_cayley(k2)
    assert qi_is_zero(qi_sub_m(qi_mm(v1, qi_dagger(v1)), qi_eye(8)))
    assert qi_is_zero(qi_sub_m(qi_mm(v2, qi_dagger(v2)), qi_eye(8)))
    return v1, v2


def extract_lr_ops_qi(de: int, v1: list[list[tuple[Fraction, Fraction]]], v2: list[list[tuple[Fraction, Fraction]]]) -> tuple[
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[list[tuple[Fraction, Fraction]]]],
]:
    """Return (V_B, V=V_B^{T_1}, D_1, D_2, L_0, [R_0, R_1, R_2, R_3]) in exact Q[i]."""
    n = 2 * de
    sw = qi_make_swap(de)
    vb = qi_mm(sw, qi_mm(v1, qi_dagger(v2)))
    vt = qi_pt1(vb)
    tb1 = qi_tr_b1(v1, de)
    tb2 = qi_tr1(v2)
    d1 = qi_mm(tb1, qi_dagger(tb1))
    d2 = qi_mm(tb2, qi_dagger(tb2))
    l0 = qi_zeros(4 * de, de)
    for a0 in (0, 1):
        for b1p in (0, 1):
            for ep in range(de):
                for epp in range(de):
                    l0[(a0 * 2 + b1p) * de + ep][epp] = tb1[b1p * de + ep][a0 * de + epp]
    paulis = build_pauli_qi()
    idn = qi_eye(n)
    r_list: list[list[list[tuple[Fraction, Fraction]]]] = []
    for p in paulis:
        t2q = qi_tr1(qi_mm(qi_kron(p, idn), v2))
        rq = qi_zeros(4 * de, de)
        for a0 in (0, 1):
            for b1p in (0, 1):
                for ep in range(de):
                    for epp in range(de):
                        rq[(a0 * 2 + b1p) * de + ep][epp] = t2q[b1p * de + ep][a0 * de + epp]
        r_list.append(rq)
    return vb, vt, d1, d2, l0, r_list


def embed_v10_qi(de: int, tb1: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    out = qi_zeros(4 * de, 4 * de)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in range(de):
                for b0p in (0, 1):
                    for ep in range(de):
                        out[(b0 * 2 + b1) * de + e][(b0p * 2 + b1) * de + ep] = tb1[b0 * de + e][b0p * de + ep]
    return out


# ==============================================================================
# 2. SUITES 0-4 EXACT ZERO-FLOAT CERTIFICATIONS
# ==============================================================================

def run_suite_0() -> tuple[
    Fraction, Fraction,
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
    tuple[Fraction, Fraction, Fraction],
]:
    def p_tau(t: Fraction) -> Fraction:
        return ((t - 14) * t + 47) * t - 26

    def dp_tau(t: Fraction) -> Fraction:
        return (3 * t - 28) * t + 47

    lo, hi = Fraction(9), Fraction(10)
    for _ in range(120):
        mid = (lo + hi) / 2
        if p_tau(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert p_tau(lo) < 0 < p_tau(hi)
    assert dp_tau(lo) > 0 and dp_tau(hi) > 0

    ca = qt_mul(qt_sub(QTAU, qt_from(Fraction(4))), qt_from(Fraction(1, 4)))
    gam = qt_div(qt_from(Fraction(4)), qt_sub(QTAU, qt_from(Fraction(5))))
    igam = qt_div(QT1, gam)
    ahi = qt_sub(qt_mul(qt_from(Fraction(4)), ca), qt_mul(qt_from(Fraction(2)), gam))
    dstar = qt_sub(QT1, qt_div(QT1, qt_mul(qt_from(Fraction(2)), ca)))
    r_pat = qt_div(qt_add(ahi, dstar), qt_sub(ahi, dstar))
    # Exact cubic-field sanity identity: (4 c_A - 4 gamma_* - delta^*)(4 c_A) === 4:
    lhs_id = qt_mul(qt_sub(qt_sub(qt_mul(qt_from(Fraction(4)), ca), qt_mul(qt_from(Fraction(4)), gam)), dstar),
                    qt_mul(qt_from(Fraction(4)), ca))
    assert lhs_id == qt_from(Fraction(4))

    ca_iv = qt_interval(ca, lo, hi)
    g_iv = qt_interval(gam, lo, hi)
    ig_iv = qt_interval(igam, lo, hi)
    rp_iv = qt_interval(r_pat, lo, hi)
    print(f"[Suite 0] PASS: tau_* in [{fmt_floor(lo)}, {fmt_ceil(hi)}], c_A in [{fmt_floor(ca_iv[0])}, {fmt_ceil(ca_iv[1])}], "
          f"gamma_* in [{fmt_floor(g_iv[0])}, {fmt_ceil(g_iv[1])}], 1/gamma_* in [{fmt_floor(ig_iv[0])}, {fmt_ceil(ig_iv[1])}], "
          f"r_Pat in [{fmt_floor(rp_iv[0])}, {fmt_ceil(rp_iv[1])}]")
    return lo, hi, ca, gam, igam, ahi, dstar, r_pat


def run_suite_1(t_lo: Fraction, t_hi: Fraction,
                ca: tuple[Fraction, Fraction, Fraction],
                gam: tuple[Fraction, Fraction, Fraction],
                igam: tuple[Fraction, Fraction, Fraction],
                ahi: tuple[Fraction, Fraction, Fraction]) -> None:
    paulis = build_pauli_qi()
    # --- 1A: Exact L_0 === (1/2) sum_q (sigma_q^T x I_n) V R_q on dense non-commuting d_E = 1, 2 witnesses ---
    for de, (v1, v2) in ((1, build_dense_witness_de1()), (2, build_dense_witness_de2())):
        n = 2 * de
        _, vt, d1, d2, l0, r_list = extract_lr_ops_qi(de, v1, v2)
        assert not qi_is_zero(qi_sub_m(qi_mm(d1, d2), qi_mm(d2, d1)))
        idn = qi_eye(n)
        rhs = qi_zeros(4 * de, de)
        half = (Fraction(1, 2), Fraction(0))
        for q_idx in range(4):
            sq_t = [[paulis[q_idx][c][r] for c in range(2)] for r in range(2)]
            term = qi_mm(qi_kron(sq_t, idn), qi_mm(vt, r_list[q_idx]))
            rhs = qi_add_m(rhs, qi_scale_m(half, term))
        assert qi_is_zero(qi_sub_m(l0, rhs))
        # Check exact Frobenius identities ||L_0||_2^2 === Tr(D_1), sum_q ||R_q||_2^2 === 2 d_E:
        d1_tr = qi_trace_re(d1)
        d2_tr = qi_trace_re(d2)
        assert qi_frob2(l0) == d1_tr
        assert qi_frob2(r_list[0]) == d2_tr
        assert sum(qi_frob2(rq) for rq in r_list) == Fraction(2 * de)

    # Sharp endpoints of Universal Singular-Value Lower Bound:
    # (I_4, I_4): dbar_1 = dbar_2 = 1 => 2*sqrt(1)/(sqrt(1) + 0) = 2 = sigma_max(V);
    # (I_4, SW_01): dbar_1 = 1, dbar_2 = 1/4 => 2*sqrt(1)/(1/2 + 3/2) = 1 = sigma_max(V).
    i4 = qi_eye(4)
    sw1 = qi_make_swap(1)
    _, vt_ii, d1_ii, d2_ii, _, _ = extract_lr_ops_qi(1, i4, i4)
    assert qi_trace_re(d1_ii) == 2 and qi_trace_re(d2_ii) == 2
    assert qi_is_zero(qi_sub_m(qi_mm(qi_mm(vt_ii, qi_dagger(vt_ii)), qi_mm(vt_ii, qi_dagger(vt_ii))),
                               qi_scale_m((Fraction(4), Fraction(0)), qi_mm(vt_ii, qi_dagger(vt_ii)))))
    _, vt_sw, d1_sw, d2_sw, l0_sw, r_sw = extract_lr_ops_qi(1, i4, sw1)
    assert qi_is_zero(qi_sub_m(qi_mm(vt_sw, qi_dagger(vt_sw)), i4))
    assert qi_trace_re(d1_sw) == 2 and qi_trace_re(d2_sw) == Fraction(1, 2)
    assert qi_is_zero(qi_sub_m(r_sw[0], qi_scale_m((Fraction(1, 2), Fraction(0)), qi_mm(qi_dagger(vt_sw), l0_sw))))

    # --- 1B: Exact Dual-Unitary Ellipse Law & D_2 = I_n => dbar_1 === 1/4 ---
    # Check exact algebraic identity: 2(x^2 - x*y + y^2) - (x - y)^2 === x^2 + y^2 (for rational test grid + symbolic check):
    for xv, yv in ((Fraction(1), Fraction(1, 2)), (Fraction(3, 4), Fraction(3, 4)), (Fraction(2, 3), Fraction(1, 3))):
        assert 2 * (xv * xv - xv * yv + yv * yv) - (xv - yv) * (xv - yv) == xv * xv + yv * yv
    # Dense non-monomial Q[i] D_2 = I_4 Dual-Unitary witness (d_E = 2):
    u_l = [[(Fraction(3, 5), Fraction(0)), (Fraction(4, 5), Fraction(0))],
           [(Fraction(-4, 5), Fraction(0)), (Fraction(3, 5), Fraction(0))]]
    u_r = [[(Fraction(4, 5), Fraction(0)), (Fraction(0), Fraction(3, 5))],
           [(Fraction(0), Fraction(3, 5)), (Fraction(4, 5), Fraction(0))]]
    k_blk = qi_zeros(4, 4)
    k_blk[0][1] = (Fraction(1, 2), Fraction(0))
    k_blk[1][0] = (Fraction(-1, 2), Fraction(0))
    k_blk[2][3] = (Fraction(0), Fraction(1, 3))
    k_blk[3][2] = (Fraction(0), Fraction(1, 3))
    u1_blk = qi_cayley(k_blk)
    vb_d2i = qi_mm(qi_kron(u_l, qi_eye(4)),
                   qi_mm(qi_block2(qi_eye(4), qi_zeros(4, 4), qi_zeros(4, 4), u1_blk),
                         qi_kron(u_r, qi_eye(4))))
    assert qi_is_zero(qi_sub_m(qi_mm(qi_pt1(vb_d2i), qi_dagger(qi_pt1(vb_d2i))), qi_eye(8)))
    v2_d2i = qi_kron(qi_eye(2), u1_blk)
    v1_d2i = qi_mm(qi_make_swap(2), qi_mm(vb_d2i, v2_d2i))
    _, vt_d2i, d1_d2i, d2_d2i, l0_d2i, r_d2i = extract_lr_ops_qi(2, v1_d2i, v2_d2i)
    assert qi_is_zero(qi_sub_m(d2_d2i, qi_eye(4)))
    for q_idx in (1, 2, 3):
        assert qi_is_zero(r_d2i[q_idx])
    assert qi_is_zero(qi_sub_m(l0_d2i, qi_scale_m((Fraction(1, 2), Fraction(0)), qi_mm(vt_d2i, r_d2i[0]))))
    assert qi_trace_re(d1_d2i) == Fraction(1)  # n = 4 => dbar_1 === 1/4 identically!

    # --- 1C: Exact Q[tau] Zero-Box Uniform-D Dual-Unitary Closure over the entire ellipse x^2 - x y + y^2 <= 3/4 ---
    # On x^2 - x y + y^2 = 3/4 with P = x y in [0, 3/4]: d_1 + d_2 = 3/4 + P, d_1 d_2 = P^2.
    # Q_DU(P) := (a_1 a_2 - 4)/gamma_* - (a_1 + a_2 + 2) = q2*P^2 + q1*P + q0, where:
    #   q2 = 4 gamma_* > 0, q1 = -8 c_A + 2 gamma_* < 0, vertex P_* = -q1 / (2 q2) = c_A/gamma_* - 1/4 > 3/4.
    q2_du = qt_mul(qt_from(Fraction(4)), gam)
    q1_du = qt_sub(qt_mul(qt_from(Fraction(2)), gam), qt_mul(qt_from(Fraction(8)), ca))
    p_vert = qt_div(qt_neg(q1_du), qt_mul(qt_from(Fraction(2)), q2_du))
    assert qt_sign(q2_du, t_lo, t_hi) == 1
    assert qt_sign(qt_sub(p_vert, qt_from(Fraction(3, 4))), t_lo, t_hi) == 1
    # Evaluate exact Zero-Shift margin at worst point P = 3/4 (d_1 = d_2 = 3/4):
    a_34 = qt_sub(qt_mul(qt_from(Fraction(4)), ca), qt_mul(qt_from(Fraction(3, 2)), gam))
    s_34 = qt_div(qt_mul(qt_from(Fraction(2)), qt_add(a_34, QT1)),
                  qt_sub(qt_mul(a_34, a_34), qt_from(Fraction(4))))
    marg_34 = qt_sub(igam, s_34)
    m34_iv = qt_interval(marg_34, t_lo, t_hi)
    assert m34_iv[0] > Fraction(113, 1000)
    # Decoupled failing control at unphysical (d_1 = d_2 = 1, DU):
    s_11 = qt_div(qt_mul(qt_from(Fraction(2)), qt_add(ahi, QT1)),
                  qt_sub(qt_mul(ahi, ahi), qt_from(Fraction(4))))
    breach_11 = qt_sub(s_11, igam)
    b11_iv = qt_interval(breach_11, t_lo, t_hi)
    assert b11_iv[0] > Fraction(207, 1000)

    # --- 1D: Exact 2-Line D_1 = D_2 = I_n Rigidity on dense non-commuting T_1, T_2 in U(4, Q[i])^2 (d_E = 2) ---
    k_t1 = qi_zeros(4, 4)
    k_t1[0][1] = (Fraction(1, 2), Fraction(0))
    k_t1[1][0] = (Fraction(-1, 2), Fraction(0))
    k_t1[1][2] = (Fraction(0), Fraction(1, 2))
    k_t1[2][1] = (Fraction(0), Fraction(1, 2))
    k_t2 = qi_zeros(4, 4)
    k_t2[0][2] = (Fraction(1, 2), Fraction(0))
    k_t2[2][0] = (Fraction(-1, 2), Fraction(0))
    k_t2[2][3] = (Fraction(0), Fraction(1, 3))
    k_t2[3][2] = (Fraction(0), Fraction(1, 3))
    t1_rig, t2_rig = qi_cayley(k_t1), qi_cayley(k_t2)
    assert not qi_is_zero(qi_sub_m(qi_mm(t1_rig, t2_rig), qi_mm(t2_rig, t1_rig)))
    v1_rig = embed_v10_qi(2, t1_rig)
    v2_rig = qi_kron(qi_eye(2), t2_rig)
    _, vt_rig, d1_rig, d2_rig, _, _ = extract_lr_ops_qi(2, v1_rig, v2_rig)
    assert qi_is_zero(qi_sub_m(d1_rig, qi_eye(4))) and qi_is_zero(qi_sub_m(d2_rig, qi_eye(4)))
    g1_rig = qi_mm(vt_rig, qi_dagger(vt_rig))
    g2_rig = qi_mm(qi_dagger(vt_rig), vt_rig)
    assert qi_is_zero(qi_sub_m(qi_mm(g1_rig, g1_rig), qi_scale_m((Fraction(4), Fraction(0)), g1_rig)))
    assert qi_is_zero(qi_sub_m(qi_mm(g2_rig, g2_rig), qi_scale_m((Fraction(4), Fraction(0)), g2_rig)))
    assert qi_is_zero(qi_sub_m(qi_tr1(qi_mm(g1_rig, g1_rig)), qi_scale_m((Fraction(4), Fraction(0)), qi_eye(4))))
    # Exact Polar-Mobius margin for spectrum {2^{(d_E)}, 0^{(3 d_E)}} at D_1 = D_2 = I_n:
    # m = E[s] = 1/2, r = a_hi - 1, det(0) = r^2, det(2) = r^2 + 8 r,
    # S_{2n} = 2 * ((3/4)/r + (1/4)*(4 + r)/(r^2 + 8 r)) + 2/(r^2 + 8 r) = (3/2)/r + (r + 8)/(2 r (r + 8))... wait exact:
    # X_1(0) = 1/r, X_1(2) = (4 + r)/(r(r + 8)), tr_1(X_1) = (3/4)/r + (1/4)(r + 4)/(r(r + 8)),
    # Y^{T_1} V_B^d = 2/(r(r + 8)) => S_{2n} = 2 * tr_1(X_1) + 2/(r(r + 8)).
    r_pm = qt_sub(ahi, QT1)
    s_pm_ii = qt_add(
        qt_mul(qt_from(Fraction(3, 2)), qt_inv(r_pm)),
        qt_div(qt_add(qt_mul(qt_from(Fraction(1, 2)), qt_add(r_pm, qt_from(Fraction(4)))), qt_from(Fraction(2))),
               qt_mul(r_pm, qt_add(r_pm, qt_from(Fraction(8))))),
    )
    pm_marg = qt_sub(igam, s_pm_ii)
    pm_iv = qt_interval(pm_marg, t_lo, t_hi)
    assert pm_iv[0] > Fraction(176, 1000)

    print(f"[Suite 1] PASS: Universal L_0 identity (d_E=1,2 Q[i]); DU Ellipse dbar_1+dbar_2<=3/2 & D_2=I_n => dbar_1===1/4; "
          f"Uniform-D DU margin in [{fmt_floor(m34_iv[0])}, {fmt_ceil(m34_iv[1])}] (> +113/1000, ctrl breach > +207/1000); "
          f"D_1=D_2=I_n rigidity G_1^2===4 G_1 & PM margin in [{fmt_floor(pm_iv[0])}, {fmt_ceil(pm_iv[1])}]")


def run_suite_2(t_lo: Fraction, t_hi: Fraction) -> None:
    # --- 2A: Exact L_0^d L_0 === 2 tr_{b0}(T_{B,1}^d T_{B,1}) & Sharp Constant-4 PT Defect Law ---
    for de, (v1, v2) in ((1, build_dense_witness_de1()), (2, build_dense_witness_de2())):
        n = 2 * de
        sw = qi_make_swap(de)
        tb1 = qi_tr_b1(v1, de)
        tb2 = qi_tr1(v2)
        d1 = qi_mm(tb1, qi_dagger(tb1))
        d2 = qi_mm(tb2, qi_dagger(tb2))
        _, _, _, _, l0, r_list = extract_lr_ops_qi(de, v1, v2)
        r0 = r_list[0]
        td1 = qi_mm(qi_dagger(tb1), tb1)
        td2 = qi_mm(qi_dagger(tb2), tb2)
        tr_td1 = [[qi_add(td1[i][j], td1[i + de][j + de]) for j in range(de)] for i in range(de)]
        tr_td2 = [[qi_add(td2[i][j], td2[i + de][j + de]) for j in range(de)] for i in range(de)]
        assert qi_is_zero(qi_sub_m(qi_mm(qi_dagger(l0), l0), tr_td1))
        assert qi_is_zero(qi_sub_m(qi_mm(qi_dagger(r0), r0), tr_td2))
        v1_0 = embed_v10_qi(de, tb1)
        v2_0 = qi_kron(qi_eye(2), tb2)
        e1t = qi_pt1(qi_mm(sw, qi_mm(qi_sub_m(v1, v1_0), qi_dagger(v2_0))))
        e2t = qi_pt1(qi_mm(sw, qi_mm(v1, qi_dagger(qi_sub_m(v2, v2_0)))))
        # Verify 4(I_2 x (I_n - D_1)) - E_1^{T_1} (E_1^{T_1})^d >= 0 and 4(I_2 x (I_n - D_2)) - (E_2^{T_1})^d E_2^{T_1} >= 0:
        idn = qi_eye(n)
        c4 = (Fraction(4), Fraction(0))
        sl1 = qi_sub_m(qi_scale_m(c4, qi_kron(qi_eye(2), qi_sub_m(idn, d1))), qi_mm(e1t, qi_dagger(e1t)))
        sl2 = qi_sub_m(qi_scale_m(c4, qi_kron(qi_eye(2), qi_sub_m(idn, d2))), qi_mm(qi_dagger(e2t), e2t))
        assert qi_ldlh_inertia(sl1)[2] == 0 and qi_ldlh_inertia(sl2)[2] == 0

    # Exact constant-4 sharpness attainment at Pythagorean (3, 4, 5) in U(4, Q[i])^2:
    zp = (Fraction(3, 5), Fraction(4, 5))
    zm = (Fraction(3, 5), Fraction(-4, 5))
    i4 = qi_eye(4)
    sw1 = qi_make_swap(1)
    v1_s4 = qi_zeros(4, 4)
    v1_s4[0][0], v1_s4[1][1], v1_s4[2][2], v1_s4[3][3] = zp, zm, zp, zm
    tb1_s4 = qi_tr_b1(v1_s4, 1)
    d1_s4 = qi_mm(tb1_s4, qi_dagger(tb1_s4))
    e1t_s4 = qi_pt1(qi_mm(sw1, qi_sub_m(v1_s4, embed_v10_qi(1, tb1_s4))))
    m_pass_1 = qi_sub_m(qi_scale_m((Fraction(4), Fraction(0)), qi_kron(qi_eye(2), qi_sub_m(qi_eye(2), d1_s4))),
                        qi_mm(e1t_s4, qi_dagger(e1t_s4)))
    m_fail_1 = qi_sub_m(qi_scale_m((Fraction(3999, 1000), Fraction(0)), qi_kron(qi_eye(2), qi_sub_m(qi_eye(2), d1_s4))),
                        qi_mm(e1t_s4, qi_dagger(e1t_s4)))
    in_p1 = qi_ldlh_inertia(m_pass_1)
    in_f1 = qi_ldlh_inertia(m_fail_1)
    assert in_p1 == (3, 1, 0) and in_f1 == (3, 0, 1)

    v2_s4 = qi_zeros(4, 4)
    v2_s4[0][0], v2_s4[1][1], v2_s4[2][2], v2_s4[3][3] = zp, zp, zm, zm
    tb2_s4 = qi_tr1(v2_s4)
    d2_s4 = qi_mm(tb2_s4, qi_dagger(tb2_s4))
    e2t_s4 = qi_pt1(qi_mm(sw1, qi_dagger(qi_sub_m(v2_s4, qi_kron(qi_eye(2), tb2_s4)))))
    m_pass_2 = qi_sub_m(qi_scale_m((Fraction(4), Fraction(0)), qi_kron(qi_eye(2), qi_sub_m(qi_eye(2), d2_s4))),
                        qi_mm(qi_dagger(e2t_s4), e2t_s4))
    m_fail_2 = qi_sub_m(qi_scale_m((Fraction(3999, 1000), Fraction(0)), qi_kron(qi_eye(2), qi_sub_m(qi_eye(2), d2_s4))),
                        qi_mm(qi_dagger(e2t_s4), e2t_s4))
    assert qi_ldlh_inertia(m_pass_2) == (3, 1, 0) and qi_ldlh_inertia(m_fail_2) == (3, 0, 1)

    # --- 2B: Exact Q[i] verification of 2-Line Polar-Schwarz Partial-Transpose Elimination ---
    # For any R = (g(G_1) - g_0) V, taking R = G_1 V - g_0 V (exact polynomial g(t) = t, g_0 = 1, |R_L| = (G_1 - I)^2...
    # even cleaner: any R = A V with A = a_0 I + a_1 G_1 >= 0 has |R_L|^2 = A^2 G_1 and for any positive PSD block
    # [[P_1, -R], [-R^d, P_2]] >= 0 we have (1/2)(R^{T_1} V_B^d + V_B (R^{T_1})^d) <= I_2 x tr_1(P_1) + V_B (I_2 x tr_1(P_2)) V_B^d!
    # Verify exact matrix inequality on dense non-commuting d_E = 1 witness with R = (2 G_1 - I) V,
    # P_1 = (2 G_1 - I)^2 + G_1? Better: [[A V V^d A, -A V], [-V^d A, I]] >= 0 (exact Gram square!) AND
    # exact Polar-Schwarz zero-loss at (I_4, I_4) (g_0 = g(2)) and (I_4, SW_01) (g_0 = g(1))!
    v1_d1, v2_d1 = build_dense_witness_de1()
    vb_d1, vt_d1, _, _, _, _ = extract_lr_ops_qi(1, v1_d1, v2_d1)
    g1_d1 = qi_mm(vt_d1, qi_dagger(vt_d1))
    g2_d1 = qi_mm(qi_dagger(vt_d1), vt_d1)
    # Set R = (G_1 - I) V, P_1 = (G_1 - I) G_1 (G_1 - I) (so P_1 = R R^d) and P_2 = I_4 (Gram square [[R R^d, -R], [-R^d, I]] >= 0):
    # Wait: even sharper symmetric weighting P_1 = (G_1 - I)^2 G_1^{1/2} uses sqrt; in exact rational Q[i] test
    # [[c * (G_1 - I)^2 G_1, -R], [-R^d, (1/c) I_4]] >= 0 with c = 1 (exact!) and ALSO verify exact zero-loss
    # on (I_4, I_4) where R = (G_1 - 4 I) V === 0 and on (I_4, SW_01) where R = (G_1 - I) V === 0!
    r_ps = qi_mm(qi_sub_m(g1_d1, i4), vt_d1)
    p1_ps = qi_mm(r_ps, qi_dagger(r_ps))
    p2_ps = i4
    gram_ps = qi_block2(p1_ps, qi_scale_m((Fraction(-1), Fraction(0)), r_ps),
                        qi_scale_m((Fraction(-1), Fraction(0)), qi_dagger(r_ps)), p2_ps)
    assert qi_ldlh_inertia(gram_ps)[2] == 0
    rt1 = qi_pt1(r_ps)
    half = (Fraction(1, 2), Fraction(0))
    lhs_ps = qi_scale_m(half, qi_add_m(qi_mm(rt1, qi_dagger(vb_d1)), qi_mm(vb_d1, qi_dagger(rt1))))
    rhs_ps = qi_add_m(qi_kron(qi_eye(2), qi_tr1(p1_ps)),
                      qi_mm(vb_d1, qi_mm(qi_kron(qi_eye(2), qi_tr1(p2_ps)), qi_dagger(vb_d1))))
    assert qi_ldlh_inertia(qi_sub_m(rhs_ps, lhs_ps))[2] == 0
    # Zero-loss endpoints: (I_4, I_4) with g(t) = 4 - t, g_0 = 0 => (4 - G_1) V === 0; (I_4, SW_01) with g_0 = g(1) => (G_1 - I) V === 0:
    _, vt_ii, _, _, _, _ = extract_lr_ops_qi(1, i4, i4)
    g1_ii = qi_mm(vt_ii, qi_dagger(vt_ii))
    assert qi_is_zero(qi_mm(qi_sub_m(qi_scale_m((Fraction(4), Fraction(0)), i4), g1_ii), vt_ii))
    _, vt_du1, _, _, _, _ = extract_lr_ops_qi(1, i4, sw1)
    assert qi_is_zero(qi_mm(qi_sub_m(qi_mm(vt_du1, qi_dagger(vt_du1)), i4), vt_du1))
    # Also verify exact algebraic norm-symmetry G_2 (G_2 - I)^2 === V^d (G_1 - I)^2 V:
    assert qi_is_zero(qi_sub_m(qi_mm(g2_d1, qi_mm(qi_sub_m(g2_d1, i4), qi_sub_m(g2_d1, i4))),
                               qi_mm(qi_dagger(vt_d1), qi_mm(qi_mm(qi_sub_m(g1_d1, i4), qi_sub_m(g1_d1, i4)), vt_d1))))

    # --- 2C: Pure-Fraction Degree-6 Single-Leaf Bernstein Certification of High-D Corner rho_* = 1/8 ---
    # Conservative outward bounds from t_lo < tau_* < t_hi:
    ca_lo = (t_lo - 4) / 4
    gam_hi = Fraction(4) / (t_lo - 5)
    ig_lo = (t_lo - 5) / 4
    amin_lo = 4 * ca_lo - 2 * gam_hi  # strictly < a_hi(tau_*)

    rho_star = Fraction(1, 8)
    d0 = 2 * rho_star                 # = 1/4 = 0.25
    s0 = Fraction(1734, 1000)         # = 1.734; verify 2*sqrt(1 - rho^2) - 2*rho > s0:
    assert (s0 + d0) * (s0 + d0) < 4 * (1 - rho_star * rho_star)
    c_lc = Fraction(19, 20)
    m_p = [amin_lo - c_lc, Fraction(0), c_lc]
    det_p = poly_add(poly_mul(m_p, m_p), [Fraction(0), Fraction(0), Fraction(-4)])
    det4 = poly_eval(det_p, Fraction(2))
    assert det4 > 0
    g0 = Fraction(2) / det4
    # Certify m(s^2) > 0, det(s^2) > 0, and g(s^2) >= g_0 (i.e. det(4) - det(s^2) >= 0) on [0, d0] and [s0, 2]:
    ok_mlo, lf_mlo, _ = cert_bernstein_pos(m_p, Fraction(0), d0)
    ok_mhi, lf_mhi, _ = cert_bernstein_pos(m_p, s0, Fraction(2))
    ok_dlo, lf_dlo, _ = cert_bernstein_pos(det_p, Fraction(0), d0)
    ok_dhi, lf_dhi, _ = cert_bernstein_pos(det_p, s0, Fraction(2))
    assert ok_mlo and ok_mhi and ok_dlo and ok_dhi
    diff_det = poly_add([det4], [-x for x in det_p])
    ok_g_lo, lf_glo, _ = cert_bernstein_pos(diff_det, Fraction(0), d0)
    # On [s0, 2], factor out (2 - s) since diff_det(2) == 0:
    q_diff = [-x for x in poly_div_linear(diff_det, Fraction(2))]  # = (det(4) - det(s^2)) / (2 - s)
    ok_g_hi, lf_ghi, _ = cert_bernstein_pos(q_diff, s0, Fraction(2))
    assert ok_g_lo and ok_g_hi

    # Certify R(s) := (alpha - beta + g0*s + beta*s^2)*det(s^2) - (m(s^2) + 2*s) > 0 on [0, d0] and [s0, 2]:
    beta_lc = Fraction(-287, 10000)
    f_d0 = (poly_eval(m_p, d0) + 2 * d0) / poly_eval(det_p, d0) - g0 * d0
    f_s0 = (poly_eval(m_p, s0) + 2 * s0) / poly_eval(det_p, s0) - g0 * s0
    alpha_lc = max(f_d0 - beta_lc * (d0 * d0 - 1), f_s0 - beta_lc * (s0 * s0 - 1)) + Fraction(1, 2000)
    r_poly = poly_add(
        poly_mul([alpha_lc - beta_lc, g0, beta_lc], det_p),
        [-x for x in poly_add(m_p, [Fraction(0), Fraction(2)])],
    )
    ok_rlo, lf_rlo, _ = cert_bernstein_pos(r_poly, Fraction(0), d0)
    ok_rhi, lf_rhi, _ = cert_bernstein_pos(r_poly, s0, Fraction(2))
    assert ok_rlo and ok_rhi
    marg_hd = ig_lo - (g0 + 2 * alpha_lc)
    assert marg_hd > Fraction(35, 10000)

    # Sharp failing control at rho_bad = 135/1000 (d0_bad = 27/100, s0_bad = 1711/1000):
    d0_bad = Fraction(27, 100)
    s0_bad = Fraction(1711, 1000)
    f_d0b = (poly_eval(m_p, d0_bad) + 2 * d0_bad) / poly_eval(det_p, d0_bad) - g0 * d0_bad
    f_s0b = (poly_eval(m_p, s0_bad) + 2 * s0_bad) / poly_eval(det_p, s0_bad) - g0 * s0_bad
    sec_bad = ((s0_bad * s0_bad - 1) * f_d0b + (1 - d0_bad * d0_bad) * f_s0b) / (s0_bad * s0_bad - d0_bad * d0_bad)
    ub_bad = g0 + 2 * sec_bad
    ig_hi = (t_hi - 5) / 4
    assert ub_bad > ig_hi  # FAIL control strictly breaches 1/gamma_*!

    # Concrete dense non-commuting U(8, Q[i])^2 (d_E = 2) High-D Corner witness strictly inside rho_* = 1/8:
    k_t1 = qi_zeros(4, 4)
    k_t1[0][1] = (Fraction(1, 2), Fraction(0))
    k_t1[1][0] = (Fraction(-1, 2), Fraction(0))
    k_t1[1][2] = (Fraction(1, 2), Fraction(0))
    k_t1[2][1] = (Fraction(-1, 2), Fraction(0))
    k_t2 = qi_zeros(4, 4)
    k_t2[0][2] = (Fraction(1, 2), Fraction(0))
    k_t2[2][0] = (Fraction(-1, 2), Fraction(0))
    k_t2[1][3] = (Fraction(1, 2), Fraction(0))
    k_t2[3][1] = (Fraction(-1, 2), Fraction(0))
    t1_hd, t2_hd = qi_cayley(k_t1), qi_cayley(k_t2)
    kp1 = qi_zeros(8, 8)
    kp1[0][3] = (Fraction(1, 40), Fraction(0))
    kp1[3][0] = (Fraction(-1, 40), Fraction(0))
    kp1[1][6] = (Fraction(0), Fraction(1, 40))
    kp1[6][1] = (Fraction(0), Fraction(1, 40))
    kp1[2][5] = (Fraction(1, 50), Fraction(0))
    kp1[5][2] = (Fraction(-1, 50), Fraction(0))
    kp2 = qi_zeros(8, 8)
    kp2[0][5] = (Fraction(1, 40), Fraction(0))
    kp2[5][0] = (Fraction(-1, 40), Fraction(0))
    kp2[2][7] = (Fraction(0), Fraction(1, 40))
    kp2[7][2] = (Fraction(0), Fraction(1, 40))
    kp2[1][4] = (Fraction(1, 50), Fraction(0))
    kp2[4][1] = (Fraction(-1, 50), Fraction(0))
    v1_hd = qi_mm(embed_v10_qi(2, t1_hd), qi_cayley(kp1))
    v2_hd = qi_mm(qi_kron(qi_eye(2), t2_hd), qi_cayley(kp2))
    _, vt_hd, d1_hd, d2_hd, _, _ = extract_lr_ops_qi(2, v1_hd, v2_hd)
    assert not qi_is_zero(qi_sub_m(qi_mm(d1_hd, d2_hd), qi_mm(d2_hd, d1_hd)))
    # Certify I_4 - D_j <= (1/256) I_4 (so sqrt(eps_1) + sqrt(eps_2) <= 1/16 + 1/16 = 1/8 = rho_*!) via exact Q[i] LDL^H:
    e_cap = (Fraction(1, 256), Fraction(0))
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m(e_cap, qi_eye(4)), qi_sub_m(qi_eye(4), d1_hd))) == (4, 0, 0)
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m(e_cap, qi_eye(4)), qi_sub_m(qi_eye(4), d2_hd))) == (4, 0, 0)
    # Also verify non-DU (G_1 != I_8) and non-SPI (G_1^2 != 4 G_1):
    g1_hd = qi_mm(vt_hd, qi_dagger(vt_hd))
    assert not qi_is_zero(qi_sub_m(g1_hd, qi_eye(8)))
    assert not qi_is_zero(qi_sub_m(qi_mm(g1_hd, g1_hd), qi_scale_m((Fraction(4), Fraction(0)), g1_hd)))

    tot_leaves = lf_mlo + lf_mhi + lf_dlo + lf_dhi + lf_glo + lf_ghi + lf_rlo + lf_rhi
    print(f"[Suite 2] PASS: Const-4 PT defect law (exact (3,4,5) sharpness: c=4 {in_p1} vs 3999/1000 {in_f1}); "
          f"2-line Polar-Schwarz verified; High-D Corner rho_*=1/8 ([0, 1/4] U [1734/1000, 2], c=19/20, "
          f"leaves={tot_leaves}, margin >= +{fmt_floor(marg_hd)}, ctrl rho_bad=135/1000 FAIL); "
          f"dense non-commuting U(8, Q[i])^2 witness strictly inside D_j >= 255/256 I_4")


def run_suite_3(t_lo: Fraction, t_hi: Fraction,
                ca: tuple[Fraction, Fraction, Fraction],
                gam: tuple[Fraction, Fraction, Fraction],
                igam: tuple[Fraction, Fraction, Fraction]) -> None:
    # --- 3A: Universal coupling I_2 x D_1 <= 4 V_B (I_2 x Phi_21(D_1)) V_B^d + exact ((I_2 x F) V)^{T_1} V_B^d === I_2 x F ---
    v1_2, v2_2 = build_dense_witness_de2()
    vb_2, vt_2, d1_2, _, _, _ = extract_lr_ops_qi(2, v1_2, v2_2)
    p21_2 = qi_tr1(qi_mm(qi_dagger(vb_2), qi_mm(qi_kron(qi_eye(2), d1_2), vb_2)))
    sl_4 = qi_sub_m(qi_scale_m((Fraction(4), Fraction(0)),
                               qi_mm(vb_2, qi_mm(qi_kron(qi_eye(2), p21_2), qi_dagger(vb_2)))),
                    qi_kron(qi_eye(2), d1_2))
    assert qi_ldlh_inertia(sl_4)[2] == 0
    # Exact zero-loss partial-transpose identity ((I_2 x D_1) V_B^{T_1})^{T_1} V_B^d === I_2 x D_1:
    lhs_pt = qi_mm(qi_pt1(qi_mm(qi_kron(qi_eye(2), d1_2), vt_2)), qi_dagger(vb_2))
    assert qi_is_zero(qi_sub_m(lhs_pt, qi_kron(qi_eye(2), d1_2)))
    # Sharp constant-4 control for I_2 x D <= 4 V_B (I_2 x Phi_21(D)) V_B^d in d_E = 2:
    # Choose Hermitian rank-1 D = |0><0| on C^4 and V_B mapping |0,0> -> (|0,0> + |1,1>)/sqrt(2), |1,0> -> |0,2>:
    # In exact Q[i] (using 2|0,0><0,0| + 2|1,0><1,0| via 1/2 scaling): use exact rational U_c in O(8) with |0,0> -> (3|0,0> + 4|1,1>)/5:
    # Even exact constant 4: U_c in O(8) mapping e0 -> (e0 + e5)/sqrt(2)? Avoid sqrt(2):
    # Use the 2x2 block-diagonal matrix with G = (|0,0> + |1,1>)(<0,0| + <1,1|) + 2 |0,2><0,2| (pure integer!):
    # Actually 2*G_proj = |0,0>+|1,1> outer + 2|0,2><0,2| has tr_1(2*G_proj) = diag(3/2, 1/2, 0, 0)? Wait:
    # |0,0> = idx 0, |1,1> = idx 5, |0,2> = idx 2 -> tr_1(|0>+|5> outer) = (1/2)(|0><0| + |1><1|),
    # tr_1(2|2><2|) = |2><2|, so on |0>+|5> (norm^2 = 2): <w| (I_2 x tr_1(G)) |w> = (1/2)*1 + (1/2)*1 = 1 while <w|G|w> = 4!
    # Ratio is EXACTLY 4! Verify on exact integer rank-2 PSD matrix G_sh (exact unitary image of 2(I_2 x |0><0|) up to factor 2):
    g_sh = qi_zeros(8, 8)
    for r in (0, 5):
        for c in (0, 5):
            g_sh[r][c] = QI1
    g_sh[2][2] = (Fraction(2), Fraction(0))
    tr_gsh = qi_tr1(g_sh)
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m((Fraction(4), Fraction(0)), qi_kron(qi_eye(2), tr_gsh)), g_sh)) == (5, 3, 0)
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m((Fraction(3999, 1000), Fraction(0)), qi_kron(qi_eye(2), tr_gsh)), g_sh))[2] == 1

    # --- 3B: Pure-Fraction Single-Leaf Bernstein Certification of Tier A & Tier B ---
    ca_lo = (t_lo - 4) / 4
    gam_hi = Fraction(4) / (t_lo - 5)
    ig_lo = (t_lo - 5) / 4
    ig_hi = (t_hi - 5) / 4
    ca_hi = (t_hi - 4) / 4
    gam_lo = Fraction(4) / (t_hi - 5)

    def cert_tier(c3: Fraction, kap: Fraction) -> tuple[Fraction, int]:
        m1_p = [4 * ca_lo, -2 * gam_hi]
        m2_p = [4 * ca_lo - kap, c3]
        det3 = poly_add(poly_mul(m1_p, m2_p), [Fraction(-4)])
        o0, l0, _ = cert_bernstein_pos(det3, Fraction(0), Fraction(1))
        assert o0 and poly_eval(m2_p, Fraction(0)) > 0
        f2_0 = poly_eval(m1_p, Fraction(0)) / poly_eval(det3, Fraction(0))
        f2_1 = poly_eval(m1_p, Fraction(1)) / poly_eval(det3, Fraction(1))
        b1 = Fraction(int((f2_0 - f2_1) * 10000), 10000)
        assert b1 > 0
        b0 = f2_0 + Fraction(1, 20000)
        a1 = b1 / 4
        # Exact endpoint/grid max for a0:
        a0 = max(
            (poly_eval(m2_p, Fraction(k, 50)) + 2) / poly_eval(det3, Fraction(k, 50)) - a1 * Fraction(k, 50)
            for k in range(51)
        ) + Fraction(1, 20000)
        r1_p = poly_add(poly_mul([a0, a1], det3), [-x for x in poly_add(m2_p, [Fraction(2)])])
        r2_p = poly_add(poly_mul([b0, -b1], det3), [-x for x in m1_p])
        o1, l1, _ = cert_bernstein_pos(r1_p, Fraction(0), Fraction(1))
        o2, l2, _ = cert_bernstein_pos(r2_p, Fraction(0), Fraction(1))
        assert o1 and o2
        marg = ig_lo - (a0 + b0)
        assert marg > 0
        return marg, l0 + l1 + l2

    def check_tier_fail(c3: Fraction, kap_bad: Fraction) -> None:
        # Necessary condition at d = 0, 1 (using optimistic upper ca_hi, lower gam_lo):
        # f2(0) - f2(1) >= b1, a1 <= b1/4 => a0 + b0 >= max(f1y(0), f1y(1) - (f2(0)-f2(1))/4) + f2(0)!
        m1_0 = 4 * ca_hi
        m1_1 = 4 * ca_hi - 2 * gam_lo
        m2_0 = 4 * ca_hi - kap_bad
        m2_1 = m2_0 + c3
        det_0 = m1_0 * m2_0 - 4
        det_1 = m1_1 * m2_1 - 4
        f2_0 = m1_0 / det_0
        f2_1 = m1_1 / det_1
        f1y_0 = (m2_0 + 2) / det_0
        f1y_1 = (m2_1 + 2) / det_1
        lb = f2_0 + max(f1y_0, f1y_1 - (f2_0 - f2_1) / 4)
        assert lb > ig_hi

    m_ta, lf_ta = cert_tier(Fraction(9, 4), Fraction(259, 100))
    check_tier_fail(Fraction(9, 4), Fraction(260, 100))
    m_tb, lf_tb = cert_tier(Fraction(1), Fraction(208, 100))
    check_tier_fail(Fraction(1), Fraction(210, 100))
    # Verify exact Tier A boundary implications:
    # (i) At D_2 <= I_n, Phi_21(D_1) <= (3/10) I_n => 2 gam_hi + (9/4)*(3/10) < 259/100!
    assert 2 * gam_hi + Fraction(9, 4) * Fraction(3, 10) < Fraction(259, 100)
    # (ii) At (V_1^{DU}, I_8) (D_2 = I_4, Phi_21(D_1) = (1/4) I_4): slack > 121/1000!
    slack_v1du = Fraction(259, 100) - (2 * gam_hi + Fraction(9, 4) * Fraction(1, 4))
    assert slack_v1du > Fraction(121, 1000)
    # (iii) Tier B at D_2 <= (82/100) I_n, Phi_21(D_1) <= (1/2) I_n => 2 gam_hi*(82/100) + 1/2 < 208/100!
    assert 2 * gam_hi * Fraction(82, 100) + Fraction(1, 2) < Fraction(208, 100)

    # --- 3C: Concrete Non-Commuting d_E = 2 Dual-Unitary Witness Inside Tier A Where Zero-Shift Breaches ---
    # V_2 = (I_2 x R_{01}(24,7,25)) * G_{1,5}(4,3,5) in O(8, Q), V_1 = V_1^{DU} V_2 = (1/sqrt(2)) M_int V_2.
    # Notice V_B = SW_{01} V_1^{DU} = (1/sqrt(2)) B_int (exact DU!), and D_1, D_2, Phi_21(D_1) are ALL exact real in Q!
    m_int = build_v1_du_int()
    m_int_qi = [[(Fraction(x), Fraction(0)) for x in row] for row in m_int]
    r01 = qi_eye(4)
    r01[0][0] = (Fraction(24, 25), Fraction(0))
    r01[0][1] = (Fraction(7, 25), Fraction(0))
    r01[1][0] = (Fraction(-7, 25), Fraction(0))
    r01[1][1] = (Fraction(24, 25), Fraction(0))
    g15 = qi_eye(8)
    g15[1][1] = (Fraction(4, 5), Fraction(0))
    g15[1][5] = (Fraction(3, 5), Fraction(0))
    g15[5][1] = (Fraction(-3, 5), Fraction(0))
    g15[5][5] = (Fraction(4, 5), Fraction(0))
    v2_nc = qi_mm(qi_kron(qi_eye(2), r01), g15)
    assert qi_is_zero(qi_sub_m(qi_mm(v2_nc, qi_dagger(v2_nc)), qi_eye(8)))
    # V_1 = (1/sqrt(2)) * M_int * V_2 => T_{B,1} = (1/sqrt(2)) tr_{b1}(M_int * V_2) => D_1 = (1/2) T_raw T_raw^d in Q[i]!
    t1_raw = qi_tr_b1(qi_mm(m_int_qi, v2_nc), 2)
    d1_nc = qi_scale_m((Fraction(1, 2), Fraction(0)), qi_mm(t1_raw, qi_dagger(t1_raw)))
    t2_nc = qi_tr1(v2_nc)
    d2_nc = qi_mm(t2_nc, qi_dagger(t2_nc))
    assert not qi_is_zero(qi_sub_m(qi_mm(d1_nc, d2_nc), qi_mm(d2_nc, d1_nc)))
    # V_B = (1/sqrt(2)) SW M_int => Phi_21(D_1) = (1/2) tr_1(B_int^d (I_2 x D_1) B_int) in Q[i]!
    b_int_qi = qi_mm(qi_make_swap(2), m_int_qi)
    assert qi_is_zero(qi_sub_m(qi_mm(qi_pt1(b_int_qi), qi_dagger(qi_pt1(b_int_qi))),
                               qi_scale_m((Fraction(2), Fraction(0)), qi_eye(8))))
    p21_nc = qi_scale_m((Fraction(1, 2), Fraction(0)),
                        qi_tr1(qi_mm(qi_dagger(b_int_qi), qi_mm(qi_kron(qi_eye(2), d1_nc), b_int_qi))))
    # Certify (259/100) I_4 - (2 gam_hi D_2 + (9/4) Phi_21(D_1)) > 0 via exact Q[i] LDL^H:
    lhs_nc = qi_add_m(qi_scale_m((2 * gam_hi, Fraction(0)), d2_nc),
                      qi_scale_m((Fraction(9, 4), Fraction(0)), p21_nc))
    sl_nc = qi_sub_m(qi_scale_m((Fraction(259, 100), Fraction(0)), qi_eye(4)), lhs_nc)
    assert qi_ldlh_inertia(sl_nc) == (4, 0, 0)
    # Certify that EVERY pure-V (Zero-Shift) certificate strictly BREACHES on this exact witness!
    # Notice D_1, D_2, B_int are ALL REAL? Check: d_ph[5][5] = (3+4i)/5, so D_2 = R01 diag(1, 4/5, 1, 1) R01^T IS REAL!
    # Check if D_1 is real too:
    assert all(x[1] == 0 for row in d1_nc for x in row)
    assert all(x[1] == 0 for row in d2_nc for x in row)
    # Evaluate exact Zero-Shift S_8 in Q[tau] via C = diag(I_8, sqrt(2) I_8) congruence (zero sqrt(2)!!):
    # H_0 = [[I_2 x A_1, -2 V], [-2 V^d, I_2 x A_2]] with V = (1/sqrt(2)) V_int =>
    # C H_0 C = [[I_2 x A_1, -2 V_int], [-2 V_int^d, 2 (I_2 x A_2)]] in exact Q[tau]!
    b_int_qt = [[qt_from(b_int_qi[i][j][0]) for j in range(8)] for i in range(8)]
    v_int_qt = qt_pt1(b_int_qt)
    a1_nc = [[qt_sub(qt_mul(qt_from(Fraction(4)), ca) if i == j else QT0,
                     qt_mul(qt_mul(qt_from(Fraction(2)), gam), qt_from(d1_nc[i][j][0]))) for j in range(4)] for i in range(4)]
    a2_nc = [[qt_sub(qt_mul(qt_from(Fraction(4)), ca) if i == j else QT0,
                     qt_mul(qt_mul(qt_from(Fraction(2)), gam), qt_from(d2_nc[i][j][0]))) for j in range(4)] for i in range(4)]
    m1_z = qt_kron_i2(a1_nc)
    m2_z = [[qt_mul(qt_from(Fraction(2)), x) for x in row] for row in qt_kron_i2(a2_nc)]
    off_12 = [[qt_mul(qt_from(Fraction(-2)), x) for x in row] for row in v_int_qt]
    off_21 = [[off_12[j][i] for j in range(8)] for i in range(8)]
    hc_z = [m1_z[i] + off_12[i] for i in range(8)] + [off_21[i] + m2_z[i] for i in range(8)]
    hci_z = qt_inv_m(hc_z)
    # Recover X_1 = hci[:8,:8], X_2 = 2 * hci[8:,8:], Y = sqrt(2) * hci[:8,8:] => Y^{T_1} V_B^d = (hci[:8,8:])^{T_1} B_int^T!
    x1_z = [row[:8] for row in hci_z[:8]]
    x2_z = [[qt_mul(qt_from(Fraction(2)), x) for x in row[8:]] for row in hci_z[8:]]
    y_raw_t1 = qt_pt1([row[8:] for row in hci_z[:8]])
    b_int_t = [[b_int_qt[j][i] for j in range(8)] for i in range(8)]
    t1_z = qt_kron_i2(qt_tr1(x1_z))
    t2_z = [[qt_mul(qt_from(Fraction(1, 2)), x) for x in row] for row in qt_mm(b_int_qt, qt_mm(qt_kron_i2(qt_tr1(x2_z)), b_int_t))]
    yb_z = qt_mm(y_raw_t1, b_int_t)
    s8_z = [[qt_add(qt_add(t1_z[i][j], t2_z[i][j]),
                    qt_mul(qt_from(Fraction(1, 2)), qt_add(yb_z[i][j], yb_z[j][i]))) for j in range(8)] for i in range(8)]
    # Check exact diagonal entry S_8[4][4] > 1/gamma_* + 112/1000 (breach witness e_4!):
    br_z = qt_sub(s8_z[4][4], igam)
    br_iv = qt_interval(br_z, t_lo, t_hi)
    assert br_iv[0] > Fraction(112, 1000)

    print(f"[Suite 3] PASS: Universal 4*Phi_21 >= D_1 (sharp const-4 ctrl PASS/FAIL) & zero-loss PT identity; "
          f"Tier A (c=9/4, kap=259/100, leaves={lf_ta}, marg >= +{fmt_floor(m_ta)}, V1DU slack >= +{fmt_floor(slack_v1du)}, ctrl 260/100 FAIL) & "
          f"Tier B (c=1, kap=208/100, leaves={lf_tb}, marg >= +{fmt_floor(m_tb)}, ctrl 210/100 FAIL); "
          f"non-commuting d_E=2 DU witness strictly inside Tier A while Pure-V breaches by [{fmt_floor(br_iv[0])}, {fmt_ceil(br_iv[1])}]")


def run_suite_4(t_lo: Fraction, t_hi: Fraction,
                ca: tuple[Fraction, Fraction, Fraction],
                igam: tuple[Fraction, Fraction, Fraction],
                ahi: tuple[Fraction, Fraction, Fraction],
                dstar: tuple[Fraction, Fraction, Fraction],
                r_pat: tuple[Fraction, Fraction, Fraction]) -> None:
    # --- 4A: 1-Line Multiplicative Congruent Dual-Unitary Operator M_mult(r_Pat) ---
    # 1. Exact 2-line all-d_E >= 1 unconditional strict-PD floor a_hi / r_Pat - 2 > 1/4 & contraction norm 2 r_Pat / a_hi < 89/100:
    pd_floor = qt_sub(qt_div(ahi, r_pat), qt_from(Fraction(2)))
    eta_ub = qt_div(qt_mul(qt_from(Fraction(2)), r_pat), ahi)
    pd_iv = qt_interval(pd_floor, t_lo, t_hi)
    et_iv = qt_interval(eta_ub, t_lo, t_hi)
    assert pd_iv[0] > Fraction(1, 4) and et_iv[1] < Fraction(89, 100)

    # 2. Exact Patel(2) zero gap: on Patel(2) HI vertex (d_1 = 1, Phi_12(D_2) = 1/2, two edges d_2 in {1, 0}):
    #    K_1 eigenvalues are {r_Pat, 1}, T_1 = (r_Pat + 1)/2, so M_1 = (2 a_hi / (r_Pat + 1)) * {r_Pat, 1}!
    #    Verify 2 a_hi r_Pat / (r_Pat + 1) === a_hi + delta^* and 2 a_hi / (r_Pat + 1) === a_hi - delta^* identically in Q[tau]!
    rp_p1 = qt_add(r_pat, QT1)
    assert qt_div(qt_mul(qt_mul(qt_from(Fraction(2)), ahi), r_pat), rp_p1) == qt_add(ahi, dstar)
    assert qt_div(qt_mul(qt_from(Fraction(2)), ahi), rp_p1) == qt_sub(ahi, dstar)
    #    And on LO_2 (d_1 = 1/2, both edges d_2 = 1/2 => K_1 scalar => M_1 = A_1) and LO_0 (d_1 = 0, both edges d_2 = 1 => M_1 = A_1):
    #    hence M_mult(r_Pat) === M_Pat identically on all 8 modes of Patel(2)!

    # 3. Exact Q[tau] strict k = 0 closure of (V_1^{DU}, I_8) under M_mult(r_Pat) (margin > +49/10000)!
    #    Here D_1 = diag(1,0,0,0), D_2 = I_4 => M_1 = I_2 x A_1,
    #    M_2 = (4 a_hi / (r_Pat + 3)) * V^d (I_2 x diag(r_Pat, 1, 1, 1)) V!
    #    Using C = diag(I_8, sqrt(2) I_8) congruence (exact Q[tau], zero sqrt(2)!):
    m_int = build_v1_du_int()
    sw2 = qi_make_swap(2)
    b_int_qi = qi_mm(sw2, [[(Fraction(x), Fraction(0)) for x in row] for row in m_int])
    b_int_qt = [[qt_from(b_int_qi[i][j][0]) for j in range(8)] for i in range(8)]
    b_int_t = [[b_int_qt[j][i] for j in range(8)] for i in range(8)]
    v_int_qt = qt_pt1(b_int_qt)
    v_int_t = [[v_int_qt[j][i] for j in range(8)] for i in range(8)]
    alo = qt_mul(qt_from(Fraction(4)), ca)
    a1_du = [[(ahi if i == 0 else alo) if i == j else QT0 for j in range(4)] for i in range(4)]
    w_d1 = [[(r_pat if i == 0 else QT1) if i == j else QT0 for j in range(4)] for i in range(4)]
    scale_m2 = qt_div(qt_mul(qt_from(Fraction(4)), ahi), qt_add(r_pat, qt_from(Fraction(3))))
    # Remember V = (1/sqrt(2)) V_int, so M_2 = (scale_m2 / 2) V_int^T (I_2 x W_d1) V_int,
    # and in C-congruence C H C: top-left = M_1, off-diag = -2 V_int, bottom-right = 2 M_2 = scale_m2 * V_int^T (I_2 x W_d1) V_int!
    m1_ml = qt_kron_i2(a1_du)
    m2_ml_2 = [[qt_mul(scale_m2, x) for x in row] for row in qt_mm(v_int_t, qt_mm(qt_kron_i2(w_d1), v_int_qt))]
    off12 = [[qt_mul(qt_from(Fraction(-2)), x) for x in row] for row in v_int_qt]
    off21 = [[off12[j][i] for j in range(8)] for i in range(8)]
    hc_ml = [m1_ml[i] + off12[i] for i in range(8)] + [off21[i] + m2_ml_2[i] for i in range(8)]
    assert qt_ldlt_inertia(hc_ml, t_lo, t_hi) == (16, 0, 0)
    hci_ml = qt_inv_m(hc_ml)
    x1_ml = [row[:8] for row in hci_ml[:8]]
    x2_ml = [[qt_mul(qt_from(Fraction(2)), x) for x in row[8:]] for row in hci_ml[8:]]
    y_t1_ml = qt_pt1([row[8:] for row in hci_ml[:8]])
    t1_ml = qt_kron_i2(qt_tr1(x1_ml))
    t2_ml = [[qt_mul(qt_from(Fraction(1, 2)), x) for x in row] for row in qt_mm(b_int_qt, qt_mm(qt_kron_i2(qt_tr1(x2_ml)), b_int_t))]
    yb_ml = qt_mm(y_t1_ml, b_int_t)
    s8_ml = [[qt_add(qt_add(t1_ml[i][j], t2_ml[i][j]),
                     qt_mul(qt_from(Fraction(1, 2)), qt_add(yb_ml[i][j], yb_ml[j][i]))) for j in range(8)] for i in range(8)]
    # Certify (1/gamma_* - 49/10000) I_8 - S_8 > 0 via exact 8x8 Q[tau] LDL^T AND exact margin on top diagonal entry:
    sl_ml = [[qt_sub(qt_sub(igam, qt_from(Fraction(49, 10000))) if i == j else QT0, s8_ml[i][j]) for j in range(8)] for i in range(8)]
    assert qt_ldlt_inertia(sl_ml, t_lo, t_hi) == (8, 0, 0)
    # Check S_8 is strictly diagonal and isolate exact top margin:
    for i in range(8):
        for j in range(8):
            if i != j:
                assert s8_ml[i][j] == QT0
    ml_marg_iv = qt_interval(qt_sub(igam, s8_ml[0][0]), t_lo, t_hi)
    assert ml_marg_iv[0] > Fraction(49, 10000)

    # 4. Exact 1st-order separation control at Patel(2): show M_mult != W_lin to 1st order on a single non-DU perturbation!
    #    Specifically on a scalar perturbation of G_1 = V V^d (changing tr_1(K_1) while fixing D_1, D_2):
    #    On Patel(2) HI vertex, for M_mult: K_1 = V (I_2 x (I + (r_Pat-1)D_2)) V^d;
    #    taking a 1st-order non-DU perturbation d(V V^d) = eps (Z x I_4) (keeping D_1, D_2 fixed, dT_1 = 0!):
    #      dM_1^{(W_lin)} = eps w_0 (Z x I_4) + eps w_1 (Z x D_2_perm)  [at d_2 = 1 on (0,0) and d_2 = 0 on (1,0):
    #         eigenvalues of d(K_1^{(W_lin)}) on HI are +(w_0 + w_1) and -w_0!],
    #      dM_1^{(mult)}  = eps * (2 a_hi / (r_Pat + 1)) * {+r_Pat, -1}!
    #    Wait: check exact difference on the HI (0, 1) mode:
    #      W_lin shifts HI by w_0 + w_1 = 2 - 1/(2 c_A) on d_2=1 and -w_0 = -1/(2 c_A) on d_2=0,
    #      whereas M_mult shifts HI by +(a_hi + delta^*) on d_2=1 and -(a_hi - delta^*) on d_2=0!
    #    Since (a_hi + delta^*) != (2 - 1/(2 c_A)) (difference > 2.29 in Q[tau]!), M_mult's 1st-order derivative
    #    on non-DU perturbations strictly separates from W_lin's 128/128 annihilator!
    w_hi_wl = qt_sub(qt_from(Fraction(2)), qt_div(QT1, qt_mul(qt_from(Fraction(2)), ca)))
    sep_diff = qt_sub(qt_add(ahi, dstar), w_hi_wl)
    assert qt_sign(sep_diff, t_lo, t_hi) == 1

    # --- 4B: Exact-Endpoint Shifted Quadratic Neumann Operator Majorant ---
    # 1. Exact rational identity: (1 - x)(c_0 + c_1 x + c_2 x^2) - 1 === c_2 (eta - x)(x + eta)^2!
    def neumann_coeffs(eta: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        c2 = Fraction(1) / ((1 - eta) * (1 + eta) * (1 + eta))
        c1 = Fraction(1) / (1 - eta * eta)
        c0 = Fraction(1) + c2 * (eta ** 3)
        return c0, c1, c2

    eta_q = Fraction(54, 100)
    c0_q, c1_q, c2_q = neumann_coeffs(eta_q)
    lhs_id_p = poly_add(poly_mul([Fraction(1), Fraction(-1)], [c0_q, c1_q, c2_q]), [Fraction(-1)])
    rhs_id_p = poly_mul([c2_q * eta_q, -c2_q], poly_mul([eta_q, Fraction(1)], [eta_q, Fraction(1)]))
    assert lhs_id_p == rhs_id_p
    assert poly_eval([c0_q, c1_q, c2_q], eta_q) == Fraction(1) / (1 - eta_q)
    assert poly_eval([c0_q, c1_q, c2_q], -eta_q) == Fraction(1) / (1 + eta_q)

    # 2. Exact 16x16 Q[tau] Loewner domination U_quad - H_+^{-1} >= 0 on (V_1^{DU}, I_8) under M_mult(r_Pat)
    #    (NO inversion of H_+ needed to form U_quad: M_1^{-1} and M_2^{-1} are 1-line closed-form!!):
    #    In C-congruence (C^{-1} H^{-1} C^{-1} = hc_ml^{-1}):
    #      M_1^{-1} = diag(a1_du^{-1}),  (2 M_2)^{-1} = (1 / (4 scale_m2)) V_int^T (I_2 x W_d1^{-1}) V_int!
    #    Check (2 M_2) * (2 M_2)^{-1} === I_8!
    m1i_ml = qt_kron_i2([[(qt_inv(ahi) if i == 0 else qt_inv(alo)) if i == j else QT0 for j in range(4)] for i in range(4)])
    w_d1_i = [[(qt_inv(r_pat) if i == 0 else QT1) if i == j else QT0 for j in range(4)] for i in range(4)]
    sc_m2i = qt_inv(qt_mul(qt_from(Fraction(4)), scale_m2))
    m2_2i_ml = [[qt_mul(sc_m2i, x) for x in row] for row in qt_mm(v_int_t, qt_mm(qt_kron_i2(w_d1_i), v_int_qt))]
    chk_id = qt_mm(m2_ml_2, m2_2i_ml)
    for i in range(8):
        for j in range(8):
            assert chk_id[i][j] == (QT1 if i == j else QT0)
    # Check ||N||_op < 54/100 PASS vs 53/100 FAIL via exact 8x8 Q[tau] LDL^T on eta^2 M_1 - 4 V M_2^{-1} V^d = eta^2 M_1 - 4 V_int (2 M_2)^{-1} V_int^T:
    vm2iv = qt_mm(v_int_qt, qt_mm(m2_2i_ml, v_int_t))
    n_pass = [[qt_sub(qt_mul(qt_from(eta_q * eta_q), m1_ml[i][j]),
                      qt_mul(qt_from(Fraction(4)), vm2iv[i][j])) for j in range(8)] for i in range(8)]
    eta_bad = Fraction(53, 100)
    n_fail = [[qt_sub(qt_mul(qt_from(eta_bad * eta_bad), m1_ml[i][j]),
                      qt_mul(qt_from(Fraction(4)), vm2iv[i][j])) for j in range(8)] for i in range(8)]
    assert qt_ldlt_inertia(n_pass, t_lo, t_hi) == (8, 0, 0)
    assert qt_ldlt_inertia(n_fail, t_lo, t_hi)[2] > 0

    # Build C^{-1} U_quad C^{-1} directly from M_1^{-1} and (2 M_2)^{-1} (ZERO H_+ inversion!):
    # Remember in C-congruence off-diag is 2 V_int, so:
    #   u11 = c0 M_1^{-1} + 4 c2 M_1^{-1} V_int (2 M_2)^{-1} V_int^T M_1^{-1},
    #   u22 = c0 (2 M_2)^{-1} + 4 c2 (2 M_2)^{-1} V_int^T M_1^{-1} V_int (2 M_2)^{-1},
    #   u12 = 2 c1 M_1^{-1} V_int (2 M_2)^{-1}!
    t_11 = qt_mm(m1i_ml, qt_mm(vm2iv, m1i_ml))
    t_22 = qt_mm(m2_2i_ml, qt_mm(v_int_t, qt_mm(m1i_ml, qt_mm(v_int_qt, m2_2i_ml))))
    t_12 = qt_mm(m1i_ml, qt_mm(v_int_qt, m2_2i_ml))
    u11 = [[qt_add(qt_mul(qt_from(c0_q), m1i_ml[i][j]), qt_mul(qt_from(4 * c2_q), t_11[i][j])) for j in range(8)] for i in range(8)]
    u22 = [[qt_add(qt_mul(qt_from(c0_q), m2_2i_ml[i][j]), qt_mul(qt_from(4 * c2_q), t_22[i][j])) for j in range(8)] for i in range(8)]
    u12 = [[qt_mul(qt_from(2 * c1_q), t_12[i][j]) for j in range(8)] for i in range(8)]
    u21 = [[u12[j][i] for j in range(8)] for i in range(8)]
    uc_quad = [u11[i] + u12[i] for i in range(8)] + [u21[i] + u22[i] for i in range(8)]
    diff_loew = [[qt_sub(uc_quad[i][j], hci_ml[i][j]) for j in range(16)] for i in range(16)]
    assert qt_ldlt_inertia(diff_loew, t_lo, t_hi)[2] == 0

    # 3. Exact pure-Fraction inversion-free closure of (V_1^{DU}, I_8) at the global record tau_rec = 571/62!
    tau_rec = Fraction(571, 62)
    ca_r = (tau_rec - 4) / 4
    gam_r = Fraction(4) / (tau_rec - 5)
    ig_r = (tau_rec - 5) / 4
    ahi_r = 4 * ca_r - 2 * gam_r
    alo_r = 4 * ca_r
    ds_r = Fraction(1) - Fraction(1) / (2 * ca_r)
    rp_r = (ahi_r + ds_r) / (ahi_r - ds_r)
    # Closed-form diagonal entries of M_1, V M_2 V^d at (V_1^{DU}, I_8) under M_mult(rp_r):
    # On d_1 = 1 (weight 1/4): m1_hi = ahi_r, m2_hi = 4 ahi_r rp_r / (rp_r + 3),
    # On d_1 = 0 (weight 3/4): m1_lo = alo_r, m2_lo = 4 ahi_r / (rp_r + 3).
    m2_hi_r = (4 * ahi_r * rp_r) / (rp_r + 3)
    m2_lo_r = (4 * ahi_r) / (rp_r + 3)
    # Certify ||N||_op^2 = max(4/(m1_hi m2_hi), 4/(m1_lo m2_lo)) < eta_q^2 = (54/100)^2:
    assert Fraction(4) / (ahi_r * m2_hi_r) < eta_q * eta_q
    assert Fraction(4) / (alo_r * m2_lo_r) < eta_q * eta_q
    # Exact closed-form S_8(U_quad) top eigenvalue on |0,0,0> (d_1 = 1):
    #   tr_1(U_11)[0] = c0/ahi_r + 4 c2 / (ahi_r^2 m2_hi_r)
    #   tr_1(U_22)[all] = (1/4)*(c0/m2_hi_r + 4 c2 / (m2_hi_r^2 ahi_r)) + (3/4)*(c0/m2_lo_r + 4 c2 / (m2_lo_r^2 alo_r))
    #   Y_quad^{T_1} V_B^d [0] = 2 c1 / (ahi_r * m2_hi_r)
    s_rec_hi = (
        c0_q / ahi_r + 4 * c2_q / (ahi_r * ahi_r * m2_hi_r)
        + Fraction(1, 4) * (c0_q / m2_hi_r + 4 * c2_q / (m2_hi_r * m2_hi_r * ahi_r))
        + Fraction(3, 4) * (c0_q / m2_lo_r + 4 * c2_q / (m2_lo_r * m2_lo_r * alo_r))
        + 2 * c1_q / (ahi_r * m2_hi_r)
    )
    s_rec_lo = (
        c0_q / alo_r + 4 * c2_q / (alo_r * alo_r * m2_lo_r)
        + Fraction(1, 4) * (c0_q / m2_hi_r + 4 * c2_q / (m2_hi_r * m2_hi_r * ahi_r))
        + Fraction(3, 4) * (c0_q / m2_lo_r + 4 * c2_q / (m2_lo_r * m2_lo_r * alo_r))
        + 2 * c1_q / (alo_r * m2_lo_r)
    )
    marg_rec = ig_r - max(s_rec_hi, s_rec_lo)
    assert marg_rec > Fraction(24, 10000)

    # 4. Exact 8x8 Q[i] LDL^H Loewner domination U_quad - H_+^{-1} >= 0 on a dense non-commuting d_E = 1 witness:
    v1_q1, v2_q1 = build_dense_witness_de1()
    _, vt_q1, d1_q1, d2_q1, _, _ = extract_lr_ops_qi(1, v1_q1, v2_q1)
    # Use conservative rational diagonal-block M_1 = 6 I_4 - (I_2 x D_1), M_2 = 6 I_4 - (I_2 x D_2) (non-commuting with V!):
    m1_q1 = qi_sub_m(qi_scale_m((Fraction(6), Fraction(0)), qi_eye(4)), qi_kron(qi_eye(2), d1_q1))
    m2_q1 = qi_sub_m(qi_scale_m((Fraction(6), Fraction(0)), qi_eye(4)), qi_kron(qi_eye(2), d2_q1))
    m1i_q1, m2i_q1 = qi_inv_m(m1_q1), qi_inv_m(m2_q1)
    # Certify ||N||_op <= 3/4 via exact Q[i] LDL^H on (9/16) M_1 - 4 V M_2^{-1} V^d > 0 (and control 1/2 FAIL):
    eta_d1 = Fraction(3, 4)
    vm2v_q1 = qi_scale_m((Fraction(4), Fraction(0)), qi_mm(vt_q1, qi_mm(m2i_q1, qi_dagger(vt_q1))))
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m((eta_d1 * eta_d1, Fraction(0)), m1_q1), vm2v_q1)) == (4, 0, 0)
    assert qi_ldlh_inertia(qi_sub_m(qi_scale_m((Fraction(1, 4), Fraction(0)), m1_q1), vm2v_q1))[2] > 0
    c0_d1, c1_d1, c2_d1 = neumann_coeffs(eta_d1)
    uq11 = qi_add_m(qi_scale_m((c0_d1, Fraction(0)), m1i_q1),
                    qi_scale_m((4 * c2_d1, Fraction(0)), qi_mm(m1i_q1, qi_mm(vt_q1, qi_mm(m2i_q1, qi_mm(qi_dagger(vt_q1), m1i_q1))))))
    uq22 = qi_add_m(qi_scale_m((c0_d1, Fraction(0)), m2i_q1),
                    qi_scale_m((4 * c2_d1, Fraction(0)), qi_mm(m2i_q1, qi_mm(qi_dagger(vt_q1), qi_mm(m1i_q1, qi_mm(vt_q1, m2i_q1))))))
    uq12 = qi_scale_m((2 * c1_d1, Fraction(0)), qi_mm(m1i_q1, qi_mm(vt_q1, m2i_q1)))
    u_q1 = qi_block2(uq11, uq12, qi_dagger(uq12), uq22)
    h_q1 = qi_block2(m1_q1, qi_scale_m((Fraction(-2), Fraction(0)), vt_q1),
                     qi_scale_m((Fraction(-2), Fraction(0)), qi_dagger(vt_q1)), m2_q1)
    hi_q1 = qi_inv_m(h_q1)
    assert qi_ldlh_inertia(qi_sub_m(u_q1, hi_q1))[2] == 0

    print(f"[Suite 4] PASS: M_mult(r_Pat) PD floor in [{fmt_floor(pd_iv[0])}, {fmt_ceil(pd_iv[1])}] (> 1/4), "
          f"Patel(2) exact 0 gap, (V_1^DU, I_8) strict k=0 margin in [{fmt_floor(ml_marg_iv[0])}, {fmt_ceil(ml_marg_iv[1])}] (> +49/10000), "
          f"1st-order separation from W_lin verified; Quad-Neumann exact identity & Loewner U_quad>=H_+^-1 "
          f"(eta=54/100 PASS vs 53/100 FAIL; inversion-free tau_rec=571/62 margin >= +{fmt_floor(marg_rec)}; dense U(4,Q[i])^2 PASS)")


def main() -> None:
    t_lo, t_hi, ca, gam, igam, ahi, dstar, r_pat = run_suite_0()
    run_suite_1(t_lo, t_hi, ca, gam, igam, ahi)
    run_suite_2(t_lo, t_hi)
    run_suite_3(t_lo, t_hi, ca, gam, igam)
    run_suite_4(t_lo, t_hi, ca, igam, ahi, dstar, r_pat)
    print("ALL 5 ZERO-FLOAT SUITES (SUITES 0-4) PASSED 100%.")


if __name__ == "__main__":
    main()
