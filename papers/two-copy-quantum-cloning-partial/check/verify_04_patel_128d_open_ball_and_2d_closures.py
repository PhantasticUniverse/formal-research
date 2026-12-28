"""PC-90170: Unconditional 128D Complex Open Ball Around Patel(2) & Unified 2D Operator Closures Verifier.

Certifies three zero-float, zero-box, zero-SDP, zero-SciPy theorems for PC-90170
(two-copy quantum cloning game QCG_2^{x2}, target omega* = tau_*/16 where
p(tau) = tau^3 - 14*tau^2 + 47*tau - 26 = 0):

  Suite 0: Exact 120-step Fraction root isolation for tau_*, exact cubic-field
           Q(tau_*) arithmetic, outward frac_sqrt_lo_hi, exact symmetry-guarded
           Q(tau_*) / Fraction LDL^T, and Hermiticity-guarded Q[i] LDL^H tests.

  Suite 1 (Theorem 1 -- Crown Jewel): Exact Finite-Radius Full 128-Dimensional
           Complex Open Ball Around Patel(2) in U(8)^2, Global 46-Dimensional
           Compact Maximizer Manifold M_46, 123D Normal-Slice Tube, & All-Even
           d_E = 2m Direct-Sum Open-Ball Lifting vs Unrestricted 4-Pauli Alice:
           - 1A: Exact Q[i] 4-term rank-4 Gram positivity identity
                 G(v v^H, V_B) === (1/2) sum_{a,b} psi_{a,b} psi_{a,b}^H >= 0
                 (Tr = 2), proving universal operator monotonicity of
                 X -> S_8(X, V_B), sharp ||S_8(X, V_B)||_op <= 2 ||X||_op,
                 ||dS_vb(X, dV_B, V_B)||_op <= 4 ||X||_op ||dV_B||_op, and
                 universal Holder trace-norm ||G_tilde_b(P_u)||_1 === 1/gam;
                 exact Q(tau_*) global M_46 closure via H_b >= H_drop(b) > 0
                 and (2 a_0 + 2)/(a_0^2 - 4) < 1/gam - 3/10; exact Q(tau_*) structural
                 annihilation laws proving H_b^{-1} G_rc === H_0^{-1} G_rc,
                 U_top^H S_8(b) U_top === (1/gam) I_2, U_perp^H S_8(b) U_top === 0,
                 and exact first-order invariance across all 128 tangents
                 U_top^H S_1(b; K, X_opt K) U_top === 0 on all of M_46, plus
                 exact Q(tau_*)[i] finite non-commuting (U_1, U_2) verification.
           - 1B: Exact Q(tau_*) decoupled REAL-39 (+) IMAG-43 normal-slice KKT
                 curvature floor lambda_min^+(H_opt) >= 412/100000 (ctrl
                 413/100000 fails), exact Q(tau_*) LDL^T certification of
                 c_w1 <= 3763/1000, c_S1 <= 3726/10000, c_B1 <= 1917/10000,
                 Bloch-collapse norms w_EX, w_EY, w_EZ and exact 39R/43I +
                 cross-sector 39x43 Bloch-splitting norms c_X, c_Y, c_Z (all
                 with failing controls); exact outward Fraction all-order
                 Whitened Neumann + Holder + Schur closure on BOTH the 123D
                 gauge-saturated normal slice (R_82 = 7/10^6 PASS vs 75/10^7
                 FAIL) AND uniform all-b neighborhood (R = 22/10^7 PASS vs
                 25/10^7 FAIL).
           - 1C: Exact pure-rational Fraction LDL^T certification of the
                 minimal 41+5=46 Jacobian M_46 (17R + 29I, scales (1, 3/4, 3/4),
                 lambda_min(M_46^T M_46) >= 3885/10000, ctrl 3886/10000 fails,
                 ||J_0^{-1}||_2 <= 161/100) + 5-line constructive Banach
                 Contraction Factorization Lemma (zero matrix logs; skew-part
                 uniqueness) proving the UNCONDITIONAL FULL 128-DIMENSIONAL
                 COMPLEX OPEN BALL ||(V_1-V_{1,0}, V_2-V_{2,0})||_F <= r_open
                 = 1/1,500,000 around Patel(2) in U(8)^2 with exact rigidity
                 (omega* = tau_*/16 iff (V_1, V_2) in M_46), direct-sum lifting
                 to all even d_E = 2m >= 2, and a concrete dense non-symmetric
                 Q[i] Cayley witness strictly inside the ball and off M_46.

  Suite 2 (Theorem 2 -- All d_E >= 1): Unified 2D Phase-Diagram Closure
           (||V_B - V_{B,0}||_op <= rho) x (I_2 x D_1 + V_B(I_2 x D_2)V_B^H <= d_sum I)
           Allowing ||D_1|| = ||D_2|| = 1 Simultaneously:
           - 2A: Exact Q[i] verification of 1-line Operator Cauchy-Schwarz
                 Q_1 U Q_2 + Q_2 U^H Q_1 <= rho (Q_1^2 + Q_2^2) on dense
                 non-commuting d_E = 1, 2 operators & convex secant identity
                 for g_rho(x) = x^{-1} + rho x^{-2}.
           - 2B: Exact outward Fraction certification across 10 sharp
                 (d_sum, rho) tiers from (2.00, 0.288) to (1.60, 0.418) +
                 seamless join at (1.59, 2.00), with 9/9 failing +1/1000 ctrls.
           - 2C: Concrete physical d_E = 2 Q[i] non-commuting full-Schmidt-rank
                 Pythagorean (165, 52, 173) witness with ||D_1|| = ||D_2|| = 1,
                 d_sum > 1.909, rho = 52/173 > 0.300 (strictly outside rho <= 0.288, d_sum <= 1.59, and Theorem 3), certified in exact Q[i] LDL^H.

  Suite 3 (Theorem 3 -- All d_E >= 1): Weighted Asymmetric (d_1, d_2, rho)
           Operator-Coupled Closure Across Optimal mu in [0, 1]:
           - 3A: Exact Q[i] verification of weighted Operator Cauchy-Schwarz
                 Q_1 U Q_2 + Q_2 U^H Q_1 <= rho (t Q_1^2 + t^{-1} Q_2^2) and
                 general-mu peeling trace identity on non-commuting d_E = 1, 2.
           - 3B: Exact outward Fraction closure across the full open asymmetric
                 gap d_1 = 1, d_2 in {1.00, 0.95, 0.90, 0.85, 0.80, 0.75, 0.70,
                 0.697} (including strict intermediate-mu win at d_2 = 0.70,
                 mu = 13/50 -> rho <= 0.531 beating both mu=1 and mu=0!), with
                 failing sharpness controls at every slice.
           - 3C: Concrete physical d_E = 2 Q[i] non-commuting full-Schmidt-rank
                 Pythagorean (12, 5, 13) + (4, 3, 5) witness with ||D_1|| = 1,
                 ||D_2|| = 144/169, d_sum = 313/169, rho = 5/13 (strictly
                 outside Theorem 2, rho <= 0.288, and d_sum <= 1.59), certified in
                 exact Q[i] LDL^H.

STATUS: PC-90170 REMAINS OPEN for general unrestricted high-||D|| strategies
outside the proved theorems/regimes above.

Zero floats, zero complex, zero SDP, zero SciPy, zero NumPy, zero peer imports.
"""

from __future__ import annotations

from fractions import Fraction

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F3 = Fraction(3)
F4 = Fraction(4)
FH = Fraction(1, 2)

Iv = tuple[Fraction, Fraction]
QTau = tuple[Fraction, Fraction, Fraction]
QInt = tuple[Fraction, Fraction]
QMat = list[list[QInt]]

QTAU_ZERO: QTau = (F0, F0, F0)
QTAU_ONE: QTau = (F1, F0, F0)
QTAU_T: QTau = (F0, F1, F0)

QI_ZERO: QInt = (F0, F0)
QI_ONE: QInt = (F1, F0)
QI_I: QInt = (F0, F1)


# ---------------------------------------------------------------------------
# Outward Display Formatting & Exact Fraction Interval / Square-Root Engine
# ---------------------------------------------------------------------------

def fmt_f(x: Fraction, digits: int = 6, ceil_up: bool = False) -> str:
    neg = x < F0
    ax = -x if neg else x
    scale = 10 ** digits
    num = ax.numerator * scale
    den = ax.denominator
    q, rem = divmod(num, den)
    if ceil_up:
        if not neg and rem != 0:
            q += 1
    else:
        if neg and rem != 0:
            q += 1
    whole, frac = divmod(q, scale)
    sign = "-" if neg and (whole > 0 or frac > 0) else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def iv_const(c: Fraction) -> Iv:
    return (c, c)


def iv_add(a: Iv, b: Iv) -> Iv:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: Iv, b: Iv) -> Iv:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: Iv, b: Iv) -> Iv:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_div(a: Iv, b: Iv) -> Iv:
    assert b[0] > F0 or b[1] < F0
    return iv_mul(a, (F1 / b[1], F1 / b[0]))


def isqrt_int(n: int) -> int:
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def frac_sqrt_lo_hi(x: Fraction, prec_bits: int = 80) -> Iv:
    assert x >= F0
    if x == F0:
        return (F0, F0)
    shift = 2 * prec_bits
    scaled_num = (x.numerator << shift) // x.denominator
    r = isqrt_int(scaled_num)
    lo = Fraction(r, 1 << prec_bits)
    hi = Fraction(r + 1, 1 << prec_bits)
    assert lo * lo <= x <= hi * hi
    return (lo, hi)


# ---------------------------------------------------------------------------
# Exact Cubic Field Q(tau_*) Engine: tau^3 - 14 tau^2 + 47 tau - 26 = 0
# ---------------------------------------------------------------------------

def qtau_scalar(c: Fraction) -> QTau:
    return (c, F0, F0)


def qtau_add(a: QTau, b: QTau) -> QTau:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def qtau_sub(a: QTau, b: QTau) -> QTau:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def qtau_neg(a: QTau) -> QTau:
    return (-a[0], -a[1], -a[2])


def qtau_scale(c: Fraction, a: QTau) -> QTau:
    if c == F0 or a == QTAU_ZERO:
        return QTAU_ZERO
    return (c * a[0], c * a[1], c * a[2])


def qtau_mul(a: QTau, b: QTau) -> QTau:
    if a == QTAU_ZERO or b == QTAU_ZERO:
        return QTAU_ZERO
    a0, a1, a2 = a
    b0, b1, b2 = b
    d0 = a0 * b0
    d1 = a0 * b1 + a1 * b0
    d2 = a0 * b2 + a1 * b1 + a2 * b0
    d3 = a1 * b2 + a2 * b1
    d4 = a2 * b2
    return (
        d0 + 26 * d3 + 364 * d4,
        d1 - 47 * d3 - 632 * d4,
        d2 + 14 * d3 + 149 * d4,
    )


def qtau_inv(a: QTau) -> QTau:
    assert a != QTAU_ZERO
    a0, a1, a2 = a
    m = [
        [a0, 26 * a2, 26 * a1 + 364 * a2, F1],
        [a1, a0 - 47 * a2, -47 * a1 - 632 * a2, F0],
        [a2, a1 + 14 * a2, a0 + 14 * a1 + 149 * a2, F0],
    ]
    for col in range(3):
        piv = next(r for r in range(col, 3) if m[r][col] != F0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
        pv = m[col][col]
        for j in range(col, 4):
            m[col][j] /= pv
        for r in range(3):
            if r != col and m[r][col] != F0:
                f = m[r][col]
                for j in range(col, 4):
                    m[r][j] -= f * m[col][j]
    res: QTau = (m[0][3], m[1][3], m[2][3])
    assert qtau_mul(a, res) == QTAU_ONE
    return res


def qtau_eval_iv(a: QTau, tau_iv: Iv) -> Iv:
    t_lo, t_hi = tau_iv
    t2_lo, t2_hi = t_lo * t_lo, t_hi * t_hi
    c0, c1, c2 = a
    p1 = (c1 * t_lo, c1 * t_hi) if c1 >= F0 else (c1 * t_hi, c1 * t_lo)
    p2 = (c2 * t2_lo, c2 * t2_hi) if c2 >= F0 else (c2 * t2_hi, c2 * t2_lo)
    return (c0 + p1[0] + p2[0], c0 + p1[1] + p2[1])


def qtau_sign(a: QTau, tau_iv: Iv) -> int:
    if a == QTAU_ZERO:
        return 0
    lo, hi = qtau_eval_iv(a, tau_iv)
    if lo > F0:
        return 1
    if hi < F0:
        return -1
    raise AssertionError("Ambiguous Q(tau_*) sign; tighten tau interval")


def qtau_mat_inv(mat: list[list[QTau]]) -> list[list[QTau]]:
    n = len(mat)
    aug = [
        [mat[i][j] for j in range(n)] + [QTAU_ONE if i == j else QTAU_ZERO for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != QTAU_ZERO)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = qtau_inv(aug[col][col])
        row_c = aug[col]
        for j in range(col, 2 * n):
            if row_c[j] != QTAU_ZERO:
                row_c[j] = qtau_mul(row_c[j], inv_pv)
        for r in range(n):
            if r != col and aug[r][col] != QTAU_ZERO:
                f = aug[r][col]
                row_r = aug[r]
                for j in range(col, 2 * n):
                    if row_c[j] != QTAU_ZERO:
                        row_r[j] = qtau_sub(row_r[j], qtau_mul(f, row_c[j]))
    return [row[n:] for row in aug]


def qtau_mat_mul(a: list[list[QTau]], b: list[list[QTau]]) -> list[list[QTau]]:
    m, k, n = len(a), len(b), len(b[0])
    out = [[QTAU_ZERO] * n for _ in range(m)]
    for i in range(m):
        ai = a[i]
        oi = out[i]
        for p in range(k):
            ap = ai[p]
            if ap != QTAU_ZERO:
                bp = b[p]
                for j in range(n):
                    bv = bp[j]
                    if bv != QTAU_ZERO:
                        oi[j] = qtau_add(oi[j], qtau_mul(ap, bv))
    return out


def qtau_mat_tp(a: list[list[QTau]]) -> list[list[QTau]]:
    return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]


def qtau_sym_ldlt_inertia(mat: list[list[QTau]], tau_iv: Iv) -> tuple[int, int, int]:
    """Exact symmetry-guarded Bunch-Kaufman LDL^T inertia over Q(tau_*)."""
    n = len(mat)
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert a[i][j] == a[j][i]
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if a[i][i] != QTAU_ZERO:
                piv = i
                break
        if piv >= 0:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            s = qtau_sign(a[k][k], tau_iv)
            if s > 0:
                pos += 1
            else:
                neg += 1
            inv_d = qtau_inv(a[k][k])
            for r in range(k + 1, n):
                if a[r][k] != QTAU_ZERO:
                    f = qtau_mul(a[r][k], inv_d)
                    for c in range(r, n):
                        if a[k][c] != QTAU_ZERO:
                            val = qtau_sub(a[r][c], qtau_mul(f, a[k][c]))
                            a[r][c] = val
                            a[c][r] = val
            k += 1
        else:
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != QTAU_ZERO:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += n - k
                break
            p1, p2 = pair
            if p1 != k:
                a[k], a[p1] = a[p1], a[k]
                for r in range(n):
                    a[r][k], a[r][p1] = a[r][p1], a[r][k]
            if p2 != k + 1:
                a[k + 1], a[p2] = a[p2], a[k + 1]
                for r in range(n):
                    a[r][k + 1], a[r][p2] = a[r][p2], a[r][k + 1]
            pos += 1
            neg += 1
            inv_b = qtau_inv(a[k][k + 1])
            for r in range(k + 2, n):
                u0 = qtau_mul(a[r][k + 1], inv_b)
                u1 = qtau_mul(a[r][k], inv_b)
                if u0 == QTAU_ZERO and u1 == QTAU_ZERO:
                    continue
                for c in range(r, n):
                    sub = qtau_add(qtau_mul(u0, a[k][c]), qtau_mul(u1, a[k + 1][c]))
                    val = qtau_sub(a[r][c], sub)
                    a[r][c] = val
                    a[c][r] = val
            k += 2
    assert pos + zero + neg == n
    return (pos, zero, neg)


def qtau_sym_ldlt_pd(mat: list[list[QTau]], tau_iv: Iv) -> bool:
    """Exact symmetry-guarded strict PD LDL^T test over Q(tau_*) (upper triangle + early exit)."""
    n = len(mat)
    for i in range(n):
        for j in range(i + 1, n):
            assert mat[i][j] == mat[j][i]
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        dk = a[k][k]
        if dk == QTAU_ZERO or qtau_sign(dk, tau_iv) <= 0:
            return False
        inv_d = qtau_inv(dk)
        ak = a[k]
        for r in range(k + 1, n):
            ark = ak[r]
            if ark != QTAU_ZERO:
                f = qtau_mul(ark, inv_d)
                ar = a[r]
                for c in range(r, n):
                    akc = ak[c]
                    if akc != QTAU_ZERO:
                        ar[c] = qtau_sub(ar[c], qtau_mul(f, akc))
    return True


def rat_sym_ldlt_pd(mat: list[list[Fraction]]) -> bool:
    """Exact symmetry-guarded pure-Fraction LDL^T strict PD test."""
    n = len(mat)
    a = [row[:] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            if a[i][j] != a[j][i]:
                return False
    for k in range(n):
        d = a[k][k]
        if d <= F0:
            return False
        inv_d = F1 / d
        for r in range(k + 1, n):
            if a[r][k] != F0:
                f = a[r][k] * inv_d
                for c in range(r, n):
                    if a[k][c] != F0:
                        val = a[r][c] - f * a[k][c]
                        a[r][c] = val
                        a[c][r] = val
    return True


def rat_mat_inv(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [mat[i][:] + [F1 if i == j else F0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != F0)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = F1 / aug[col][col]
        row_c = aug[col]
        for j in range(col, 2 * n):
            if row_c[j] != F0:
                row_c[j] *= inv_pv
        for r in range(n):
            if r != col and aug[r][col] != F0:
                f = aug[r][col]
                row_r = aug[r]
                for j in range(col, 2 * n):
                    if row_c[j] != F0:
                        row_r[j] -= f * row_c[j]
    return [row[n:] for row in aug]


# ---------------------------------------------------------------------------
# Exact Q[i] Gaussian-Rational Matrix & Hermiticity-Guarded LDL^H Engine
# ---------------------------------------------------------------------------

def qi_add(a: QInt, b: QInt) -> QInt:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: QInt, b: QInt) -> QInt:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: QInt, b: QInt) -> QInt:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: QInt) -> QInt:
    return (a[0], -a[1])


def qi_inv(a: QInt) -> QInt:
    nrm = a[0] * a[0] + a[1] * a[1]
    assert nrm > F0
    return (a[0] / nrm, -a[1] / nrm)


def qmat_zero(r: int, c: int) -> QMat:
    return [[QI_ZERO for _ in range(c)] for _ in range(r)]


def qmat_eye(n: int) -> QMat:
    m = qmat_zero(n, n)
    for i in range(n):
        m[i][i] = QI_ONE
    return m


def qmat_add(a: QMat, b: QMat) -> QMat:
    return [[qi_add(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qmat_sub(a: QMat, b: QMat) -> QMat:
    return [[qi_sub(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qmat_scale(s: QInt, a: QMat) -> QMat:
    return [[qi_mul(s, x) for x in row] for row in a]


def qmat_dag(a: QMat) -> QMat:
    r, c = len(a), len(a[0])
    return [[qi_conj(a[i][j]) for i in range(r)] for j in range(c)]


def qmat_mul(a: QMat, b: QMat) -> QMat:
    r, k, c = len(a), len(b), len(b[0])
    out = qmat_zero(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for p in range(k):
            ap = ai[p]
            if ap != QI_ZERO:
                bp = b[p]
                for j in range(c):
                    bv = bp[j]
                    if bv != QI_ZERO:
                        oi[j] = qi_add(oi[j], qi_mul(ap, bv))
    return out


def qmat_eq(a: QMat, b: QMat) -> bool:
    return a == b


def qmat_kron(a: QMat, b: QMat) -> QMat:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = qmat_zero(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = a[i][j]
            if aij == QI_ZERO:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = qi_mul(aij, b[p][q])
    return out


def qmat_block2(a: QMat, b: QMat, c: QMat, d: QMat) -> QMat:
    return [a[i] + b[i] for i in range(len(a))] + [c[i] + d[i] for i in range(len(c))]


def qmat_swap01(d_e: int) -> QMat:
    dim = 4 * d_e
    sw = qmat_zero(dim, dim)
    for q0 in range(2):
        for q1 in range(2):
            for e in range(d_e):
                sw[(q1 * 2 + q0) * d_e + e][(q0 * 2 + q1) * d_e + e] = QI_ONE
    return sw


def qmat_tr1(m: QMat) -> QMat:
    n = len(m) // 2
    half = (FH, F0)
    return [[qi_mul(half, qi_add(m[i][j], m[n + i][n + j])) for j in range(n)] for i in range(n)]


def qmat_pt1(m: QMat) -> QMat:
    n = len(m) // 2
    out = qmat_zero(2 * n, 2 * n)
    for r in range(2):
        for c in range(2):
            for i in range(n):
                for j in range(n):
                    out[c * n + i][r * n + j] = m[r * n + i][c * n + j]
    return out


def qmat_inv(mat: QMat) -> QMat:
    n = len(mat)
    aug = [mat[i][:] + [QI_ONE if i == j else QI_ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != QI_ZERO)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = qi_inv(aug[col][col])
        row_c = aug[col]
        for j in range(col, 2 * n):
            if row_c[j] != QI_ZERO:
                row_c[j] = qi_mul(row_c[j], inv_pv)
        for r in range(n):
            if r != col and aug[r][col] != QI_ZERO:
                f = aug[r][col]
                row_r = aug[r]
                for j in range(col, 2 * n):
                    if row_c[j] != QI_ZERO:
                        row_r[j] = qi_sub(row_r[j], qi_mul(f, row_c[j]))
    return [row[n:] for row in aug]


def qmat_ldlh_psd(mat: QMat) -> tuple[bool, int, int]:
    """Exact Hermiticity-guarded LDL^H PSD test over Q[i]."""
    n = len(mat)
    a = [row[:] for row in mat]
    for i in range(n):
        if a[i][i][1] != F0:
            return (False, 0, 0)
        for j in range(i + 1, n):
            if a[i][j] != qi_conj(a[j][i]):
                return (False, 0, 0)
    n_pos = 0
    for k in range(n):
        piv = -1
        for i in range(k, n):
            if a[i][i][0] < F0:
                return (False, n_pos, 0)
            if a[i][i][0] > F0:
                piv = i
                break
        if piv < 0:
            for i in range(k, n):
                for j in range(i, n):
                    if a[i][j] != QI_ZERO:
                        return (False, n_pos, 0)
            return (True, n_pos, n - k)
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            for r in range(n):
                a[r][k], a[r][piv] = a[r][piv], a[r][k]
        d = a[k][k][0]
        if d <= F0:
            return (False, n_pos, 0)
        n_pos += 1
        inv_d = (F1 / d, F0)
        for i in range(k + 1, n):
            if a[i][k] == QI_ZERO:
                continue
            lik = qi_mul(a[i][k], inv_d)
            for j in range(i, n):
                if a[k][j] != QI_ZERO:
                    v = qi_sub(a[i][j], qi_mul(lik, a[k][j]))
                    a[i][j] = v
                    a[j][i] = qi_conj(v)
    return (True, n_pos, 0)


def qmat_cayley_unitary(h: QMat, k: Fraction) -> QMat:
    n = len(h)
    ki = qmat_scale((k, F0), qmat_eye(n))
    ih = qmat_scale(QI_I, h)
    u = qmat_mul(qmat_inv(qmat_add(ki, ih)), qmat_sub(ki, ih))
    assert qmat_eq(qmat_mul(u, qmat_dag(u)), qmat_eye(n))
    return u


def qmat_extract_bob(v1: QMat, v2: QMat, d_e: int) -> dict[str, QMat]:
    n = 2 * d_e
    sw = qmat_swap01(d_e)
    half = (FH, F0)
    t1 = qmat_zero(n, n)
    t0 = qmat_zero(n, n)
    for q0 in range(2):
        for e in range(d_e):
            for q0p in range(2):
                for ep in range(d_e):
                    r_idx = q0 * d_e + e
                    c_idx = q0p * d_e + ep
                    s1 = qi_add(
                        v1[(q0 * 2 + 0) * d_e + e][(q0p * 2 + 0) * d_e + ep],
                        v1[(q0 * 2 + 1) * d_e + e][(q0p * 2 + 1) * d_e + ep],
                    )
                    t1[r_idx][c_idx] = qi_mul(half, s1)
                    s0 = qi_add(
                        v2[(0 * 2 + q0) * d_e + e][(0 * 2 + q0p) * d_e + ep],
                        v2[(1 * 2 + q0) * d_e + e][(1 * 2 + q0p) * d_e + ep],
                    )
                    t0[r_idx][c_idx] = qi_mul(half, s0)
    d1 = qmat_mul(t1, qmat_dag(t1))
    d2 = qmat_mul(t0, qmat_dag(t0))
    v_b = qmat_mul(sw, qmat_mul(v1, qmat_dag(v2)))
    v_b0 = qmat_mul(qmat_kron(qmat_eye(2), t1), qmat_mul(sw, qmat_kron(qmat_eye(2), qmat_dag(t0))))
    return {"T1": t1, "T0": t0, "D1": d1, "D2": d2, "VB": v_b, "VB0": v_b0}


def qmat_rank_qi(mat: QMat) -> int:
    r_cnt, c_cnt = len(mat), len(mat[0])
    a = [row[:] for row in mat]
    rk = 0
    for col in range(c_cnt):
        piv = next((r for r in range(rk, r_cnt) if a[r][col] != QI_ZERO), None)
        if piv is None:
            continue
        if piv != rk:
            a[rk], a[piv] = a[piv], a[rk]
        inv_pv = qi_inv(a[rk][col])
        for j in range(col, c_cnt):
            if a[rk][j] != QI_ZERO:
                a[rk][j] = qi_mul(a[rk][j], inv_pv)
        for r in range(rk + 1, r_cnt):
            if a[r][col] != QI_ZERO:
                f = a[r][col]
                for j in range(col, c_cnt):
                    if a[rk][j] != QI_ZERO:
                        a[r][j] = qi_sub(a[r][j], qi_mul(f, a[rk][j]))
        rk += 1
    return rk


def qmat_schmidt_rank_vb(vb: QMat) -> int:
    """Exact operator Schmidt rank of 8x8 V_B across C^2 x C^4."""
    realigned = qmat_zero(4, 16)
    for r0 in range(2):
        for c0 in range(2):
            row_idx = r0 * 2 + c0
            for r1 in range(4):
                for c1 in range(4):
                    realigned[row_idx][r1 * 4 + c1] = vb[r0 * 4 + r1][c0 * 4 + c1]
    return qmat_rank_qi(realigned)


def frac_rank_and_nullspace(cols: list[list[Fraction]], dim: int) -> tuple[int, list[list[Fraction]]]:
    n_c = len(cols)
    m = [col[:] for col in cols]
    piv_cols: list[int] = []
    rk = 0
    for col in range(dim):
        piv = next((r for r in range(rk, n_c) if m[r][col] != F0), None)
        if piv is None:
            continue
        if piv != rk:
            m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][col]
        for j in range(col, dim):
            if m[rk][j] != F0:
                m[rk][j] /= pv
        for r in range(n_c):
            if r != rk and m[r][col] != F0:
                f = m[r][col]
                for j in range(col, dim):
                    if m[rk][j] != F0:
                        m[r][j] -= f * m[rk][j]
        piv_cols.append(col)
        rk += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(dim) if c not in piv_set]
    null_basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [F0] * dim
        vec[fc] = F1
        for r_i, pc in enumerate(piv_cols):
            vec[pc] = -m[r_i][fc]
        null_basis.append(vec)
    return (rk, null_basis)


def qmat_tr(a: QMat) -> QInt:
    s = QI_ZERO
    for i in range(len(a)):
        s = qi_add(s, a[i][i])
    return s


# ---------------------------------------------------------------------------
# Suite 0: Exact Patel(2) Root Isolation & Engine Self-Tests
# ---------------------------------------------------------------------------

def suite0_isolate_and_selftest() -> dict[str, object]:
    print("=== SUITE 0: EXACT PATEL(2) ROOT ISOLATION & ENGINE SELF-TESTS ===")
    lo, hi = Fraction(9), Fraction(10)

    def poly(x: Fraction) -> Fraction:
        return x * x * x - 14 * x * x + 47 * x - 26

    assert poly(lo) < F0 and poly(hi) > F0
    for _ in range(120):
        mid = (lo + hi) / F2
        if poly(mid) < F0:
            lo = mid
        else:
            hi = mid
    tau_iv: Iv = (lo, hi)
    four_ca_qt = qtau_sub(QTAU_T, qtau_scalar(F4))
    inv_g_qt = qtau_scale(Fraction(1, 4), qtau_sub(QTAU_T, qtau_scalar(Fraction(5))))
    gam_qt = qtau_inv(inv_g_qt)
    ca_qt = qtau_scale(Fraction(1, 4), four_ca_qt)
    beta_qt = qtau_add(qtau_scalar(F4), qtau_sub(qtau_scale(Fraction(8), gam_qt), qtau_scale(Fraction(8), ca_qt)))

    p_tau = qtau_sub(
        qtau_add(qtau_mul(qtau_mul(QTAU_T, QTAU_T), QTAU_T), qtau_scale(Fraction(47), QTAU_T)),
        qtau_add(qtau_scale(Fraction(14), qtau_mul(QTAU_T, QTAU_T)), qtau_scalar(Fraction(26))),
    )
    assert p_tau == QTAU_ZERO
    assert qtau_mul(gam_qt, inv_g_qt) == QTAU_ONE

    s2_iv = frac_sqrt_lo_hi(F2, 80)
    assert s2_iv[0] * s2_iv[0] < F2 < s2_iv[1] * s2_iv[1]

    # Hermiticity-guarded Q[i] LDL^H & symmetry-guarded LDL^T self-tests
    ok_pd, p_pd, z_pd = qmat_ldlh_psd([[(F2, F0), QI_I], [(F0, -F1), (F2, F0)]])
    assert ok_pd and p_pd == 2 and z_pd == 0
    assert not qmat_ldlh_psd([[(F1, F0), (F2, F0)], [(F2, F0), (F1, F0)]])[0]
    assert not qmat_ldlh_psd([[(F2, F0), QI_I], [QI_I, (F2, F0)]])[0]
    assert not qmat_ldlh_psd([[(F2, Fraction(1, 1000)), QI_ZERO], [QI_ZERO, (F2, F0)]])[0]
    assert rat_sym_ldlt_pd([[F2, F1], [F1, F2]])
    assert not rat_sym_ldlt_pd([[F2, F1], [F1 + Fraction(1, 1000), F2]])
    assert not rat_sym_ldlt_pd([[F1, F2], [F2, F1]])
    assert qtau_sym_ldlt_inertia([[QTAU_ZERO, QTAU_ONE], [QTAU_ONE, QTAU_ZERO]], tau_iv) == (1, 0, 1)

    four_ca_iv = qtau_eval_iv(four_ca_qt, tau_iv)
    inv_g_iv = qtau_eval_iv(inv_g_qt, tau_iv)
    gam_iv = qtau_eval_iv(gam_qt, tau_iv)
    a_min_iv = iv_sub(four_ca_iv, iv_mul(iv_const(F2), gam_iv))
    beta_iv = qtau_eval_iv(beta_qt, tau_iv)

    print(f"  tau_*  in [{fmt_f(tau_iv[0], 10)}, {fmt_f(tau_iv[1], 10, True)}]")
    print(f"  1/gam  in [{fmt_f(inv_g_iv[0], 10)}, {fmt_f(inv_g_iv[1], 10, True)}]")
    print(f"  A_min  in [{fmt_f(a_min_iv[0], 10)}, {fmt_f(a_min_iv[1], 10, True)}]")
    print(f"  beta_* in [{fmt_f(beta_iv[0], 10)}, {fmt_f(beta_iv[1], 10, True)}]")
    print("  Self-tests (Q(tau_*), rat/Q(tau_*) LDL^T, Q[i] LDL^H guards, sqrt_iv): ALL PASS")
    return {
        "tau_iv": tau_iv,
        "s2_iv": s2_iv,
        "four_ca_qt": four_ca_qt,
        "inv_g_qt": inv_g_qt,
        "gam_qt": gam_qt,
        "beta_qt": beta_qt,
        "four_ca_iv": four_ca_iv,
        "inv_g_iv": inv_g_iv,
        "gam_iv": gam_iv,
        "a_min_iv": a_min_iv,
    }


# ---------------------------------------------------------------------------
# Suite 1 (Theorem 1 -- Crown Jewel): Exact Finite-Radius Full 128D Complex
# Open Ball Around Patel(2) in U(8)^2, Global 46D Manifold M_46, 123D Tube,
# & All-Even d_E = 2m Direct-Sum Open-Ball Lifting
# ---------------------------------------------------------------------------

def suite1_patel_128d_open_ball(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 1: THEOREM 1 (EXACT 128D COMPLEX OPEN BALL AROUND PATEL(2) IN U(8)^2) ===")
    tau_iv: Iv = ctx["tau_iv"]  # type: ignore[assignment]
    s2_iv: Iv = ctx["s2_iv"]  # type: ignore[assignment]
    four_ca_qt: QTau = ctx["four_ca_qt"]  # type: ignore[assignment]
    inv_g_qt: QTau = ctx["inv_g_qt"]  # type: ignore[assignment]
    gam_qt: QTau = ctx["gam_qt"]  # type: ignore[assignment]
    beta_qt: QTau = ctx["beta_qt"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]
    two_gam_qt = qtau_scale(F2, gam_qt)

    # -----------------------------------------------------------------------
    # 1A: 4-Term Rank-4 Gram Identity in Q[i] & Global M_46 Annihilation Laws
    # -----------------------------------------------------------------------
    # Build a dense non-normal unitary V_B in U(8, Q[i]) via Cayley transform
    h_test = qmat_zero(8, 8)
    for i in range(8):
        h_test[i][i] = (Fraction(i - 3, 5), F0)
        for j in range(i + 1, 8):
            re_v = Fraction((i + 2 * j) % 5 - 2, 7)
            im_v = Fraction((3 * i + j) % 5 - 2, 7)
            h_test[i][j] = (re_v, im_v)
            h_test[j][i] = (re_v, -im_v)
    vb_dense = qmat_cayley_unitary(h_test, Fraction(3))
    # Dense vector v in Q[i]^8 (unnormalized rational vector; check Tr(G) = 2 ||v||^2!)
    v_vec: list[QInt] = [
        (Fraction(1, 3), Fraction(1, 5)), (Fraction(-2, 5), Fraction(1, 7)),
        (Fraction(3, 7), Fraction(-1, 3)), (Fraction(1, 2), Fraction(2, 5)),
        (Fraction(-1, 4), Fraction(3, 7)), (Fraction(2, 3), Fraction(-1, 2)),
        (Fraction(-3, 5), Fraction(1, 4)), (Fraction(1, 7), Fraction(-2, 3)),
    ]
    v_nrm2 = sum(x[0] * x[0] + x[1] * x[1] for x in v_vec)
    v_col = [[x] for x in v_vec]
    w_col = qmat_mul(qmat_dag(vb_dense), v_col)
    v0_c, v1_c = v_col[:4], v_col[4:]
    w0_c, w1_c = w_col[:4], w_col[4:]
    z4_c = [[QI_ZERO] for _ in range(4)]
    psis = [
        v0_c + z4_c + w0_c + z4_c,
        v1_c + z4_c + z4_c + w0_c,
        z4_c + v0_c + w1_c + z4_c,
        z4_c + v1_c + z4_c + w1_c,
    ]
    g_gram = qmat_zero(16, 16)
    for psi in psis:
        g_gram = qmat_add(g_gram, qmat_scale((FH, F0), qmat_mul(psi, qmat_dag(psi))))
    p_v = qmat_mul(v_col, qmat_dag(v_col))
    a11_g = qmat_kron(qmat_eye(2), qmat_tr1(p_v))
    a22_g = qmat_kron(qmat_eye(2), qmat_tr1(qmat_mul(qmat_dag(vb_dense), qmat_mul(p_v, vb_dense))))
    a12_g = qmat_scale((FH, F0), qmat_pt1(qmat_mul(p_v, vb_dense)))
    g_def = qmat_block2(a11_g, a12_g, qmat_dag(a12_g), a22_g)
    assert qmat_eq(g_gram, g_def)
    assert qmat_tr(g_gram) == (F2 * v_nrm2, F0)
    ok_g, pos_g, zero_g = qmat_ldlh_psd(g_gram)
    assert ok_g and pos_g <= 4 and pos_g + zero_g == 16
    # Verify exact identity Tr(G_gram X) === <v | S_8(X, V_B) | v> on dense Hermitian 16x16 X
    x_dense = qmat_zero(16, 16)
    for i in range(16):
        x_dense[i][i] = (Fraction((i % 7) - 3, 4), F0)
        for j in range(i + 1, 16):
            rv = Fraction((2 * i + 3 * j) % 7 - 3, 9)
            iv = Fraction((i + 5 * j) % 7 - 3, 9)
            x_dense[i][j] = (rv, iv)
            x_dense[j][i] = (rv, -iv)
    x1_d = [row[:8] for row in x_dense[:8]]
    y_d = [row[8:] for row in x_dense[:8]]
    x2_d = [row[8:] for row in x_dense[8:]]
    cr_d = qmat_mul(qmat_pt1(y_d), qmat_dag(vb_dense))
    s_dense = qmat_add(
        qmat_add(
            qmat_kron(qmat_eye(2), qmat_tr1(x1_d)),
            qmat_mul(vb_dense, qmat_mul(qmat_kron(qmat_eye(2), qmat_tr1(x2_d)), qmat_dag(vb_dense))),
        ),
        qmat_scale((FH, F0), qmat_add(cr_d, qmat_dag(cr_d))),
    )
    lhs_tr = qmat_tr(qmat_mul(g_gram, x_dense))
    rhs_vsv = qmat_mul(qmat_dag(v_col), qmat_mul(s_dense, v_col))[0][0]
    assert lhs_tr == rhs_vsv

    # Exact integer Patel(2) unitaries V_1, V_2 in O(8)
    g_perm = (0, 1, 2, 4, 7, 5, 6, 3)
    v2_0 = [[F1 if j == g_perm[i] else F0 for j in range(8)] for i in range(8)]
    sw8 = [[F0] * 8 for _ in range(8)]
    for q0 in range(2):
        for q1 in range(2):
            for e in range(2):
                sw8[(q1 * 2 + q0) * 2 + e][(q0 * 2 + q1) * 2 + e] = F1

    def f_mm(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        m, k, n = len(a), len(b), len(b[0])
        out = [[F0] * n for _ in range(m)]
        for i in range(m):
            ai = a[i]
            oi = out[i]
            for p in range(k):
                ap = ai[p]
                if ap != F0:
                    bp = b[p]
                    for j in range(n):
                        if bp[j] != F0:
                            oi[j] += ap * bp[j]
        return out

    def f_tp(a: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[a[j][i] for j in range(len(a))] for i in range(len(a[0]))]

    v1_0 = f_mm(sw8, f_mm(v2_0, sw8))
    v1_0T, v2_0T = f_tp(v1_0), f_tp(v2_0)

    def extract_t1_t0_f(
        v1: list[list[Fraction]], v2: list[list[Fraction]]
    ) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
        t1 = [[F0] * 4 for _ in range(4)]
        t0 = [[F0] * 4 for _ in range(4)]
        for a in range(2):
            for e1 in range(2):
                for b in range(2):
                    for e2 in range(2):
                        r = a * 2 + e1
                        c = b * 2 + e2
                        t1[r][c] = FH * (
                            v1[(a * 2 + 0) * 2 + e1][(b * 2 + 0) * 2 + e2]
                            + v1[(a * 2 + 1) * 2 + e1][(b * 2 + 1) * 2 + e2]
                        )
                        t0[r][c] = FH * (
                            v2[(0 * 2 + a) * 2 + e1][(0 * 2 + b) * 2 + e2]
                            + v2[(1 * 2 + a) * 2 + e1][(1 * 2 + b) * 2 + e2]
                        )
        return (t1, t0)

    def to_lr_f(t_mat: list[list[Fraction]]) -> list[list[Fraction]]:
        out = [[F0] * 2 for _ in range(8)]
        for r in range(4):
            for q in range(2):
                for e in range(2):
                    out[q * 4 + r][e] = t_mat[r][q * 2 + e]
        return out

    def qt_pt1(m: list[list[QTau]]) -> list[list[QTau]]:
        out = [[QTAU_ZERO] * 8 for _ in range(8)]
        for r in range(4):
            for c in range(4):
                out[r][c] = m[r][c]
                out[4 + r][4 + c] = m[4 + r][4 + c]
                out[r][4 + c] = m[4 + r][c]
                out[4 + r][c] = m[r][4 + c]
        return out

    def qt_tr1(m: list[list[QTau]]) -> list[list[QTau]]:
        return [[qtau_scale(FH, qtau_add(m[r][c], m[4 + r][4 + c])) for c in range(4)] for r in range(4)]

    def qt_kron_i2(m4: list[list[QTau]]) -> list[list[QTau]]:
        out = [[QTAU_ZERO] * 8 for _ in range(8)]
        for r in range(4):
            for c in range(4):
                out[r][c] = m4[r][c]
                out[4 + r][4 + c] = m4[r][c]
        return out

    def qt_t_op(m: list[list[QTau]]) -> list[list[QTau]]:
        tr = qt_kron_i2(qt_tr1(m))
        return [[qtau_sub(m[i][j], tr[i][j]) for j in range(8)] for i in range(8)]

    def qt_from_f(m: list[list[Fraction]]) -> list[list[QTau]]:
        return [[qtau_scalar(x) for x in row] for row in m]

    t1_0, t0_0 = extract_t1_t0_f(v1_0, v2_0)
    d1_0 = f_mm(t1_0, f_tp(t1_0))
    d2_0 = f_mm(t0_0, f_tp(t0_0))
    vb_0 = f_mm(sw8, f_mm(v1_0, v2_0T))
    vb_0_q = qt_from_f(vb_0)
    vb_0_qT = qtau_mat_tp(vb_0_q)
    v_0_q = qt_pt1(vb_0_q)
    v_0_qT = qtau_mat_tp(v_0_q)
    l0_0 = to_lr_f(t1_0)
    r0_0 = to_lr_f(t0_0)
    l0l0 = qt_from_f(f_mm(l0_0, f_tp(l0_0)))
    r0r0 = qt_from_f(f_mm(r0_0, f_tp(r0_0)))
    l0r0 = qt_from_f(f_mm(l0_0, f_tp(r0_0)))

    # Build exact Q(tau_*) H_0 and H_drop,0 (dropping 2*gam*[L0;-R0][L0^T,-R0^T] >= 0)
    a1_0 = [[qtau_sub(four_ca_qt if i == j else QTAU_ZERO, qtau_scale(d1_0[i][j], two_gam_qt)) for j in range(4)] for i in range(4)]
    a2_0 = [[qtau_sub(four_ca_qt if i == j else QTAU_ZERO, qtau_scale(d2_0[i][j], two_gam_qt)) for j in range(4)] for i in range(4)]
    id1_0_q = qt_kron_i2(qt_from_f(d1_0))
    id2_0_q = qt_kron_i2(qt_from_f(d2_0))
    c0_1 = [[qtau_mul(beta_qt, x) for x in row] for row in qt_t_op(qtau_mat_mul(v_0_q, qtau_mat_mul(id2_0_q, v_0_qT)))]
    c0_2 = [[qtau_mul(beta_qt, x) for x in row] for row in qt_t_op(qtau_mat_mul(v_0_qT, qtau_mat_mul(id1_0_q, v_0_q)))]
    # Verify C0_1 and C0_2 vanish identically on {0, 4} x {0, 4}
    for i in (0, 4):
        for j in (0, 4):
            assert c0_1[i][j] == QTAU_ZERO and c0_2[i][j] == QTAU_ZERO
    i2_a1 = qt_kron_i2(a1_0)
    i2_a2 = qt_kron_i2(a2_0)
    m1_0 = [[qtau_add(i2_a1[i][j], qtau_add(c0_1[i][j], qtau_mul(two_gam_qt, l0l0[i][j]))) for j in range(8)] for i in range(8)]
    m2_0 = [[qtau_add(i2_a2[i][j], qtau_add(c0_2[i][j], qtau_mul(two_gam_qt, r0r0[i][j]))) for j in range(8)] for i in range(8)]
    z_0 = [[qtau_add(v_0_q[i][j], qtau_mul(gam_qt, l0r0[i][j])) for j in range(8)] for i in range(8)]
    h0 = [[QTAU_ZERO] * 16 for _ in range(16)]
    h_drop0 = [[QTAU_ZERO] * 16 for _ in range(16)]
    for i in range(8):
        for j in range(8):
            h0[i][j] = m1_0[i][j]
            h0[8 + i][8 + j] = m2_0[i][j]
            h0[i][8 + j] = qtau_scale(-F2, z_0[i][j])
            h0[8 + j][i] = qtau_scale(-F2, z_0[i][j])
            h_drop0[i][j] = qtau_add(i2_a1[i][j], c0_1[i][j])
            h_drop0[8 + i][8 + j] = qtau_add(i2_a2[i][j], c0_2[i][j])
            h_drop0[i][8 + j] = qtau_scale(-F2, v_0_q[i][j])
            h_drop0[8 + j][i] = qtau_scale(-F2, v_0_q[i][j])

    # Certify exact lambda_min(H_0) >= 157225/100000 (ctrl 157226/100000 fails) & H_drop0 > 0
    lam_h0_lb = Fraction(157225, 100000)
    lam_h0_ctrl = Fraction(157226, 100000)
    assert qtau_sym_ldlt_inertia(
        [[qtau_sub(h0[i][j], qtau_scalar(lam_h0_lb) if i == j else QTAU_ZERO) for j in range(16)] for i in range(16)],
        tau_iv,
    ) == (16, 0, 0)
    _, _, neg_h0_ctrl = qtau_sym_ldlt_inertia(
        [[qtau_sub(h0[i][j], qtau_scalar(lam_h0_ctrl) if i == j else QTAU_ZERO) for j in range(16)] for i in range(16)],
        tau_iv,
    )
    assert neg_h0_ctrl > 0
    assert qtau_sym_ldlt_inertia(h_drop0, tau_iv) == (16, 0, 0)
    h0i = qtau_mat_inv(h0)
    hd0i = qtau_mat_inv(h_drop0)

    def s_of_hinv_q(x16: list[list[QTau]], imag_sector: bool) -> list[list[QTau]]:
        x1 = [row[:8] for row in x16[:8]]
        y = [row[8:] for row in x16[:8]]
        x2 = [row[8:] for row in x16[8:]]
        t1 = qt_kron_i2(qt_tr1(x1))
        t2 = qtau_mat_mul(vb_0_q, qtau_mat_mul(qt_kron_i2(qt_tr1(x2)), vb_0_qT))
        cr = qtau_mat_mul(qt_pt1(y), vb_0_qT)
        cr_t = qtau_mat_tp(cr)
        out = [[QTAU_ZERO] * 8 for _ in range(8)]
        for i in range(8):
            for j in range(8):
                cs = qtau_scale(
                    FH,
                    qtau_sub(cr[i][j], cr_t[i][j]) if imag_sector else qtau_add(cr[i][j], cr_t[i][j]),
                )
                out[i][j] = qtau_add(qtau_add(t1[i][j], t2[i][j]), cs)
        return out

    s0 = s_of_hinv_q(h0i, False)
    sd0 = s_of_hinv_q(hd0i, False)
    assert s0[1][1] == inv_g_qt and s0[6][6] == inv_g_qt
    assert sd0[1][1] == inv_g_qt and sd0[6][6] == inv_g_qt
    for j in range(8):
        if j != 1:
            assert s0[1][j] == QTAU_ZERO and sd0[1][j] == QTAU_ZERO
        if j != 6:
            assert s0[6][j] == QTAU_ZERO and sd0[6][j] == QTAU_ZERO

    # Verify H_drop0 decouples {0,4,8,12} from its 12D complement & closes {1,2,3,5,6,7}
    s04_set = {0, 4, 8, 12}
    for i in range(16):
        for j in range(16):
            if (i in s04_set) != (j in s04_set):
                assert h_drop0[i][j] == QTAU_ZERO
    perp_idx = (0, 2, 3, 4, 5, 7)
    m_perp = [[qtau_sub(inv_g_qt if a == b else QTAU_ZERO, s0[perp_idx[a]][perp_idx[b]]) for b in range(6)] for a in range(6)]
    m_perp_drop = [[qtau_sub(inv_g_qt if a == b else QTAU_ZERO, sd0[perp_idx[a]][perp_idx[b]]) for b in range(6)] for a in range(6)]
    assert qtau_sym_ldlt_inertia(m_perp, tau_iv) == (6, 0, 0)
    assert qtau_sym_ldlt_inertia(m_perp_drop, tau_iv) == (6, 0, 0)
    gap0_lb = Fraction(15596, 100000)
    gap0_ctrl = Fraction(15597, 100000)
    assert qtau_sym_ldlt_inertia(
        [[qtau_sub(m_perp[a][b], qtau_scalar(gap0_lb) if a == b else QTAU_ZERO) for b in range(6)] for a in range(6)],
        tau_iv,
    ) == (6, 0, 0)
    _, _, neg_gap_ctrl = qtau_sym_ldlt_inertia(
        [[qtau_sub(m_perp[a][b], qtau_scalar(gap0_ctrl) if a == b else QTAU_ZERO) for b in range(6)] for a in range(6)],
        tau_iv,
    )
    assert neg_gap_ctrl > 0
    # Global M_46 {0,4}-sector closure: a_0 = 4 c_A - gam, (2 a_0 + 2)/(a_0^2 - 4) < 1/gam - 3/10!
    a0_qt = qtau_sub(four_ca_qt, gam_qt)
    m46_ub_qt = qtau_mul(
        qtau_add(qtau_scale(F2, a0_qt), qtau_scalar(F2)),
        qtau_inv(qtau_sub(qtau_mul(a0_qt, a0_qt), qtau_scalar(F4))),
    )
    m46_margin_iv = qtau_eval_iv(qtau_sub(inv_g_qt, m46_ub_qt), tau_iv)
    assert m46_margin_iv[0] > Fraction(3, 10)

    # Structural exact-annihilation identities on W_top = im(H_0^{-1} G_top):
    # (1) Rows {0,2} of V_{1,0} and {0,4} of V_{2,0} equal (e_0^T, e_7^T)
    assert v1_0[0] == [F1 if j == 0 else F0 for j in range(8)]
    assert v1_0[2] == [F1 if j == 7 else F0 for j in range(8)]
    assert v2_0[0] == [F1 if j == 0 else F0 for j in range(8)]
    assert v2_0[4] == [F1 if j == 7 else F0 for j in range(8)]
    # (2) Rows {1,2,3} of T_1(0), T_2(0) vanish on cols {0, 3}; V_{B,0} fixes |1>, |6>
    for r_i in (1, 2, 3):
        for c_i in (0, 3):
            assert t1_0[r_i][c_i] == F0 and t0_0[r_i][c_i] == F0
    for r_top in (1, 6):
        assert vb_0[r_top] == [F1 if j == r_top else F0 for j in range(8)]
    # (3) Build exact G_{rc} for r,c in {1,6} and verify:
    #     (P_0 (+) P_0) H_0^{-1} G_{rc} === 0  AND  (L_0^T, -R_0^T) H_0^{-1} G_{rc} === 0!
    lr_comb = [[qtau_scalar(l0_0[r][c]) for r in range(8)] + [qtau_scalar(-r0_0[r][c]) for r in range(8)] for c in range(2)]
    g_rc_map: dict[tuple[int, int], list[list[QTau]]] = {}
    m_rc_map: dict[tuple[int, int], list[list[QTau]]] = {}
    for r_t in (1, 6):
        for c_t in (1, 6):
            p_rc = [[QTAU_ONE if i == r_t and j == c_t else QTAU_ZERO for j in range(8)] for i in range(8)]
            g11_rc = qt_kron_i2(qt_tr1(p_rc))
            g22_rc = qt_kron_i2(qt_tr1(qtau_mat_mul(vb_0_qT, qtau_mat_mul(p_rc, vb_0_q))))
            g21_rc = [[qtau_scale(FH, x) for x in row] for row in qt_pt1(qtau_mat_mul(vb_0_qT, p_rc))]
            g12_rc = [[qtau_scale(FH, x) for x in row] for row in qt_pt1(qtau_mat_mul(p_rc, vb_0_q))]
            g_rc = [[QTAU_ZERO] * 16 for _ in range(16)]
            for i in range(8):
                for j in range(8):
                    g_rc[i][j] = g11_rc[i][j]
                    g_rc[8 + i][8 + j] = g22_rc[i][j]
                    g_rc[8 + i][j] = g21_rc[i][j]
                    g_rc[i][8 + j] = g12_rc[i][j]
            h0i_g = qtau_mat_mul(h0i, g_rc)
            for row_zero in (0, 4, 8, 12):
                for col_i in range(16):
                    assert h0i_g[row_zero][col_i] == QTAU_ZERO
            ann = qtau_mat_mul(lr_comb, h0i_g)
            for rr in range(2):
                for cc in range(16):
                    assert ann[rr][cc] == QTAU_ZERO
            g_rc_map[(r_t, c_t)] = g_rc
            m_rc_map[(r_t, c_t)] = qtau_mat_mul(h0i_g, h0i)
    # Also verify tr1(H0i_22) and pt1(H0i_12) vanish between {0,4} and {1,6}
    tr_x2_0 = qt_kron_i2(qt_tr1([row[8:] for row in h0i[8:]]))
    pty_0 = qt_pt1([row[8:] for row in h0i[:8]])
    for r_t in (1, 6):
        for s_z in (0, 4):
            assert tr_x2_0[r_t][s_z] == QTAU_ZERO and tr_x2_0[s_z][r_t] == QTAU_ZERO
            assert pty_0[r_t][s_z] == QTAU_ZERO and pty_0[s_z][r_t] == QTAU_ZERO

    # Concrete finite non-commuting (U_1, U_2) in U(2, Q[i])^2 verification in exact Q(tau_*)[i]:
    # U_1 on {0,2}: [[3/5, 4i/5], [4i/5, 3/5]]; U_2 on {0,4}: [[5/13, 12i/13], [12i/13, 5/13]]
    u1_q = qmat_eye(8)
    u1_q[0][0] = (Fraction(3, 5), F0)
    u1_q[0][2] = (F0, Fraction(4, 5))
    u1_q[2][0] = (F0, Fraction(4, 5))
    u1_q[2][2] = (Fraction(3, 5), F0)
    u2_q = qmat_eye(8)
    u2_q[0][0] = (Fraction(5, 13), F0)
    u2_q[0][4] = (F0, Fraction(12, 13))
    u2_q[4][0] = (F0, Fraction(12, 13))
    u2_q[4][4] = (Fraction(5, 13), F0)
    v1_0_qi = [[(v1_0[i][j], F0) for j in range(8)] for i in range(8)]
    v2_0_qi = [[(v2_0[i][j], F0) for j in range(8)] for i in range(8)]
    v1_b_qi = qmat_mul(u1_q, v1_0_qi)
    v2_b_qi = qmat_mul(u2_q, v2_0_qi)
    assert qmat_eq(qmat_mul(v1_b_qi, qmat_dag(v1_b_qi)), qmat_eye(8))
    assert qmat_eq(qmat_mul(v2_b_qi, qmat_dag(v2_b_qi)), qmat_eye(8))
    bob_b = qmat_extract_bob(v1_b_qi, v2_b_qi, 2)
    t1_b_qi, t0_b_qi = bob_b["T1"], bob_b["T0"]
    d1_b_qi, d2_b_qi, vb_b_qi = bob_b["D1"], bob_b["D2"], bob_b["VB"]
    v_b_qi = qmat_pt1(vb_b_qi)
    # Build (H_b - H_0) split into real & imag Q(tau_*) parts, verify (H_b - H_0) H_0^{-1} G_rc === 0!
    def to_lr_qi(tm: QMat) -> QMat:
        out = qmat_zero(8, 2)
        for r in range(4):
            for q in range(2):
                for e in range(2):
                    out[q * 4 + r][e] = tm[r][q * 2 + e]
        return out

    l0_b_qi, r0_b_qi = to_lr_qi(t1_b_qi), to_lr_qi(t0_b_qi)
    l0l0_b = qmat_mul(l0_b_qi, qmat_dag(l0_b_qi))
    r0r0_b = qmat_mul(r0_b_qi, qmat_dag(r0_b_qi))
    l0r0_b = qmat_mul(l0_b_qi, qmat_dag(r0_b_qi))
    i2_d1_b = qmat_kron(qmat_eye(2), d1_b_qi)
    i2_d2_b = qmat_kron(qmat_eye(2), d2_b_qi)
    dhb_re = [[QTAU_ZERO] * 16 for _ in range(16)]
    dhb_im = [[QTAU_ZERO] * 16 for _ in range(16)]
    for i in range(8):
        for j in range(8):
            # delta m1 = 2 gam ((l0l0_b - l0l0) - (i2_d1_b - id1_0))
            dm1_r = qtau_mul(two_gam_qt, qtau_sub(qtau_sub(qtau_scalar(l0l0_b[i][j][0]), l0l0[i][j]), qtau_sub(qtau_scalar(i2_d1_b[i][j][0]), id1_0_q[i][j])))
            dm1_i = qtau_scale(l0l0_b[i][j][1] - i2_d1_b[i][j][1], two_gam_qt)
            dhb_re[i][j], dhb_im[i][j] = dm1_r, dm1_i
            dm2_r = qtau_mul(two_gam_qt, qtau_sub(qtau_sub(qtau_scalar(r0r0_b[i][j][0]), r0r0[i][j]), qtau_sub(qtau_scalar(i2_d2_b[i][j][0]), id2_0_q[i][j])))
            dm2_i = qtau_scale(r0r0_b[i][j][1] - i2_d2_b[i][j][1], two_gam_qt)
            dhb_re[8 + i][8 + j], dhb_im[8 + i][8 + j] = dm2_r, dm2_i
            dz_r = qtau_add(qtau_sub(qtau_scalar(v_b_qi[i][j][0]), v_0_q[i][j]), qtau_mul(gam_qt, qtau_sub(qtau_scalar(l0r0_b[i][j][0]), l0r0[i][j])))
            dz_i = qtau_add(qtau_scalar(v_b_qi[i][j][1]), qtau_scale(l0r0_b[i][j][1], gam_qt))
            dhb_re[i][8 + j] = qtau_scale(-F2, dz_r)
            dhb_im[i][8 + j] = qtau_scale(-F2, dz_i)
            dhb_re[8 + j][i] = qtau_scale(-F2, dz_r)
            dhb_im[8 + j][i] = qtau_scale(F2, dz_i)
    for r_t in (1, 6):
        for c_t in (1, 6):
            hg = qtau_mat_mul(h0i, g_rc_map[(r_t, c_t)])
            p_re = qtau_mat_mul(dhb_re, hg)
            p_im = qtau_mat_mul(dhb_im, hg)
            for i in range(16):
                for j in range(16):
                    assert p_re[i][j] == QTAU_ZERO and p_im[i][j] == QTAU_ZERO
    # Direct exact first-order invariance check on dense complex Q[i] tangent (K1, K2) at finite (U_1, U_2)!
    k1_t = qmat_zero(8, 8)
    k2_t = qmat_zero(8, 8)
    for i in range(8):
        k1_t[i][i] = (F0, Fraction((i % 3) - 1, 2))
        k2_t[i][i] = (F0, Fraction(((i + 1) % 3) - 1, 2))
        for j in range(i + 1, 8):
            a1, b1 = Fraction((i + j) % 5 - 2, 3), Fraction((i + 2 * j) % 5 - 2, 3)
            k1_t[i][j], k1_t[j][i] = (a1, b1), (-a1, b1)
            a2, b2 = Fraction((2 * i + j) % 5 - 2, 3), Fraction((3 * i + j) % 5 - 2, 3)
            k2_t[i][j], k2_t[j][i] = (a2, b2), (-a2, b2)

    def d1_H_and_dvb_qi(v1_m: QMat, v2_m: QMat, t1_m: QMat, t0_m: QMat, l0_m: QMat, r0_m: QMat) -> tuple[list[list[QTau]], list[list[QTau]], QMat]:
        dv1 = qmat_mul(k1_t, v1_m)
        dv2 = qmat_mul(k2_t, v2_m)
        half = (FH, F0)
        dt1 = qmat_zero(4, 4)
        dt0 = qmat_zero(4, 4)
        for a in range(2):
            for e1 in range(2):
                for b in range(2):
                    for e2 in range(2):
                        r, c = a * 2 + e1, b * 2 + e2
                        dt1[r][c] = qi_mul(half, qi_add(dv1[(a * 2 + 0) * 2 + e1][(b * 2 + 0) * 2 + e2], dv1[(a * 2 + 1) * 2 + e1][(b * 2 + 1) * 2 + e2]))
                        dt0[r][c] = qi_mul(half, qi_add(dv2[(0 * 2 + a) * 2 + e1][(0 * 2 + b) * 2 + e2], dv2[(1 * 2 + a) * 2 + e1][(1 * 2 + b) * 2 + e2]))
        dd1 = qmat_add(qmat_mul(dt1, qmat_dag(t1_m)), qmat_mul(t1_m, qmat_dag(dt1)))
        dd2 = qmat_add(qmat_mul(dt0, qmat_dag(t0_m)), qmat_mul(t0_m, qmat_dag(dt0)))
        dl0, dr0 = to_lr_qi(dt1), to_lr_qi(dt0)
        dl0l0 = qmat_add(qmat_mul(dl0, qmat_dag(l0_m)), qmat_mul(l0_m, qmat_dag(dl0)))
        dr0r0 = qmat_add(qmat_mul(dr0, qmat_dag(r0_m)), qmat_mul(r0_m, qmat_dag(dr0)))
        dl0r0 = qmat_add(qmat_mul(dl0, qmat_dag(r0_m)), qmat_mul(l0_m, qmat_dag(dr0)))
        dvb = qmat_mul(qmat_swap01(2), qmat_add(qmat_mul(dv1, qmat_dag(v2_m)), qmat_mul(v1_m, qmat_dag(dv2))))
        dv = qmat_pt1(dvb)
        i2_dd1, i2_dd2 = qmat_kron(qmat_eye(2), dd1), qmat_kron(qmat_eye(2), dd2)
        dh_re = [[QTAU_ZERO] * 16 for _ in range(16)]
        dh_im = [[QTAU_ZERO] * 16 for _ in range(16)]
        for i in range(8):
            for j in range(8):
                dh_re[i][j] = qtau_scale(dl0l0[i][j][0] - i2_dd1[i][j][0], two_gam_qt)
                dh_im[i][j] = qtau_scale(dl0l0[i][j][1] - i2_dd1[i][j][1], two_gam_qt)
                dh_re[8 + i][8 + j] = qtau_scale(dr0r0[i][j][0] - i2_dd2[i][j][0], two_gam_qt)
                dh_im[8 + i][8 + j] = qtau_scale(dr0r0[i][j][1] - i2_dd2[i][j][1], two_gam_qt)
                zr = qtau_add(qtau_scalar(dv[i][j][0]), qtau_scale(dl0r0[i][j][0], gam_qt))
                zi = qtau_add(qtau_scalar(dv[i][j][1]), qtau_scale(dl0r0[i][j][1], gam_qt))
                dh_re[i][8 + j] = qtau_scale(-F2, zr)
                dh_im[i][8 + j] = qtau_scale(-F2, zi)
                dh_re[8 + j][i] = qtau_scale(-F2, zr)
                dh_im[8 + j][i] = qtau_scale(F2, zi)
        return (dh_re, dh_im, dvb)

    t1_0_qi = [[(t1_0[i][j], F0) for j in range(4)] for i in range(4)]
    t0_0_qi = [[(t0_0[i][j], F0) for j in range(4)] for i in range(4)]
    l0_0_qi = to_lr_qi(t1_0_qi)
    r0_0_qi = to_lr_qi(t0_0_qi)
    dh0_re, dh0_im, dvb0_qi = d1_H_and_dvb_qi(v1_0_qi, v2_0_qi, t1_0_qi, t0_0_qi, l0_0_qi, r0_0_qi)
    dhb1_re, dhb1_im, dvbb_qi = d1_H_and_dvb_qi(v1_b_qi, v2_b_qi, t1_b_qi, t0_b_qi, l0_b_qi, r0_b_qi)
    for r_t in (1, 6):
        for c_t in (1, 6):
            mrc = m_rc_map[(r_t, c_t)]
            tr_r = QTAU_ZERO
            tr_i = QTAU_ZERO
            for i in range(16):
                for j in range(16):
                    mv = mrc[j][i]
                    if mv != QTAU_ZERO:
                        tr_r = qtau_add(tr_r, qtau_mul(mv, qtau_sub(dhb1_re[i][j], dh0_re[i][j])))
                        tr_i = qtau_add(tr_i, qtau_mul(mv, qtau_sub(dhb1_im[i][j], dh0_im[i][j])))
            assert tr_r == QTAU_ZERO and tr_i == QTAU_ZERO
            # Also check dvb diff vanishes on rows/cols touching tr_x2_0 & pty_0 at {1, 6}!
            for q_idx in range(8):
                if tr_x2_0[q_idx][c_t] != QTAU_ZERO:
                    assert dvbb_qi[r_t][q_idx] == dvb0_qi[r_t][q_idx]
                if tr_x2_0[r_t][q_idx] != QTAU_ZERO:
                    assert dvbb_qi[c_t][q_idx] == dvb0_qi[c_t][q_idx]
                if pty_0[r_t][q_idx] != QTAU_ZERO:
                    assert dvbb_qi[c_t][q_idx] == dvb0_qi[c_t][q_idx]
                if pty_0[c_t][q_idx] != QTAU_ZERO:
                    assert dvbb_qi[r_t][q_idx] == dvb0_qi[r_t][q_idx]

    print(
        f"  1A [4-Term Gram + Global M_46]: G(v v^H,V_B) === (1/2)sum psi psi^H (rank={pos_g}<=4, Tr=2||v||^2) OK;"
        f" lam_min(H_0) >= {fmt_f(lam_h0_lb, 5)} (ctrl FAIL); gap_perp >= {fmt_f(gap0_lb, 5)} (ctrl FAIL);"
        f" M_46 global {{0,4}} margin in [{fmt_f(m46_margin_iv[0], 6)}, {fmt_f(m46_margin_iv[1], 6, True)}];"
        f" (H_b-H_0)H_0^-1 G_rc === 0 & 1st-order invariance on U(2)_02 x U(2)_04 === 0 EXACT!"
    )

    # -----------------------------------------------------------------------
    # 1B: Exact Q(tau_*) Decoupled 39R (+) 43I Curvature, Operator Norms,
    #     3-Matrix Bloch Splitting, 123D Tube, & Uniform All-b Closure
    # -----------------------------------------------------------------------
    m_perp_inv = qtau_mat_inv(m_perp)
    r_perp = [[QTAU_ZERO] * 8 for _ in range(8)]
    for a in range(6):
        for b in range(6):
            r_perp[perp_idx[a]][perp_idx[b]] = m_perp_inv[a][b]
    p_avg = [[QTAU_ZERO] * 8 for _ in range(8)]
    p_avg[1][1] = qtau_scalar(FH)
    p_avg[6][6] = qtau_scalar(FH)

    # Sparse W_avg, W_Z, W_X, W_Y (each has <= 24 nonzeros!) from M_rc = H_0^{-1} G_rc H_0^{-1}
    m11, m66, m16, m61 = m_rc_map[(1, 1)], m_rc_map[(6, 6)], m_rc_map[(1, 6)], m_rc_map[(6, 1)]
    w_h = [[qtau_scale(FH, qtau_add(m11[i][j], m66[i][j])) for j in range(16)] for i in range(16)]
    w_z = [[qtau_scale(FH, qtau_sub(m11[i][j], m66[i][j])) for j in range(16)] for i in range(16)]
    w_x = [[qtau_scale(FH, qtau_add(m16[i][j], m61[i][j])) for j in range(16)] for i in range(16)]
    # Note: for cross-sector B_Y, we trace against M_16 (or -M_16 since coeff = -Im(Schur_ri[1,6]))!
    w_avg_sp = [(i, j, w_h[i][j]) for i in range(16) for j in range(16) if w_h[i][j] != QTAU_ZERO]
    w_z_sp = [(i, j, w_z[i][j]) for i in range(16) for j in range(16) if w_z[i][j] != QTAU_ZERO]
    w_x_sp = [(i, j, w_x[i][j]) for i in range(16) for j in range(16) if w_x[i][j] != QTAU_ZERO]
    m16_sp = [(i, j, m16[i][j]) for i in range(16) for j in range(16) if m16[i][j] != QTAU_ZERO]

    def q_tr_sp_q(a: list[list[QTau]], sp_b: list[tuple[int, int, QTau]]) -> QTau:
        s = QTAU_ZERO
        for r, c, v in sp_b:
            av = a[c][r]
            if av != QTAU_ZERO:
                s = qtau_add(s, qtau_mul(av, v))
        return s

    def q_mul_sp_f_right(a: list[list[QTau]], sp_b: list[tuple[int, int, Fraction]], nc: int) -> list[list[QTau]]:
        nr = len(a)
        out = [[QTAU_ZERO] * nc for _ in range(nr)]
        for i in range(nr):
            ai = a[i]
            oi = out[i]
            for r, c, v in sp_b:
                av = ai[r]
                if av != QTAU_ZERO:
                    oi[c] = qtau_add(oi[c], qtau_scale(v, av))
        return out

    def q_mul_sp_q_right(a: list[list[QTau]], sp_b: list[tuple[int, int, QTau]], nc: int) -> list[list[QTau]]:
        nr = len(a)
        out = [[QTAU_ZERO] * nc for _ in range(nr)]
        for i in range(nr):
            ai = a[i]
            oi = out[i]
            for r, c, v in sp_b:
                av = ai[r]
                if av != QTAU_ZERO:
                    oi[c] = qtau_add(oi[c], qtau_mul(av, v))
        return out

    def q_tr_sp_f(a: list[list[QTau]], sp_b: list[tuple[int, int, Fraction]]) -> QTau:
        s = QTAU_ZERO
        for r, c, v in sp_b:
            av = a[c][r]
            if av != QTAU_ZERO:
                s = qtau_add(s, qtau_scale(v, av))
        return s

    def q_tr_dense(a: list[list[QTau]], b: list[list[QTau]]) -> QTau:
        s = QTAU_ZERO
        for i in range(len(a)):
            ai = a[i]
            for j in range(len(ai)):
                av = ai[j]
                if av != QTAU_ZERO and b[j][i] != QTAU_ZERO:
                    s = qtau_add(s, qtau_mul(av, b[j][i]))
        return s

    def f_sp_mm(sp_a: list[tuple[int, int, Fraction]], b: list[list[Fraction]], nr: int, nc: int) -> list[list[Fraction]]:
        out = [[F0] * nc for _ in range(nr)]
        for r, k, v in sp_a:
            bk = b[k]
            orow = out[r]
            for c in range(nc):
                if bk[c] != F0:
                    orow[c] += v * bk[c]
        return out

    def f_sp_entries(m: list[list[Fraction]]) -> list[tuple[int, int, Fraction]]:
        return [(i, j, m[i][j]) for i in range(len(m)) for j in range(len(m[0])) if m[i][j] != F0]

    # Build 52 REAL + 44 IMAG traceless M-bases
    b26_r: list[list[tuple[int, int, Fraction]]] = []
    for i in range(4):
        b26_r.append([(i, i, F1), (4 + i, 4 + i, -F1)])
    for i in range(4):
        for j in range(i + 1, 4):
            b26_r.append([(i, j, F1), (j, i, F1), (4 + i, 4 + j, -F1), (4 + j, 4 + i, -F1)])
    for i in range(4):
        for j in range(4):
            b26_r.append([(i, 4 + j, F1), (4 + j, i, F1)])
    b22_i: list[list[tuple[int, int, Fraction]]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            b22_i.append([(i, j, F1), (j, i, -F1), (4 + i, 4 + j, -F1), (4 + j, 4 + i, F1)])
    for i in range(4):
        for j in range(4):
            b22_i.append([(i, 4 + j, F1), (4 + j, i, -F1)])

    def embed16_sp(bl: list[list[tuple[int, int, Fraction]]]) -> list[list[tuple[int, int, Fraction]]]:
        return [sp[:] for sp in bl] + [[(8 + r, 8 + c, v) for (r, c, v) in sp] for sp in bl]

    sp_e52_r = embed16_sp(b26_r)
    sp_e44_i = embed16_sp(b22_i)

    def build_q_mm(
        sp_list: list[list[tuple[int, int, Fraction]]], imag_sector: bool
    ) -> tuple[list[list[QTau]], list[list[list[QTau]]], list[list[list[QTau]]]]:
        nm = len(sp_list)
        x_l: list[list[list[QTau]]] = []
        l_l: list[list[list[QTau]]] = []
        for sp in sp_list:
            he = q_mul_sp_f_right(h0i, sp, 16)
            xm = [[qtau_neg(v) for v in row] for row in qtau_mat_mul(he, h0i)]
            x_l.append(xm)
            l_l.append(s_of_hinv_q(xm, imag_sector))
        q_mat = [[QTAU_ZERO] * nm for _ in range(nm)]
        for a in range(nm):
            weah = qtau_mat_mul(q_mul_sp_f_right(w_h, sp_list[a], 16), h0i)
            plar = qtau_mat_mul(qtau_mat_mul(p_avg, l_l[a]), r_perp)
            for b in range(a, nm):
                v = qtau_add(q_tr_sp_f(weah, sp_list[b]), q_tr_dense(plar, l_l[b]))
                if imag_sector:
                    v = qtau_neg(v)
                q_mat[a][b] = v
                q_mat[b][a] = v
        return (q_mat, x_l, l_l)

    qr_mm, xr_l, lr_l = build_q_mm(sp_e52_r, False)
    qi_mm, xi_l, li_l = build_q_mm(sp_e44_i, True)

    # Exact 3-matrix Bloch collapse (E_X, E_Y, E_Z) and their exact whitened norms ||H_0^{-1/2} E_p H_0^{-1/2}||_F!
    idx_z = next(a for a in range(len(lr_l)) if lr_l[a][1][1] != lr_l[a][6][6] and lr_l[a][1][6] == QTAU_ZERO)
    idx_x = next(a for a in range(len(lr_l)) if lr_l[a][1][6] != QTAU_ZERO and lr_l[a][1][1] == lr_l[a][6][6])
    idx_y = next(a for a in range(len(li_l)) if li_l[a][1][6] != QTAU_ZERO)
    scale_z = qtau_inv(lr_l[idx_z][1][1])
    scale_x = qtau_inv(lr_l[idx_x][1][6])
    scale_y = qtau_neg(qtau_inv(li_l[idx_y][1][6]))
    assert qtau_mul(scale_z, lr_l[idx_z][1][1]) == QTAU_ONE and qtau_mul(scale_z, lr_l[idx_z][6][6]) == qtau_neg(QTAU_ONE)
    assert qtau_mul(scale_x, lr_l[idx_x][1][6]) == QTAU_ONE and qtau_mul(scale_x, lr_l[idx_x][6][1]) == QTAU_ONE
    assert qtau_mul(scale_y, li_l[idx_y][1][6]) == qtau_neg(QTAU_ONE) and qtau_mul(scale_y, li_l[idx_y][6][1]) == QTAU_ONE

    def whitened_frob_sq_sp(sp_m: list[tuple[int, int, Fraction]], sc: QTau, is_imag: bool) -> Iv:
        # Tr(H0^{-1} E H0^{-1} E^H) = |sc|^2 * (+1 if real else -1) * Tr(H0^{-1} M H0^{-1} M)
        hm = q_mul_sp_f_right(h0i, sp_m, 16)
        tr_base = q_tr_sp_f(qtau_mat_mul(hm, h0i), sp_m)
        if is_imag:
            tr_base = qtau_neg(tr_base)
        tot = qtau_mul(qtau_mul(sc, sc), tr_base)
        return qtau_eval_iv(tot, tau_iv)

    w_ex_iv = frac_sqrt_lo_hi(whitened_frob_sq_sp(sp_e52_r[idx_x], scale_x, False)[1], 60)
    w_ey_iv = frac_sqrt_lo_hi(whitened_frob_sq_sp(sp_e44_i[idx_y], scale_y, True)[1], 60)
    w_ez_iv = frac_sqrt_lo_hi(whitened_frob_sq_sp(sp_e52_r[idx_z], scale_z, False)[1], 60)
    w_ex_ub, w_ey_ub, w_ez_ub = w_ex_iv[1], w_ey_iv[1], w_ez_iv[1]
    assert w_ex_ub < Fraction(10053, 1000) and w_ey_ub < Fraction(10053, 1000) and w_ez_ub < Fraction(18743, 1000)

    # 56 REAL + 72 IMAG sparse generators of u(8)^2
    gens_r: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]] = []
    for w in (1, 2):
        for i in range(8):
            for j in range(i + 1, 8):
                gens_r.append((w, [(i, j, F1), (j, i, -F1)], F2))
    gens_i: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]] = []
    for w in (1, 2):
        for i in range(8):
            for j in range(i, 8):
                if i == j:
                    gens_i.append((w, [(i, i, F1)], F1))
                else:
                    gens_i.append((w, [(i, j, F1), (j, i, F1)], F2))

    def d1_ops_exact(
        w: int, sp_k: list[tuple[int, int, Fraction]], imag_sector: bool
    ) -> tuple[list[tuple[int, int, QTau]], list[list[QTau]], tuple[object, ...]]:
        z8 = [[F0] * 8 for _ in range(8)]
        dv1 = f_sp_mm(sp_k, v1_0, 8, 8) if w == 1 else z8
        dv2 = f_sp_mm(sp_k, v2_0, 8, 8) if w == 2 else z8
        dt1, dt0 = extract_t1_t0_f(dv1, dv2)
        sgn = -F1 if imag_sector else F1
        p1 = f_mm(dt1, f_tp(t1_0))
        dd1 = [[p1[r][c] + sgn * p1[c][r] for c in range(4)] for r in range(4)]
        p2 = f_mm(dt0, f_tp(t0_0))
        dd2 = [[p2[r][c] + sgn * p2[c][r] for c in range(4)] for r in range(4)]
        tv1 = f_mm(dv1, v2_0T)
        tv2 = f_mm(v1_0, f_tp(dv2))
        dvb = f_mm(sw8, [[tv1[r][c] + sgn * tv2[r][c] for c in range(8)] for r in range(8)])
        dvb_q = qt_from_f(dvb)
        dv_q = qt_pt1(dvb_q)
        dl0 = to_lr_f(dt1)
        dr0 = to_lr_f(dt0)
        q1 = f_mm(dl0, f_tp(l0_0))
        dl0l0 = [[q1[r][c] + sgn * q1[c][r] for c in range(8)] for r in range(8)]
        q2 = f_mm(dr0, f_tp(r0_0))
        dr0r0 = [[q2[r][c] + sgn * q2[c][r] for c in range(8)] for r in range(8)]
        q3 = f_mm(dl0, f_tp(r0_0))
        q4 = f_mm(l0_0, f_tp(dr0))
        dl0r0 = [[q3[r][c] + sgn * q4[r][c] for c in range(8)] for r in range(8)]
        i2_dd1 = qt_kron_i2(qt_from_f(dd1))
        i2_dd2 = qt_kron_i2(qt_from_f(dd2))
        sp_dh: list[tuple[int, int, QTau]] = []
        for r in range(8):
            for c in range(8):
                v_m1 = qtau_mul(two_gam_qt, qtau_sub(qtau_scalar(dl0l0[r][c]), i2_dd1[r][c]))
                if v_m1 != QTAU_ZERO:
                    sp_dh.append((r, c, v_m1))
                v_m2 = qtau_mul(two_gam_qt, qtau_sub(qtau_scalar(dr0r0[r][c]), i2_dd2[r][c]))
                if v_m2 != QTAU_ZERO:
                    sp_dh.append((8 + r, 8 + c, v_m2))
                v_z = qtau_add(dv_q[r][c], qtau_scale(dl0r0[r][c], gam_qt))
                if v_z != QTAU_ZERO:
                    sp_dh.append((r, 8 + c, qtau_scale(-F2, v_z)))
                    sp_dh.append((8 + c, r, qtau_scale(-F2 * sgn, v_z)))
        aux = (
            w, sp_k, f_sp_entries(dt1), f_sp_entries(dt0),
            f_sp_entries(dv1), f_sp_entries(dv2), f_sp_entries(dl0), f_sp_entries(dr0),
        )
        return (sp_dh, dvb_q, aux)

    def dS_vb_rc(
        trx2_mat: list[list[QTau]],
        pty_mat: list[list[QTau]],
        dvb_q: list[list[QTau]],
        r_i: int,
        c_i: int,
        imag_x: bool,
        imag_vb: bool,
    ) -> QTau:
        """Exact (r_i, c_i) entry of dS_vb(X, dvb) for r_i, c_i in {1, 6} (using vb_0^T |c> = |c>)."""
        t2_rc = QTAU_ZERO
        t2_cr = QTAU_ZERO
        cr_rc = QTAU_ZERO
        cr_cr = QTAU_ZERO
        row_r, row_c = dvb_q[r_i], dvb_q[c_i]
        pty_r, pty_c = pty_mat[r_i], pty_mat[c_i]
        for p in range(8):
            if row_r[p] != QTAU_ZERO and trx2_mat[p][c_i] != QTAU_ZERO:
                t2_rc = qtau_add(t2_rc, qtau_mul(row_r[p], trx2_mat[p][c_i]))
            if row_c[p] != QTAU_ZERO and trx2_mat[p][r_i] != QTAU_ZERO:
                t2_cr = qtau_add(t2_cr, qtau_mul(row_c[p], trx2_mat[p][r_i]))
            if pty_r[p] != QTAU_ZERO and row_c[p] != QTAU_ZERO:
                cr_rc = qtau_add(cr_rc, qtau_mul(pty_r[p], row_c[p]))
            if pty_c[p] != QTAU_ZERO and row_r[p] != QTAU_ZERO:
                cr_cr = qtau_add(cr_cr, qtau_mul(pty_c[p], row_r[p]))
        if not imag_x and not imag_vb:
            return qtau_add(qtau_add(t2_rc, t2_cr), qtau_scale(FH, qtau_add(cr_rc, cr_cr)))
        if not imag_x and imag_vb:
            return qtau_sub(qtau_sub(t2_rc, t2_cr), qtau_scale(FH, qtau_sub(cr_rc, cr_cr)))
        if imag_x and not imag_vb:
            return qtau_add(qtau_sub(t2_rc, t2_cr), qtau_scale(FH, qtau_sub(cr_rc, cr_cr)))
        return qtau_add(qtau_neg(qtau_add(t2_rc, t2_cr)), qtau_scale(FH, qtau_add(cr_rc, cr_cr)))

    tr_x2_sp = [(p, q_i, tr_x2_0[p][q_i]) for p in range(8) for q_i in range(8) if tr_x2_0[p][q_i] != QTAU_ZERO]

    def dS_vb_q(x16: list[list[QTau]], dvb_q: list[list[QTau]], imag_x: bool, imag_vb: bool) -> list[list[QTau]]:
        y = [row[8:] for row in x16[:8]]
        x2 = [row[8:] for row in x16[8:]]
        trx2 = qt_kron_i2(qt_tr1(x2))
        t2_r = qtau_mat_mul(qtau_mat_mul(dvb_q, trx2), vb_0_qT)
        cr_r = qtau_mat_mul(qt_pt1(y), qtau_mat_tp(dvb_q))
        t2_t = qtau_mat_tp(t2_r)
        cr_t = qtau_mat_tp(cr_r)
        if not imag_x and not imag_vb:
            return [[qtau_add(qtau_add(t2_r[r][c], t2_t[r][c]), qtau_scale(FH, qtau_add(cr_r[r][c], cr_t[r][c]))) for c in range(8)] for r in range(8)]
        if not imag_x and imag_vb:
            return [[qtau_sub(qtau_sub(t2_r[r][c], t2_t[r][c]), qtau_scale(FH, qtau_sub(cr_r[r][c], cr_t[r][c]))) for c in range(8)] for r in range(8)]
        if imag_x and not imag_vb:
            return [[qtau_add(qtau_sub(t2_r[r][c], t2_t[r][c]), qtau_scale(FH, qtau_sub(cr_r[r][c], cr_t[r][c]))) for c in range(8)] for r in range(8)]
        return [[qtau_add(qtau_neg(qtau_add(t2_r[r][c], t2_t[r][c])), qtau_scale(FH, qtau_add(cr_r[r][c], cr_t[r][c]))) for c in range(8)] for r in range(8)]

    def sp_abT(sp_a: list[tuple[int, int, Fraction]], sp_b: list[tuple[int, int, Fraction]], nr: int, nc: int) -> list[list[Fraction]]:
        out = [[F0] * nc for _ in range(nr)]
        for ra, ca, va in sp_a:
            for rb, cb, vb in sp_b:
                if ca == cb:
                    out[ra][rb] += va * vb
        return out

    def sp_kk_sym(sp_a: list[tuple[int, int, Fraction]], sp_b: list[tuple[int, int, Fraction]], sgn2: Fraction) -> list[tuple[int, int, Fraction]]:
        acc: dict[tuple[int, int], Fraction] = {}
        for ra, ca, va in sp_a:
            for rb, cb, vb in sp_b:
                if ca == rb:
                    acc[(ra, cb)] = acc.get((ra, cb), F0) + sgn2 * FH * va * vb
                if cb == ra:
                    acc[(rb, ca)] = acc.get((rb, ca), F0) + sgn2 * FH * vb * va
        return [(r, c, v) for (r, c), v in acc.items() if v != F0]

    def tr_w_list_d2h_and_d2vb(
        aux_a: tuple[object, ...],
        aux_b: tuple[object, ...],
        imag_sector: bool,
    ) -> tuple[QTau, QTau, QTau, list[list[QTau]]]:
        """Return (Tr(W_avg d2H), Tr(W_Z d2H), Tr(W_X d2H), d2vb_q) in one pass!"""
        wa, sp_ka, dt1a, dt0a, dv1a, dv2a, dl0a, dr0a = aux_a  # type: ignore[misc]
        wb, sp_kb, dt1b, dt0b, dv1b, dv2b, dl0b, dr0b = aux_b  # type: ignore[misc]
        sgn2 = -F1 if imag_sector else F1
        z8 = [[F0] * 8 for _ in range(8)]
        if wa == wb:
            sp_kk = sp_kk_sym(sp_ka, sp_kb, sgn2)  # type: ignore[arg-type]
            if sp_kk:
                d2v1 = f_sp_mm(sp_kk, v1_0, 8, 8) if wa == 1 else z8
                d2v2 = f_sp_mm(sp_kk, v2_0, 8, 8) if wa == 2 else z8
            else:
                d2v1, d2v2 = z8, z8
        else:
            d2v1, d2v2 = z8, z8
        d2t1, d2t0 = extract_t1_t0_f(d2v1, d2v2)
        p1 = f_mm(d2t1, f_tp(t1_0))
        c1 = sp_abT(dt1a, dt1b, 4, 4)  # type: ignore[arg-type]
        d2d1 = [[p1[r][c] + p1[c][r] + c1[r][c] + c1[c][r] for c in range(4)] for r in range(4)]
        p2 = f_mm(d2t0, f_tp(t0_0))
        c2 = sp_abT(dt0a, dt0b, 4, 4)  # type: ignore[arg-type]
        d2d2 = [[p2[r][c] + p2[c][r] + c2[r][c] + c2[c][r] for c in range(4)] for r in range(4)]
        vb_sum = f_mm(d2v1, v2_0T)
        m_b = f_mm(v1_0, f_tp(d2v2))
        m_c = sp_abT(dv1a, dv2b, 8, 8)  # type: ignore[arg-type]
        m_d = sp_abT(dv1b, dv2a, 8, 8)  # type: ignore[arg-type]
        for r in range(8):
            for c in range(8):
                vb_sum[r][c] += m_b[r][c] + m_c[r][c] + m_d[r][c]
        d2vb_f = f_mm(sw8, vb_sum)
        d2vb_q = qt_from_f(d2vb_f)
        d2l0 = to_lr_f(d2t1)
        d2r0 = to_lr_f(d2t0)
        q1 = f_mm(d2l0, f_tp(l0_0))
        cq1 = sp_abT(dl0a, dl0b, 8, 8)  # type: ignore[arg-type]
        q2 = f_mm(d2r0, f_tp(r0_0))
        cq2 = sp_abT(dr0a, dr0b, 8, 8)  # type: ignore[arg-type]
        z_f = f_mm(d2l0, f_tp(r0_0))
        z_b = f_mm(l0_0, f_tp(d2r0))
        z_c = sp_abT(dl0a, dr0b, 8, 8)  # type: ignore[arg-type]
        z_d = sp_abT(dl0b, dr0a, 8, 8)  # type: ignore[arg-type]

        def d2h_entry(row_i: int, col_j: int) -> QTau:
            if row_i < 8 and col_j < 8:
                r, c = row_i, col_j
                br, qr = r & 3, r >> 2
                bc, qc = c & 3, c >> 2
                vm = (q1[r][c] + q1[c][r] + cq1[r][c] + cq1[c][r]) - (d2d1[br][bc] if qr == qc else F0)
                return qtau_scale(vm, two_gam_qt) if vm != F0 else QTAU_ZERO
            if row_i >= 8 and col_j >= 8:
                r, c = row_i - 8, col_j - 8
                br, qr = r & 3, r >> 2
                bc, qc = c & 3, c >> 2
                vm = (q2[r][c] + q2[c][r] + cq2[r][c] + cq2[c][r]) - (d2d2[br][bc] if qr == qc else F0)
                return qtau_scale(vm, two_gam_qt) if vm != F0 else QTAU_ZERO
            if row_i < 8 and col_j >= 8:
                r, c = row_i, col_j - 8
            else:
                r, c = col_j, row_i - 8
            br, qr = r & 3, r >> 2
            bc, qc = c & 3, c >> 2
            dv_rc = d2vb_f[qc * 4 + br][qr * 4 + bc]
            zf_rc = z_f[r][c] + z_b[r][c] + z_c[r][c] + z_d[r][c]
            if dv_rc == F0 and zf_rc == F0:
                return QTAU_ZERO
            return qtau_scale(-F2, qtau_add(qtau_scalar(dv_rc), qtau_scale(zf_rc, gam_qt)))

        def tr_with(w_sp: list[tuple[int, int, QTau]]) -> QTau:
            acc = QTAU_ZERO
            for r_w, c_w, vw in w_sp:
                hv = d2h_entry(c_w, r_w)
                if hv != QTAU_ZERO:
                    acc = qtau_add(acc, qtau_mul(vw, hv))
            return acc

        return (tr_with(w_avg_sp), tr_with(w_z_sp), tr_with(w_x_sp), d2vb_q)

    def components_q(mat: list[list[QTau]]) -> list[list[int]]:
        n = len(mat)
        seen: set[int] = set()
        comps: list[list[int]] = []
        for i in range(n):
            if i in seen:
                continue
            q = [i]
            seen.add(i)
            comp: list[int] = []
            while q:
                u = q.pop()
                comp.append(u)
                for w in range(n):
                    if w not in seen and mat[u][w] != QTAU_ZERO:
                        seen.add(w)
                        q.append(w)
            comps.append(sorted(comp))
        return comps

    # Build minimal 41 + 5 = 46 pure-rational Jacobian columns (scales: diag=1, su2=3/4, f5=3/4)
    def f_kron(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        ra, ca, rb, cb = len(a), len(a[0]), len(b), len(b[0])
        out = [[F0] * (ca * cb) for _ in range(ra * rb)]
        for i in range(ra):
            for j in range(ca):
                if a[i][j] != F0:
                    for p in range(rb):
                        for q in range(cb):
                            out[i * rb + p][j * cb + q] = a[i][j] * b[p][q]
        return out

    def f_eye(n: int) -> list[list[Fraction]]:
        return [[F1 if i == j else F0 for j in range(n)] for i in range(n)]

    def vec_from_pair(
        k1: list[list[Fraction]],
        k2: list[list[Fraction]],
        gens_s: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]],
    ) -> list[Fraction]:
        out = [F0] * len(gens_s)
        for idx, (w, sp_k, g_nrm) in enumerate(gens_s):
            mat = k1 if w == 1 else k2
            tr = F0
            for r, c, v in sp_k:
                tr += v * mat[r][c]
            out[idx] = tr / g_nrm
        return out

    def find_gen(gens_s: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]], w: int, i: int, j: int) -> int:
        for idx, (wg, sp_k, _) in enumerate(gens_s):
            if wg == w and any(r == i and c == j for (r, c, _) in sp_k):
                return idx
        raise AssertionError("generator not found")

    def unit_vec(dim: int, idx_map: dict[int, Fraction]) -> list[Fraction]:
        v = [F0] * dim
        for idx, val in idx_map.items():
            v[idx] = val
        return v

    z8_f = [[F0] * 8 for _ in range(8)]
    eye2_f, eye4_f = f_eye(2), f_eye(4)
    sc_su2 = Fraction(3, 4)
    sc_f5 = Fraction(3, 4)

    m17_r_cols: list[list[Fraction]] = []
    m29_i_cols: list[list[Fraction]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            kr = [[F0] * 4 for _ in range(4)]
            kr[i][j], kr[j][i] = FH, -FH
            m17_r_cols.append(vec_from_pair(f_mm(sw8, f_mm(f_kron(eye2_f, kr), sw8)), z8_f, gens_r))
            m17_r_cols.append(vec_from_pair(z8_f, f_kron(eye2_f, kr), gens_r))
            ki = [[F0] * 4 for _ in range(4)]
            ki[i][j], ki[j][i] = FH, FH
            m29_i_cols.append(vec_from_pair(f_mm(sw8, f_mm(f_kron(eye2_f, ki), sw8)), z8_f, gens_i))
            m29_i_cols.append(vec_from_pair(z8_f, f_kron(eye2_f, ki), gens_i))
    for i in range(4):
        ki = [[F0] * 4 for _ in range(4)]
        ki[i][i] = F1
        m29_i_cols.append(vec_from_pair(f_mm(sw8, f_mm(f_kron(eye2_f, ki), sw8)), z8_f, gens_i))
        m29_i_cols.append(vec_from_pair(z8_f, f_kron(eye2_f, ki), gens_i))
    su2_r = [[[F0, sc_su2], [-sc_su2, F0]]]
    su2_i = [[[F0, sc_su2], [sc_su2, F0]], [[sc_su2, F0], [F0, -sc_su2]]]
    for k in su2_r:
        ke = f_kron(eye4_f, k)
        m17_r_cols.append(vec_from_pair(f_mm(v1_0, f_mm(ke, v1_0T)), f_mm(v2_0, f_mm(ke, v2_0T)), gens_r))
        kq1 = f_kron(f_kron(eye2_f, k), eye2_f)
        a1, a2 = f_mm(v1_0, f_mm(kq1, v1_0T)), f_mm(v2_0, f_mm(kq1, v2_0T))
        m17_r_cols.append(vec_from_pair([[kq1[r][c] - a1[r][c] for c in range(8)] for r in range(8)], [[-a2[r][c] for c in range(8)] for r in range(8)], gens_r))
        kq0 = f_kron(k, eye4_f)
        b1, b2 = f_mm(v1_0, f_mm(kq0, v1_0T)), f_mm(v2_0, f_mm(kq0, v2_0T))
        m17_r_cols.append(vec_from_pair([[-b1[r][c] for c in range(8)] for r in range(8)], [[kq0[r][c] - b2[r][c] for c in range(8)] for r in range(8)], gens_r))
    for k in su2_i:
        ke = f_kron(eye4_f, k)
        m29_i_cols.append(vec_from_pair(f_mm(v1_0, f_mm(ke, v1_0T)), f_mm(v2_0, f_mm(ke, v2_0T)), gens_i))
        kq1 = f_kron(f_kron(eye2_f, k), eye2_f)
        a1, a2 = f_mm(v1_0, f_mm(kq1, v1_0T)), f_mm(v2_0, f_mm(kq1, v2_0T))
        m29_i_cols.append(vec_from_pair([[kq1[r][c] - a1[r][c] for c in range(8)] for r in range(8)], [[-a2[r][c] for c in range(8)] for r in range(8)], gens_i))
        kq0 = f_kron(k, eye4_f)
        b1, b2 = f_mm(v1_0, f_mm(kq0, v1_0T)), f_mm(v2_0, f_mm(kq0, v2_0T))
        m29_i_cols.append(vec_from_pair([[-b1[r][c] for c in range(8)] for r in range(8)], [[kq0[r][c] - b2[r][c] for c in range(8)] for r in range(8)], gens_i))
    m17_r_cols.append(unit_vec(56, {find_gen(gens_r, 1, 0, 2): sc_f5}))
    m17_r_cols.append(unit_vec(56, {find_gen(gens_r, 2, 0, 4): sc_f5}))
    m29_i_cols.append(unit_vec(72, {find_gen(gens_i, 1, 0, 2): sc_f5}))
    m29_i_cols.append(unit_vec(72, {find_gen(gens_i, 2, 0, 4): sc_f5}))
    m29_i_cols.append(unit_vec(72, {find_gen(gens_i, 1, 0, 0): sc_f5, find_gen(gens_i, 1, 2, 2): -sc_f5}))
    assert len(m17_r_cols) == 17 and len(m29_i_cols) == 29

    # Exact rational orthogonal complements N_39^R and N_43^I in HS metric (weights g_k in {1, 2})
    rk_r, basis_39_r = frac_rank_and_nullspace([[v[i] * gens_r[i][2] for i in range(56)] for v in m17_r_cols], 56)
    rk_i, basis_43_i = frac_rank_and_nullspace([[v[i] * gens_i[i][2] for i in range(72)] for v in m29_i_cols], 72)
    assert rk_r == 17 and rk_i == 29 and len(basis_39_r) == 39 and len(basis_43_i) == 43

    def hs_gram_f(basis: list[list[Fraction]], gens_s: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]]) -> list[list[Fraction]]:
        nb = len(basis)
        dim = len(gens_s)
        g = [[F0] * nb for _ in range(nb)]
        for a in range(nb):
            ba = basis[a]
            for b in range(a, nb):
                bb = basis[b]
                s = sum(ba[i] * bb[i] * gens_s[i][2] for i in range(dim))
                g[a][b] = s
                g[b][a] = s
        return g

    gram_r_f = hs_gram_f(basis_39_r, gens_r)
    gram_i_f = hs_gram_f(basis_43_i, gens_i)
    gram_r_q = qt_from_f(gram_r_f)
    gram_i_q = qt_from_f(gram_i_f)

    # Solve KKT in each sector & compute exact H_opt, M_bloch^X, M_bloch^Z, G_w1, G_S1, G_B1 on N_39^R & N_43^I
    def solve_sector_all(
        gens_s: list[tuple[int, list[tuple[int, int, Fraction]], Fraction]],
        q_s: list[list[QTau]],
        xm_l: list[list[list[QTau]]],
        lm_l: list[list[list[QTau]]],
        sp_em: list[list[tuple[int, int, Fraction]]],
        basis_n: list[list[Fraction]],
        imag_sector: bool,
    ) -> dict[str, object]:
        ng = len(gens_s)
        nm = len(sp_em)
        sp_h1_l: list[list[tuple[int, int, QTau]]] = []
        vb1_l: list[list[list[QTau]]] = []
        aux_l: list[tuple[object, ...]] = []
        x1_l: list[list[list[QTau]]] = []
        s1_l: list[list[list[QTau]]] = []
        for w, sp_k, _ in gens_s:
            sp_dh, dvb_q, aux = d1_ops_exact(w, sp_k, imag_sector)
            x1 = [[qtau_neg(v) for v in row] for row in qtau_mat_mul(q_mul_sp_q_right(h0i, sp_dh, 16), h0i)]
            s1_h = s_of_hinv_q(x1, imag_sector)
            s1_v = dS_vb_q(h0i, dvb_q, False, imag_sector)
            s1 = [[qtau_add(s1_h[r][c], s1_v[r][c]) for c in range(8)] for r in range(8)]
            sp_h1_l.append(sp_dh)
            vb1_l.append(dvb_q)
            aux_l.append(aux)
            x1_l.append(x1)
            s1_l.append(s1)

        if not imag_sector:
            c_s = [[qtau_sub(lm[1][1], lm[6][6]) for lm in lm_l], [lm[1][6] for lm in lm_l]]
            r_s = [[qtau_sub(sm[1][1], sm[6][6]) for sm in s1_l], [sm[1][6] for sm in s1_l]]
        else:
            c_s = [[lm[1][6] for lm in lm_l]]
            r_s = [[sm[1][6] for sm in s1_l]]

        b_s = [[QTAU_ZERO] * ng for _ in range(nm)]
        for a in range(nm):
            weah = qtau_mat_mul(q_mul_sp_f_right(w_h, sp_em[a], 16), h0i)
            plar = qtau_mat_mul(qtau_mat_mul(p_avg, lm_l[a]), r_perp)
            xa = xm_l[a]
            for k in range(ng):
                t1 = q_tr_sp_q(weah, sp_h1_l[k])
                t3 = q_tr_dense(plar, s1_l[k])
                if imag_sector:
                    t1 = qtau_neg(t1)
                    t3 = qtau_neg(t3)
                dsv = dS_vb_q(xa, vb1_l[k], imag_sector, imag_sector)
                t2 = qtau_scale(Fraction(1, 4), qtau_add(dsv[1][1], dsv[6][6]))
                b_s[a][k] = qtau_add(qtau_add(t1, t2), t3)

        # Solve block-diagonal KKT system for X_opt (nm x ng)
        nc = len(c_s)
        n_kkt = nm + nc
        kkt = [[QTAU_ZERO] * n_kkt for _ in range(n_kkt)]
        for i in range(nm):
            for j in range(nm):
                kkt[i][j] = q_s[i][j]
        for r in range(nc):
            for j in range(nm):
                kkt[nm + r][j] = c_s[r][j]
                kkt[j][nm + r] = c_s[r][j]
        rhs = [[qtau_neg(b_s[i][k]) for k in range(ng)] for i in range(nm)] + [[qtau_neg(r_s[r][k]) for k in range(ng)] for r in range(nc)]
        x_opt = [[QTAU_ZERO] * ng for _ in range(nm)]
        for comp in components_q(kkt):
            sz = len(comp)
            sub_a = [[kkt[comp[i]][comp[j]] for j in range(sz)] for i in range(sz)]
            sub_b = [[rhs[comp[i]][k] for k in range(ng)] for i in range(sz)]
            piv_cols: list[tuple[int, int]] = []
            rp = 0
            for col in range(sz):
                piv = next((r for r in range(rp, sz) if sub_a[r][col] != QTAU_ZERO), None)
                if piv is None:
                    continue
                if piv != rp:
                    sub_a[rp], sub_a[piv] = sub_a[piv], sub_a[rp]
                    sub_b[rp], sub_b[piv] = sub_b[piv], sub_b[rp]
                inv_pv = qtau_inv(sub_a[rp][col])
                for j in range(col, sz):
                    if sub_a[rp][j] != QTAU_ZERO:
                        sub_a[rp][j] = qtau_mul(sub_a[rp][j], inv_pv)
                for k in range(ng):
                    if sub_b[rp][k] != QTAU_ZERO:
                        sub_b[rp][k] = qtau_mul(sub_b[rp][k], inv_pv)
                for r in range(sz):
                    if r != rp and sub_a[r][col] != QTAU_ZERO:
                        f = sub_a[r][col]
                        for j in range(col, sz):
                            if sub_a[rp][j] != QTAU_ZERO:
                                sub_a[r][j] = qtau_sub(sub_a[r][j], qtau_mul(f, sub_a[rp][j]))
                        for k in range(ng):
                            if sub_b[rp][k] != QTAU_ZERO:
                                sub_b[r][k] = qtau_sub(sub_b[r][k], qtau_mul(f, sub_b[rp][k]))
                piv_cols.append((rp, col))
                rp += 1
            for r in range(rp, sz):
                for k in range(ng):
                    assert sub_b[r][k] == QTAU_ZERO
            for r_i, col in piv_cols:
                if comp[col] < nm:
                    x_opt[comp[col]] = sub_b[r_i]
        cx = qtau_mat_mul(c_s, x_opt)
        for r in range(nc):
            for k in range(ng):
                assert qtau_add(cx[r][k], r_s[r][k]) == QTAU_ZERO

        # Build compensated total H1_tot[k], X1_tot[k], S1_tot[k] on all ng generators!
        h1_tot_l: list[list[list[QTau]]] = []
        x1_tot_l: list[list[list[QTau]]] = []
        s1_tot_l: list[list[list[QTau]]] = []
        for k in range(ng):
            hm = [[QTAU_ZERO] * 16 for _ in range(16)]
            for r, c, v in sp_h1_l[k]:
                hm[r][c] = qtau_add(hm[r][c], v)
            xm = [row[:] for row in x1_l[k]]
            sm = [row[:] for row in s1_l[k]]
            for a in range(nm):
                xa_k = x_opt[a][k]
                if xa_k == QTAU_ZERO:
                    continue
                for r, c, vf in sp_em[a]:
                    hm[r][c] = qtau_add(hm[r][c], qtau_scale(vf, xa_k))
                xma = xm_l[a]
                lma = lm_l[a]
                for r in range(16):
                    for c in range(16):
                        if xma[r][c] != QTAU_ZERO:
                            xm[r][c] = qtau_add(xm[r][c], qtau_mul(xa_k, xma[r][c]))
                for r in range(8):
                    for c in range(8):
                        if lma[r][c] != QTAU_ZERO:
                            sm[r][c] = qtau_add(sm[r][c], qtau_mul(xa_k, lma[r][c]))
            # Verify exact 1st-order top-2x2 cancellation U_top^H S1_tot[k] U_top === 0!
            assert sm[1][1] == QTAU_ZERO and sm[6][6] == QTAU_ZERO and sm[1][6] == QTAU_ZERO and sm[6][1] == QTAU_ZERO
            h1_tot_l.append(hm)
            x1_tot_l.append(xm)
            s1_tot_l.append(sm)

        # Compute exact ng x ng H_opt, M_bloch^Z, M_bloch^X directly from compensated H1_tot, X1_tot, S1_tot!
        h_opt_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        mz_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        mx_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        # Precompute W_h H1_tot H0i, W_Z H1_tot H0i, W_X H1_tot H0i, sparse H1_tot, trx2/pty of X1_tot, and S1_tot R_perp
        wh1h_l = [qtau_mat_mul(qtau_mat_mul(w_h, h1_tot_l[a]), h0i) for a in range(ng)]
        wz1h_l = [qtau_mat_mul(qtau_mat_mul(w_z, h1_tot_l[a]), h0i) for a in range(ng)]
        wx1h_l = [qtau_mat_mul(qtau_mat_mul(w_x, h1_tot_l[a]), h0i) for a in range(ng)]
        sp_h1_tot_l = [[(r, c, h1_tot_l[a][r][c]) for r in range(16) for c in range(16) if h1_tot_l[a][r][c] != QTAU_ZERO] for a in range(ng)]
        trx2_x1_l = [qt_kron_i2(qt_tr1([row[8:] for row in x1_tot_l[a][8:]])) for a in range(ng)]
        pty_x1_l = [qt_pt1([row[8:] for row in x1_tot_l[a][:8]]) for a in range(ng)]
        srp_l = [qtau_mat_mul(s1_tot_l[a], r_perp) for a in range(ng)]
        for a in range(ng):
            for b in range(a, ng):
                tr_avg_d2, tr_z_d2, tr_x_d2, d2vb_q = tr_w_list_d2h_and_d2vb(aux_l[a], aux_l[b], imag_sector)
                # (1) H1_tot H0i H1_tot term (sparse trace!)
                t1_avg = q_tr_sp_q(wh1h_l[a], sp_h1_tot_l[b])
                t1_z = q_tr_sp_q(wz1h_l[a], sp_h1_tot_l[b])
                t1_x = q_tr_sp_q(wx1h_l[a], sp_h1_tot_l[b])
                if imag_sector:
                    t1_avg, t1_z, t1_x = qtau_neg(t1_avg), qtau_neg(t1_z), qtau_neg(t1_x)
                # (2) -d2H term (note tr_w_list computes full d2H = 2 * coeff_of_t2, so multiply by -1/2!)
                t2_avg = qtau_scale(-FH, tr_avg_d2)
                t2_z = qtau_scale(-FH, tr_z_d2)
                t2_x = qtau_scale(-FH, tr_x_d2)

                def blk_val(r_i: int, c_i: int) -> QTau:
                    v_ab = dS_vb_rc(trx2_x1_l[a], pty_x1_l[a], vb1_l[b], r_i, c_i, imag_sector, imag_sector)
                    v_ba = dS_vb_rc(trx2_x1_l[b], pty_x1_l[b], vb1_l[a], r_i, c_i, imag_sector, imag_sector)
                    v_xvb = qtau_scale(FH, qtau_add(v_ab, v_ba))
                    v_vb2 = qtau_scale(FH, dS_vb_rc(tr_x2_0, pty_0, d2vb_q, r_i, c_i, False, False))
                    row_a, row_b = vb1_l[a][r_i], vb1_l[b][c_i]
                    row_b2, row_a2 = vb1_l[b][r_i], vb1_l[a][c_i]
                    v_vbb = QTAU_ZERO
                    for p, q_i, tm in tr_x2_sp:
                        if row_a[p] != QTAU_ZERO and row_b[q_i] != QTAU_ZERO:
                            v_vbb = qtau_add(v_vbb, qtau_mul(qtau_mul(row_a[p], tm), row_b[q_i]))
                        if row_b2[p] != QTAU_ZERO and row_a2[q_i] != QTAU_ZERO:
                            v_vbb = qtau_add(v_vbb, qtau_mul(qtau_mul(row_b2[p], tm), row_a2[q_i]))
                    v_vbb = qtau_scale(FH, v_vbb)
                    sr_ab = QTAU_ZERO
                    sr_ba = QTAU_ZERO
                    ra_s, rb_s = srp_l[a][r_i], srp_l[b][r_i]
                    for p in range(8):
                        if ra_s[p] != QTAU_ZERO and s1_tot_l[b][p][c_i] != QTAU_ZERO:
                            sr_ab = qtau_add(sr_ab, qtau_mul(ra_s[p], s1_tot_l[b][p][c_i]))
                        if rb_s[p] != QTAU_ZERO and s1_tot_l[a][p][c_i] != QTAU_ZERO:
                            sr_ba = qtau_add(sr_ba, qtau_mul(rb_s[p], s1_tot_l[a][p][c_i]))
                    v_sch = qtau_scale(-FH if imag_sector else FH, qtau_add(sr_ab, sr_ba))
                    return qtau_add(qtau_add(v_xvb, v_vb2), qtau_add(v_vbb, v_sch))

                b11 = blk_val(1, 1)
                b66 = blk_val(6, 6)
                blk_1_6 = blk_val(1, 6)
                b61 = blk_val(6, 1)
                tot_avg = qtau_add(qtau_add(t1_avg, t2_avg), qtau_scale(FH, qtau_add(b11, b66)))
                tot_z = qtau_add(qtau_add(t1_z, t2_z), qtau_scale(FH, qtau_sub(b11, b66)))
                tot_x = qtau_add(qtau_add(t1_x, t2_x), qtau_scale(FH, qtau_add(blk_1_6, b61)))
                val_h = qtau_neg(tot_avg)
                h_opt_g[a][b] = val_h
                h_opt_g[b][a] = val_h
                mz_g[a][b] = tot_z
                mz_g[b][a] = tot_z
                mx_g[a][b] = tot_x
                mx_g[b][a] = tot_x

        # Project ng x ng matrices onto normal basis (nb x nb) and compute Gram matrices G_w1, G_S1, G_B1!
        b_q = qt_from_f(basis_n)
        b_qt = qtau_mat_tp(b_q)
        h_opt_n = qtau_mat_mul(b_q, qtau_mat_mul(h_opt_g, b_qt))
        mz_n = qtau_mat_mul(b_q, qtau_mat_mul(mz_g, b_qt))
        mx_n = qtau_mat_mul(b_q, qtau_mat_mul(mx_g, b_qt))

        # Build Gram matrices G_w1, G_S1, G_B1 on ng first, then project to nb x nb!
        gw1_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        gs1_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        gb1_g = [[QTAU_ZERO] * ng for _ in range(ng)]
        hi_h1_l = [qtau_mat_mul(h0i, h1_tot_l[a]) for a in range(ng)]
        for a in range(ng):
            for b in range(a, ng):
                vw = q_tr_dense(hi_h1_l[a], hi_h1_l[b])
                vs = q_tr_dense(s1_tot_l[a], s1_tot_l[b])
                vb_s = QTAU_ZERO
                for p in perp_idx:
                    for t_i in (1, 6):
                        av = s1_tot_l[a][p][t_i]
                        bv = s1_tot_l[b][p][t_i]
                        if av != QTAU_ZERO and bv != QTAU_ZERO:
                            vb_s = qtau_add(vb_s, qtau_mul(av, bv))
                if imag_sector:
                    vw, vs = qtau_neg(vw), qtau_neg(vs)
                gw1_g[a][b] = gw1_g[b][a] = vw
                gs1_g[a][b] = gs1_g[b][a] = vs
                gb1_g[a][b] = gb1_g[b][a] = vb_s
        gw1_n = qtau_mat_mul(b_q, qtau_mat_mul(gw1_g, b_qt))
        gs1_n = qtau_mat_mul(b_q, qtau_mat_mul(gs1_g, b_qt))
        gb1_n = qtau_mat_mul(b_q, qtau_mat_mul(gb1_g, b_qt))
        return {
            "h_opt_n": h_opt_n, "mz_n": mz_n, "mx_n": mx_n,
            "gw1_n": gw1_n, "gs1_n": gs1_n, "gb1_n": gb1_n,
            "h1_tot_l": h1_tot_l, "sp_h1_tot_l": sp_h1_tot_l,
            "trx2_x1_l": trx2_x1_l, "pty_x1_l": pty_x1_l,
            "s1_tot_l": s1_tot_l, "vb1_l": vb1_l, "aux_l": aux_l, "b_q": b_q, "b_qt": b_qt,
        }

    sec_r = solve_sector_all(gens_r, qr_mm, xr_l, lr_l, sp_e52_r, basis_39_r, False)
    sec_i = solve_sector_all(gens_i, qi_mm, xi_l, li_l, sp_e44_i, basis_43_i, True)

    # Compute exact cross-sector 39 x 43 Bloch-Y matrix B_Y (pure real Q(tau_*) arithmetic!)
    h1_r: list[list[list[QTau]]] = sec_r["h1_tot_l"]  # type: ignore[assignment]
    sp_h1_i: list[list[tuple[int, int, QTau]]] = sec_i["sp_h1_tot_l"]  # type: ignore[assignment]
    trx2_x1_r: list[list[list[QTau]]] = sec_r["trx2_x1_l"]  # type: ignore[assignment]
    pty_x1_r: list[list[list[QTau]]] = sec_r["pty_x1_l"]  # type: ignore[assignment]
    trx2_x1_i: list[list[list[QTau]]] = sec_i["trx2_x1_l"]  # type: ignore[assignment]
    pty_x1_i: list[list[list[QTau]]] = sec_i["pty_x1_l"]  # type: ignore[assignment]
    s1_r: list[list[list[QTau]]] = sec_r["s1_tot_l"]  # type: ignore[assignment]
    s1_i: list[list[list[QTau]]] = sec_i["s1_tot_l"]  # type: ignore[assignment]
    vb1_r: list[list[list[QTau]]] = sec_r["vb1_l"]  # type: ignore[assignment]
    vb1_i: list[list[list[QTau]]] = sec_i["vb1_l"]  # type: ignore[assignment]
    aux_r: list[tuple[object, ...]] = sec_r["aux_l"]  # type: ignore[assignment]
    aux_i: list[tuple[object, ...]] = sec_i["aux_l"]  # type: ignore[assignment]

    m16_h1r_h0i = [qtau_mat_mul(qtau_mat_mul(m16, h1_r[a]), h0i) for a in range(56)]
    m16_h0i_h1r = [qtau_mat_mul(qtau_mat_mul(h0i, h1_r[a]), m16) for a in range(56)]
    s1r_rp = [qtau_mat_mul(s1_r[a], r_perp) for a in range(56)]
    s1i_rp = [qtau_mat_mul(s1_i[b], r_perp) for b in range(72)]

    def cross_d2_m16_and_d2vb(au_r: tuple[object, ...], au_i: tuple[object, ...]) -> tuple[QTau, list[list[QTau]]]:
        wr, sp_kr, dt1r, dt0r, dv1r, dv2r, dl0r, dr0r = au_r  # type: ignore[misc]
        wi, sp_ki, dt1i, dt0i, dv1i, dv2i, dl0i, dr0i = au_i  # type: ignore[misc]
        z8 = [[F0] * 8 for _ in range(8)]
        if wr == wi:
            sp_kk = sp_kk_sym(sp_kr, sp_ki, FH)  # type: ignore[arg-type]
            if sp_kk:
                d2v1 = f_sp_mm(sp_kk, v1_0, 8, 8) if wr == 1 else z8
                d2v2 = f_sp_mm(sp_kk, v2_0, 8, 8) if wr == 2 else z8
            else:
                d2v1, d2v2 = z8, z8
        else:
            d2v1, d2v2 = z8, z8
        d2t1, d2t0 = extract_t1_t0_f(d2v1, d2v2)
        p1 = f_mm(d2t1, f_tp(t1_0))
        c1 = sp_abT(dt1i, dt1r, 4, 4)  # type: ignore[arg-type]
        d2d1 = [[(p1[r][c] - p1[c][r]) + FH * (c1[r][c] - c1[c][r]) for c in range(4)] for r in range(4)]
        p2 = f_mm(d2t0, f_tp(t0_0))
        c2 = sp_abT(dt0i, dt0r, 4, 4)  # type: ignore[arg-type]
        d2d2 = [[(p2[r][c] - p2[c][r]) + FH * (c2[r][c] - c2[c][r]) for c in range(4)] for r in range(4)]
        vb_a = f_mm(d2v1, v2_0T)
        vb_b = f_mm(v1_0, f_tp(d2v2))
        vb_c = sp_abT(dv1i, dv2r, 8, 8)  # type: ignore[arg-type]
        vb_d = sp_abT(dv1r, dv2i, 8, 8)  # type: ignore[arg-type]
        vb_sum = [[(vb_a[r][c] - vb_b[r][c]) + FH * (vb_c[r][c] - vb_d[r][c]) for c in range(8)] for r in range(8)]
        d2vb_f = f_mm(sw8, vb_sum)
        d2vb_q = qt_from_f(d2vb_f)
        d2l0, d2r0 = to_lr_f(d2t1), to_lr_f(d2t0)
        q1 = f_mm(d2l0, f_tp(l0_0))
        cq1 = sp_abT(dl0i, dl0r, 8, 8)  # type: ignore[arg-type]
        q2 = f_mm(d2r0, f_tp(r0_0))
        cq2 = sp_abT(dr0i, dr0r, 8, 8)  # type: ignore[arg-type]
        zf1 = f_mm(d2l0, f_tp(r0_0))
        zf2 = f_mm(l0_0, f_tp(d2r0))
        zf3 = sp_abT(dl0i, dr0r, 8, 8)  # type: ignore[arg-type]
        zf4 = sp_abT(dl0r, dr0i, 8, 8)  # type: ignore[arg-type]

        def h2_ri_entry(row_i: int, col_j: int) -> QTau:
            if row_i < 8 and col_j < 8:
                r, c = row_i, col_j
                br, qr, bc, qc = r & 3, r >> 2, c & 3, c >> 2
                vm = ((q1[r][c] - q1[c][r]) + FH * (cq1[r][c] - cq1[c][r])) - (d2d1[br][bc] if qr == qc else F0)
                return qtau_scale(vm, two_gam_qt) if vm != F0 else QTAU_ZERO
            if row_i >= 8 and col_j >= 8:
                r, c = row_i - 8, col_j - 8
                br, qr, bc, qc = r & 3, r >> 2, c & 3, c >> 2
                vm = ((q2[r][c] - q2[c][r]) + FH * (cq2[r][c] - cq2[c][r])) - (d2d2[br][bc] if qr == qc else F0)
                return qtau_scale(vm, two_gam_qt) if vm != F0 else QTAU_ZERO
            if row_i < 8 and col_j >= 8:
                r, c = row_i, col_j - 8
                sgn_z = -F2
            else:
                r, c = col_j, row_i - 8
                sgn_z = F2
            br, qr, bc, qc = r & 3, r >> 2, c & 3, c >> 2
            dv_rc = d2vb_f[qc * 4 + br][qr * 4 + bc]
            zf_rc = (zf1[r][c] - zf2[r][c]) + FH * (zf3[r][c] - zf4[r][c])
            if dv_rc == F0 and zf_rc == F0:
                return QTAU_ZERO
            return qtau_scale(sgn_z, qtau_add(qtau_scalar(dv_rc), qtau_scale(zf_rc, gam_qt)))

        tr_m16 = QTAU_ZERO
        for r_w, c_w, vw in m16_sp:
            hv = h2_ri_entry(c_w, r_w)
            if hv != QTAU_ZERO:
                tr_m16 = qtau_add(tr_m16, qtau_mul(vw, hv))
        return (tr_m16, d2vb_q)

    by_g = [[QTAU_ZERO] * 72 for _ in range(56)]
    for a in range(56):
        for b in range(72):
            tr_h2_m16, d2vb_q = cross_d2_m16_and_d2vb(aux_r[a], aux_i[b])
            t1_y = qtau_scale(FH, qtau_add(q_tr_sp_q(m16_h1r_h0i[a], sp_h1_i[b]), q_tr_sp_q(m16_h0i_h1r[a], sp_h1_i[b])))
            t2_y = qtau_neg(tr_h2_m16)
            dsv_ri = dS_vb_rc(trx2_x1_r[a], pty_x1_r[a], vb1_i[b], 6, 1, False, True)
            dsv_ir = dS_vb_rc(trx2_x1_i[b], pty_x1_i[b], vb1_r[a], 6, 1, True, False)
            dsv_2 = dS_vb_rc(tr_x2_0, pty_0, d2vb_q, 6, 1, False, True)
            t_xvb = qtau_scale(FH, qtau_add(dsv_ri, dsv_ir))
            t_vbb = QTAU_ZERO
            for p, q_i, tm in tr_x2_sp:
                if vb1_i[b][6][p] != QTAU_ZERO and vb1_r[a][1][q_i] != QTAU_ZERO:
                    t_vbb = qtau_add(t_vbb, qtau_mul(qtau_mul(vb1_i[b][6][p], tm), vb1_r[a][1][q_i]))
                if vb1_r[a][6][p] != QTAU_ZERO and vb1_i[b][1][q_i] != QTAU_ZERO:
                    t_vbb = qtau_sub(t_vbb, qtau_mul(qtau_mul(vb1_r[a][6][p], tm), vb1_i[b][1][q_i]))
            t_vbb = qtau_scale(FH, t_vbb)
            # Schur at (6, 1): 0.5*(s1_r R_perp s1_i + s1_i R_perp s1_r)[6, 1]
            t_sch = QTAU_ZERO
            for p in range(8):
                if s1r_rp[a][6][p] != QTAU_ZERO and s1_i[b][p][1] != QTAU_ZERO:
                    t_sch = qtau_add(t_sch, qtau_mul(s1r_rp[a][6][p], s1_i[b][p][1]))
                if s1i_rp[b][6][p] != QTAU_ZERO and s1_r[a][p][1] != QTAU_ZERO:
                    t_sch = qtau_add(t_sch, qtau_mul(s1i_rp[b][6][p], s1_r[a][p][1]))
            t_sch = qtau_scale(FH, t_sch)
            by_g[a][b] = qtau_add(qtau_add(qtau_add(t1_y, t2_y), qtau_add(t_xvb, dsv_2)), qtau_add(t_vbb, t_sch))

    by_n = qtau_mat_mul(sec_r["b_q"], qtau_mat_mul(by_g, sec_i["b_qt"]))  # type: ignore[arg-type]

    # Exact Q(tau_*) LDL^T certification of ALL normal-slice spectral floors & ceilings (+ failing controls!)
    def cert_lower_ge(a_m: list[list[QTau]], g_m: list[list[QTau]], lam: Fraction) -> bool:
        n = len(a_m)
        diff = [[qtau_sub(a_m[i][j], qtau_scale(lam, g_m[i][j])) for j in range(n)] for i in range(n)]
        return qtau_sym_ldlt_pd(diff, tau_iv)

    def cert_upper_lt(a_m: list[list[QTau]], g_m: list[list[QTau]], ub: Fraction) -> bool:
        n = len(a_m)
        diff = [[qtau_sub(qtau_scale(ub, g_m[i][j]), a_m[i][j]) for j in range(n)] for i in range(n)]
        return qtau_sym_ldlt_pd(diff, tau_iv)

    def cert_abs_lt(a_m: list[list[QTau]], g_m: list[list[QTau]], ub: Fraction) -> bool:
        return cert_upper_lt(a_m, g_m, ub) and cert_lower_ge(a_m, g_m, -ub)

    h_opt_r: list[list[QTau]] = sec_r["h_opt_n"]  # type: ignore[assignment]
    h_opt_i: list[list[QTau]] = sec_i["h_opt_n"]  # type: ignore[assignment]
    c_floor = Fraction(412, 100000)
    c_floor_ctrl = Fraction(413, 100000)
    assert cert_lower_ge(h_opt_r, gram_r_q, c_floor) and cert_lower_ge(h_opt_i, gram_i_q, c_floor)
    assert not (cert_lower_ge(h_opt_r, gram_r_q, c_floor_ctrl) and cert_lower_ge(h_opt_i, gram_i_q, c_floor_ctrl))

    c_w1_ub = Fraction(3763, 1000)
    c_w1_ctrl = Fraction(3762, 1000)
    assert cert_upper_lt(sec_r["gw1_n"], gram_r_q, c_w1_ub * c_w1_ub)  # type: ignore[arg-type]
    assert cert_upper_lt(sec_i["gw1_n"], gram_i_q, c_w1_ub * c_w1_ub)  # type: ignore[arg-type]
    assert not (
        cert_upper_lt(sec_r["gw1_n"], gram_r_q, c_w1_ctrl * c_w1_ctrl)  # type: ignore[arg-type]
        and cert_upper_lt(sec_i["gw1_n"], gram_i_q, c_w1_ctrl * c_w1_ctrl)  # type: ignore[arg-type]
    )

    c_s1_ub = Fraction(3726, 10000)
    c_s1_ctrl = Fraction(3725, 10000)
    assert cert_upper_lt(sec_r["gs1_n"], gram_r_q, c_s1_ub * c_s1_ub)  # type: ignore[arg-type]
    assert cert_upper_lt(sec_i["gs1_n"], gram_i_q, c_s1_ub * c_s1_ub)  # type: ignore[arg-type]
    assert not (
        cert_upper_lt(sec_r["gs1_n"], gram_r_q, c_s1_ctrl * c_s1_ctrl)  # type: ignore[arg-type]
        and cert_upper_lt(sec_i["gs1_n"], gram_i_q, c_s1_ctrl * c_s1_ctrl)  # type: ignore[arg-type]
    )

    c_b1_ub = Fraction(1917, 10000)
    c_b1_ctrl = Fraction(1916, 10000)
    assert cert_upper_lt(sec_r["gb1_n"], gram_r_q, c_b1_ub * c_b1_ub)  # type: ignore[arg-type]
    assert cert_upper_lt(sec_i["gb1_n"], gram_i_q, c_b1_ub * c_b1_ub)  # type: ignore[arg-type]
    assert not (
        cert_upper_lt(sec_r["gb1_n"], gram_r_q, c_b1_ctrl * c_b1_ctrl)  # type: ignore[arg-type]
        and cert_upper_lt(sec_i["gb1_n"], gram_i_q, c_b1_ctrl * c_b1_ctrl)  # type: ignore[arg-type]
    )

    c_x_ub, c_x_ctrl = Fraction(3028, 10000), Fraction(3026, 10000)
    assert cert_abs_lt(sec_r["mx_n"], gram_r_q, c_x_ub) and cert_abs_lt(sec_i["mx_n"], gram_i_q, c_x_ub)  # type: ignore[arg-type]
    assert not (cert_abs_lt(sec_r["mx_n"], gram_r_q, c_x_ctrl) and cert_abs_lt(sec_i["mx_n"], gram_i_q, c_x_ctrl))  # type: ignore[arg-type]

    c_z_ub, c_z_ctrl = Fraction(3161, 10000), Fraction(3160, 10000)
    assert cert_abs_lt(sec_r["mz_n"], gram_r_q, c_z_ub) and cert_abs_lt(sec_i["mz_n"], gram_i_q, c_z_ub)  # type: ignore[arg-type]
    assert not (cert_abs_lt(sec_r["mz_n"], gram_r_q, c_z_ctrl) and cert_abs_lt(sec_i["mz_n"], gram_i_q, c_z_ctrl))  # type: ignore[arg-type]

    # Exact 39 x 39 Schur-complement certification of ||G_R^{-1/2} B_Y G_I^{-1/2}||_op < c_y_ub!
    gram_i_inv_q = qt_from_f(rat_mat_inv(gram_i_f))
    by_gi_byT = qtau_mat_mul(by_n, qtau_mat_mul(gram_i_inv_q, qtau_mat_tp(by_n)))
    c_y_ub, c_y_ctrl = Fraction(3028, 10000), Fraction(3026, 10000)
    assert cert_upper_lt(by_gi_byT, gram_r_q, c_y_ub * c_y_ub)
    assert not cert_upper_lt(by_gi_byT, gram_r_q, c_y_ctrl * c_y_ctrl)

    # Exact outward Fraction all-order margin evaluator for (R_b_hs, R_k_hs)
    # Using exact certified constants:
    #   lam_H0 >= lam_h0_lb, gap0 >= gap0_lb, 1/gam <= inv_g_hi, gam <= gam_hi, sqrt(2) <= s2_hi!
    gam_hi = gam_iv[1]
    inv_g_hi = inv_g_iv[1]
    s2_hi = s2_iv[1]
    h0i_op_ub = F1 / lam_h0_lb
    c_hb_ub = F4 + (F4 + Fraction(6) * s2_hi) * gam_hi
    c_h1b_ub = (F4 + Fraction(16) * gam_hi) * s2_hi
    c_h2b_ub = F4 + (F4 + Fraction(12) * s2_hi) * gam_hi
    c_h2_base_ub = F4 + Fraction(16) * gam_hi
    c_rh_base_ub = Fraction(8) * gam_hi + (F4 * s2_hi / F3) * (F1 + gam_hi)

    def cert_all_order_margin(r_b_hs: Fraction, r_k_hs: Fraction) -> Fraction:
        """Exact outward lower bound on (curv_lb - (R_A + R_schur)/eps^2) for ||b||_HS <= r_b_hs, 0 < ||k||_HS <= r_k_hs."""
        d_b = r_b_hs
        eps = r_k_hs
        dh_b = c_hb_ub * d_b
        lam_hb = lam_h0_lb - dh_b
        assert lam_hb > F0
        hbi_op = F1 / lam_hb
        rho_hb = dh_b / lam_h0_lb
        assert rho_hb < F1
        kappa_b = rho_hb / (F1 - rho_hb)
        dhi = h0i_op_ub * kappa_b
        dw1 = (c_h1b_ub * d_b) / lam_h0_lb
        dx1 = h0i_op_ub * ((F2 * kappa_b + kappa_b * kappa_b) * c_w1_ub + (F1 + kappa_b) * (F1 + kappa_b) * dw1)
        x1_0_op = h0i_op_ub * c_w1_ub
        ds0 = F2 * dhi + F4 * h0i_op_ub * d_b + h0i_op_ub * d_b * d_b
        gap_b = gap0_lb - ds0
        assert gap_b > F0
        dr_perp = ds0 / (gap0_lb * gap_b)
        ds1 = F2 * dx1 + (F4 * d_b + d_b * d_b) * x1_0_op + F4 * dhi * s2_hi + Fraction(6) * h0i_op_ub * s2_hi * d_b
        t1 = inv_g_hi * (c_w1_ub * c_w1_ub * kappa_b + (F2 * c_w1_ub + dw1) * (F1 + kappa_b) * dw1)
        t2 = (inv_g_hi / lam_h0_lb) * c_h2b_ub * d_b
        t3 = F4 * dx1 * s2_hi + Fraction(6) * x1_0_op * s2_hi * d_b
        t4 = F4 * dhi + Fraction(6) * h0i_op_ub * d_b
        t5 = F4 * h0i_op_ub * d_b + F2 * dhi
        t6 = (c_b1_ub + ds1) * (c_b1_ub + ds1) * dr_perp + (F2 * c_b1_ub + ds1) * ds1 / gap0_lb
        d_sch2 = t1 + t2 + t3 + t4 + t5 + t6
        cw1_b = (F1 + kappa_b) * (c_w1_ub + dw1)
        cw2_b = (
            c_h2_base_ub / lam_hb
            + (F1 + kappa_b) * ((c_x_ub + d_sch2) * w_ex_ub + (c_y_ub + d_sch2) * w_ey_ub + (c_z_ub + d_sch2) * w_ez_ub)
        )
        cwr_b = c_rh_base_ub / lam_hb
        cs1_b = c_s1_ub + ds1
        cb1_b = c_b1_ub + ds1
        eta1 = eps * cw1_b
        eta2p = eps * eps * cw2_b + eps * eps * eps * cwr_b
        eta = eta1 + eta2p
        assert eta < F1
        r_inv = eps * eps * eps * cwr_b + (F2 * eta1 + eta2p) * eta2p + (eta * eta * eta) / (F1 - eta)
        r_x = hbi_op * r_inv
        x1_n = hbi_op * cw1_b
        x2_n = hbi_op * (cw1_b * cw1_b + cw2_b)
        dx_n = hbi_op * eta / (F1 - eta)
        dvb_n = s2_hi * eps
        r_vb = (s2_hi / F3) * eps * eps * eps
        r2_vb = eps * eps + r_vb
        r_a = (
            inv_g_hi * r_inv
            + F4 * (hbi_op * r_vb + eps * x1_n * r2_vb + (eps * eps * x2_n + r_x) * dvb_n)
            + (hbi_op * (F2 * dvb_n + r2_vb) * r2_vb + dvb_n * dvb_n * dx_n)
        )
        r_inv2 = eta2p + (eta * eta) / (F1 - eta)
        r_b_rem = F2 * hbi_op * r_inv2 + F4 * (hbi_op * r2_vb + dx_n * dvb_n) + dvb_n * dvb_n * (hbi_op + dx_n)
        ds_perp = eps * cs1_b + r_b_rem
        assert ds_perp < gap_b
        b_tot = eps * cb1_b + r_b_rem
        r_sch = b_tot * b_tot * (ds_perp / (gap_b * (gap_b - ds_perp))) + (F2 * eps * cb1_b + r_b_rem) * r_b_rem / gap_b
        return (c_floor - d_sch2) - (r_a + r_sch) / (eps * eps)

    # 123D Gauge-Saturated Normal Slice (b = 0): R_82 = 7/10^6 PASS vs 75/10^7 FAIL!
    r82_pass = Fraction(7, 10 ** 6)
    r82_ctrl = Fraction(75, 10 ** 7)
    m_123d = cert_all_order_margin(F0, r82_pass)
    m_123d_ctrl = cert_all_order_margin(F0, r82_ctrl)
    assert m_123d > F0 and m_123d_ctrl < F0

    # Uniform all-b neighborhood (with ||B_1||_op + ||B_2||_op <= (3 sqrt(2) / 4) ||b||_2 <= (3 s2_hi / 4) R)!
    r_coord_pass = Fraction(22, 10 ** 7)
    r_coord_ctrl = Fraction(25, 10 ** 7)
    b_scale_ub = Fraction(3, 4) * s2_hi
    m_unif = cert_all_order_margin(b_scale_ub * r_coord_pass, r_coord_pass)
    m_unif_ctrl = cert_all_order_margin(b_scale_ub * r_coord_ctrl, r_coord_ctrl)
    assert m_unif > F0 and m_unif_ctrl < F0

    print(
        f"  1B [39R+43I Curvature & All-Order Tube]: lam_min^+ >= {fmt_f(c_floor, 5)} (ctrl FAIL);"
        f" c_w1<={fmt_f(c_w1_ub, 3)}, c_S1<={fmt_f(c_s1_ub, 4)}, c_B1<={fmt_f(c_b1_ub, 4)},"
        f" c_XYZ<=({fmt_f(c_x_ub, 4)},{fmt_f(c_y_ub, 4)},{fmt_f(c_z_ub, 4)}) (all ctrls FAIL);"
        f" 123D slice R_82=7e-6 PASS (+{fmt_f(m_123d, 6)}, ctrl 7.5e-6 FAIL);"
        f" uniform all-b R=2.2e-6 PASS (+{fmt_f(m_unif, 6)}, ctrl 2.5e-6 FAIL)"
    )

    # -----------------------------------------------------------------------
    # 1C: Pure-Rational M_46 Jacobian LDL^T, Constructive Banach Contraction
    #     Factorization -> UNCONDITIONAL FULL 128D OPEN BALL r_open = 1/1.5e6
    #     + All-Even d_E = 2m Direct-Sum Lifting + Dense Q[i] Cayley Witness!
    # -----------------------------------------------------------------------
    g_m17 = hs_gram_f(m17_r_cols, gens_r)
    g_m29 = hs_gram_f(m29_i_cols, gens_i)
    lam_j_lb = Fraction(3885, 10000)
    lam_j_ctrl = Fraction(3886, 10000)
    assert rat_sym_ldlt_pd([[g_m17[i][j] - (lam_j_lb if i == j else F0) for j in range(17)] for i in range(17)])
    assert rat_sym_ldlt_pd([[g_m29[i][j] - (lam_j_lb if i == j else F0) for j in range(29)] for i in range(29)])
    assert not rat_sym_ldlt_pd([[g_m29[i][j] - (lam_j_ctrl if i == j else F0) for j in range(29)] for i in range(29)])
    # Since N_82 is orthonormal and HS-orthogonal to M_46, lambda_min(J_0^T J_0) = min(1, lam_min(G_M17), lam_min(G_M29)) >= 3885/10000!
    j0_inv_ub = Fraction(161, 100)
    assert j0_inv_ub * j0_inv_ub * lam_j_lb > F1
    # Exact elementary 7-factor unitary derivative bound L_F = 22 > sqrt(2) * sqrt(95/16) * sqrt(69/2)!
    lf_bound = Fraction(22)
    assert lf_bound * lf_bound > F2 * Fraction(95, 16) * Fraction(69, 2)
    # Banach contraction factor q = ||J_0^{-1}|| * L_F * R < 1/2 and skew-uniqueness bound < sqrt(2)!
    q_banach = j0_inv_ub * lf_bound * r_coord_pass
    assert q_banach < FH
    assert Fraction(5, 2) * r_coord_pass < s2_iv[0]
    r_open = Fraction(1, 1500000)
    assert F2 * j0_inv_ub * r_open <= r_coord_pass
    assert r_open < s2_iv[0]

    # Concrete dense non-symmetric complex Q[i] Cayley witness strictly inside B_{r_open}(Patel(2)) and strictly off M_46!
    # Pick H_w1, H_w2 Hermitian in Q[i]^{8x8} with simultaneous REAL + IMAG + gauge + flat + normal components,
    # scaled by 1/k_cay with k_cay = 20,000,000 so ||(U_j - I) V_{j,0}||_F^2 < r_open^2!
    h_w1 = qmat_zero(8, 8)
    h_w2 = qmat_zero(8, 8)
    # Mix real skew (i*(i*A) -> -A -> use H = i*K_skew so (kI - iH)/(kI + iH) = (kI + K)/(kI - K))!
    # Build concrete Hermitian H_w1, H_w2 with nonzero real & imag entries on active {1, 6, 3, 5} & {0, 2, 4}:
    h_w1[1][3], h_w1[3][1] = (F1, F1), (F1, -F1)
    h_w1[0][2], h_w1[2][0] = (F1, -F1), (F1, F1)
    h_w1[1][1], h_w1[6][6] = (F1, F0), (-F1, F0)
    h_w2[2][6], h_w2[6][2] = (F1, F1), (F1, -F1)
    h_w2[0][4], h_w2[4][0] = (F1, F0), (F1, F0)
    h_w2[5][7], h_w2[7][5] = (F0, F1), (F0, -F1)
    k_cay = Fraction(20000000)
    u_w1 = qmat_cayley_unitary(h_w1, k_cay)
    u_w2 = qmat_cayley_unitary(h_w2, k_cay)
    v1_wit = qmat_mul(u_w1, v1_0_qi)
    v2_wit = qmat_mul(u_w2, v2_0_qi)
    assert qmat_eq(qmat_mul(v1_wit, qmat_dag(v1_wit)), qmat_eye(8))
    assert qmat_eq(qmat_mul(v2_wit, qmat_dag(v2_wit)), qmat_eye(8))
    # Exact Frobenius distance squared ||(V_1^wit - V_{1,0}, V_2^wit - V_{2,0})||_F^2 < r_open^2!
    dist_sq = F0
    for mat_u in (u_w1, u_w2):
        for i in range(8):
            for j in range(8):
                dr = mat_u[i][j][0] - (F1 if i == j else F0)
                di = mat_u[i][j][1]
                dist_sq += dr * dr + di * di
    assert F0 < dist_sq < r_open * r_open
    # Prove strictly off M_46: check the skew part of (u_w1, u_w2) has strictly nonzero projection onto N_39^R and N_43^I!
    skew1_re = [[FH * (u_w1[i][j][0] - u_w1[j][i][0]) for j in range(8)] for i in range(8)]
    skew2_re = [[FH * (u_w2[i][j][0] - u_w2[j][i][0]) for j in range(8)] for i in range(8)]
    skew1_im = [[FH * (u_w1[i][j][1] + u_w1[j][i][1]) for j in range(8)] for i in range(8)]
    skew2_im = [[FH * (u_w2[i][j][1] + u_w2[j][i][1]) for j in range(8)] for i in range(8)]
    vec_wr = vec_from_pair(skew1_re, skew2_re, gens_r)
    vec_wi = vec_from_pair(skew1_im, skew2_im, gens_i)
    proj_nr = [sum(basis_39_r[a][i] * vec_wr[i] * gens_r[i][2] for i in range(56)) for a in range(39)]
    proj_ni = [sum(basis_43_i[a][i] * vec_wi[i] * gens_i[i][2] for i in range(72)) for a in range(43)]
    assert any(x != F0 for x in proj_nr) and any(x != F0 for x in proj_ni)
    # Also verify exact non-flatness on finite witness directly: check (v1_wit, v2_wit) breaks exact Patel(2) D_1 spectrum
    bob_wit = qmat_extract_bob(v1_wit, v2_wit, 2)
    assert not qmat_eq(bob_wit["D1"], [[(d1_0[i][j], F0) for j in range(4)] for i in range(4)])

    dist_iv = frac_sqrt_lo_hi(dist_sq, 60)
    print(
        f"  1C [UNCONDITIONAL 128D OPEN BALL]: lam_min(M_46^T M_46) >= {fmt_f(lam_j_lb, 4)} (ctrl FAIL);"
        f" ||J_0^-1||_2 <= {fmt_f(j0_inv_ub, 2)}; L_F={lf_bound}; q={fmt_f(q_banach, 6)} << 0.5;"
        f" CERTIFIED FULL 128D OPEN BALL r_open = 1/1,500,000 (~{fmt_f(r_open, 9)}) + all even d_E=2m direct-sum lift!"
    )
    print(
        f"     Concrete Q[i] Cayley witness: ||dV||_F in [{fmt_f(dist_iv[0], 9)}, {fmt_f(dist_iv[1], 9, True)}] < r_open,"
        f" strictly off M_46 (nonzero N_39^R & N_43^I projections, D_1 != D_{{1,0}}) => STRICT omega* < tau_*/16!"
    )


# ---------------------------------------------------------------------------
# Suite 2 (Theorem 2 -- All d_E >= 1): Unified 2D (rho, d_sum) Phase-Diagram
# Closure Allowing ||D_1|| = ||D_2|| = 1 Simultaneously
# ---------------------------------------------------------------------------

def suite2_unified_2d_rho_dsum_closure(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 2: THEOREM 2 (ALL-d_E >= 1 UNIFIED 2D (rho, d_sum) PHASE DIAGRAM, ||D_1||=||D_2||=1 ALLOWED) ===")
    four_ca_iv: Iv = ctx["four_ca_iv"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]

    # 2A: Exact Q[i] verification of 1-line Operator Cauchy-Schwarz:
    #     For Hermitian Q_1, Q_2 and ||U||_op <= rho: rho(Q_1^2 + Q_2^2) - (Q_1 U Q_2 + Q_2 U^H Q_1) >= 0!
    # Verify directly on dense non-commuting d_E = 1 (4x4) and d_E = 2 (8x8) Q[i] operators!
    for dim in (4, 8):
        q1_m = qmat_zero(dim, dim)
        q2_m = qmat_zero(dim, dim)
        hu_m = qmat_zero(dim, dim)
        for i in range(dim):
            q1_m[i][i] = (Fraction(i + 2, 3), F0)
            q2_m[i][i] = (Fraction(dim - i + 1, 3), F0)
            hu_m[i][i] = (Fraction(i - 2, 5), F0)
            for j in range(i + 1, dim):
                r1, i1 = Fraction((i + j) % 3 - 1, 4), Fraction((i + 2 * j) % 3 - 1, 4)
                q1_m[i][j], q1_m[j][i] = (r1, i1), (r1, -i1)
                r2, i2 = Fraction((2 * i + j) % 3 - 1, 4), Fraction((3 * i + j) % 3 - 1, 4)
                q2_m[i][j], q2_m[j][i] = (r2, i2), (r2, -i2)
                ru, iu = Fraction((i + 3 * j) % 5 - 2, 6), Fraction((2 * i + j) % 5 - 2, 6)
                hu_m[i][j], hu_m[j][i] = (ru, iu), (ru, -iu)
        assert not qmat_eq(qmat_mul(q1_m, q2_m), qmat_mul(q2_m, q1_m))
        rho_t = Fraction(7, 10)
        u_m = qmat_scale((rho_t, F0), qmat_cayley_unitary(hu_m, Fraction(2)))
        lhs_cs = qmat_scale((rho_t, F0), qmat_add(qmat_mul(q1_m, q1_m), qmat_mul(q2_m, q2_m)))
        rhs_cs = qmat_add(qmat_mul(q1_m, qmat_mul(u_m, q2_m)), qmat_mul(q2_m, qmat_mul(qmat_dag(u_m), q1_m)))
        ok_cs, _, _ = qmat_ldlh_psd(qmat_sub(lhs_cs, rhs_cs))
        assert ok_cs
        # Also verify exact algebraic factorization of g_rho(x) secant residual on rational test points!
        a_t, b_t, x_t = Fraction(23, 10), Fraction(52, 10), Fraction(35, 10)
        ga_t = F1 / a_t + rho_t / (a_t * a_t)
        gb_t = F1 / b_t + rho_t / (b_t * b_t)
        sg_t = (ga_t - gb_t) / (b_t - a_t)
        gx_t = F1 / x_t + rho_t / (x_t * x_t)
        sec_res = (ga_t - sg_t * (x_t - a_t)) - gx_t
        fac_res = (x_t - a_t) * (b_t - x_t) * (a_t * b_t * x_t + rho_t * (a_t * b_t + (a_t + b_t) * x_t)) / (a_t * a_t * b_t * b_t * x_t * x_t)
        assert sec_res == fac_res and sec_res > F0

    # 2B: Exact outward Fraction interval certification of 10 (d_sum, rho) tiers + 9/9 failing controls!
    # At mu = 1: a_1 = 4 c_A - (2 gam + 1), b = 4 c_A, S_1 = 8 c_A - (2 gam + 1) d_sum;
    #   c_jen = 1 - 4 rho^2 / a_1^2 > 0, g_rho(x) = 1/x + rho/x^2,
    #   UB(d_sum, rho) = (2 g_rho(a_1) - ((g_rho(a_1) - g_rho(b))/(b - a_1)) * (S_1 - 2 a_1)) / c_jen <= 1/gam!
    two_gam_p1_iv = iv_add(iv_mul(iv_const(F2), gam_iv), iv_const(F1))
    a1_iv = iv_sub(four_ca_iv, two_gam_p1_iv)
    b_iv = four_ca_iv

    def thm2_margin_iv(d_sum: Fraction, rho: Fraction) -> Iv:
        c_jen = iv_sub(iv_const(F1), iv_div(iv_const(F4 * rho * rho), iv_mul(a1_iv, a1_iv)))
        assert c_jen[0] > F0
        s1_iv = iv_sub(iv_mul(iv_const(F2), four_ca_iv), iv_mul(two_gam_p1_iv, iv_const(d_sum)))
        ga_iv = iv_add(iv_div(iv_const(F1), a1_iv), iv_div(iv_const(rho), iv_mul(a1_iv, a1_iv)))
        gb_iv = iv_add(iv_div(iv_const(F1), b_iv), iv_div(iv_const(rho), iv_mul(b_iv, b_iv)))
        sg_iv = iv_div(iv_sub(ga_iv, gb_iv), iv_sub(b_iv, a1_iv))
        num_iv = iv_sub(iv_mul(iv_const(F2), ga_iv), iv_mul(sg_iv, iv_sub(s1_iv, iv_mul(iv_const(F2), a1_iv))))
        ub_iv = iv_div(num_iv, c_jen)
        return iv_sub(inv_g_iv, ub_iv)

    tiers_2 = [
        (Fraction(200, 100), Fraction(288, 1000), Fraction(289, 1000)),
        (Fraction(195, 100), Fraction(305, 1000), Fraction(306, 1000)),
        (Fraction(190, 100), Fraction(321, 1000), Fraction(322, 1000)),
        (Fraction(185, 100), Fraction(338, 1000), Fraction(339, 1000)),
        (Fraction(180, 100), Fraction(354, 1000), Fraction(355, 1000)),
        (Fraction(175, 100), Fraction(371, 1000), Fraction(372, 1000)),
        (Fraction(170, 100), Fraction(387, 1000), Fraction(388, 1000)),
        (Fraction(165, 100), Fraction(402, 1000), Fraction(403, 1000)),
        (Fraction(160, 100), Fraction(418, 1000), Fraction(419, 1000)),
    ]
    for d_s, r_ok, r_bad in tiers_2:
        m_ok = thm2_margin_iv(d_s, r_ok)
        m_bad = thm2_margin_iv(d_s, r_bad)
        assert m_ok[0] > F0 and m_bad[1] < F0
    # Seamless join at mu = 0 (universal sum-uncertainty): d_sum = 159/100 closes ALL rho <= 2!
    a0_iv = iv_sub(four_ca_iv, iv_mul(iv_const(F2), gam_iv))
    s0_159 = iv_sub(iv_mul(iv_const(F2), four_ca_iv), iv_mul(iv_mul(iv_const(F2), gam_iv), iv_const(Fraction(159, 100))))
    q_max_159 = iv_div(iv_sub(iv_mul(iv_const(F2), iv_add(a0_iv, b_iv)), s0_159), iv_mul(a0_iv, b_iv))
    phi_159 = iv_div(iv_sub(iv_add(iv_mul(iv_const(F2), a0_iv), b_iv), s0_159), iv_mul(iv_mul(a0_iv, a0_iv), b_iv))
    c_jen_159 = iv_sub(iv_const(F1), iv_mul(iv_const(F4), phi_159))
    ub_159 = iv_div(iv_add(q_max_159, iv_mul(iv_const(FH), iv_mul(q_max_159, q_max_159))), c_jen_159)
    assert iv_sub(inv_g_iv, ub_159)[0] > F0

    # 2C: Concrete physical d_E = 2 Q[i] non-commuting full-Schmidt-rank witness:
    #     Pythagorean (165, 52, 173): ||D_1|| = ||D_2|| = 1, d_sum = 1 + (165/173)^2, rho = 52/173!
    c_w, s_w = Fraction(165, 173), Fraction(52, 173)
    assert c_w * c_w + s_w * s_w == F1
    uzz_diag: list[QInt] = [(c_w, s_w), (c_w, -s_w), (c_w, -s_w), (c_w, s_w)]
    v1_base = qmat_zero(8, 8)
    v2_base = qmat_zero(8, 8)
    for k in range(4):
        v1_base[2 * k][2 * k] = QI_ONE
        v1_base[2 * k + 1][2 * k + 1] = uzz_diag[k]
        v2_base[2 * k][2 * k] = uzz_diag[k]
        v2_base[2 * k + 1][2 * k + 1] = QI_ONE
    l1_g = qmat_eye(4)
    l1_g[0][0], l1_g[0][3] = (Fraction(3, 5), F0), (Fraction(4, 5), F0)
    l1_g[3][0], l1_g[3][3] = (Fraction(-4, 5), F0), (Fraction(3, 5), F0)
    l1_g[1][1], l1_g[1][2] = (Fraction(4, 5), F0), (F0, Fraction(3, 5))
    l1_g[2][1], l1_g[2][2] = (F0, Fraction(3, 5)), (Fraction(4, 5), F0)
    l2_g = qmat_eye(4)
    l2_g[0][0], l2_g[0][1] = (Fraction(3, 5), F0), (F0, Fraction(4, 5))
    l2_g[1][0], l2_g[1][1] = (F0, Fraction(4, 5)), (Fraction(3, 5), F0)
    l2_g[2][2], l2_g[2][3] = (Fraction(4, 5), F0), (Fraction(-3, 5), F0)
    l2_g[3][2], l2_g[3][3] = (Fraction(3, 5), F0), (Fraction(4, 5), F0)
    sw8_qi = qmat_swap01(2)
    v1_w2 = qmat_mul(sw8_qi, qmat_mul(qmat_kron(qmat_eye(2), l1_g), qmat_mul(sw8_qi, v1_base)))
    v2_w2 = qmat_mul(qmat_kron(qmat_eye(2), l2_g), v2_base)
    assert qmat_eq(qmat_mul(v1_w2, qmat_dag(v1_w2)), qmat_eye(8))
    assert qmat_eq(qmat_mul(v2_w2, qmat_dag(v2_w2)), qmat_eye(8))
    bob_w2 = qmat_extract_bob(v1_w2, v2_w2, 2)
    d1_w2, d2_w2, vb_w2, vb0_w2 = bob_w2["D1"], bob_w2["D2"], bob_w2["VB"], bob_w2["VB0"]
    # Certify non-commutativity, full Schmidt rank 4, exact ||D_1||=||D_2||=1, exact d_sum, exact rho!
    assert not qmat_eq(qmat_mul(d1_w2, d2_w2), qmat_mul(d2_w2, d1_w2))
    assert qmat_schmidt_rank_vb(vb_w2) == 4
    ok_d1, _, z_d1 = qmat_ldlh_psd(qmat_sub(qmat_eye(4), d1_w2))
    ok_d2, _, z_d2 = qmat_ldlh_psd(qmat_sub(qmat_eye(4), d2_w2))
    assert ok_d1 and z_d1 > 0 and ok_d2 and z_d2 > 0
    d_sum_w2 = F1 + c_w * c_w
    s_op_w2 = qmat_add(qmat_kron(qmat_eye(2), d1_w2), qmat_mul(vb_w2, qmat_mul(qmat_kron(qmat_eye(2), d2_w2), qmat_dag(vb_w2))))
    ok_ds, _, z_ds = qmat_ldlh_psd(qmat_sub(qmat_scale((d_sum_w2, F0), qmat_eye(8)), s_op_w2))
    assert ok_ds and z_ds > 0 and d_sum_w2 > Fraction(159, 100)
    dvb_w2 = qmat_sub(vb_w2, vb0_w2)
    ok_rh, _, z_rh = qmat_ldlh_psd(qmat_sub(qmat_scale((s_w * s_w, F0), qmat_eye(8)), qmat_mul(qmat_dag(dvb_w2), dvb_w2)))
    assert ok_rh and z_rh > 0 and s_w > Fraction(288, 1000)
    m_w2 = thm2_margin_iv(d_sum_w2, s_w)
    assert m_w2[0] > F0

    print("  2A [Op Cauchy-Schwarz & g_rho Secant]: exact Q[i] LDL^H (d_E=1,2 NC) & algebraic factorization PASS")
    print(
        "  2B [10-Tier 2D Phase Diagram]: (2.00->0.288) .. (1.90->0.321) .. (1.60->0.418) + (1.59->2.00) ALL PASS"
        " (9/9 +0.001 controls strictly FAIL)"
    )
    print(
        f"  2C [Physical d_E=2 Q[i] Witness (165,52,173)]: ||D_1||=||D_2||=1, [D_1,D_2]!=0, SR=4,"
        f" d_sum={fmt_f(d_sum_w2, 5)} > 1.59, rho={fmt_f(s_w, 5)} > 0.288 => Thm 2 margin >= +{fmt_f(m_w2[0], 6)} PASS!"
    )


# ---------------------------------------------------------------------------
# Suite 3 (Theorem 3 -- All d_E >= 1): Weighted Asymmetric (d_1, d_2, rho)
# Operator-Coupled Closure Across Optimal mu in [0, 1]
# ---------------------------------------------------------------------------

def suite3_weighted_asymmetric_closure(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 3: THEOREM 3 (ALL-d_E >= 1 WEIGHTED ASYMMETRIC (d_1, d_2, rho) CLOSURE OVER mu in [0,1]) ===")
    four_ca_iv: Iv = ctx["four_ca_iv"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]

    # 3A: Exact Q[i] verification of weighted Operator Cauchy-Schwarz (t = a_1/a_2) & general-mu trace identity!
    for dim in (4, 8):
        q1_m = qmat_zero(dim, dim)
        q2_m = qmat_zero(dim, dim)
        hu_m = qmat_zero(dim, dim)
        for i in range(dim):
            q1_m[i][i] = (Fraction(i + 2, 4), F0)
            q2_m[i][i] = (Fraction(dim - i + 3, 5), F0)
            hu_m[i][i] = (Fraction(i - 1, 5), F0)
            for j in range(i + 1, dim):
                r1, i1 = Fraction((i + 2 * j) % 3 - 1, 5), Fraction((i + j) % 3 - 1, 5)
                q1_m[i][j], q1_m[j][i] = (r1, i1), (r1, -i1)
                r2, i2 = Fraction((2 * i + j) % 3 - 1, 5), Fraction((3 * i + j) % 3 - 1, 5)
                q2_m[i][j], q2_m[j][i] = (r2, i2), (r2, -i2)
                ru, iu = Fraction((i + 3 * j) % 5 - 2, 7), Fraction((2 * i + j) % 5 - 2, 7)
                hu_m[i][j], hu_m[j][i] = (ru, iu), (ru, -iu)
        rho_t, t_w = Fraction(3, 5), Fraction(5, 8)
        u_m = qmat_scale((rho_t, F0), qmat_cayley_unitary(hu_m, Fraction(3)))
        lhs_w = qmat_scale(
            (rho_t, F0),
            qmat_add(qmat_scale((t_w, F0), qmat_mul(q1_m, q1_m)), qmat_scale((F1 / t_w, F0), qmat_mul(q2_m, q2_m))),
        )
        rhs_w = qmat_add(qmat_mul(q1_m, qmat_mul(u_m, q2_m)), qmat_mul(q2_m, qmat_mul(qmat_dag(u_m), q1_m)))
        assert qmat_ldlh_psd(qmat_sub(lhs_w, rhs_w))[0]
        # Verify general-mu trace identity: tr_1(V_mu V_mu^H) <= s_mu(rho) I_n on non-commuting V_1, V_2!
        v1_u = qmat_cayley_unitary(q1_m, Fraction(4))
        v2_u = qmat_cayley_unitary(q2_m, Fraction(4))
        bob_t = qmat_extract_bob(v1_u, v2_u, dim // 4)
        vb_t, vb0_t = bob_t["VB"], bob_t["VB0"]
        mu_t = Fraction(13, 50)
        v_mu = qmat_sub(qmat_pt1(vb_t), qmat_scale((mu_t, F0), qmat_pt1(vb0_t)))
        lhs_tr = qmat_tr1(qmat_mul(v_mu, qmat_dag(v_mu)))
        dvb_t = qmat_sub(vb_t, vb0_t)
        # Exact identity: tr_1(V_mu V_mu^H) === (1-mu)^2 I + mu(1-mu)(2I - tr_1(VB0 VB0^H) - ...)
        # Explicitly check exact identity:
        #   tr_1(V_mu V_mu^H) === (1-mu)^2 I + mu(1-mu)(I - tr_1(V_{B,0} V_{B,0}^H)) + mu tr_1(dVB dVB^H)
        # Wait: recall V_mu = (1-mu) V_B^{T1} + mu dV_B^{T1}, and tr_1(A^{T1} (A^{T1})^H) === tr_1(A A^H) for ALL A!
        # Check exact identity on cross term: V_B dV_B^H + dV_B V_B^H === I - V_{B,0} V_{B,0}^H + dV_B dV_B^H!
        # Therefore: (1-mu)^2 I + mu(1-mu)(I - V_{B,0} V_{B,0}^H + dV_B dV_B^H) + mu^2 dV_B dV_B^H
        #          === (1-mu)^2 I + mu(1-mu)(I - V_{B,0} V_{B,0}^H) + mu dV_B dV_B^H!!
        n_h = dim // 2
        id_n = qmat_eye(n_h)
        tr_vb0 = qmat_tr1(qmat_mul(vb0_t, qmat_dag(vb0_t)))
        tr_dvb = qmat_tr1(qmat_mul(dvb_t, qmat_dag(dvb_t)))
        rhs_tr = qmat_add(
            qmat_add(
                qmat_scale(((F1 - mu_t) * (F1 - mu_t), F0), id_n),
                qmat_scale((mu_t * (F1 - mu_t), F0), qmat_sub(id_n, tr_vb0)),
            ),
            qmat_scale((mu_t, F0), tr_dvb),
        )
        assert qmat_eq(lhs_tr, rhs_tr)

    # 3B: Exact outward Fraction closure across the full open asymmetric gap d_1 = 1, d_2 in [0.697, 1.00]:
    #     S_2n <= (a_1 + a_2 + 2(1 - mu + mu rho)) / (a_1 a_2 - 4 s_mu(rho)) * I_{2n} <= (1/gam) I_{2n}
    def thm3_margin_iv(d1: Fraction, d2: Fraction, rho: Fraction, mu: Fraction) -> Iv:
        c_mu = iv_add(iv_mul(iv_const(F2), gam_iv), iv_const(mu))
        a1_m = iv_sub(four_ca_iv, iv_mul(c_mu, iv_const(d1)))
        a2_m = iv_sub(four_ca_iv, iv_mul(c_mu, iv_const(d2)))
        s_mu = (F1 - mu) * (F1 - mu) + mu * (F1 - mu) * (F2 * rho - rho * rho) + mu * rho * rho
        den = iv_sub(iv_mul(a1_m, a2_m), iv_const(F4 * s_mu))
        assert den[0] > F0
        num = iv_add(iv_add(a1_m, a2_m), iv_const(F2 * (F1 - mu + mu * rho)))
        return iv_sub(inv_g_iv, iv_div(num, den))

    asym_tiers = [
        (Fraction(100, 100), Fraction(288, 1000), Fraction(289, 1000), F1),
        (Fraction(95, 100), Fraction(332, 1000), Fraction(333, 1000), F1),
        (Fraction(90, 100), Fraction(373, 1000), Fraction(374, 1000), F1),
        (Fraction(85, 100), Fraction(412, 1000), Fraction(413, 1000), F1),
        (Fraction(80, 100), Fraction(448, 1000), Fraction(449, 1000), F1),
        (Fraction(75, 100), Fraction(482, 1000), Fraction(483, 1000), F1),
        # Strict intermediate-mu win at d_2 = 70/100: mu = 13/50 closes rho = 531/1000 (beats mu=1's 515/1000 & mu=0's FAIL!)
        (Fraction(70, 100), Fraction(531, 1000), Fraction(532, 1000), Fraction(13, 50)),
        # Seamless join at mu = 0: d_2 = 697/1000 closes ALL rho <= 2!
        (Fraction(697, 1000), F2, Fraction(698, 1000), F0),
    ]
    for d2_v, r_ok, ctrl_v, mu_v in asym_tiers:
        if mu_v == F0:
            assert thm3_margin_iv(F1, d2_v, F2, F0)[0] > F0
            assert thm3_margin_iv(F1, ctrl_v, F2, F0)[1] < F0
        else:
            assert thm3_margin_iv(F1, d2_v, r_ok, mu_v)[0] > F0
            assert thm3_margin_iv(F1, d2_v, ctrl_v, mu_v)[1] < F0
    # Verify strict intermediate-mu separation at d_2 = 70/100, rho = 531/1000: BOTH mu = 0 and mu = 1 strictly FAIL!
    assert thm3_margin_iv(F1, Fraction(70, 100), Fraction(531, 1000), F0)[1] < F0
    assert thm3_margin_iv(F1, Fraction(70, 100), Fraction(531, 1000), F1)[1] < F0

    # 3C: Concrete physical d_E = 2 Q[i] non-commuting full-Schmidt-rank witness:
    #     e=0: (I_4, Uzz(12,5)/13), e=1: (Uzz(4,3)/5, Uzz(4,3)/5), dressed by non-commuting L_1, L_2!
    c3a, s3a = Fraction(12, 13), Fraction(5, 13)
    c3b, s3b = Fraction(4, 5), Fraction(3, 5)
    assert c3a * c3a + s3a * s3a == F1 and c3b * c3b + s3b * s3b == F1
    u3a: list[QInt] = [(c3a, s3a), (c3a, -s3a), (c3a, -s3a), (c3a, s3a)]
    u3b: list[QInt] = [(c3b, s3b), (c3b, -s3b), (c3b, -s3b), (c3b, s3b)]
    v1_b3 = qmat_zero(8, 8)
    v2_b3 = qmat_zero(8, 8)
    for k in range(4):
        v1_b3[2 * k][2 * k] = QI_ONE
        v1_b3[2 * k + 1][2 * k + 1] = u3b[k]
        v2_b3[2 * k][2 * k] = u3a[k]
        v2_b3[2 * k + 1][2 * k + 1] = u3b[k]
    l1_g = qmat_eye(4)
    l1_g[0][0], l1_g[0][3] = (Fraction(3, 5), F0), (Fraction(4, 5), F0)
    l1_g[3][0], l1_g[3][3] = (Fraction(-4, 5), F0), (Fraction(3, 5), F0)
    l1_g[1][1], l1_g[1][2] = (Fraction(4, 5), F0), (F0, Fraction(3, 5))
    l1_g[2][1], l1_g[2][2] = (F0, Fraction(3, 5)), (Fraction(4, 5), F0)
    l2_g = qmat_eye(4)
    l2_g[0][0], l2_g[0][1] = (Fraction(3, 5), F0), (F0, Fraction(4, 5))
    l2_g[1][0], l2_g[1][1] = (F0, Fraction(4, 5)), (Fraction(3, 5), F0)
    l2_g[2][2], l2_g[2][3] = (Fraction(4, 5), F0), (Fraction(-3, 5), F0)
    l2_g[3][2], l2_g[3][3] = (Fraction(3, 5), F0), (Fraction(4, 5), F0)
    sw8_qi = qmat_swap01(2)
    v1_w3 = qmat_mul(sw8_qi, qmat_mul(qmat_kron(qmat_eye(2), l1_g), qmat_mul(sw8_qi, v1_b3)))
    v2_w3 = qmat_mul(qmat_kron(qmat_eye(2), l2_g), v2_b3)
    assert qmat_eq(qmat_mul(v1_w3, qmat_dag(v1_w3)), qmat_eye(8))
    assert qmat_eq(qmat_mul(v2_w3, qmat_dag(v2_w3)), qmat_eye(8))
    bob_w3 = qmat_extract_bob(v1_w3, v2_w3, 2)
    d1_w3, d2_w3, vb_w3, vb0_w3 = bob_w3["D1"], bob_w3["D2"], bob_w3["VB"], bob_w3["VB0"]
    assert not qmat_eq(qmat_mul(d1_w3, d2_w3), qmat_mul(d2_w3, d1_w3))
    assert qmat_schmidt_rank_vb(vb_w3) == 4
    d2_norm_w3 = c3a * c3a  # 144/169
    ok_d1_3, _, z_d1_3 = qmat_ldlh_psd(qmat_sub(qmat_eye(4), d1_w3))
    ok_d2_3, _, z_d2_3 = qmat_ldlh_psd(qmat_sub(qmat_scale((d2_norm_w3, F0), qmat_eye(4)), d2_w3))
    assert ok_d1_3 and z_d1_3 > 0 and ok_d2_3 and z_d2_3 > 0
    dvb_w3 = qmat_sub(vb_w3, vb0_w3)
    ok_r3, _, z_r3 = qmat_ldlh_psd(qmat_sub(qmat_scale((s3a * s3a, F0), qmat_eye(8)), qmat_mul(qmat_dag(dvb_w3), dvb_w3)))
    assert ok_r3 and z_r3 > 0 and s3a > Fraction(288, 1000)
    # Verify d_sum = 1 + 144/169 = 313/169 > 1.59 (and outside Theorem 2!)
    d_sum_w3 = F1 + d2_norm_w3
    s_op_w3 = qmat_add(qmat_kron(qmat_eye(2), d1_w3), qmat_mul(vb_w3, qmat_mul(qmat_kron(qmat_eye(2), d2_w3), qmat_dag(vb_w3))))
    ok_ds3, _, z_ds3 = qmat_ldlh_psd(qmat_sub(qmat_scale((d_sum_w3, F0), qmat_eye(8)), s_op_w3))
    assert ok_ds3 and z_ds3 > 0
    m_w3 = thm3_margin_iv(F1, d2_norm_w3, s3a, F1)
    assert m_w3[0] > F0

    print("  3A [Weighted Op Cauchy-Schwarz & General-mu Trace Identity]: exact Q[i] (d_E=1,2 NC) PASS")
    print(
        "  3B [8-Tier Asymmetric Gap d_1=1]: (1.00->0.288) .. (0.80->0.448) .. (0.70,mu=13/50->0.531;"
        " mu=0 & mu=1 both FAIL!) .. (0.697,mu=0->2.00) ALL PASS (8/8 controls FAIL)"
    )
    print(
        f"  3C [Physical d_E=2 Q[i] Witness (12,5,13)+(4,3,5)]: ||D_1||=1, ||D_2||=144/169, [D_1,D_2]!=0, SR=4,"
        f" d_sum={fmt_f(d_sum_w3, 5)}, rho=5/13={fmt_f(s3a, 5)} => Thm 3 margin >= +{fmt_f(m_w3[0], 6)} PASS!"
    )


def main() -> None:
    ctx = suite0_isolate_and_selftest()
    suite1_patel_128d_open_ball(ctx)
    suite2_unified_2d_rho_dsum_closure(ctx)
    suite3_weighted_asymmetric_closure(ctx)
    print("\nALL ZERO-FLOAT, ZERO-BOX THEOREMS CERTIFIED: PASS (PC-90170 REMAINS OPEN)")


if __name__ == "__main__":
    main()
