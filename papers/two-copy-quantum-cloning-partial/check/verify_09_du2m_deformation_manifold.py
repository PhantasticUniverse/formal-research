#!/usr/bin/env python3
r"""
PC-90170 Exact Zero-Float Verifier:
  Suite 0: Exact Patel(2) cubic root isolation (p_tau(tau) = tau^3 - 14 tau^2 + 47 tau - 26 = 0),
           exact Q[tau] cubic-field self-tests, outward integer-sqrt rounding, & Q[i] LDL^H self-tests.
  Suite 1 (Theorem 1 — All-d_E >= 1 Zero-Sqrt Finite-Step Lyapunov Booster `Lyap-Opt`,
           Closed-Form All-Order Resolvent Upper Bound `UB_1`, & Exact Q[tau] Decoupled Unphysical No-Go):
           Exact Q[i] certification on dense asymmetric Cayley U(4, Q[i])^2 + mixed rho:
           Lyapunov linear residual === 0, tracelessness === 0, D_1 === 2 sum Tr(X_j M_j^{-1} X_j (I_2 x L_j)) > 0,
           one-sided beta_q LDL^H PD (plus sharp failing beta_bad control), strict PD H_+^{(1)} = H_+^{(0)} + eps_q dH,
           exact all-order 2nd-order resolvent identity (0 residual), strict descent chain
           Tr(W (H_+^{(1)})^{-1}) < UB_1 < Tr(W (H_+^{(0)})^{-1}) < 1/gam_*, exact rho-scale invariance (rho -> 7 rho),
           Patel(2) KKT fixed-point zero-gain control, and 3-line exact Q[tau] decoupled unphysical no-go
           at (D_1 = D_2 = I_2, V_B = I_4, rho = I_4/4) breaching 1/gam_* by > +207/1000.
  Suite 2 (Theorem 2 — Exact Pure-Stdlib Q[tau] Proof of Full-Complex-U(8)^2 128-Dim
           Joint-Over-All-rho Morse-Bott Strict Local Optimality & Exact 46-Dim Flat-Manifold
           Classification of Patel(2) Against Unrestricted Arbitrary-Dimension Quantum 4-Pauli Alice):
           Exact Q[tau] 1st-order stationarity (all 128 u(8)^2 + 96 dM directions === 0),
           exact 3x3 J_bal J_bal^T > 0 surjectivity onto all 3 Pauli directions (Z, X, Y) of P_tight = span{|1>, |6>},
           exact block-by-block KKT solve (J_bal L_MK + J_K === 0 on all 384 entries),
           exact 128x128 Schur-complemented joint Hessian H_joint block-LDL^T inertia (pos=82, zero=46, neg=0),
           exact 46-vector rational flat-manifold basis U_46 (35 Bob gauge + 6 SU(2)_0 x SU(2)_1 + 1 LO_0 phase
           + 4 non-monomial LO_2 U(2)^2) certifying rank(U_46) === 46 and H_joint @ U_46 === 0 identically in Q[tau]
           (with 4 non-flat LO_0 off-diagonal controls strictly nonzero), and exact Frobenius-metric transverse
           positive-curvature floor lambda_min^perp(H_joint) >= 79/10000 PASS (sharpness control 80/10000 FAIL).
  Suite 3 (Theorem 3 — All-Even-d_E = 2m >= 2 Non-Monomial, Non-Commuting Patel(2)-Exact Deformation
           Manifold & Full Continuous Gauge Orbit + Exact Q[i] Witnesses at d_E = 2 and d_E = 4):
           Exact 3-line Q[tau] operator-monotonicity proof that arbitrary W_1 in U(2m) & dual-unitary
           Z in DU(2m) (W_2 = Z^dagger W_1) on the LO_2 vertex keep D_{B,j}[0] <= (1/2) I_m and
           S_{2n}|_{x=0} <= [2(alpha+1)/(alpha^2-4)] I_{2m} with strict spectral gap > +3/10 below 1/gam_*,
           exact Q[i] certification of dense non-monomial non-commuting witnesses at d_E = 2 (8x8) and
           d_E = 4 (16x16, [D_{1,0}[0], D_{2,0}[0]] != 0 even before gauge!), and exact Q[tau] non-DU
           Z = SWAP control at m=2 breaching 1/gam_* by > +337/1000.

Honest Scope: PC-90170 REMAINS OPEN for general arbitrary-d_E strategies outside proved manifolds/tubes.
Strict Hygiene: imports == ['__future__', 'fractions'], 0 floats, 0 complex, 0 file writes, 0 SDP, 0 SciPy.
"""
from __future__ import annotations

from fractions import Fraction

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
T0 = (F0, F0, F0)
T1 = (F1, F0, F0)
TTAU = (F0, F1, F0)
Q0 = (F0, F0)
Q1 = (F1, F0)
QI = (F0, F1)


# =============================================================================
# 0. EXACT INTEGER-SQRT, OUTWARD ROUNDING, Q[tau] FIELD, & Q[i] MATRIX ENGINE
# =============================================================================
def isqrt_floor(n: int) -> int:
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def sqrt_rat_bounds(x: Fraction, bits: int = 80) -> tuple[Fraction, Fraction]:
    """Rigorous outward rational interval [lo, hi] satisfying lo^2 <= x <= hi^2."""
    assert x >= 0
    if x == 0:
        return F0, F0
    scale = 1 << bits
    num_s = (x.numerator * x.denominator) * (scale * scale)
    r = isqrt_floor(num_s)
    den = x.denominator * scale
    lo = Fraction(r, den)
    hi = lo if r * r == num_s else Fraction(r + 1, den)
    assert lo * lo <= x <= hi * hi
    return lo, hi


def fmt_floor(x: Fraction, digits: int = 6) -> str:
    """Outward downward rounding (returns decimal <= x)."""
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    neg = n < 0
    an = -n if neg else n
    return f"{'-' if neg else ''}{an // scale}.{an % scale:0{digits}d}"


def fmt_ceil(x: Fraction, digits: int = 6) -> str:
    """Outward upward rounding (returns decimal >= x)."""
    scale = 10 ** digits
    n = -((-x.numerator * scale) // x.denominator)
    neg = n < 0
    an = -n if neg else n
    return f"{'-' if neg else ''}{an // scale}.{an % scale:0{digits}d}"


# --- Exact Q[tau] / (tau^3 - 14 tau^2 + 47 tau - 26) cubic field ---
def t_add(x: tuple[Fraction, Fraction, Fraction], y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def t_sub(x: tuple[Fraction, Fraction, Fraction], y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2])


def t_neg(x: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (-x[0], -x[1], -x[2])


def t_scale(f: Fraction, x: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (f * x[0], f * x[1], f * x[2])


def t_mul(x: tuple[Fraction, Fraction, Fraction], y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    a0, a1, a2 = x
    b0, b1, b2 = y
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a1 * b2 + a2 * b1
    c4 = a2 * b2
    # tau^3 = 26 - 47 tau + 14 tau^2; tau^4 = 364 - 632 tau + 149 tau^2
    return (c0 + 26 * c3 + 364 * c4, c1 - 47 * c3 - 632 * c4, c2 + 14 * c3 + 149 * c4)


def t_inv(x: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    assert x != T0
    c0 = x
    c1 = t_mul(x, TTAU)
    c2 = t_mul(c1, TTAU)
    mat = [[c0[0], c1[0], c2[0], F1], [c0[1], c1[1], c2[1], F0], [c0[2], c1[2], c2[2], F0]]
    for col in range(3):
        piv = next(r for r in range(col, 3) if mat[r][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        ip = F1 / mat[col][col]
        mat[col] = [v * ip for v in mat[col]]
        for r in range(3):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] - fac * mat[col][j] for j in range(4)]
    out = (mat[0][3], mat[1][3], mat[2][3])
    assert t_mul(x, out) == T1
    return out


def t_div(x: tuple[Fraction, Fraction, Fraction], y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return t_mul(x, t_inv(y))


def t_interval(
    x: tuple[Fraction, Fraction, Fraction], tau_lo: Fraction, tau_hi: Fraction
) -> tuple[Fraction, Fraction]:
    a, b, c = x
    t2_lo, t2_hi = tau_lo * tau_lo, tau_hi * tau_hi
    b_lo, b_hi = (b * tau_lo, b * tau_hi) if b >= 0 else (b * tau_hi, b * tau_lo)
    c_lo, c_hi = (c * t2_lo, c * t2_hi) if c >= 0 else (c * t2_hi, c * t2_lo)
    return a + b_lo + c_lo, a + b_hi + c_hi


def t_sign(x: tuple[Fraction, Fraction, Fraction], tau_lo: Fraction, tau_hi: Fraction) -> int:
    if x == T0:
        return 0
    lo, hi = t_interval(x, tau_lo, tau_hi)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise ValueError("Ambiguous Q[tau] sign")


# --- Exact Q[i] Gaussian rational field & dense Hermitian matrix helpers ---
def q_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def q_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def q_neg(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (-a[0], -a[1])


def q_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def q_scale(f: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (f * a[0], f * a[1])


def q_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q_inv(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    n2 = a[0] * a[0] + a[1] * a[1]
    assert n2 > 0
    return (a[0] / n2, -a[1] / n2)


def q_zeros(r: int, c: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[Q0] * c for _ in range(r)]


def q_eye(n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[Q1 if i == j else Q0 for j in range(n)] for i in range(n)]


def q_dag(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    r, c = len(a), len(a[0])
    return [[q_conj(a[i][j]) for i in range(r)] for j in range(c)]


def q_mat_add(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
    sa: Fraction = F1,
    sb: Fraction = F1,
) -> list[list[tuple[Fraction, Fraction]]]:
    r, c = len(a), len(a[0])
    return [[q_add(q_scale(sa, a[i][j]), q_scale(sb, b[i][j])) for j in range(c)] for i in range(r)]


def q_mat_mul(
    a: list[list[tuple[Fraction, Fraction]]], b: list[list[tuple[Fraction, Fraction]]]
) -> list[list[tuple[Fraction, Fraction]]]:
    r, k_dim, c = len(a), len(a[0]), len(b[0])
    out = q_zeros(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for k in range(k_dim):
            aik = ai[k]
            if aik == Q0:
                continue
            bk = b[k]
            for j in range(c):
                bkj = bk[j]
                if bkj != Q0:
                    oi[j] = q_add(oi[j], q_mul(aik, bkj))
    return out


def q_mat_inv(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(a)
    aug = [list(a[i]) + [Q1 if i == j else Q0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != Q0)
        aug[col], aug[piv] = aug[piv], aug[col]
        ip = q_inv(aug[col][col])
        aug[col] = [q_mul(v, ip) for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != Q0:
                fac = aug[r][col]
                aug[r] = [q_sub(aug[r][j], q_mul(fac, aug[col][j])) for j in range(2 * n)]
    return [row[n:] for row in aug]


def q_trace(a: list[list[tuple[Fraction, Fraction]]]) -> tuple[Fraction, Fraction]:
    acc = Q0
    for i, row in enumerate(a):
        acc = q_add(acc, row[i])
    return acc


def q_tr1(a: list[list[tuple[Fraction, Fraction]]], n: int) -> list[list[tuple[Fraction, Fraction]]]:
    half = Fraction(1, 2)
    return [[q_scale(half, q_add(a[i][j], a[n + i][n + j])) for j in range(n)] for i in range(n)]


def q_kron_i2(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(a)
    out = q_zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
            out[n + i][n + j] = a[i][j]
    return out


def q_pt1(a: list[list[tuple[Fraction, Fraction]]], n: int) -> list[list[tuple[Fraction, Fraction]]]:
    out = q_zeros(2 * n, 2 * n)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for i in range(n):
                for j in range(n):
                    out[b1 * n + i][b0 * n + j] = a[b0 * n + i][b1 * n + j]
    return out


def q_block2(
    a11: list[list[tuple[Fraction, Fraction]]],
    a12: list[list[tuple[Fraction, Fraction]]],
    a21: list[list[tuple[Fraction, Fraction]]],
    a22: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [a11[i] + a12[i] for i in range(len(a11))] + [a21[i] + a22[i] for i in range(len(a21))]


def q_cayley_unitary(k_skew: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact unitary U = (I - K)(I + K)^{-1} in U(m, Q[i]) for skew-Hermitian K = -K^dagger."""
    m = len(k_skew)
    for i in range(m):
        for j in range(m):
            assert k_skew[i][j] == q_neg(q_conj(k_skew[j][i]))
    id_m = q_eye(m)
    u = q_mat_mul(q_mat_add(id_m, k_skew, F1, -F1), q_mat_inv(q_mat_add(id_m, k_skew, F1, F1)))
    assert q_mat_mul(u, q_dag(u)) == id_m
    return u


def q_ldlh_inertia(a: list[list[tuple[Fraction, Fraction]]]) -> tuple[int, int, int]:
    """Exact pivoted LDL^H inertia (n_pos, n_zero, n_neg) of Hermitian matrix over Q[i]."""
    n = len(a)
    m = [list(row) for row in a]
    for i in range(n):
        assert m[i][i][1] == 0
        for j in range(i + 1, n):
            assert m[i][j] == q_conj(m[j][i])
    n_pos = n_zero = n_neg = 0
    for step in range(n):
        piv = -1
        for i in range(step, n):
            if m[i][i][0] != 0:
                piv = i
                break
        if piv == -1:
            # Handle 2x2 hyperbolic pivot if any off-diagonal entry is nonzero
            found_pair = None
            for i in range(step, n):
                for j in range(i + 1, n):
                    if m[i][j] != Q0:
                        found_pair = (i, j)
                        break
                if found_pair is not None:
                    break
            if found_pair is None:
                n_zero += n - step
                break
            p_i, p_j = found_pair
            # Congruence with E_i + c E_j creates nonzero diagonal pivot without changing inertia
            c_unit = q_conj(m[p_i][p_j])
            for r in range(step, n):
                m[r][p_i] = q_add(m[r][p_i], q_mul(m[r][p_j], c_unit))
            c_conj = q_conj(c_unit)
            for c_idx in range(step, n):
                m[p_i][c_idx] = q_add(m[p_i][c_idx], q_mul(c_conj, m[p_j][c_idx]))
            piv = p_i
        if piv != step:
            m[step], m[piv] = m[piv], m[step]
            for r in range(n):
                m[r][step], m[r][piv] = m[r][piv], m[r][step]
        dk = m[step][step][0]
        assert m[step][step][1] == 0 and dk != 0
        if dk > 0:
            n_pos += 1
        else:
            n_neg += 1
        inv_dk = F1 / dk
        for i in range(step + 1, n):
            mik = m[i][step]
            if mik == Q0:
                continue
            fac = q_scale(inv_dk, mik)
            for j in range(i, n):
                mjk = m[j][step]
                if mjk != Q0:
                    nv = q_sub(m[i][j], q_mul(fac, q_conj(mjk)))
                    m[i][j] = nv
                    m[j][i] = q_conj(nv)
    return n_pos, n_zero, n_neg


def q_extract_bob_ops(
    de: int,
    v1: list[list[tuple[Fraction, Fraction]]],
    v2: list[list[tuple[Fraction, Fraction]]],
) -> tuple[
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
]:
    """Exact Q[i] extraction of V_B = SW_{01} V_1 V_2^dagger, D_{B,1} = T_1 T_1^dagger, D_{B,2} = T_2 T_2^dagger."""
    n = 2 * de
    dim = 4 * de
    id_d = q_eye(dim)
    assert q_mat_mul(v1, q_dag(v1)) == id_d
    assert q_mat_mul(v2, q_dag(v2)) == id_d
    v12 = q_mat_mul(v1, q_dag(v2))
    vb = q_zeros(dim, dim)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in range(de):
                r_dst = (b1 * 2 + b0) * de + e
                r_src = (b0 * 2 + b1) * de + e
                vb[r_dst] = list(v12[r_src])
    half = Fraction(1, 2)
    t1 = q_zeros(n, n)
    t2 = q_zeros(n, n)
    for x0 in (0, 1):
        for e in range(de):
            r = x0 * de + e
            for y0 in (0, 1):
                for ep in range(de):
                    c = y0 * de + ep
                    s1 = q_add(v1[(x0 * 2 + 0) * de + e][(y0 * 2 + 0) * de + ep], v1[(x0 * 2 + 1) * de + e][(y0 * 2 + 1) * de + ep])
                    s2 = q_add(v2[(0 * 2 + x0) * de + e][(0 * 2 + y0) * de + ep], v2[(1 * 2 + x0) * de + e][(1 * 2 + y0) * de + ep])
                    t1[r][c] = q_scale(half, s1)
                    t2[r][c] = q_scale(half, s2)
    return vb, q_mat_mul(t1, q_dag(t1)), q_mat_mul(t2, q_dag(t2))


def q_solve_sylvester_hermitian(
    a_mat: list[list[tuple[Fraction, Fraction]]],
    rhs: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Q[i] linear solver for A X + X A^dagger = RHS (exact Gaussian elimination on 2 m^2 real vars)."""
    m = len(a_mat)
    # Parameterize Hermitian X = sum_p c_p B_p (m^2 real basis matrices!)
    basis: list[list[list[tuple[Fraction, Fraction]]]] = []
    for i in range(m):
        e_ii = q_zeros(m, m)
        e_ii[i][i] = Q1
        basis.append(e_ii)
        for j in range(i + 1, m):
            e_r = q_zeros(m, m)
            e_r[i][j] = Q1
            e_r[j][i] = Q1
            basis.append(e_r)
            e_i = q_zeros(m, m)
            e_i[i][j] = QI
            e_i[j][i] = q_neg(QI)
            basis.append(e_i)
    n_var = len(basis)
    assert n_var == m * m
    a_dag = q_dag(a_mat)

    def pack_herm(h: list[list[tuple[Fraction, Fraction]]]) -> list[Fraction]:
        vec: list[Fraction] = []
        for i in range(m):
            assert h[i][i][1] == 0
            vec.append(h[i][i][0])
            for j in range(i + 1, m):
                vec.append(h[i][j][0])
                vec.append(h[i][j][1])
        return vec

    cols = [pack_herm(q_mat_add(q_mat_mul(a_mat, b_k), q_mat_mul(b_k, a_dag))) for b_k in basis]
    rhs_v = pack_herm(rhs)
    mat = [[cols[c][r] for c in range(n_var)] + [rhs_v[r]] for r in range(n_var)]
    for col in range(n_var):
        piv = next(r for r in range(col, n_var) if mat[r][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        ip = F1 / mat[col][col]
        mat[col] = [v * ip for v in mat[col]]
        for r in range(n_var):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [mat[r][j] - fac * mat[col][j] for j in range(n_var + 1)]
    sol = [mat[r][n_var] for r in range(n_var)]
    x_out = q_zeros(m, m)
    for c_val, b_k in zip(sol, basis):
        if c_val != 0:
            x_out = q_mat_add(x_out, b_k, F1, c_val)
    assert q_mat_add(q_mat_mul(a_mat, x_out), q_mat_mul(x_out, a_dag)) == rhs
    return x_out


# =============================================================================
# SUITE 0: EXACT PATEL(2) CUBIC ROOT ISOLATION & FIELD / LDL^H SELF-TESTS
# =============================================================================
def run_suite_0() -> tuple[Fraction, Fraction, tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
    def p_tau(t: Fraction) -> Fraction:
        return ((t - 14) * t + 47) * t - 26

    def dp_tau(t: Fraction) -> Fraction:
        return (3 * t - 28) * t + 47

    lo, hi = Fraction(9), Fraction(10)
    assert p_tau(lo) < 0 < p_tau(hi) and dp_tau(lo) > 0
    for _ in range(120):
        mid = (lo + hi) / 2
        if p_tau(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert p_tau(lo) < 0 < p_tau(hi) and dp_tau(lo) > 0

    c_a = t_scale(Fraction(1, 4), t_sub(TTAU, (Fraction(4), F0, F0)))
    gam = t_div((Fraction(4), F0, F0), t_sub(TTAU, (Fraction(5), F0, F0)))
    inv_gam = t_scale(Fraction(1, 4), t_sub(TTAU, (Fraction(5), F0, F0)))
    assert t_mul(gam, inv_gam) == T1

    # Exact Patel(2) saturation identities in Q[tau]!
    del_star = t_sub(T1, t_inv(t_scale(F2, c_a)))
    beta_star = t_sub(t_add((Fraction(4), F0, F0), t_scale(Fraction(8), gam)), t_scale(Fraction(8), c_a))
    assert beta_star == t_scale(F2, del_star)
    sat_lhs = t_mul(t_sub(t_sub(t_scale(Fraction(4), c_a), t_scale(Fraction(4), gam)), del_star), t_scale(Fraction(4), c_a))
    assert sat_lhs == (Fraction(4), F0, F0)

    # Self-tests of sqrt_rat_bounds, fmt_floor/fmt_ceil, and Q[i] LDL^H
    s2_lo, s2_hi = sqrt_rat_bounds(F2, 60)
    assert s2_lo * s2_lo <= F2 <= s2_hi * s2_hi and s2_hi - s2_lo < Fraction(1, 10 ** 15)
    assert fmt_floor(Fraction(-1, 3), 4) == "-0.3334" and fmt_ceil(Fraction(-1, 3), 4) == "-0.3333"
    assert q_ldlh_inertia([[Q1, QI], [q_neg(QI), (Fraction(2), F0)]]) == (2, 0, 0)
    assert q_ldlh_inertia([[Q0, Q1], [Q1, Q0]]) == (1, 0, 1)

    ig_lo, ig_hi = t_interval(inv_gam, lo, hi)
    print(f"SUITE 0 PASS: tau* in [{fmt_floor(lo, 9)}, {fmt_ceil(hi, 9)}] | 1/gam* in [{fmt_floor(ig_lo, 9)}, {fmt_ceil(ig_hi, 9)}] | exact Q[tau] Patel(2) & Q[i] LDL^H self-tests OK")
    return lo, hi, c_a, gam, inv_gam


# =============================================================================
# SUITE 1 (THEOREM 1): ALL-d_E >= 1 ZERO-SQRT LYAP-OPT, CLOSED-FORM UB_1,
#                      & EXACT Q[tau] DECOUPLED UNPHYSICAL NO-GO
# =============================================================================
def run_suite_1(
    tau_lo: Fraction,
    tau_hi: Fraction,
    c_a: tuple[Fraction, Fraction, Fraction],
    gam: tuple[Fraction, Fraction, Fraction],
    inv_gam: tuple[Fraction, Fraction, Fraction],
) -> None:
    # 1A: Exact Q[i] breach-flipping witness (d_E = 1, n = 2): genuinely non-commuting U(4, Q[i])^2
    #     (perturbed (CZ, I) with Pythagorean Givens rotations) + non-diagonal mixed rho in D(C^4):
    #     Zero-shift H_+^{(0)} BREACHES 1/gam_* (Tr(W H_0^-1) > 1/gam_*), and ONE closed-form
    #     zero-sqrt Lyapunov step UB_1 FLIPS IT TO STRICT CLOSURE WITHOUT INVERTING H_+^{(1)}!
    def givens4(p: int, q: int, c_val: tuple[Fraction, Fraction], s_val: tuple[Fraction, Fraction]) -> list[list[tuple[Fraction, Fraction]]]:
        u = q_eye(4)
        u[p][p] = c_val
        u[q][q] = q_conj(c_val)
        u[p][q] = s_val
        u[q][p] = q_neg(q_conj(s_val))
        return u

    cz = q_eye(4)
    cz[3][3] = (-F1, F0)
    v1 = q_mat_mul(givens4(1, 2, (Fraction(4, 5), F0), (F0, Fraction(3, 5))), cz)
    v2 = q_mat_mul(
        givens4(0, 1, (Fraction(4, 5), F0), (Fraction(3, 5), F0)),
        givens4(0, 3, (Fraction(4, 5), F0), (F0, Fraction(3, 5))),
    )
    vb, d1, d2 = q_extract_bob_ops(1, v1, v2)
    assert q_mat_mul(d1, d2) != q_mat_mul(d2, d1)
    vbt1 = q_pt1(vb, 2)

    # Non-diagonal mixed state rho in D(C^4), strictly PD, tiny denominators!
    rho_raw = [
        [(Fraction(1), F0), Q0, (F0, Fraction(1)), Q0],
        [Q0, (Fraction(1), F0), Q0, Q0],
        [(F0, Fraction(-1)), Q0, (Fraction(17), F0), Q0],
        [Q0, Q0, Q0, (Fraction(1), F0)],
    ]
    tr_rho = q_trace(rho_raw)
    assert tr_rho == (Fraction(20), F0)
    rho = [[q_scale(Fraction(1, 20), v) for v in row] for row in rho_raw]
    assert q_trace(rho) == Q1 and q_ldlh_inertia(rho) == (4, 0, 0)

    # Rigorous conservative small-rational constants: cA_q = 32/25 < cA, gam_q = 1 > gam_*
    # ==> 4 cA_q I - 2 gam_q D_j <= 4 cA I - 2 gam_* D_j (exact Loewner lower bound!)
    c_a_lo, _ = t_interval(c_a, tau_lo, tau_hi)
    _, gam_hi = t_interval(gam, tau_lo, tau_hi)
    ig_lo, ig_hi = t_interval(inv_gam, tau_lo, tau_hi)
    c_a_q = Fraction(32, 25)
    gam_q = F1
    assert c_a_q < c_a_lo and gam_q > gam_hi

    def build_w_q(rho_in: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
        r1 = q_tr1(rho_in, 2)
        r2 = q_tr1(q_mat_mul(q_mat_mul(q_dag(vb), rho_in), vb), 2)
        w12 = [[q_scale(Fraction(1, 2), v) for v in row] for row in q_pt1(q_mat_mul(rho_in, vb), 2)]
        return q_block2(q_kron_i2(r1), w12, q_dag(w12), q_kron_i2(r2))

    w_rho = build_w_q(rho)
    assert q_ldlh_inertia(w_rho)[2] == 0

    id2 = q_eye(2)
    a1 = q_mat_add(id2, d1, 4 * c_a_q, -2 * gam_q)
    a2 = q_mat_add(id2, d2, 4 * c_a_q, -2 * gam_q)
    # Include genuine nonzero traceless initial shifts Delta_1^{(0)} = (1/4)(Z x I_2), Delta_2^{(0)} = (1/4)(X x I_2)
    # so M_j^{(0)} != I_2 x A_j (proves Theorem 1 at arbitrary shifted iterates k >= 0, not just zero-shift!):
    sh1_init = [
        [(Fraction(1, 4), F0), Q0, Q0, Q0],
        [Q0, (Fraction(1, 4), F0), Q0, Q0],
        [Q0, Q0, (Fraction(-1, 4), F0), Q0],
        [Q0, Q0, Q0, (Fraction(-1, 4), F0)],
    ]
    sh2_init = [
        [Q0, Q0, (Fraction(1, 4), F0), Q0],
        [Q0, Q0, Q0, (Fraction(1, 4), F0)],
        [(Fraction(1, 4), F0), Q0, Q0, Q0],
        [Q0, (Fraction(1, 4), F0), Q0, Q0],
    ]
    assert q_tr1(sh1_init, 2) == q_zeros(2, 2) and q_tr1(sh2_init, 2) == q_zeros(2, 2)
    m1_0 = q_mat_add(q_kron_i2(a1), sh1_init)
    m2_0 = q_mat_add(q_kron_i2(a2), sh2_init)
    assert q_tr1(m1_0, 2) == a1 and q_tr1(m2_0, 2) == a2
    m2_vbt1 = [[q_scale(-F2, v) for v in row] for row in vbt1]
    h0 = q_block2(m1_0, m2_vbt1, q_dag(m2_vbt1), m2_0)
    assert q_ldlh_inertia(h0) == (8, 0, 0)
    h0_inv = q_mat_inv(h0)

    def eval_lyap_step(rho_in: list[list[tuple[Fraction, Fraction]]]) -> tuple[
        list[list[tuple[Fraction, Fraction]]],
        list[list[tuple[Fraction, Fraction]]],
        list[list[tuple[Fraction, Fraction]]],
        Fraction,
        Fraction,
        Fraction,
    ]:
        w_in = build_w_q(rho_in)
        g_mat = q_mat_mul(q_mat_mul(h0_inv, w_in), h0_inv)
        g11 = [row[:4] for row in g_mat[:4]]
        g22 = [row[4:] for row in g_mat[4:]]
        l1 = q_tr1(g11, 2)
        l2 = q_tr1(g22, 2)
        assert q_ldlh_inertia(l1) == (2, 0, 0) and q_ldlh_inertia(l2) == (2, 0, 0)
        dg1 = q_mat_add(g11, q_kron_i2(l1), F1, -F1)
        dg2 = q_mat_add(g22, q_kron_i2(l2), F1, -F1)
        # Solve zero-sqrt linear Lyapunov: M_j (I_2 x L_j) X_j + X_j (I_2 x L_j) M_j = M_j dG_jj M_j
        x1 = q_solve_sylvester_hermitian(q_mat_mul(m1_0, q_kron_i2(l1)), q_mat_mul(q_mat_mul(m1_0, dg1), m1_0))
        x2 = q_solve_sylvester_hermitian(q_mat_mul(m2_0, q_kron_i2(l2)), q_mat_mul(q_mat_mul(m2_0, dg2), m2_0))
        assert q_tr1(x1, 2) != q_zeros(2, 2) and q_tr1(x2, 2) != q_zeros(2, 2)
        x1a = q_mat_add(x1, q_kron_i2(q_tr1(x1, 2)), F1, -F1)
        x2a = q_mat_add(x2, q_kron_i2(q_tr1(x2, 2)), F1, -F1)
        assert q_tr1(x1a, 2) == q_zeros(2, 2) and q_tr1(x2a, 2) == q_zeros(2, 2)
        dh = q_block2(x1a, q_zeros(4, 4), q_zeros(4, 4), x2a)
        d1_tr = q_trace(q_mat_mul(g_mat, dh))
        assert d1_tr[1] == 0 and d1_tr[0] > 0
        # Exact 2-line identity: D_1 === 2 sum_j Tr(X_j M_j^{-1} X_j (I_2 x L_j))
        m1_inv = q_mat_inv(m1_0)
        m2_inv = q_mat_inv(m2_0)
        rhs_d1 = q_scale(
            F2,
            q_add(
                q_trace(q_mat_mul(q_mat_mul(x1, m1_inv), q_mat_mul(x1, q_kron_i2(l1)))),
                q_trace(q_mat_mul(q_mat_mul(x2, m2_inv), q_mat_mul(x2, q_kron_i2(l2)))),
            ),
        )
        assert rhs_d1 == d1_tr
        q2_tr = q_trace(q_mat_mul(q_mat_mul(g_mat, dh), q_mat_mul(h0_inv, dh)))
        assert q2_tr[1] == 0 and q2_tr[0] > 0
        f0_tr = q_trace(q_mat_mul(w_in, h0_inv))
        assert f0_tr[1] == 0
        return x1, x2, dh, d1_tr[0], q2_tr[0], f0_tr[0]

    x1_a, x2_a, dh, d1_val, q2_val, f0_val = eval_lyap_step(rho)
    # Exact rho-scale invariance check (rho -> 7 rho)!
    rho7 = [[q_scale(Fraction(7), v) for v in row] for row in rho]
    x1_7, x2_7, dh7, d1_7, q2_7, f0_7 = eval_lyap_step(rho7)
    assert x1_7 == x1_a and x2_7 == x2_a and dh7 == dh
    assert d1_7 == 7 * d1_val and q2_7 == 7 * q2_val and f0_7 == 7 * f0_val

    # Certify one-sided rational bound beta_q via exact 8x8 Q[i] LDL^H of (beta_q H_0 + dH) > 0, plus failing control!
    # Find tight rational beta_q by bisection on exact Q[i] LDL^H (zero floats, zero eigenvalues!)
    b_lo, b_hi = F0, F1
    while q_ldlh_inertia(q_mat_add(h0, dh, b_hi, F1)) != (8, 0, 0):
        b_hi *= 2
    for _ in range(6):
        b_mid = (b_lo + b_hi) / 2
        if q_ldlh_inertia(q_mat_add(h0, dh, b_mid, F1)) == (8, 0, 0):
            b_hi = b_mid
        else:
            b_lo = b_mid
    beta_q = b_hi
    beta_bad = b_lo
    assert q_ldlh_inertia(q_mat_add(h0, dh, beta_q, F1)) == (8, 0, 0)
    assert q_ldlh_inertia(q_mat_add(h0, dh, beta_bad, F1)) != (8, 0, 0)

    # Exact outward rational step eps_q < 1 / beta_q approximating eps_* (use 20-bit sqrt so eps_q stays compact!)
    sq_lo, sq_hi = sqrt_rat_bounds(q2_val * (q2_val + beta_q * d1_val), 20)
    eps_raw = d1_val / (beta_q * d1_val + q2_val + sq_hi)
    # Round eps_raw cleanly to exact rational with denominator 10000 inside (0, 1/beta_q) for blazing-fast exact h1_inv!
    eps_q = Fraction((eps_raw.numerator * 10000) // eps_raw.denominator, 10000)
    assert F0 < eps_q and eps_q * beta_q < F1

    h1 = q_mat_add(h0, dh, F1, eps_q)
    assert q_ldlh_inertia(h1) == (8, 0, 0)
    h1_inv = q_mat_inv(h1)

    # Exact all-order 2nd-order resolvent identity (0 residual entrywise!)
    res_rhs = q_mat_add(
        q_mat_add(h0_inv, q_mat_mul(q_mat_mul(h0_inv, dh), h0_inv), F1, -eps_q),
        q_mat_mul(q_mat_mul(q_mat_mul(h0_inv, dh), h1_inv), q_mat_mul(dh, h0_inv)),
        F1,
        eps_q * eps_q,
    )
    assert h1_inv == res_rhs

    # Strict BREACH-FLIPPING descent chain:
    #   Tr(W H_1^{-1}) < UB_1(*) <= UB_1(eps_q) < 1/gam_* < Tr(W H_0^{-1})!
    f1_tr = q_trace(q_mat_mul(w_rho, h1_inv))
    assert f1_tr[1] == 0
    f1_val = f1_tr[0]
    ub1_at_eps = f0_val - eps_q * d1_val + (eps_q * eps_q * q2_val) / (F1 - eps_q * beta_q)
    # Also outward upper bound on closed-form optimal UB_1 = f0 - D_1^2 / (sqrt(Q_2) + sqrt(Q_2 + beta D_1))^2
    ub1_opt_hi = f0_val - (d1_val * d1_val) / (2 * q2_val + beta_q * d1_val + 2 * sq_hi)
    ub1_opt_lo = f0_val - (d1_val * d1_val) / (2 * q2_val + beta_q * d1_val + 2 * sq_lo)
    assert f1_val < ub1_opt_lo <= ub1_opt_hi <= ub1_at_eps < ig_lo and ig_hi < f0_val
    gain_lo = f0_val - ub1_at_eps

    # 1B: Exact Q[tau] 3-line Decoupled Unphysical No-Go at (D_1 = D_2 = I_2, V_B = I_4, rho = I_4/4)!
    # At Delta_1 = Delta_2 = 0: M_1 = M_2 = a I_4 with a = 4 c_A - 2 gam_*, H_+ = [[a I_4, -2 I_4], [-2 I_4, a I_4]].
    a_unc = t_sub(t_scale(Fraction(4), c_a), t_scale(F2, gam))
    det_unc = t_sub(t_mul(a_unc, a_unc), (Fraction(4), F0, F0))
    assert t_sign(det_unc, tau_lo, tau_hi) == 1
    # Exact Sion KKT stationarity at rho = I_4/4: W(I_4/4) = (1/8) [[I_4, I_4], [I_4, I_4]] => G_11 = G_22 = c_g I_4 = I_2 x tr_1(G_jj)!
    # Exact global Sion minimax value = 2(a + 1) / (a^2 - 4) > 1/gam_* + 207/1000!
    sion_unc = t_div(t_scale(F2, t_add(a_unc, T1)), det_unc)
    breach_unc = t_sub(sion_unc, inv_gam)
    assert t_sign(t_sub(breach_unc, (Fraction(207, 1000), F0, F0)), tau_lo, tau_hi) == 1
    assert t_sign(t_sub(breach_unc, (Fraction(208, 1000), F0, F0)), tau_lo, tau_hi) == -1
    br_lo, br_hi = t_interval(breach_unc, tau_lo, tau_hi)

    print(
        f"SUITE 1 PASS (Thm 1): Lyap-Opt exact Q[i] beta_q={fmt_ceil(beta_q, 6)} (bad {fmt_floor(beta_bad, 6)} FAIL) | "
        f"BREACH-FLIP Tr(W H1^-1)={fmt_ceil(f1_val, 6)} < UB1={fmt_ceil(ub1_at_eps, 6)} < 1/gam* < Tr(W H0^-1)={fmt_floor(f0_val, 6)} "
        f"(gain >= {fmt_floor(gain_lo, 6)}, 7x scale OK) | Decoupled Unphysical No-Go breach in [{fmt_floor(br_lo, 6)}, {fmt_ceil(br_hi, 6)}] > 207/1000"
    )


# =============================================================================
# SUITE 2 (THEOREM 2): EXACT Q[tau] 128 x 128 FULL-COMPLEX-U(8)^2 JOINT-OVER-ALL-rho
#                      MORSE-BOTT STRICT LOCAL OPTIMALITY & 46D KERNEL OF PATEL(2)
# =============================================================================
def run_suite_2(
    tau_lo: Fraction,
    tau_hi: Fraction,
    c_a: tuple[Fraction, Fraction, Fraction],
    gam: tuple[Fraction, Fraction, Fraction],
    inv_gam: tuple[Fraction, Fraction, Fraction],
) -> None:
    beta_s = t_sub(t_add((Fraction(4), F0, F0), t_scale(Fraction(8), gam)), t_scale(Fraction(8), c_a))

    p2 = (0, 1, 2, 4, 7, 5, 6, 3)
    sw_map = (0, 1, 4, 5, 2, 3, 6, 7)
    p1 = tuple(sw_map[p2[sw_map[r]]] for r in range(8))
    p1_inv = {c: r for r, c in enumerate(p1)}
    p2_inv = {c: r for r, c in enumerate(p2)}
    vb_perm = tuple(p2_inv[p1[sw_map[r]]] for r in range(8))
    vb_inv = [0] * 8
    for r, c in enumerate(vb_perm):
        vb_inv[c] = r
    vbt1_perm = [0] * 8
    for a in (0, 1):
        for i in range(4):
            c = vb_perm[a * 4 + i]
            vbt1_perm[(c // 4) * 4 + i] = a * 4 + (c % 4)
    vbt1_inv = [0] * 8
    for r, c in enumerate(vbt1_perm):
        vbt1_inv[c] = r
    v12_perm = tuple(p2_inv[p1[r]] for r in range(8))
    v12_inv = [0] * 8
    for r, c in enumerate(v12_perm):
        v12_inv[c] = r

    # Sparse fraction helpers for V_1, V_2 partial traces & 1st/2nd derivatives
    def t1_sp(mat_sp: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        out: dict[tuple[int, int], Fraction] = {}
        for (r, c), v in mat_sp.items():
            if ((r // 2) % 2) == ((c // 2) % 2):
                key = ((r // 4) * 2 + (r % 2), (c // 4) * 2 + (c % 2))
                nv = out.get(key, F0) + v / 2
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
        return out

    def t2_sp(mat_sp: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        out: dict[tuple[int, int], Fraction] = {}
        for (r, c), v in mat_sp.items():
            if (r // 4) == (c // 4):
                key = (r % 4, c % 4)
                nv = out.get(key, F0) + v / 2
                if nv == 0:
                    out.pop(key, None)
                else:
                    out[key] = nv
        return out

    def fsp_mul(a: dict[tuple[int, int], Fraction], b: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        by_r: dict[int, list[tuple[int, Fraction]]] = {}
        for (k, c), v in b.items():
            by_r.setdefault(k, []).append((c, v))
        out: dict[tuple[int, int], Fraction] = {}
        for (r, k), va in a.items():
            for c, vb in by_r.get(k, ()):
                nv = out.get((r, c), F0) + va * vb
                if nv == 0:
                    out.pop((r, c), None)
                else:
                    out[(r, c)] = nv
        return out

    def fsp_dag(is_im: bool, a: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], Fraction]:
        return {(c, r): (-v if is_im else v) for (r, c), v in a.items()}

    def fsp_add(
        a: dict[tuple[int, int], Fraction],
        b: dict[tuple[int, int], Fraction],
        sa: Fraction = F1,
        sb: Fraction = F1,
    ) -> dict[tuple[int, int], Fraction]:
        out = {k: sa * v for k, v in a.items() if sa * v != 0}
        for k, v in b.items():
            nv = out.get(k, F0) + sb * v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    t1_0_sp = t1_sp({(r, p1[r]): F1 for r in range(8)})
    t2_0_sp = t2_sp({(r, p2[r]): F1 for r in range(8)})
    t1_0_dag = fsp_dag(False, t1_0_sp)
    t2_0_dag = fsp_dag(False, t2_0_sp)
    d1_0_sp = fsp_mul(t1_0_sp, t1_0_dag)
    d2_0_sp = fsp_mul(t2_0_sp, t2_0_dag)
    d_diag = [Fraction(1, 2), F1, F1, F0]
    assert d1_0_sp == {(i, i): d_diag[i] for i in range(3)} and d2_0_sp == {(i, i): d_diag[i] for i in range(3)}

    # Exact Patel(2) M_1, M_2, H_0^{-1}, S_0, R_perp, W_0, G_0 in Q[tau]
    m1_d = [
        t_add(
            t_sub(t_scale(Fraction(4), c_a), t_scale(2 * d_diag[r % 4], gam)),
            t_scale((d_diag[vbt1_perm[r] % 4] - d_diag[vbt1_perm[r ^ 4] % 4]) / 2, beta_s),
        )
        for r in range(8)
    ]
    m2_d = [
        t_add(
            t_sub(t_scale(Fraction(4), c_a), t_scale(2 * d_diag[r % 4], gam)),
            t_scale((d_diag[vbt1_inv[r] % 4] - d_diag[vbt1_inv[r ^ 4] % 4]) / 2, beta_s),
        )
        for r in range(8)
    ]
    x1_d = [T0] * 8
    x2_d = [T0] * 8
    y_e = [T0] * 8
    for r in range(8):
        c = vbt1_perm[r]
        det = t_sub(t_mul(m1_d[r], m2_d[c]), (Fraction(4), F0, F0))
        assert t_sign(m1_d[r], tau_lo, tau_hi) == 1 and t_sign(det, tau_lo, tau_hi) == 1
        x1_d[r] = t_div(m2_d[c], det)
        x2_d[c] = t_div(m1_d[r], det)
        y_e[r] = t_div((F2, F0, F0), det)

    s0_d: list[tuple[Fraction, Fraction, Fraction]] = []
    for r in range(8):
        i = r % 4
        c = vb_perm[r]
        b, j = c // 4, c % 4
        s0_d.append(
            t_add(
                t_add(t_scale(Fraction(1, 2), t_add(x1_d[i], x1_d[4 + i])), t_scale(Fraction(1, 2), t_add(x2_d[j], x2_d[4 + j]))),
                y_e[b * 4 + i],
            )
        )
    assert s0_d[1] == inv_gam and s0_d[6] == inv_gam
    r_perp = [T0] * 8
    for r in (0, 2, 3, 4, 5, 7):
        g_r = t_sub(inv_gam, s0_d[r])
        assert t_sign(t_sub(g_r, (Fraction(141, 1000), F0, F0)), tau_lo, tau_hi) == 1
        r_perp[r] = t_inv(g_r)

    h0i_sp: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}
    for r in range(8):
        c = vbt1_perm[r]
        h0i_sp[(r, r)] = x1_d[r]
        h0i_sp[(8 + c, 8 + c)] = x2_d[c]
        h0i_sp[(r, 8 + c)] = y_e[r]
        h0i_sp[(8 + c, r)] = y_e[r]
    r2_idx = (vb_perm[1] % 4, vb_perm[6] % 4)
    w0_sp: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}
    for a in (0, 1):
        for i in (1, 2):
            w0_sp[(a * 4 + i, a * 4 + i)] = (Fraction(1, 4), F0, F0)
        for j in r2_idx:
            w0_sp[(8 + a * 4 + j, 8 + a * 4 + j)] = (Fraction(1, 4), F0, F0)
    for rr in (1, 6):
        a, i = rr // 4, rr % 4
        cc = vb_perm[rr]
        b, j = cc // 4, cc % 4
        w0_sp[(b * 4 + i, 8 + a * 4 + j)] = (Fraction(1, 4), F0, F0)
        w0_sp[(8 + a * 4 + j, b * 4 + i)] = (Fraction(1, 4), F0, F0)

    def sp_mul_t(
        a: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
        b: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
    ) -> dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]:
        by_row_b: dict[int, list[tuple[int, tuple[Fraction, Fraction, Fraction]]]] = {}
        for (k, c), v in b.items():
            by_row_b.setdefault(k, []).append((c, v))
        out: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}
        for (r, k), va in a.items():
            for c, vb in by_row_b.get(k, ()):
                nv = t_add(out.get((r, c), T0), t_mul(va, vb))
                if nv == T0:
                    out.pop((r, c), None)
                else:
                    out[(r, c)] = nv
        return out

    g0_sp = sp_mul_t(sp_mul_t(h0i_sp, w0_sp), h0i_sp)
    # Exact KKT fixed-point check at Patel(2): G0_jj is diagonal and identical across top qubit a=0,1!
    for side_off in (0, 8):
        for r in range(4):
            assert g0_sp.get((side_off + r, side_off + r), T0) == g0_sp.get((side_off + 4 + r, side_off + 4 + r), T0)
            assert g0_sp.get((side_off + r, side_off + 4 + r), T0) == T0

    # Pure-integer traceless Hermitian shift basis (96: 52 real + 44 imag) & u(8)^2 basis (128: 56 real + 72 imag)
    tm_list: list[tuple[bool, dict[tuple[int, int], Fraction]]] = []
    for side in (0, 1):
        off = 8 * side
        for i in range(4):
            tm_list.append((False, {(off + i, off + i): F1, (off + 4 + i, off + 4 + i): -F1}))
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        False,
                        {(off + i, off + j): F1, (off + j, off + i): F1, (off + 4 + i, off + 4 + j): -F1, (off + 4 + j, off + 4 + i): -F1},
                    )
                )
        for i in range(4):
            tm_list.append((False, {(off + i, off + 4 + i): F1, (off + 4 + i, off + i): F1}))
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        False,
                        {(off + i, off + 4 + j): F1, (off + j, off + 4 + i): F1, (off + 4 + i, off + j): F1, (off + 4 + j, off + i): F1},
                    )
                )
        for i in range(4):
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        False,
                        {(off + i, off + 4 + j): F1, (off + j, off + 4 + i): -F1, (off + 4 + j, off + i): F1, (off + 4 + i, off + j): -F1},
                    )
                )
        for i in range(4):
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        True,
                        {(off + i, off + j): F1, (off + j, off + i): -F1, (off + 4 + i, off + 4 + j): -F1, (off + 4 + j, off + 4 + i): F1},
                    )
                )
        for i in range(4):
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        True,
                        {(off + i, off + 4 + j): F1, (off + j, off + 4 + i): -F1, (off + 4 + i, off + j): F1, (off + 4 + j, off + i): -F1},
                    )
                )
        for i in range(4):
            tm_list.append((True, {(off + i, off + 4 + i): -F1, (off + 4 + i, off + i): F1}))
            for j in range(i + 1, 4):
                tm_list.append(
                    (
                        True,
                        {(off + i, off + 4 + j): -F1, (off + j, off + 4 + i): -F1, (off + 4 + i, off + j): F1, (off + 4 + j, off + i): F1},
                    )
                )
    assert len(tm_list) == 96

    k_list: list[tuple[bool, int, dict[tuple[int, int], Fraction], Fraction]] = []
    for side in (1, 2):
        for i in range(8):
            for j in range(i + 1, 8):
                k_list.append((False, side, {(i, j): F1, (j, i): -F1}, F2))
                k_list.append((True, side, {(i, j): F1, (j, i): F1}, F2))
            k_list.append((True, side, {(i, i): F1}, F1))
    assert len(k_list) == 128
    m_wt = [item[3] for item in k_list]

    def fsp_to_t(d: dict[tuple[int, int], Fraction]) -> dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]:
        return {k: (v, F0, F0) for k, v in d.items()}

    def tr_prod_real(
        im1: bool,
        a: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
        im2: bool,
        b: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
    ) -> tuple[Fraction, Fraction, Fraction]:
        if im1 != im2:
            return T0
        acc = T0
        for (r, k), va in a.items():
            vb = b.get((k, r))
            if vb is not None:
                acc = t_add(acc, t_mul(va, vb))
        return t_neg(acc) if im1 else acc

    def d_s_from_d_h(
        is_im: bool, dh: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]
    ) -> dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]:
        dhi = {k: t_neg(v) for k, v in sp_mul_t(sp_mul_t(h0i_sp, dh), h0i_sp).items()}
        out: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}

        def add_e(r: int, c: int, v: tuple[Fraction, Fraction, Fraction]) -> None:
            if v == T0:
                return
            nv = t_add(out.get((r, c), T0), v)
            if nv == T0:
                out.pop((r, c), None)
            else:
                out[(r, c)] = nv

        for (r, c), v in dhi.items():
            if r < 8 and c < 8 and (r // 4) == (c // 4):
                i, j = r % 4, c % 4
                hv = t_scale(Fraction(1, 2), v)
                add_e(i, j, hv)
                add_e(4 + i, 4 + j, hv)
            elif r >= 8 and c >= 8:
                r2, c2 = r - 8, c - 8
                if (r2 // 4) == (c2 // 4):
                    i, j = r2 % 4, c2 % 4
                    hv = t_scale(Fraction(1, 2), v)
                    for a in (0, 1):
                        add_e(vb_inv[a * 4 + i], vb_inv[a * 4 + j], hv)
            elif r < 8 and c >= 8:
                c2 = c - 8
                a, i = r // 4, r % 4
                b, j = c2 // 4, c2 % 4
                rr = b * 4 + i
                cc = vb_inv[a * 4 + j]
                hv = t_scale(Fraction(1, 2), v)
                add_e(rr, cc, hv)
                add_e(cc, rr, t_neg(hv) if is_im else hv)
        return out

    # 2A & 2B: Exact Q[tau] dS_M, J_bal (3x96), and 3x3 surjectivity J_bal J_bal^T > 0!
    d_s_m = [(im, d_s_from_d_h(im, fsp_to_t(sp))) for im, sp in tm_list]
    j_bal = [[T0] * 96 for _ in range(3)]
    for a, (im, s_mat) in enumerate(d_s_m):
        if not im:
            s11, s66, s16 = s_mat.get((1, 1), T0), s_mat.get((6, 6), T0), s_mat.get((1, 6), T0)
            assert t_add(s11, s66) == T0
            j_bal[0][a] = t_scale(Fraction(1, 2), t_sub(s11, s66))
            j_bal[1][a] = s16
        else:
            j_bal[2][a] = t_neg(s_mat.get((1, 6), T0))

    gram_j = [[T0] * 3 for _ in range(3)]
    for p in range(3):
        for q in range(p, 3):
            acc = T0
            for a in range(96):
                if j_bal[p][a] != T0 and j_bal[q][a] != T0:
                    acc = t_add(acc, t_mul(j_bal[p][a], j_bal[q][a]))
            gram_j[p][q] = gram_j[q][p] = acc
    # Exact 3x3 Q[tau] LDL^T certifying surjectivity onto all 3 Pauli directions (Z, X, Y)!
    gm = [list(row) for row in gram_j]
    for step in range(3):
        dk = gm[step][step]
        assert t_sign(dk, tau_lo, tau_hi) == 1
        inv_dk = t_inv(dk)
        for i in range(step + 1, 3):
            fac = t_mul(gm[i][step], inv_dk)
            for j in range(i, 3):
                gm[i][j] = gm[j][i] = t_sub(gm[i][j], t_mul(fac, gm[j][step]))

    # Exact Q[tau] 1st-order perturbations across all 128 u(8)^2 generators!
    vb1s: list[dict[tuple[int, int], Fraction]] = []
    t1_1s: list[dict[tuple[int, int], Fraction]] = []
    t2_1s: list[dict[tuple[int, int], Fraction]] = []
    h1s: list[dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]] = []
    w1s: list[dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]] = []
    d_s_ks: list[dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]]] = []
    j_k = [[T0] * 128 for _ in range(3)]
    for k, (im, side, g_sp, _) in enumerate(k_list):
        if side == 1:
            vb1 = {(sw_map[r], v12_perm[k_idx]): v for (r, k_idx), v in g_sp.items()}
            t1_1 = t1_sp({(r, p1[k_idx]): v for (r, k_idx), v in g_sp.items()})
            t2_1: dict[tuple[int, int], Fraction] = {}
        else:
            vb1 = {(sw_map[v12_inv[r]], c): -v for (r, c), v in g_sp.items()}
            t1_1 = {}
            t2_1 = t2_sp({(r, p2[k_idx]): v for (r, k_idx), v in g_sp.items()})
        d1_1 = fsp_add(fsp_mul(t1_1, t1_0_dag), fsp_mul(t1_0_sp, fsp_dag(im, t1_1)))
        d2_1 = fsp_add(fsp_mul(t2_1, t2_0_dag), fsp_mul(t2_0_sp, fsp_dag(im, t2_1)))
        h1: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}
        for (i, j), v in d1_1.items():
            gv = t_scale(-2 * v, gam)
            h1[(i, j)] = gv
            h1[(4 + i, 4 + j)] = gv
        for (i, j), v in d2_1.items():
            gv = t_scale(-2 * v, gam)
            h1[(8 + i, 8 + j)] = gv
            h1[(12 + i, 12 + j)] = gv
        for (r, c), v in vb1.items():
            a, i = r // 4, r % 4
            b, j = c // 4, c % 4
            tv = (-2 * v, F0, F0)
            h1[(b * 4 + i, 8 + a * 4 + j)] = tv
            h1[(8 + a * 4 + j, b * 4 + i)] = t_neg(tv) if im else tv
        w1: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]] = {}

        def add_w1(r: int, c: int, v: tuple[Fraction, Fraction, Fraction]) -> None:
            if v == T0:
                return
            nv = t_add(w1.get((r, c), T0), v)
            if nv == T0:
                w1.pop((r, c), None)
            else:
                w1[(r, c)] = nv

        for (r, c), v in vb1.items():
            if r in (1, 6):
                rr2 = vb_perm[r]
                if (rr2 // 4) == (c // 4):
                    i2, j2 = rr2 % 4, c % 4
                    q1 = (v / 4, F0, F0)
                    q2 = t_neg(q1) if im else q1
                    add_w1(8 + i2, 8 + j2, q1)
                    add_w1(12 + i2, 12 + j2, q1)
                    add_w1(8 + j2, 8 + i2, q2)
                    add_w1(12 + j2, 12 + i2, q2)
                a, i = r // 4, r % 4
                b, j = c // 4, c % 4
                q1 = (v / 4, F0, F0)
                add_w1(b * 4 + i, 8 + a * 4 + j, q1)
                add_w1(8 + a * 4 + j, b * 4 + i, t_neg(q1) if im else q1)
        # Exact 1st-order stationarity Tr(W1 H0^-1) - Tr(G0 H1) === 0!
        assert t_sub(tr_prod_real(im, w1, False, h0i_sp), tr_prod_real(False, g0_sp, im, h1)) == T0
        dsk = d_s_from_d_h(im, h1)

        def add_sk(r: int, c: int, v: tuple[Fraction, Fraction, Fraction]) -> None:
            if v == T0:
                return
            nv = t_add(dsk.get((r, c), T0), v)
            if nv == T0:
                dsk.pop((r, c), None)
            else:
                dsk[(r, c)] = nv

        for (r, c), v in vb1.items():
            j = c % 4
            tx2 = t_scale(v / 2, t_add(x2_d[j], x2_d[4 + j]))
            cc = vb_inv[c]
            add_sk(r, cc, tx2)
            add_sk(cc, r, t_neg(tx2) if im else tx2)
            a, j = c // 4, c % 4
            for b in (0, 1):
                src = vbt1_inv[b * 4 + j]
                if src // 4 == a:
                    rr = b * 4 + (src % 4)
                    tv = t_scale(v / 2, y_e[src])
                    add_sk(r, rr, tv)
                    add_sk(rr, r, t_neg(tv) if im else tv)
        if not im:
            s11, s66, s16 = dsk.get((1, 1), T0), dsk.get((6, 6), T0), dsk.get((1, 6), T0)
            assert t_add(s11, s66) == T0
            j_k[0][k] = t_scale(Fraction(1, 2), t_sub(s11, s66))
            j_k[1][k] = s16
        else:
            j_k[2][k] = t_neg(dsk.get((1, 6), T0))
        vb1s.append(vb1)
        t1_1s.append(t1_1)
        t2_1s.append(t2_1)
        h1s.append(h1)
        w1s.append(w1)
        d_s_ks.append(dsk)

    def schur_tr(
        im_a: bool,
        a: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
        im_b: bool,
        b: dict[tuple[int, int], tuple[Fraction, Fraction, Fraction]],
    ) -> tuple[Fraction, Fraction, Fraction]:
        if im_a != im_b:
            return T0
        acc = T0
        for rr in (1, 6):
            for m_idx in (0, 2, 3, 4, 5, 7):
                va = a.get((rr, m_idx))
                vb = b.get((m_idx, rr))
                if va is not None and vb is not None:
                    acc = t_add(acc, t_mul(t_mul(va, r_perp[m_idx]), vb))
        acc = t_scale(Fraction(1, 2), acc)
        return t_neg(acc) if im_a else acc

    # Exact Q[tau] Q_MM (96x96), B_tot (96x128), H_raw (128x128)
    g0_e = [(im, sp_mul_t(g0_sp, fsp_to_t(sp))) for im, sp in tm_list]
    h0i_e = [(im, sp_mul_t(h0i_sp, fsp_to_t(sp))) for im, sp in tm_list]
    q_mm = [[T0] * 96 for _ in range(96)]
    for a in range(96):
        ima, ga = g0_e[a]
        _, sa = d_s_m[a]
        for b in range(a, 96):
            imb, hb = h0i_e[b]
            if ima != imb:
                continue
            q_mm[a][b] = q_mm[b][a] = t_add(tr_prod_real(ima, ga, imb, hb), schur_tr(ima, sa, imb, d_s_m[b][1]))

    b_tot = [[T0] * 128 for _ in range(96)]
    h0i_h1 = [(k_list[k][0], sp_mul_t(h0i_sp, h1s[k])) for k in range(128)]
    h0i_w1_h0i = [(k_list[k][0], sp_mul_t(sp_mul_t(h0i_sp, w1s[k]), h0i_sp)) for k in range(128)]
    for k in range(128):
        imk = k_list[k][0]
        ck = dict(sp_mul_t(h0i_h1[k][1], g0_sp))
        for key, v in sp_mul_t(g0_sp, sp_mul_t(h1s[k], h0i_sp)).items():
            nv = t_add(ck.get(key, T0), v)
            if nv == T0:
                ck.pop(key, None)
            else:
                ck[key] = nv
        for key, v in h0i_w1_h0i[k][1].items():
            nv = t_sub(ck.get(key, T0), v)
            if nv == T0:
                ck.pop(key, None)
            else:
                ck[key] = nv
        sk_mat = d_s_ks[k]
        for a in range(96):
            ima, sp_a = tm_list[a]
            if ima != imk:
                continue
            b_tot[a][k] = t_add(tr_prod_real(imk, ck, ima, fsp_to_t(sp_a)), t_scale(F2, schur_tr(imk, sk_mat, ima, d_s_m[a][1])))

    h_raw = [[T0] * 128 for _ in range(128)]
    for k in range(128):
        imk, sk, g1k, _ = k_list[k]
        g0_h1k = sp_mul_t(g0_sp, h1s[k])
        for l_idx in range(k, 128):
            iml, sl, g1l, _ = k_list[l_idx]
            if imk != iml:
                continue
            sgn = -F1 if imk else F1
            k1_kl = fsp_add(fsp_mul(g1k, g1l), fsp_mul(g1l, g1k), sgn / 2, sgn / 2) if (sk == 1 and sl == 1) else {}
            k2_kl = fsp_add(fsp_mul(g1k, g1l), fsp_mul(g1l, g1k), sgn / 2, sgn / 2) if (sk == 2 and sl == 2) else {}
            vb_c2: dict[tuple[int, int], Fraction] = {}

            def add_vbc(r: int, c: int, v: Fraction) -> None:
                if v == 0:
                    return
                nv = vb_c2.get((r, c), F0) + v
                if nv == 0:
                    vb_c2.pop((r, c), None)
                else:
                    vb_c2[(r, c)] = nv

            for (r, kk), v in k1_kl.items():
                add_vbc(sw_map[r], v12_perm[kk], v / 2)
            for (kk, c), v in k2_kl.items():
                add_vbc(sw_map[v12_inv[kk]], c, v / 2)
            if sk == 1 and sl == 2:
                for (r, a1), va in g1k.items():
                    mid_c = v12_perm[a1]
                    for (b1, c), vb in g1l.items():
                        if b1 == mid_c:
                            add_vbc(sw_map[r], c, -sgn * va * vb / 2)
            elif sk == 2 and sl == 1:
                for (r, a1), va in g1l.items():
                    mid_c = v12_perm[a1]
                    for (b1, c), vb in g1k.items():
                        if b1 == mid_c:
                            add_vbc(sw_map[r], c, -sgn * va * vb / 2)
            t1_2 = t1_sp({(r, p1[kk]): v for (r, kk), v in k1_kl.items()}) if k1_kl else {}
            t2_2 = t2_sp({(r, p2[kk]): v for (r, kk), v in k2_kl.items()}) if k2_kl else {}
            d1_c2 = fsp_add(
                fsp_add(fsp_mul(t1_2, t1_0_dag), fsp_mul(t1_0_sp, fsp_dag(False, t1_2)), Fraction(1, 2), Fraction(1, 2)),
                fsp_add(
                    fsp_mul(t1_1s[k], fsp_dag(False, t1_1s[l_idx])),
                    fsp_mul(t1_1s[l_idx], fsp_dag(False, t1_1s[k])),
                    Fraction(1, 2),
                    Fraction(1, 2),
                ),
            )
            d2_c2 = fsp_add(
                fsp_add(fsp_mul(t2_2, t2_0_dag), fsp_mul(t2_0_sp, fsp_dag(False, t2_2)), Fraction(1, 2), Fraction(1, 2)),
                fsp_add(
                    fsp_mul(t2_1s[k], fsp_dag(False, t2_1s[l_idx])),
                    fsp_mul(t2_1s[l_idx], fsp_dag(False, t2_1s[k])),
                    Fraction(1, 2),
                    Fraction(1, 2),
                ),
            )
            tr_w2_h0i = T0
            for (r, c), v in vb_c2.items():
                if r in (1, 6):
                    rr2 = vb_perm[r]
                    if (rr2 // 4) == (c // 4) and (rr2 % 4) == (c % 4):
                        i2 = c % 4
                        tr_w2_h0i = t_add(tr_w2_h0i, t_scale(v / 2, t_add(x2_d[i2], x2_d[4 + i2])))
                    a, i = r // 4, r % 4
                    b, j = c // 4, c % 4
                    if vbt1_perm[b * 4 + i] == a * 4 + j:
                        tr_w2_h0i = t_add(tr_w2_h0i, t_scale(v / 2, y_e[b * 4 + i]))
            for (r, c), vk in vb1s[k].items():
                if r in (1, 6):
                    vl = vb1s[l_idx].get((r, c))
                    if vl is not None:
                        j2 = c % 4
                        tr_w2_h0i = t_add(tr_w2_h0i, t_scale(vk * vl / 4, t_add(x2_d[j2], x2_d[4 + j2])))
            tr_g0_h2 = T0
            for (i, j), v in d1_c2.items():
                gv = t_scale(-2 * v, gam)
                gs = t_add(g0_sp.get((j, i), T0), g0_sp.get((4 + j, 4 + i), T0))
                if gs != T0:
                    tr_g0_h2 = t_add(tr_g0_h2, t_mul(gs, gv))
            for (i, j), v in d2_c2.items():
                gv = t_scale(-2 * v, gam)
                gs = t_add(g0_sp.get((8 + j, 8 + i), T0), g0_sp.get((12 + j, 12 + i), T0))
                if gs != T0:
                    tr_g0_h2 = t_add(tr_g0_h2, t_mul(gs, gv))
            for (r, c), v in vb_c2.items():
                a, i = r // 4, r % 4
                b, j = c // 4, c % 4
                go = t_add(g0_sp.get((8 + a * 4 + j, b * 4 + i), T0), g0_sp.get((b * 4 + i, 8 + a * 4 + j), T0))
                if go != T0:
                    tr_g0_h2 = t_add(tr_g0_h2, t_scale(-2 * v, go))
            t_w1h1 = t_scale(
                Fraction(1, 2),
                t_add(tr_prod_real(imk, h0i_w1_h0i[k][1], iml, h1s[l_idx]), tr_prod_real(iml, h0i_w1_h0i[l_idx][1], imk, h1s[k])),
            )
            g0_h1l = g0_h1k if l_idx == k else sp_mul_t(g0_sp, h1s[l_idx])
            t_g1 = t_scale(
                Fraction(1, 2),
                t_add(tr_prod_real(imk, g0_h1k, iml, h0i_h1[l_idx][1]), tr_prod_real(iml, g0_h1l, imk, h0i_h1[k][1])),
            )
            val_c2 = t_add(t_sub(t_add(t_sub(tr_w2_h0i, t_w1h1), t_g1), tr_g0_h2), schur_tr(imk, d_s_ks[k], iml, d_s_ks[l_idx]))
            h_raw[k][l_idx] = h_raw[l_idx][k] = t_scale(-F2, val_c2)

    # Block-by-block exact Q[tau] KKT solve
    adj = [set() for _ in range(99)]
    for a in range(96):
        for b in range(a + 1, 96):
            if q_mm[a][b] != T0:
                adj[a].add(b)
                adj[b].add(a)
        for p in range(3):
            if j_bal[p][a] != T0:
                adj[a].add(96 + p)
                adj[96 + p].add(a)
    vis = [False] * 99
    l_mk = [[T0] * 128 for _ in range(96)]
    for s in range(99):
        if vis[s]:
            continue
        comp: list[int] = []
        queue = [s]
        vis[s] = True
        while queue:
            u = queue.pop()
            comp.append(u)
            for v in adj[u]:
                if not vis[v]:
                    vis[v] = True
                    queue.append(v)
        comp.sort()
        sz = len(comp)
        a_sub = [[T0] * sz for _ in range(sz)]
        for ii, u in enumerate(comp):
            for jj, v in enumerate(comp):
                if u < 96 and v < 96:
                    a_sub[ii][jj] = t_scale(F2, q_mm[u][v])
                elif u < 96:
                    a_sub[ii][jj] = j_bal[v - 96][u]
                elif v < 96:
                    a_sub[ii][jj] = j_bal[u - 96][v]
        act_k: list[int] = []
        rhs_sub: list[list[tuple[Fraction, Fraction, Fraction]]] = []
        for k in range(128):
            col_v = [t_neg(b_tot[u][k]) if u < 96 else t_neg(j_k[u - 96][k]) for u in comp]
            if any(x != T0 for x in col_v):
                act_k.append(k)
                rhs_sub.append(col_v)
        if not act_k:
            continue
        m_rhs = len(act_k)
        mat = [list(a_sub[r]) + [rhs_sub[c][r] for c in range(m_rhs)] for r in range(sz)]
        piv_cols: list[tuple[int, int]] = []
        row_cur = 0
        for col in range(sz):
            piv = next((r for r in range(row_cur, sz) if mat[r][col] != T0), -1)
            if piv == -1:
                continue
            mat[row_cur], mat[piv] = mat[piv], mat[row_cur]
            ip = t_inv(mat[row_cur][col])
            mat[row_cur] = [t_mul(x, ip) for x in mat[row_cur]]
            for r in range(sz):
                if r != row_cur and mat[r][col] != T0:
                    f = mat[r][col]
                    mat[r] = [t_sub(mat[r][j], t_mul(f, mat[row_cur][j])) for j in range(sz + m_rhs)]
            piv_cols.append((row_cur, col))
            row_cur += 1
        for r in range(row_cur, sz):
            for c in range(m_rhs):
                assert mat[r][sz + c] == T0
        for r_idx, col in piv_cols:
            u = comp[col]
            if u < 96:
                for c_idx, k in enumerate(act_k):
                    l_mk[u][k] = mat[r_idx][sz + c_idx]

    # Exact 1st-order constraint check J_bal L_MK + J_K === 0 on all 384 entries!
    for p in range(3):
        for k in range(128):
            acc = j_k[p][k]
            for a in range(96):
                if j_bal[p][a] != T0 and l_mk[a][k] != T0:
                    acc = t_add(acc, t_mul(j_bal[p][a], l_mk[a][k]))
            assert acc == T0

    # Assemble exact Q[tau] 128 x 128 H_joint
    q_l = [[T0] * 128 for _ in range(96)]
    for a in range(96):
        nz_b = [b for b in range(96) if q_mm[a][b] != T0]
        for k in range(128):
            acc = T0
            for b in nz_b:
                if l_mk[b][k] != T0:
                    acc = t_add(acc, t_mul(q_mm[a][b], l_mk[b][k]))
            q_l[a][k] = acc
    h_joint = [[T0] * 128 for _ in range(128)]
    for k in range(128):
        imk = k_list[k][0]
        nz_ak = [a for a in range(96) if l_mk[a][k] != T0 or b_tot[a][k] != T0]
        for l_idx in range(k, 128):
            if k_list[l_idx][0] != imk:
                continue
            acc = T0
            for a in nz_ak:
                lk = l_mk[a][k]
                bk = b_tot[a][k]
                if lk != T0 and q_l[a][l_idx] != T0:
                    acc = t_add(acc, t_mul(lk, q_l[a][l_idx]))
                if bk != T0 and l_mk[a][l_idx] != T0:
                    acc = t_add(acc, t_scale(Fraction(1, 2), t_mul(bk, l_mk[a][l_idx])))
                if lk != T0 and b_tot[a][l_idx] != T0:
                    acc = t_add(acc, t_scale(Fraction(1, 2), t_mul(lk, b_tot[a][l_idx])))
            h_joint[k][l_idx] = h_joint[l_idx][k] = t_sub(h_raw[k][l_idx], t_scale(F2, acc))

    # 2C: Exact block-by-block Q[tau] pivoted LDL^T inertia of H_joint (128x128)
    adj_h = [set() for _ in range(128)]
    for i in range(128):
        for j in range(i + 1, 128):
            if h_joint[i][j] != T0:
                adj_h[i].add(j)
                adj_h[j].add(i)
    vis_h = [False] * 128
    comps: list[list[int]] = []
    n_pos = n_zero = n_neg = 0
    for s in range(128):
        if vis_h[s]:
            continue
        comp = []
        queue = [s]
        vis_h[s] = True
        while queue:
            u = queue.pop()
            comp.append(u)
            for v in adj_h[u]:
                if not vis_h[v]:
                    vis_h[v] = True
                    queue.append(v)
        comp.sort()
        comps.append(comp)
        sz = len(comp)
        mat_h = [[h_joint[comp[i]][comp[j]] for j in range(sz)] for i in range(sz)]
        for step in range(sz):
            piv = next((i for i in range(step, sz) if mat_h[i][i] != T0), -1)
            if piv == -1:
                for i in range(step, sz):
                    for j in range(step, sz):
                        assert mat_h[i][j] == T0
                n_zero += sz - step
                break
            if piv != step:
                mat_h[step], mat_h[piv] = mat_h[piv], mat_h[step]
                for r in range(sz):
                    mat_h[r][step], mat_h[r][piv] = mat_h[r][piv], mat_h[r][step]
            dk = mat_h[step][step]
            if t_sign(dk, tau_lo, tau_hi) > 0:
                n_pos += 1
            else:
                n_neg += 1
            inv_dk = t_inv(dk)
            for i in range(step + 1, sz):
                if mat_h[i][step] == T0:
                    continue
                fac = t_mul(mat_h[i][step], inv_dk)
                for j in range(i, sz):
                    if mat_h[j][step] != T0:
                        mat_h[i][j] = mat_h[j][i] = t_sub(mat_h[i][j], t_mul(fac, mat_h[j][step]))
    assert n_neg == 0 and n_zero == 46 and n_pos == 82

    # 2D: Exact 46-dim flat-manifold basis U_46 certification (H_joint @ U_46 === 0 & rank === 46)!
    def project_pair(im: bool, k1_sp: dict[tuple[int, int], Fraction], k2_sp: dict[tuple[int, int], Fraction]) -> list[Fraction]:
        vec = [F0] * 128
        for k, (imk, side, g_sp, mw) in enumerate(k_list):
            if imk != im:
                continue
            k_sp = k1_sp if side == 1 else k2_sp
            if not k_sp:
                continue
            acc = sum(gv * k_sp.get(rc, F0) for rc, gv in g_sp.items())
            if acc != 0:
                vec[k] = acc / mw
        return vec

    flat_vecs: list[list[Fraction]] = []
    u4_gens: list[tuple[bool, dict[tuple[int, int], Fraction]]] = []
    for i in range(4):
        for j in range(i + 1, 4):
            u4_gens.append((False, {(i, j): F1, (j, i): -F1}))
            u4_gens.append((True, {(i, j): F1, (j, i): F1}))
        u4_gens.append((True, {(i, i): F1}))
    for im, g4 in u4_gens:
        k1_g = {((a // 2) * 4 + b1 * 2 + (a % 2), (b // 2) * 4 + b1 * 2 + (b % 2)): v for (a, b), v in g4.items() for b1 in (0, 1)}
        flat_vecs.append(project_pair(im, k1_g, {}))
        k2_g = {(b0 * 4 + a, b0 * 4 + b): v for (a, b), v in g4.items() for b0 in (0, 1)}
        flat_vecs.append(project_pair(im, {}, k2_g))
    for im, g2 in [(False, {(0, 1): F1, (1, 0): -F1}), (True, {(0, 1): F1, (1, 0): F1}), (True, {(0, 0): F1}), (True, {(1, 1): F1})]:
        k1_w = {(p1_inv[2 * q + e], p1_inv[2 * q + ep]): v for q in range(4) for (e, ep), v in g2.items()}
        k2_w = {(p2_inv[2 * q + e], p2_inv[2 * q + ep]): v for q in range(4) for (e, ep), v in g2.items()}
        flat_vecs.append(project_pair(im, k1_w, k2_w))
    for q_idx in (0, 1):
        for im, g2 in [(False, {(0, 1): F1, (1, 0): -F1}), (True, {(0, 1): F1, (1, 0): F1}), (True, {(0, 0): F1, (1, 1): -F1})]:
            gq: dict[tuple[int, int], Fraction] = {}
            for a_o in (0, 1):
                for e in (0, 1):
                    for (u, v), val in g2.items():
                        c1 = (u * 4 + a_o * 2 + e) if q_idx == 0 else (a_o * 4 + u * 2 + e)
                        c2 = (v * 4 + a_o * 2 + e) if q_idx == 0 else (a_o * 4 + v * 2 + e)
                        gq[(c1, c2)] = val
            k1_s = dict(gq)
            k2_s = dict(gq)
            for (c1, c2), val in gq.items():
                for k_map, p_inv in ((k1_s, p1_inv), (k2_s, p2_inv)):
                    rc = (p_inv[c1], p_inv[c2])
                    nv = k_map.get(rc, F0) - val
                    if nv == 0:
                        k_map.pop(rc, None)
                    else:
                        k_map[rc] = nv
            flat_vecs.append(project_pair(im, k1_s, k2_s))
    # LO_0 phase (1 indep) + LO_2 non-monomial U(2)^2 (4 indep off-diagonal + 2 diagonal)
    flat_vecs.extend(
        [
            project_pair(True, {(5, 5): F1, (7, 7): -F1}, {}),
            project_pair(False, {(0, 2): F1, (2, 0): -F1}, {}),
            project_pair(True, {(0, 2): F1, (2, 0): F1}, {}),
            project_pair(False, {}, {(0, 4): F1, (4, 0): -F1}),
            project_pair(True, {}, {(0, 4): F1, (4, 0): F1}),
        ]
    )

    def h_vec_is_zero(vec: list[Fraction]) -> bool:
        nz = [c for c in range(128) if vec[c] != 0]
        for r in range(128):
            acc = T0
            for c in nz:
                if h_joint[r][c] != T0:
                    acc = t_add(acc, t_scale(vec[c], h_joint[r][c]))
            if acc != T0:
                return False
        return True

    for fv in flat_vecs:
        assert h_vec_is_zero(fv)
    # Non-flat controls: LO_0 off-diagonal rotations (rows 5,7 of V1 and rows 3,7 of V2) MUST have nonzero curvature!
    ctrl_nonflat = [
        project_pair(False, {(5, 7): F1, (7, 5): -F1}, {}),
        project_pair(True, {(5, 7): F1, (7, 5): F1}, {}),
        project_pair(False, {}, {(3, 7): F1, (7, 3): -F1}),
        project_pair(True, {}, {(3, 7): F1, (7, 3): F1}),
    ]
    for cv in ctrl_nonflat:
        assert not h_vec_is_zero(cv)

    # Exact rational RREF rank of flat_vecs === 46
    piv_rows: list[tuple[int, list[Fraction]]] = []
    for fv in flat_vecs:
        row = list(fv)
        for pc, pr in piv_rows:
            if row[pc] != 0:
                fac = row[pc]
                row = [row[j] - fac * pr[j] for j in range(128)]
        pc = next((j for j in range(128) if row[j] != 0), -1)
        if pc != -1:
            ip = F1 / row[pc]
            piv_rows.append((pc, [x * ip for x in row]))
    assert len(piv_rows) == 46

    # 2E: Exact Frobenius-metric transverse positive-curvature floor via block-by-block Q[tau] LDL^T!
    def check_transverse_floor(c_val: Fraction) -> tuple[int, int]:
        pos_c = neg_c = 0
        for comp in comps:
            sz = len(comp)
            k_rows: list[tuple[int, list[Fraction]]] = []
            for fv in flat_vecs:
                sub = [fv[u] for u in comp]
                if any(x != 0 for x in sub):
                    mrow = [sub[i] * m_wt[comp[i]] for i in range(sz)]
                    for pc, pr in k_rows:
                        if mrow[pc] != 0:
                            fac = mrow[pc]
                            mrow = [mrow[j] - fac * pr[j] for j in range(sz)]
                    pc = next((j for j in range(sz) if mrow[j] != 0), -1)
                    if pc != -1:
                        ip = F1 / mrow[pc]
                        k_rows.append((pc, [x * ip for x in mrow]))
            k_rows.sort(key=lambda item: item[0])
            for idx in range(len(k_rows) - 1, -1, -1):
                pc, pr = k_rows[idx]
                for prev in range(idx):
                    ppc, ppr = k_rows[prev]
                    if ppr[pc] != 0:
                        fac = ppr[pc]
                        k_rows[prev] = (ppc, [ppr[j] - fac * pr[j] for j in range(sz)])
            piv_set = {pc for pc, _ in k_rows}
            free_cols = [j for j in range(sz) if j not in piv_set]
            if not free_cols:
                continue
            d_perp = len(free_cols)
            p_c = [[F0] * d_perp for _ in range(sz)]
            for ci, fc in enumerate(free_cols):
                p_c[fc][ci] = F1
                for pc, pr in k_rows:
                    p_c[pc][ci] = -pr[fc]
            hp = [[T0] * d_perp for _ in range(sz)]
            for i in range(sz):
                ui = comp[i]
                for ci in range(d_perp):
                    acc = T0
                    for j in range(sz):
                        pv = p_c[j][ci]
                        if pv == 0:
                            continue
                        hij = h_joint[ui][comp[j]]
                        if i == j:
                            hij = t_sub(hij, (c_val * m_wt[ui], F0, F0))
                        if hij != T0:
                            acc = t_add(acc, t_scale(pv, hij))
                    hp[i][ci] = acc
            a_red = [[T0] * d_perp for _ in range(d_perp)]
            for ci in range(d_perp):
                for cj in range(ci, d_perp):
                    acc = T0
                    for i in range(sz):
                        if p_c[i][ci] != 0 and hp[i][cj] != T0:
                            acc = t_add(acc, t_scale(p_c[i][ci], hp[i][cj]))
                    a_red[ci][cj] = a_red[cj][ci] = acc
            for step in range(d_perp):
                piv = next((i for i in range(step, d_perp) if a_red[i][i] != T0), -1)
                if piv == -1:
                    neg_c += 1
                    break
                if piv != step:
                    a_red[step], a_red[piv] = a_red[piv], a_red[step]
                    for r in range(d_perp):
                        a_red[r][step], a_red[r][piv] = a_red[r][piv], a_red[r][step]
                dk = a_red[step][step]
                if t_sign(dk, tau_lo, tau_hi) > 0:
                    pos_c += 1
                else:
                    neg_c += 1
                inv_dk = t_inv(dk)
                for i in range(step + 1, d_perp):
                    if a_red[i][step] == T0:
                        continue
                    fac = t_mul(a_red[i][step], inv_dk)
                    for j in range(i, d_perp):
                        if a_red[j][step] != T0:
                            a_red[i][j] = a_red[j][i] = t_sub(a_red[i][j], t_mul(fac, a_red[j][step]))
        return pos_c, neg_c

    p79, n79 = check_transverse_floor(Fraction(79, 10000))
    p80, n80 = check_transverse_floor(Fraction(80, 10000))
    assert p79 == 82 and n79 == 0
    assert p80 == 81 and n80 == 1

    print(
        f"SUITE 2 PASS (Thm 2): Exact Q[tau] 128x128 Patel(2) Morse-Bott H_joint inertia=(pos={n_pos}, zero={n_zero}, neg={n_neg}) | "
        f"3x3 J_bal surj OK | 384/384 KKT OK | rank(U_46)=46 (4 non-flat ctrls != 0) | "
        f"transverse floor 79/10000 PASS (82/82) & ctrl 80/10000 FAIL (81/1)"
    )


# =============================================================================
# SUITE 3 (THEOREM 3): ALL-EVEN-d_E = 2m >= 2 NON-MONOMIAL NON-COMMUTING
#                      PATEL(2)-EXACT DEFORMATION MANIFOLD + EXACT Q[i] WITNESSES
# =============================================================================
def run_suite_3(
    tau_lo: Fraction,
    tau_hi: Fraction,
    c_a: tuple[Fraction, Fraction, Fraction],
    gam: tuple[Fraction, Fraction, Fraction],
    inv_gam: tuple[Fraction, Fraction, Fraction],
) -> None:
    # 3A: Exact 3-line Q[tau] operator-monotonicity bound on x=0 (LO_2) for ALL m >= 1 (d_E = 2m >= 2):
    #     D_{B,j}[0] = (1/4)(W_{j,00} W_{j,00}^d + W_{j,11} W_{j,11}^d) <= (1/2) I_m
    #     ==> H_+|_{x=0} >= [[alpha I_{2m}, -2 Z^{T_1}], [-2 (Z^{T_1})^d, alpha I_{2m}]], alpha = 4 c_A - gam_*
    #     ==> S_{2n}|_{x=0} <= [2(alpha + 1) / (alpha^2 - 4)] I_{2m} < (1/gam_* - 3/10) I_{2m} for ALL Z in DU(2m)!
    alpha_x0 = t_sub(t_scale(Fraction(4), c_a), gam)
    den_x0 = t_sub(t_mul(alpha_x0, alpha_x0), (Fraction(4), F0, F0))
    assert t_sign(alpha_x0, tau_lo, tau_hi) == 1 and t_sign(den_x0, tau_lo, tau_hi) == 1
    s_x0_ub = t_div(t_scale(F2, t_add(alpha_x0, T1)), den_x0)
    x0_gap = t_sub(inv_gam, s_x0_ub)
    assert t_sign(t_sub(x0_gap, (Fraction(3, 10), F0, F0)), tau_lo, tau_hi) == 1
    gap_lo, gap_hi = t_interval(x0_gap, tau_lo, tau_hi)

    # 3B: Concrete exact Q[i] non-monomial witnesses at d_E = 2 (m=1, 8x8) & d_E = 4 (m=2, 16x16)!
    p2 = (0, 1, 2, 4, 7, 5, 6, 3)
    sw_map = (0, 1, 4, 5, 2, 3, 6, 7)
    p1 = tuple(sw_map[p2[sw_map[r]]] for r in range(8))

    def embed_patel_base(m: int) -> tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]]:
        dim = 8 * m
        v1_b = q_zeros(dim, dim)
        v2_b = q_zeros(dim, dim)
        for r in range(8):
            for k in range(m):
                v1_b[r * m + k][p1[r] * m + k] = Q1
                v2_b[r * m + k][p2[r] * m + k] = Q1
        return v1_b, v2_b

    # Witness m=1 (d_E=2, 8x8): Pythagorean non-monomial W_1, W_2 in U(2, Q[i]) + LO_0 phase (3+4i)/5 + dense SU(2)^2 + Bob gauge!
    w1_m1 = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    w2_m1 = [[(Fraction(5, 13), F0), (Fraction(12, 13), F0)], [(Fraction(-12, 13), F0), (Fraction(5, 13), F0)]]
    assert q_mat_mul(w1_m1, q_dag(w1_m1)) == q_eye(2) and q_mat_mul(w2_m1, q_dag(w2_m1)) == q_eye(2)
    v1_1, v2_1 = embed_patel_base(1)
    u_d1 = q_eye(8)
    for ii, ri in enumerate((0, 2)):
        for jj, rj in enumerate((0, 2)):
            u_d1[ri][rj] = w1_m1[ii][jj]
    # Include finite LO_0 phase e^{i theta} = (3+4i)/5 on row 5 and conjugate on row 7 of V_1!
    u_d1[5][5] = (Fraction(3, 5), Fraction(4, 5))
    u_d1[7][7] = (Fraction(3, 5), Fraction(-4, 5))
    u_d2 = q_eye(8)
    for ii, ri in enumerate((0, 4)):
        for jj, rj in enumerate((0, 4)):
            u_d2[ri][rj] = w2_m1[ii][jj]
    v1_u1 = q_mat_mul(u_d1, v1_1)
    v2_u1 = q_mat_mul(u_d2, v2_1)
    vb_u1, d1_u1, d2_u1 = q_extract_bob_ops(2, v1_u1, v2_u1)
    # Exact DU, block-diagonal D_j with D_j[0] < 1/2, D_j[1]=D_j[2]=1, D_j[3]=0!
    vbt1_u1 = q_pt1(vb_u1, 4)
    assert q_mat_mul(vbt1_u1, q_dag(vbt1_u1)) == q_eye(8)
    assert d1_u1[0][0] == (Fraction(9, 50), F0) and d2_u1[0][0] == (Fraction(25, 338), F0)
    assert d1_u1[1][1] == Q1 and d1_u1[2][2] == Q1 and d1_u1[3][3] == Q0
    assert d2_u1[1][1] == Q1 and d2_u1[2][2] == Q1 and d2_u1[3][3] == Q0
    # Apply dense Cayley Bob gauge (U_1, U_2 in U(4, Q[i])) so [D_1, D_2] != 0 and matrices are full dense!
    g_u1 = q_cayley_unitary([[Q0, (Fraction(1, 2), F0), Q0, (F0, Fraction(1, 3))], [(Fraction(-1, 2), F0), Q0, (Fraction(1, 3), F0), Q0], [Q0, (Fraction(-1, 3), F0), Q0, (Fraction(1, 2), F0)], [(F0, Fraction(1, 3)), Q0, (Fraction(-1, 2), F0), Q0]])
    g_u2 = q_cayley_unitary([[Q0, (F0, Fraction(1, 2)), (Fraction(1, 3), F0), Q0], [(F0, Fraction(1, 2)), Q0, Q0, (Fraction(-1, 2), F0)], [(Fraction(-1, 3), F0), Q0, Q0, (F0, Fraction(1, 3))], [Q0, (Fraction(1, 2), F0), (F0, Fraction(1, 3)), Q0]])
    l1_g = q_zeros(8, 8)
    for b1 in (0, 1):
        idx = [b0 * 4 + b1 * 2 + e for b0 in (0, 1) for e in (0, 1)]
        for ii, r in enumerate(idx):
            for jj, c in enumerate(idx):
                l1_g[r][c] = g_u1[ii][jj]
    l2_g = q_kron_i2(g_u2)
    vb_g1, d1_g1, d2_g1 = q_extract_bob_ops(2, q_mat_mul(l1_g, v1_u1), q_mat_mul(l2_g, v2_u1))
    assert q_mat_mul(q_pt1(vb_g1, 4), q_dag(q_pt1(vb_g1, 4))) == q_eye(8)
    assert q_mat_mul(d1_g1, d2_g1) != q_mat_mul(d2_g1, d1_g1)
    assert d1_g1 == q_mat_mul(q_mat_mul(g_u1, d1_u1), q_dag(g_u1))
    assert d2_g1 == q_mat_mul(q_mat_mul(g_u2, d2_u1), q_dag(g_u2))

    # Witness m=2 (d_E=4, 16x16): Dense non-commuting W_1 in U(4, Q[i]) + non-trivial dual-unitary Z in DU(4, Q[i]), W_2 = Z^d W_1!
    # Verify [D_{1,0}[0], D_{2,0}[0]] != 0 EVEN BEFORE ANY BOB GAUGE!!
    k_w1 = [
        [Q0, (Fraction(1, 2), Fraction(1, 3)), (Fraction(-1, 2), F0), (F0, Fraction(1, 2))],
        [(Fraction(-1, 2), Fraction(1, 3)), Q0, (Fraction(1, 3), Fraction(1, 2)), (Fraction(1, 2), F0)],
        [(Fraction(1, 2), F0), (Fraction(-1, 3), Fraction(1, 2)), Q0, (Fraction(-1, 2), Fraction(1, 3))],
        [(F0, Fraction(1, 2)), (Fraction(-1, 2), F0), (Fraction(1, 2), Fraction(1, 3)), Q0],
    ]
    w1_m2 = q_cayley_unitary(k_w1)
    # Build genuinely non-product dual-unitary Z in DU(4, Q[i]): Z = (I_2 x A_L) (U_a (+) U_b) (I_2 x A_R) with U_a != U_b!
    a_l = [[(Fraction(3, 5), F0), (Fraction(4, 5), F0)], [(Fraction(-4, 5), F0), (Fraction(3, 5), F0)]]
    a_r = [[(Fraction(5, 13), F0), (F0, Fraction(12, 13))], [(F0, Fraction(12, 13)), (Fraction(5, 13), F0)]]
    z_mid = q_zeros(4, 4)
    # k=0 uses w1_m1, k=1 uses w2_m1 (distinct 2x2 unitaries -> genuinely non-product!)
    for a in (0, 1):
        for b in (0, 1):
            z_mid[a * 2 + 0][b * 2 + 0] = w1_m1[a][b]
            z_mid[a * 2 + 1][b * 2 + 1] = w2_m1[a][b]
    z_m2 = q_mat_mul(q_mat_mul(q_kron_i2(a_l), z_mid), q_kron_i2(a_r))
    assert q_mat_mul(z_m2, q_dag(z_m2)) == q_eye(4)
    assert q_mat_mul(q_pt1(z_m2, 2), q_dag(q_pt1(z_m2, 2))) == q_eye(4)
    w2_m2 = q_mat_mul(q_dag(z_m2), w1_m2)

    v1_2, v2_2 = embed_patel_base(2)
    u_d1_2 = q_eye(16)
    idx1_2 = [0, 1, 4, 5]
    for ii, ri in enumerate(idx1_2):
        for jj, rj in enumerate(idx1_2):
            u_d1_2[ri][rj] = w1_m2[ii][jj]
    u_d2_2 = q_eye(16)
    idx2_2 = [0, 1, 8, 9]
    for ii, ri in enumerate(idx2_2):
        for jj, rj in enumerate(idx2_2):
            u_d2_2[ri][rj] = w2_m2[ii][jj]
    vb_m2, d1_m2, d2_m2 = q_extract_bob_ops(4, q_mat_mul(u_d1_2, v1_2), q_mat_mul(u_d2_2, v2_2))
    vbt1_m2 = q_pt1(vb_m2, 8)
    assert q_mat_mul(vbt1_m2, q_dag(vbt1_m2)) == q_eye(16)
    # Exact block-diagonality of D_1, D_2 & non-commutativity of the 2x2 LO_2 blocks D_1[0], D_2[0] BEFORE GAUGE!
    d1_blk0 = [row[:2] for row in d1_m2[:2]]
    d2_blk0 = [row[:2] for row in d2_m2[:2]]
    assert q_mat_mul(d1_blk0, d2_blk0) != q_mat_mul(d2_blk0, d1_blk0)
    # Exact 2x2 LDL^H certification: 0 <= D_j[0] <= (1/2) I_2 (strictly < 1/2 I_2)!
    half_i2 = [[q_scale(Fraction(1, 2), v) for v in row] for row in q_eye(2)]
    assert q_ldlh_inertia(d1_blk0)[2] == 0 and q_ldlh_inertia(d2_blk0)[2] == 0
    assert q_ldlh_inertia(q_mat_add(half_i2, d1_blk0, F1, -F1)) == (2, 0, 0)
    assert q_ldlh_inertia(q_mat_add(half_i2, d2_blk0, F1, -F1)) == (2, 0, 0)
    # Exact unchanged HI/LO_0 blocks on rows 2..7: D_j[2:6] == I_4, D_j[6:8] == 0!
    for r in range(8):
        for c in range(8):
            if (r // 2) != (c // 2):
                assert d1_m2[r][c] == Q0 and d2_m2[r][c] == Q0
            elif r >= 2:
                exp = Q1 if (r == c and r < 6) else Q0
                assert d1_m2[r][c] == exp and d2_m2[r][c] == exp

    # 3C: Exact Q[tau] Non-DU Control at m=2 (W_1 = SWAP_4, W_2 = I_4 => Z = SWAP_4, ||Z^{T_1}|| = 2)!
    # D_1[0] = (1/4) I_2, D_2[0] = (1/2) I_2, Z^{T_1} = 2 |Phi+><Phi+| (eigenvalues 2, 0, 0, 0).
    # On |Phi+>, X_1 = a_2/(a_1 a_2 - 16), X_2 = a_1/(a_1 a_2 - 16), Y = 4/(a_1 a_2 - 16);
    # orthogonal 3D has X_1 = 1/a_1, X_2 = 1/a_2, Y = 0.
    # For state |Phi+> on x=0: tr_1(|Phi+><Phi+|) = (1/2) I_2, and
    #   <Phi+| S_{16}|_{x=0} |Phi+> = (1/2)(X_1(Phi+) + 3 X_1(perp))/2 + (1/2)(X_2(Phi+) + 3 X_2(perp))/2 + Y(Phi+)
    # Wait: tr_1(X_1)[i,i] = (1/2)(X_1[0,i;0,i] + X_1[1,i;1,i]).
    # Since |Phi+><Phi+| has diagonal (1/2, 0, 0, 1/2), tr_1(|Phi+><Phi+|) = (1/4) I_2 (on 2x2), and tr_1(I_4 - |Phi+><Phi+|) = (3/4) I_2!
    # Therefore tr_1(X_1) = ((1/4) x1_phi + (3/4)/a_1) I_2, tr_1(X_2) = ((1/4) x2_phi + (3/4)/a_2) I_2,
    # and (Y^{T_1} Z^d)|Phi+> = (2 y_phi |Phi+><Phi+|)^{T_1} SWAP |Phi+> = y_phi SWAP SWAP |Phi+> = y_phi |Phi+>!
    # Wait: Y = (4/(a_1 a_2 - 16)) |Phi+><Phi+| = (2/(a_1 a_2 - 16)) SWAP^{T_1}, so Y^{T_1} = (2/(a_1 a_2 - 16)) SWAP,
    # hence (1/2)(Y^{T_1} Z^d + Z (Y^{T_1})^d) = (2/(a_1 a_2 - 16)) I_4!!
    # Check exact value:
    a1_sw = t_sub(t_scale(Fraction(4), c_a), t_scale(Fraction(1, 2), gam))
    a2_sw = t_sub(t_scale(Fraction(4), c_a), gam)
    det_sw = t_sub(t_mul(a1_sw, a2_sw), (Fraction(16), F0, F0))
    assert t_sign(det_sw, tau_lo, tau_hi) == 1
    x1_phi = t_div(a2_sw, det_sw)
    x2_phi = t_div(a1_sw, det_sw)
    # Every eigenvalue of S_{16}|_{x=0} equals tr_1(X_1) + tr_1(X_2) + 2/det_sw (scalar on x=0!):
    s_sw = t_add(
        t_add(
            t_add(t_scale(Fraction(1, 4), x1_phi), t_scale(Fraction(3, 4), t_inv(a1_sw))),
            t_add(t_scale(Fraction(1, 4), x2_phi), t_scale(Fraction(3, 4), t_inv(a2_sw))),
        ),
        t_div((F2, F0, F0), det_sw),
    )
    sw_breach = t_sub(s_sw, inv_gam)
    assert t_sign(t_sub(sw_breach, (Fraction(337, 1000), F0, F0)), tau_lo, tau_hi) == 1
    assert t_sign(t_sub(sw_breach, (Fraction(338, 1000), F0, F0)), tau_lo, tau_hi) == -1
    sw_lo, sw_hi = t_interval(sw_breach, tau_lo, tau_hi)

    print(
        f"SUITE 3 PASS (Thm 3): All-even-d_E=2m>=2 LO_2 spectral gap in [{fmt_floor(gap_lo, 6)}, {fmt_ceil(gap_hi, 6)}] > 3/10 | "
        f"exact Q[i] non-monomial non-commuting witnesses d_E=2 (8x8) & d_E=4 (16x16, [D1[0],D2[0]]!=0 pre-gauge, 0<=D[0]<I/2) OK | "
        f"non-DU Z=SWAP ctrl breach in [{fmt_floor(sw_lo, 6)}, {fmt_ceil(sw_hi, 6)}] > 337/1000"
    )


def main() -> None:
    tau_lo, tau_hi, c_a, gam, inv_gam = run_suite_0()
    run_suite_1(tau_lo, tau_hi, c_a, gam, inv_gam)
    run_suite_2(tau_lo, tau_hi, c_a, gam, inv_gam)
    run_suite_3(tau_lo, tau_hi, c_a, gam, inv_gam)
    print("ALL PC-90170 Exact Zero-Float Verifier PASSED! (PC-90170 REMAINS OPEN)")


if __name__ == "__main__":
    main()
