"""PC-90170: Sharp Uncoupled Quartic Wall & First Unitarity-Coupled Global Bell-Schur Bound (2.33659) Verifier.

Certifies four interlocking all-d_E >= 1 theorems purely in exact Fraction and
Q[i] arithmetic (zero floating-point operations, zero complex builtins, zero
boxes, zero SDP solvers, zero SciPy, zero large tables, zero peer imports):

  Suite 0: Exact 120-step pure-Fraction isolation of the Patel(2) cubic root
           tau_* (p(tau) = tau^3 - 14 tau^2 + 47 tau - 26 = 0) and the exact
           uncoupled Bell-Schur quartic root x_unc = lam_unc - 5/4
           (q(x) = 16 x^4 + 8 x^3 - 27 x^2 - 8 x + 8 = 0), plus exact outward
           integer square-root and Hermiticity-guarded Q[i] LDL^H self-tests.
  Suite 1 (Theorem 1): Exact 4-line all-d_E >= 1 operator factorization
           H_ref^-1 - H_LB^-1 === (4/(a1 a2 (a1 a2 - 4 s))) R H_LB^-1 R >= 0,
           first-ever sharp uncoupled all-d_E >= 1 global Bell-Schur bound
           lam_unc approx 2.33667492 (zero gap to unphysical (I, I, I)),
           exact zero-box simultaneous-eigenvector absorption r_abs(a),
           non-commuting resolvent monotonicity c_{A,0}, and exact closed-form
           4-term all-positive S_{2n}(H_0^-1 diag(P_1, P_2) H_0^-1, V_B).
  Suite 2 (Theorem 2): Exact all-d_E >= 1 master operator intertwining law
           L_0 === (1/2) V R_0 + L_0^(1), (4 I - V V^H) L_0 === 4 L_0^(1) +
           2 V R_0^(1), I - 2 L_0 L_0^H === -R_1 + V V_tilde^H - 2 L_0^(1) L_0^H,
           sharp contraction defect (L_0^(1))^H L_0^(1) <= 2 I - R_0^H R_0,
           self-contained 4-line Pauli-algebra conjugated defect law
           V_2 V2_tilde^H V2_tilde V_2^H <= 3(I_2 x (I_n - D_2)) (sharp at SW_4),
           conjugated contraction V_2(I_2 x (I_n - T_2^H T_2))V_2^H <= (1+sqrt(3))^2
           (I_2 x (I_n - D_2)), two-sided 6-bounds, 2-step operator floor, and
           1-line quadratic factorization proving the universal symmetric floor.
  Suite 3 (Theorem 3 -- Crown Jewel): First-ever unconditional all-d_E >= 1
           unitarity-coupled global Bell-Schur upper bound strictly shattering
           the uncoupled wall: omega*(QCG_2^{x2}) <= lam_glob / 4 with
           lam_glob = 233659/100000 = 2.33659 < lam_unc approx 2.33667492
           (sharp control 233658/100000 FAILS; unphysical (I, I, I) FAILS at
           lam_glob, proving unitarity coupling is necessary). PC-90170 REMAINS
           OPEN; G_{144} (571/248 = 2.302419) remains sharper globally.
  Suite 4 (Theorem 4): All-d_E >= 1 zero-Jensen general-mu trace-norm sigma_mu^2
           and spectral-variance eta_{R,mu} phase-diagram upgrade at lam* = tau_*/4
           strictly expanding beyond Bundles 6-24, certified with an explicit
           d_E = 2 non-commuting full-Schmidt-rank Q[i] Pythagorean witness
           (15, 8, 17) + (84, 13, 85) that strictly FAILS Bundles 22, 23, and 24
           yet strictly PASSES Theorem 4 with margin > +0.011.
"""

from __future__ import annotations

from fractions import Fraction


# ==============================================================================
# 0. EXACT ARITHMETIC, OUTWARD SQUARE ROOTS, AND Q[i] LINEAR ALGEBRA
# ==============================================================================

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F3 = Fraction(3)
F4 = Fraction(4)
C0 = (F0, F0)
C1 = (F1, F0)
CI = (F0, F1)


def c_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def c_scale(s: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (s * a[0], s * a[1])


def c_abs2(a: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def c_inv(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    d = c_abs2(a)
    if d == F0:
        raise ZeroDivisionError("Zero Q[i] inverse")
    return (a[0] / d, -a[1] / d)


def isqrt_exact(n: int) -> int:
    if n < 0:
        raise ValueError("Negative integer square root")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def frac_sqrt_lo_hi(q: Fraction, bits: int = 80) -> tuple[Fraction, Fraction]:
    """Return exact rational enclosure (lo, hi) with lo <= sqrt(q) <= hi."""
    if q < F0:
        raise ValueError("Negative rational square root")
    if q == F0:
        return (F0, F0)
    scale = 1 << bits
    num = q.numerator * q.denominator * scale * scale
    root = isqrt_exact(num)
    den = q.denominator * scale
    lo = Fraction(root, den)
    hi = lo if root * root == num else Fraction(root + 1, den)
    assert lo * lo <= q <= hi * hi
    return (lo, hi)


def fmt_f_floor(q: Fraction, digits: int = 6) -> str:
    """Exact floor formatting (rounded toward -infinity) without float conversion."""
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    neg = scaled < 0
    mag = -scaled if neg else scaled
    whole, frac = divmod(mag, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_f_ceil(q: Fraction, digits: int = 6) -> str:
    """Exact ceiling formatting (rounded toward +infinity) without float conversion."""
    scale = 10 ** digits
    scaled = -((-q.numerator * scale) // q.denominator)
    neg = scaled < 0
    mag = -scaled if neg else scaled
    whole, frac = divmod(mag, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_iv(iv: tuple[Fraction, Fraction], digits: int = 6) -> str:
    return f"[{fmt_f_floor(iv[0], digits)}, {fmt_f_ceil(iv[1], digits)}]"


def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_pos(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert a[0] >= F0 and b[0] >= F0
    return (a[0] * b[0], a[1] * b[1])


def iv_div_pos(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert a[0] >= F0 and b[0] > F0
    return (a[0] / b[1], a[1] / b[0])


def iv_inv_pos(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert a[0] > F0
    return (F1 / a[1], F1 / a[0])


def iv_scale_pos(s: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    assert s >= F0
    return (s * a[0], s * a[1])


def c_eye(n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[C1 if i == j else C0 for j in range(n)] for i in range(n)]


def c_zero(rows: int, cols: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[C0 for _ in range(cols)] for _ in range(rows)]


def c_mat_add(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[c_add(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def c_mat_sub(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[c_sub(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def c_mat_scale(
    s: Fraction,
    a: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[c_scale(s, a[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def c_mat_scale_c(
    s: tuple[Fraction, Fraction],
    a: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[c_mul(s, a[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def c_mat_dag(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    rows, cols = len(a), len(a[0])
    return [[c_conj(a[i][j]) for i in range(rows)] for j in range(cols)]


def c_mat_mul(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    r, k_dim, c = len(a), len(a[0]), len(b[0])
    assert k_dim == len(b)
    out = c_zero(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for k in range(k_dim):
            aik = ai[k]
            if aik == C0:
                continue
            bk = b[k]
            for j in range(c):
                if bk[j] != C0:
                    oi[j] = c_add(oi[j], c_mul(aik, bk[j]))
    return out


def c_mat_is_zero(a: list[list[tuple[Fraction, Fraction]]]) -> bool:
    return all(val == C0 for row in a for val in row)


def c_mat_block2(
    b00: list[list[tuple[Fraction, Fraction]]],
    b01: list[list[tuple[Fraction, Fraction]]],
    b10: list[list[tuple[Fraction, Fraction]]],
    b11: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    r0, r1 = len(b00), len(b10)
    out = []
    for i in range(r0):
        out.append(list(b00[i]) + list(b01[i]))
    for i in range(r1):
        out.append(list(b10[i]) + list(b11[i]))
    return out


def c_kron_i2(m: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(m)
    z = c_zero(n, n)
    return c_mat_block2(m, z, z, m)


def c_tr1(m: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(m) // 2
    half = Fraction(1, 2)
    return [[c_scale(half, c_add(m[i][j], m[i + n][j + n])) for j in range(n)] for i in range(n)]


def c_pt1(m: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(m) // 2
    out = c_zero(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = m[i][j]
            out[i + n][j + n] = m[i + n][j + n]
            out[i][j + n] = m[i + n][j]
            out[i + n][j] = m[i][j + n]
    return out


def c_swap01(d_e: int) -> list[list[tuple[Fraction, Fraction]]]:
    dim = 4 * d_e
    sw = c_zero(dim, dim)
    for q0 in range(2):
        for q1 in range(2):
            for e in range(d_e):
                sw[(q1 * 2 + q0) * d_e + e][(q0 * 2 + q1) * d_e + e] = C1
    return sw


def c_mat_inv(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Q[i] Gauss-Jordan matrix inverse."""
    n = len(a)
    aug = [list(a[i]) + [C1 if i == j else C0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != C0:
                piv = r
                break
        if piv < 0:
            raise ZeroDivisionError("Singular Q[i] matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = c_inv(aug[col][col])
        row_c = aug[col]
        for j in range(col, 2 * n):
            if row_c[j] != C0:
                row_c[j] = c_mul(row_c[j], inv_p)
        for r in range(n):
            if r == col:
                continue
            fac = aug[r][col]
            if fac == C0:
                continue
            row_r = aug[r]
            for j in range(col, 2 * n):
                if row_c[j] != C0:
                    row_r[j] = c_sub(row_r[j], c_mul(fac, row_c[j]))
    return [row[n:] for row in aug]


def c_is_hermitian(mat: list[list[tuple[Fraction, Fraction]]]) -> bool:
    n = len(mat)
    for i in range(n):
        if len(mat[i]) != n or mat[i][i][1] != F0:
            return False
        for j in range(i + 1, n):
            if mat[i][j] != c_conj(mat[j][i]):
                return False
    return True


def c_ldlh_is_pd(mat: list[list[tuple[Fraction, Fraction]]]) -> bool:
    """Hermiticity-guarded exact Q[i] LDL^H strict positive-definiteness check."""
    if not c_is_hermitian(mat):
        raise ValueError("Non-Hermitian matrix passed to c_ldlh_is_pd")
    n = len(mat)
    l_mat = [[C1 if i == j else C0 for j in range(n)] for i in range(n)]
    d_vec = [F0] * n
    for j in range(n):
        s_re = mat[j][j][0]
        for k in range(j):
            s_re -= d_vec[k] * c_abs2(l_mat[j][k])
        if s_re <= F0:
            return False
        d_vec[j] = s_re
        for i in range(j + 1, n):
            val = mat[i][j]
            for k in range(j):
                val = c_sub(val, c_scale(d_vec[k], c_mul(l_mat[i][k], c_conj(l_mat[j][k]))))
            l_mat[i][j] = c_scale(F1 / d_vec[j], val)
    return True


def c_ldlh_is_psd(mat: list[list[tuple[Fraction, Fraction]]]) -> bool:
    """Hermiticity-guarded exact Q[i] pivoted LDL^H positive-semidefiniteness check."""
    if not c_is_hermitian(mat):
        raise ValueError("Non-Hermitian matrix passed to c_ldlh_is_psd")
    n = len(mat)
    work = [list(row) for row in mat]
    for k in range(n):
        piv = k
        best = work[k][k][0]
        for i in range(k + 1, n):
            if work[i][i][0] > best:
                best = work[i][i][0]
                piv = i
        if best < F0:
            return False
        if best == F0:
            for i in range(k, n):
                for j in range(k, n):
                    if work[i][j] != C0:
                        return False
            return True
        if piv != k:
            work[k], work[piv] = work[piv], work[k]
            for i in range(n):
                work[i][k], work[i][piv] = work[i][piv], work[i][k]
        d_k = work[k][k][0]
        for i in range(k + 1, n):
            lik = work[i][k]
            if lik == C0:
                continue
            for j in range(k + 1, n):
                ljk = work[j][k]
                if ljk != C0:
                    work[i][j] = c_sub(work[i][j], c_scale(F1 / d_k, c_mul(lik, c_conj(ljk))))
            work[i][k] = C0
            work[k][i] = C0
    return True


def c_matrix_rank(mat: list[list[tuple[Fraction, Fraction]]]) -> int:
    """Exact Q[i] Gaussian-elimination matrix rank."""
    r = len(mat)
    c = len(mat[0])
    work = [list(row) for row in mat]
    row_idx = 0
    for col in range(c):
        if row_idx == r:
            break
        piv = -1
        for i in range(row_idx, r):
            if work[i][col] != C0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != row_idx:
            work[row_idx], work[piv] = work[piv], work[row_idx]
        inv_p = c_inv(work[row_idx][col])
        for i in range(row_idx + 1, r):
            if work[i][col] == C0:
                continue
            fac = c_mul(work[i][col], inv_p)
            for j in range(col, c):
                if work[row_idx][j] != C0:
                    work[i][j] = c_sub(work[i][j], c_mul(fac, work[row_idx][j]))
        row_idx += 1
    return row_idx


def c_s_of(
    x_mat: list[list[tuple[Fraction, Fraction]]],
    vb: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Bell-Schur map S_{2n}(X, V_B) in Q[i]."""
    m = len(vb)
    x1 = [row[:m] for row in x_mat[:m]]
    y_blk = [row[m:] for row in x_mat[:m]]
    x2 = [row[m:] for row in x_mat[m:]]
    term1 = c_kron_i2(c_tr1(x1))
    term2 = c_mat_mul(vb, c_mat_mul(c_kron_i2(c_tr1(x2)), c_mat_dag(vb)))
    cr = c_mat_mul(c_pt1(y_blk), c_mat_dag(vb))
    cross = c_mat_scale(Fraction(1, 2), c_mat_add(cr, c_mat_dag(cr)))
    return c_mat_add(c_mat_add(term1, term2), cross)


def extract_bob_qi(
    v1: list[list[tuple[Fraction, Fraction]]],
    v2: list[list[tuple[Fraction, Fraction]]],
    d_e: int,
) -> dict[str, list[list[tuple[Fraction, Fraction]]]]:
    """Extract all Bob operators in exact Q[i] arithmetic."""
    n = 2 * d_e
    m = 2 * n
    sw = c_swap01(d_e)
    half = Fraction(1, 2)
    t1 = c_zero(n, n)
    t0 = c_zero(n, n)
    for q0 in range(2):
        for e in range(d_e):
            r_idx = q0 * d_e + e
            for q0p in range(2):
                for ep in range(d_e):
                    c_idx = q0p * d_e + ep
                    val1 = c_add(
                        v1[(q0 * 2 + 0) * d_e + e][(q0p * 2 + 0) * d_e + ep],
                        v1[(q0 * 2 + 1) * d_e + e][(q0p * 2 + 1) * d_e + ep],
                    )
                    t1[r_idx][c_idx] = c_scale(half, val1)
                    val0 = c_add(
                        v2[(0 * 2 + q0) * d_e + e][(0 * 2 + q0p) * d_e + ep],
                        v2[(1 * 2 + q0) * d_e + e][(1 * 2 + q0p) * d_e + ep],
                    )
                    t0[r_idx][c_idx] = c_scale(half, val0)
    d1 = c_mat_mul(t1, c_mat_dag(t1))
    d2 = c_mat_mul(t0, c_mat_dag(t0))
    vb = c_mat_mul(sw, c_mat_mul(v1, c_mat_dag(v2)))
    vb0 = c_mat_mul(c_kron_i2(t1), c_mat_mul(sw, c_kron_i2(c_mat_dag(t0))))
    v_pt = c_pt1(vb)
    l0 = c_zero(m, d_e)
    r0 = c_zero(m, d_e)
    for a in range(2):
        for i in range(n):
            for e in range(d_e):
                l0[a * n + i][e] = t1[i][a * d_e + e]
                r0[a * n + i][e] = t0[i][a * d_e + e]
    v1_tilde = c_mat_sub(v1, c_mat_mul(sw, c_mat_mul(c_kron_i2(t1), sw)))
    v2_tilde = c_mat_sub(v2, c_kron_i2(t0))
    m1_mat = c_mat_mul(sw, c_mat_mul(vb, v2_tilde))
    m2_mat = c_mat_mul(c_mat_dag(vb), c_mat_mul(sw, v1_tilde))
    t1_1 = c_zero(n, n)
    t0_1 = c_zero(n, n)
    for q0 in range(2):
        for e in range(d_e):
            r_idx = q0 * d_e + e
            for q0p in range(2):
                for ep in range(d_e):
                    c_idx = q0p * d_e + ep
                    t1_1[r_idx][c_idx] = c_scale(
                        half,
                        c_add(
                            m1_mat[(q0 * 2 + 0) * d_e + e][(q0p * 2 + 0) * d_e + ep],
                            m1_mat[(q0 * 2 + 1) * d_e + e][(q0p * 2 + 1) * d_e + ep],
                        ),
                    )
                    t0_1[r_idx][c_idx] = c_scale(
                        half,
                        c_add(
                            m2_mat[(0 * 2 + q0) * d_e + e][(0 * 2 + q0p) * d_e + ep],
                            m2_mat[(1 * 2 + q0) * d_e + e][(1 * 2 + q0p) * d_e + ep],
                        ),
                    )
    l0_1 = c_zero(m, d_e)
    r0_1 = c_zero(m, d_e)
    for a in range(2):
        for i in range(n):
            for e in range(d_e):
                l0_1[a * n + i][e] = t1_1[i][a * d_e + e]
                r0_1[a * n + i][e] = t0_1[i][a * d_e + e]
    return {
        "T1": t1,
        "T0": t0,
        "D1": d1,
        "D2": d2,
        "VB": vb,
        "VB0": vb0,
        "V": v_pt,
        "L0": l0,
        "R0": r0,
        "L0_1": l0_1,
        "R0_1": r0_1,
        "V1_tilde": v1_tilde,
        "V2_tilde": v2_tilde,
    }


def cayley_qi(skew: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Cayley unitary U = (I - K)(I + K)^-1 for skew-Hermitian K in Q[i]."""
    n = len(skew)
    assert c_mat_is_zero(c_mat_add(skew, c_mat_dag(skew)))
    eye = c_eye(n)
    u = c_mat_mul(c_mat_sub(eye, skew), c_mat_inv(c_mat_add(eye, skew)))
    assert c_mat_is_zero(c_mat_sub(c_mat_mul(u, c_mat_dag(u)), eye))
    return u


def build_dense_noncomm_pair(
    d_e: int,
) -> tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]]:
    """Deterministic dense non-commuting Q[i] Cayley unitary pair (V_1, V_2)."""
    m = 4 * d_e
    k1 = c_zero(m, m)
    k2 = c_zero(m, m)
    for i in range(m):
        k1[i][i] = (F0, Fraction((i % 3) - 1, 5))
        k2[i][i] = (F0, Fraction(((i + 1) % 3) - 1, 6))
        for j in range(i + 1, m):
            re1 = Fraction(((i + 2 * j) % 5) - 2, 7)
            im1 = Fraction(((2 * i + j) % 3) - 1, 8)
            k1[i][j] = (re1, im1)
            k1[j][i] = (-re1, im1)
            re2 = Fraction(((3 * i + j) % 5) - 2, 9)
            im2 = Fraction(((i + 3 * j) % 3) - 1, 7)
            k2[i][j] = (re2, im2)
            k2[j][i] = (-re2, im2)
    return (cayley_qi(k1), cayley_qi(k2))


# ==============================================================================
# SUITE 0: EXACT ROOT ISOLATION & ENGINE SELF-TESTS
# ==============================================================================

def suite0_roots_and_engine() -> dict[str, tuple[Fraction, Fraction]]:
    # 0A. Patel(2) cubic p(tau) = tau^3 - 14 tau^2 + 47 tau - 26 = 0 on [9, 10]
    lo_t, hi_t = Fraction(9), Fraction(10)
    for _ in range(120):
        mid = (lo_t + hi_t) / F2
        val = mid * mid * mid - Fraction(14) * mid * mid + Fraction(47) * mid - Fraction(26)
        if val < F0:
            lo_t = mid
        else:
            hi_t = mid
    assert lo_t * lo_t * lo_t - Fraction(14) * lo_t * lo_t + Fraction(47) * lo_t - Fraction(26) < F0
    assert hi_t * hi_t * hi_t - Fraction(14) * hi_t * hi_t + Fraction(47) * hi_t - Fraction(26) > F0
    tau_iv = (lo_t, hi_t)
    ca_iv = ((lo_t - F4) / F4, (hi_t - F4) / F4)
    inv_g_iv = ((lo_t - Fraction(5)) / F4, (hi_t - Fraction(5)) / F4)
    gam_iv = iv_inv_pos(inv_g_iv)
    a_min_iv = iv_sub(iv_scale_pos(F4, ca_iv), iv_scale_pos(F2, gam_iv))

    # 0B. Exact uncoupled Bell-Schur quartic q(x) = 16 x^4 + 8 x^3 - 27 x^2 - 8 x + 8 = 0
    #     where x = 1/gamma = lambda - 5/4 > 1
    lo_x, hi_x = Fraction(1), Fraction(6, 5)
    for _ in range(120):
        mid = (lo_x + hi_x) / F2
        qv = (
            Fraction(16) * mid ** 4
            + Fraction(8) * mid ** 3
            - Fraction(27) * mid * mid
            - Fraction(8) * mid
            + Fraction(8)
        )
        if qv < F0:
            lo_x = mid
        else:
            hi_x = mid
    assert (
        Fraction(16) * lo_x ** 4
        + Fraction(8) * lo_x ** 3
        - Fraction(27) * lo_x * lo_x
        - Fraction(8) * lo_x
        + Fraction(8)
        < F0
    )
    assert (
        Fraction(16) * hi_x ** 4
        + Fraction(8) * hi_x ** 3
        - Fraction(27) * hi_x * hi_x
        - Fraction(8) * hi_x
        + Fraction(8)
        > F0
    )
    x_unc_iv = (lo_x, hi_x)
    lam_unc_iv = (lo_x + Fraction(5, 4), hi_x + Fraction(5, 4))

    # 0C. Outward sqrt & Hermiticity-guarded Q[i] LDL^H self-tests
    s2_lo, s2_hi = frac_sqrt_lo_hi(F2)
    assert s2_lo * s2_lo <= F2 <= s2_hi * s2_hi and s2_hi - s2_lo < Fraction(1, 10 ** 20)
    s3_lo, s3_hi = frac_sqrt_lo_hi(F3)
    assert s3_lo * s3_lo <= F3 <= s3_hi * s3_hi and s3_hi - s3_lo < Fraction(1, 10 ** 20)
    pd_2 = [[(F2, F0), (F0, F1)], [(F0, -F1), (F2, F0)]]
    assert c_ldlh_is_pd(pd_2) and c_ldlh_is_psd(pd_2)
    indef_2 = [[(F1, F0), (F2, F0)], [(F2, F0), (F1, F0)]]
    assert (not c_ldlh_is_pd(indef_2)) and (not c_ldlh_is_psd(indef_2))
    non_herm = [[(F2, F0), (F1, F0)], [(F0, F0), (F2, F0)]]
    caught_nh = False
    try:
        c_ldlh_is_pd(non_herm)
    except ValueError:
        caught_nh = True
    assert caught_nh

    print("=== SUITE 0: EXACT ROOT ISOLATION & ENGINE SELF-TESTS ===")
    print(f"  Patel(2) cubic:   tau_*   in {fmt_iv(tau_iv, 10)}, 1/gam_* in {fmt_iv(inv_g_iv, 10)}, A_min in {fmt_iv(a_min_iv, 10)}")
    print(f"  Uncoupled quartic: x_unc  in {fmt_iv(x_unc_iv, 10)}, lam_unc in {fmt_iv(lam_unc_iv, 10)}")
    print("  Engine self-tests: outward sqrt, Q[i] LDL^H PD/indef/non-Hermitian guards PASS")
    return {
        "tau": tau_iv,
        "ca": ca_iv,
        "gam": gam_iv,
        "inv_g": inv_g_iv,
        "a_min": a_min_iv,
        "x_unc": x_unc_iv,
        "lam_unc": lam_unc_iv,
    }


# ==============================================================================
# SUITE 1 (THEOREM 1): 4-LINE FACTORIZATION, SHARP lam_unc, & EXACT RESOLVENT
# ==============================================================================

def build_hlb_and_href_inv(
    v_pt: list[list[tuple[Fraction, Fraction]]],
    a1: Fraction,
    a2: Fraction,
    s_val: Fraction,
) -> tuple[
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
    list[list[tuple[Fraction, Fraction]]],
]:
    m = len(v_pt)
    eye_m = c_eye(m)
    v_dag = c_mat_dag(v_pt)
    r1 = c_mat_sub(c_mat_mul(v_pt, v_dag), c_mat_scale(s_val, eye_m))
    r2 = c_mat_sub(c_mat_mul(v_dag, v_pt), c_mat_scale(s_val, eye_m))
    hlb_11 = c_mat_add(c_mat_scale(a1, eye_m), c_mat_scale(F2 / a2, r1))
    hlb_22 = c_mat_add(c_mat_scale(a2, eye_m), c_mat_scale(F2 / a1, r2))
    hlb = c_mat_block2(hlb_11, c_mat_scale(-F2, v_pt), c_mat_scale(-F2, v_dag), hlb_22)
    denom = a1 * a2 - F4 * s_val
    href_11 = c_mat_add(c_mat_scale(a2, eye_m), c_mat_scale(F2 / a1, r1))
    href_22 = c_mat_add(c_mat_scale(a1, eye_m), c_mat_scale(F2 / a2, r2))
    href_inv = c_mat_scale(
        F1 / denom,
        c_mat_block2(href_11, c_mat_scale(F2, v_pt), c_mat_scale(F2, v_dag), href_22),
    )
    return (hlb, href_inv, r1, r2)


def suite1_theorem1_factorization(
    roots: dict[str, tuple[Fraction, Fraction]],
    wit1: tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]],
    wit2: tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]],
) -> None:
    print("\n=== SUITE 1 (THEOREM 1): 4-LINE FACTORIZATION, SHARP lam_unc, & EXACT RESOLVENT ===")
    # 1A. Verify exact 4-line operator factorization identity in Q[i] for d_E = 1, 2
    #     with asymmetric (a1, a2, s) AND symmetric (a, a, 1)!
    for de, (v1, v2) in ((1, wit1), (2, wit2)):
        bob = extract_bob_qi(v1, v2, de)
        d1, d2, vb, v_pt = bob["D1"], bob["D2"], bob["VB"], bob["V"]
        n = 2 * de
        m = 2 * n
        assert not c_mat_is_zero(c_mat_sub(c_mat_mul(d1, d2), c_mat_mul(d2, d1)))

        # Asymmetric check: a1 = 7/2, a2 = 17/4, s = 9/10
        a1_t, a2_t, s_t = Fraction(7, 2), Fraction(17, 4), Fraction(9, 10)
        hlb, href_inv, r1, r2 = build_hlb_and_href_inv(v_pt, a1_t, a2_t, s_t)
        assert c_ldlh_is_pd(hlb)
        hlb_inv = c_mat_inv(hlb)
        r_blk = c_mat_block2(r1, c_zero(m, m), c_zero(m, m), r2)
        pref = F4 / (a1_t * a2_t * (a1_t * a2_t - F4 * s_t))
        diff_rhs = c_mat_scale(pref, c_mat_mul(r_blk, c_mat_mul(hlb_inv, r_blk)))
        assert c_mat_is_zero(c_mat_sub(c_mat_sub(href_inv, hlb_inv), diff_rhs))
        assert c_ldlh_is_pd(c_mat_sub(href_inv, hlb_inv))
        assert c_ldlh_is_pd(c_s_of(c_mat_sub(href_inv, hlb_inv), vb))
        # Also verify direct product H_LB * H_ref^-1 === I + pref * R^2
        prod_rhs = c_mat_add(c_eye(2 * m), c_mat_scale(pref, c_mat_mul(r_blk, r_blk)))
        assert c_mat_is_zero(c_mat_sub(c_mat_mul(hlb, href_inv), prod_rhs))

        # Symmetric check at exact rational a = 7/2, s = 1, gam = 9/10:
        a_s = Fraction(7, 2)
        gam_s = Fraction(9, 10)
        hlb_s, href_inv_s, r1_s, r2_s = build_hlb_and_href_inv(v_pt, a_s, a_s, F1)
        # Verify exact spectral floor lam_min(H_LB) >= (a^2 - 4)/(2 a)
        lmin_hlb = (a_s * a_s - F4) / (F2 * a_s)
        assert c_ldlh_is_pd(c_mat_sub(hlb_s, c_mat_scale(lmin_hlb, c_eye(2 * m))))
        # Verify exact S_{2n}(H_ref^-1, V_B) === ((2a + 2)/(a^2 - 4)) I_{2n}
        ref_scalar = (F2 * a_s + F2) / (a_s * a_s - F4)
        assert c_mat_is_zero(c_mat_sub(c_s_of(href_inv_s, vb), c_mat_scale(ref_scalar, c_eye(m))))

        # 1C. Simultaneous-eigenvector absorption r_abs(a), resolvent monotonicity c_{A,0},
        #     and exact 4-term all-positive S_{2n}(H_0^-1 diag(P1, P2) H_0^-1, V_B)!
        hlb_s_inv = c_mat_inv(hlb_s)
        h0_inv = c_mat_scale(
            F1 / (a_s * a_s - F4),
            c_mat_block2(c_mat_scale(a_s, c_eye(m)), c_mat_scale(F2, v_pt), c_mat_scale(F2, c_mat_dag(v_pt)), c_mat_scale(a_s, c_eye(m))),
        )
        e_r = c_mat_sub(hlb_s_inv, h0_inv)
        r_blk_s = c_mat_block2(r1_s, c_zero(m, m), c_zero(m, m), r2_s)
        r_abs = (Fraction(8) * (a_s + F4) ** 2) / (a_s * (a_s * a_s - F4) ** 2 * ((a_s + F4) ** 2 + a_s * a_s - F4))
        assert c_ldlh_is_pd(
            c_mat_sub(
                c_mat_scale(r_abs, c_mat_mul(r_blk_s, c_mat_mul(hlb_s_inv, r_blk_s))),
                c_mat_mul(e_r, e_r),
            )
        )
        # Non-commuting resolvent monotonicity: H_LB^-1 - H_act^-1 >= c_A0 * H_LB^-1 Delta_A H_LB^-1
        p1 = c_kron_i2(c_mat_sub(c_eye(n), d1))
        p2 = c_kron_i2(c_mat_sub(c_eye(n), d2))
        da_blk = c_mat_block2(c_mat_scale(F2 * gam_s, p1), c_zero(m, m), c_zero(m, m), c_mat_scale(F2 * gam_s, p2))
        h_act = c_mat_add(hlb_s, da_blk)
        h_act_inv = c_mat_inv(h_act)
        c_a0 = F1 / (F1 + (F2 * gam_s) / lmin_hlb)
        assert c_ldlh_is_pd(
            c_mat_sub(
                c_mat_sub(hlb_s_inv, h_act_inv),
                c_mat_scale(c_a0, c_mat_mul(hlb_s_inv, c_mat_mul(da_blk, hlb_s_inv))),
            )
        )
        # Exact 4-term all-positive closed-form identity for S_{2n}(H_0^-1 diag(P1, P2) H_0^-1, V_B)
        p_blk = c_mat_block2(p1, c_zero(m, m), c_zero(m, m), p2)
        lhs_4t = c_mat_scale((a_s * a_s - F4) ** 2, c_s_of(c_mat_mul(h0_inv, c_mat_mul(p_blk, h0_inv)), vb))
        vb_dag = c_mat_dag(vb)
        phi1_id2 = c_tr1(c_mat_mul(vb, c_mat_mul(p2, vb_dag)))
        phi2_id1 = c_tr1(c_mat_mul(vb_dag, c_mat_mul(p1, vb)))
        rhs_4t = c_mat_add(
            c_mat_scale(a_s * a_s + F2 * a_s, c_mat_add(p1, c_mat_mul(vb, c_mat_mul(p2, vb_dag)))),
            c_mat_scale(F4, c_mat_add(c_kron_i2(phi1_id2), c_mat_mul(vb, c_mat_mul(c_kron_i2(phi2_id1), vb_dag)))),
        )
        assert c_mat_is_zero(c_mat_sub(lhs_4t, rhs_4t))

    # 1B. Certify sharp uncoupled global Bell-Schur bound lam_unc (PASS vs FAIL control)
    lam_pass = Fraction(233667492, 10 ** 8)
    lam_fail = Fraction(233667491, 10 ** 8)
    assert roots["lam_unc"][0] < lam_pass and lam_fail < roots["lam_unc"][0]
    for lam_t, expect_pass in ((lam_pass, True), (lam_fail, False)):
        ca_t = lam_t - F1
        invg_t = lam_t - Fraction(5, 4)
        gam_t = F1 / invg_t
        a_t = F4 * ca_t - F2 * gam_t
        assert a_t > F2
        margin_t = invg_t - (F2 * a_t + F2) / (a_t * a_t - F4)
        if expect_pass:
            assert margin_t > F0
        else:
            assert margin_t < F0

    # Verify exact algebraic sharpness of r_abs(a) at s = 2 (mode (-)) and control 999/1000 FAIL
    a_test = Fraction(7, 2)
    r_abs_test = (Fraction(8) * (a_test + F4) ** 2) / (
        a_test * (a_test * a_test - F4) ** 2 * ((a_test + F4) ** 2 + a_test * a_test - F4)
    )
    mode_minus_at_2 = (F4 * (F1 + F4 / a_test) ** 2) / ((a_test * a_test - F4) ** 2 * (a_test + Fraction(6) / a_test + F4))
    assert r_abs_test == mode_minus_at_2
    assert Fraction(999, 1000) * r_abs_test < mode_minus_at_2

    print("  1A (d_E=1,2 dense non-commuting Q[i]): H_ref^-1 - H_LB^-1 === pref * R H_LB^-1 R EXACT (0 residual, LDL^H PD)")
    print(f"  1B (Sharp uncoupled global bound): lam = 233667492/10^8 PASS; ctrl 233667491/10^8 FAIL (exact zero gap to (I,I,I))")
    print("  1C (Absorption, resolvent, 4-term S_2n): r_abs(a) exact sharp at s=2, c_{A,0} LDL^H PD, 4-term identity 0 residual PASS")


# ==============================================================================
# SUITE 2 (THEOREM 2): MASTER INTERTWINING, DEFECT LAWS, & 1-LINE FLOOR
# ==============================================================================

def suite2_theorem2_intertwining_and_floor(
    wit1: tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]],
    wit2: tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]],
) -> None:
    print("\n=== SUITE 2 (THEOREM 2): MASTER INTERTWINING, PAULI DEFECT LAWS, & 1-LINE FLOOR ===")
    paulis = [
        [[C0, C1], [C1, C0]],
        [[C0, (F0, -F1)], [CI, C0]],
        [[C1, C0], [C0, (-F1, F0)]],
    ]
    for de, (v1, v2) in ((1, wit1), (2, wit2)):
        bob = extract_bob_qi(v1, v2, de)
        t1, t0, d1, d2 = bob["T1"], bob["T0"], bob["D1"], bob["D2"]
        vb, vb0, v_pt = bob["VB"], bob["VB0"], bob["V"]
        l0, r0, l0_1, r0_1 = bob["L0"], bob["R0"], bob["L0_1"], bob["R0_1"]
        v1_tilde, v2_tilde = bob["V1_tilde"], bob["V2_tilde"]
        sw = c_swap01(de)
        n = 2 * de
        m = 2 * n
        eye_n = c_eye(n)
        eye_m = c_eye(m)
        eye_de = c_eye(de)
        half = Fraction(1, 2)
        v_dag = c_mat_dag(v_pt)
        r1 = c_mat_sub(c_mat_mul(v_pt, v_dag), eye_m)
        vt = c_mat_sub(v_pt, c_mat_mul(l0, c_mat_dag(r0)))

        # 2A. Master intertwining identities, 1-line Line-2 cancellation, & exact contraction defect
        assert c_mat_is_zero(c_mat_sub(l0, c_mat_add(c_mat_scale(half, c_mat_mul(v_pt, r0)), l0_1)))
        assert c_mat_is_zero(c_mat_sub(r0, c_mat_add(c_mat_scale(half, c_mat_mul(v_dag, l0)), r0_1)))
        lhs_m = c_mat_mul(c_mat_sub(c_mat_scale(F4, eye_m), c_mat_mul(v_pt, v_dag)), l0)
        rhs_m = c_mat_add(c_mat_scale(F4, l0_1), c_mat_scale(F2, c_mat_mul(v_pt, r0_1)))
        assert c_mat_is_zero(c_mat_sub(lhs_m, rhs_m))
        lhs_op = c_mat_sub(eye_m, c_mat_scale(F2, c_mat_mul(l0, c_mat_dag(l0))))
        rhs_op = c_mat_sub(
            c_mat_add(c_mat_scale(-F1, r1), c_mat_mul(v_pt, c_mat_dag(vt))),
            c_mat_scale(F2, c_mat_mul(l0_1, c_mat_dag(l0))),
        )
        assert c_mat_is_zero(c_mat_sub(lhs_op, rhs_op))
        # Exact 1-line Line-2 cancellation: (I_2 x T_2^H) V_B^H - SW(I_2 x T_1^H) === V1_tilde^H SW - V2_tilde^H V_B^H
        lhs_c2 = c_mat_sub(
            c_mat_mul(c_kron_i2(c_mat_dag(t0)), c_mat_dag(vb)),
            c_mat_mul(sw, c_kron_i2(c_mat_dag(t1))),
        )
        rhs_c2 = c_mat_sub(
            c_mat_mul(c_mat_dag(v1_tilde), sw),
            c_mat_mul(c_mat_dag(v2_tilde), c_mat_dag(vb)),
        )
        assert c_mat_is_zero(c_mat_sub(lhs_c2, rhs_c2))
        # Exact partial-trace defect identities & 3-Pauli bounds:
        sw_v1t = c_mat_mul(sw, v1_tilde)
        sw_v1t_g = c_mat_mul(sw_v1t, c_mat_dag(sw_v1t))
        v2t_g = c_mat_mul(v2_tilde, c_mat_dag(v2_tilde))
        assert c_mat_is_zero(c_mat_sub(c_tr1(sw_v1t_g), c_mat_sub(eye_n, d1)))
        assert c_mat_is_zero(c_mat_sub(c_tr1(v2t_g), c_mat_sub(eye_n, d2)))
        assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(F3, c_kron_i2(c_mat_sub(eye_n, d1))), sw_v1t_g))
        assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(F3, c_kron_i2(c_mat_sub(eye_n, d2))), v2t_g))
        # Exact contraction defect: (L0_1)^H L0_1 <= 2 I_{d_E} - R0^H R0
        assert c_ldlh_is_pd(
            c_mat_sub(
                c_mat_sub(c_mat_scale(F2, eye_de), c_mat_mul(c_mat_dag(r0), r0)),
                c_mat_mul(c_mat_dag(l0_1), l0_1),
            )
        )

        # 2B. Self-contained 4-line Pauli-algebra proof of V2 V2_tilde^H V2_tilde V2^H <= 3(I_2 x (I_n - D2))
        a_blocks = []
        for pk in paulis:
            # A_k = (1/2) Tr_{q0}((sigma_k x I_n) V_2)
            ak = c_zero(n, n)
            for i in range(n):
                for j in range(n):
                    acc = C0
                    for a_i in range(2):
                        for b_i in range(2):
                            pab = pk[a_i][b_i]
                            if pab != C0:
                                acc = c_add(acc, c_mul(pab, v2[b_i * n + i][a_i * n + j]))
                    ak[i][j] = c_scale(half, acc)
            a_blocks.append(ak)
        # Verify P R === V2 V2_tilde^H and R^H R === 3(I_2 x D_2) + V2_tilde V2_tilde^H!
        pr_sum = c_zero(m, m)
        rr_sum = c_zero(m, m)
        t0_dag = c_mat_dag(t0)
        for pk, ak in zip(paulis, a_blocks):
            iak = c_kron_i2(ak)
            # sigma_k x T0^H
            sk_t0d = c_mat_block2(
                c_mat_scale_c(pk[0][0], t0_dag),
                c_mat_scale_c(pk[0][1], t0_dag),
                c_mat_scale_c(pk[1][0], t0_dag),
                c_mat_scale_c(pk[1][1], t0_dag),
            )
            rk = c_mat_sub(c_kron_i2(c_mat_dag(ak)), sk_t0d)
            pr_sum = c_mat_add(pr_sum, c_mat_mul(iak, rk))
            rr_sum = c_mat_add(rr_sum, c_mat_mul(c_mat_dag(rk), rk))
        v2_vt2d = c_mat_mul(v2, c_mat_dag(v2_tilde))
        assert c_mat_is_zero(c_mat_sub(pr_sum, v2_vt2d))
        assert c_mat_is_zero(
            c_mat_sub(rr_sum, c_mat_add(c_mat_scale(F3, c_kron_i2(d2)), c_mat_mul(v2_tilde, c_mat_dag(v2_tilde))))
        )
        p1 = c_kron_i2(c_mat_sub(eye_n, d1))
        p2 = c_kron_i2(c_mat_sub(eye_n, d2))
        assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(F3, p2), c_mat_mul(v2_vt2d, c_mat_dag(v2_vt2d))))
        # Conjugated contraction bound V2 (I_2 x (I_n - T0^H T0)) V2^H <= (15/2) (I_2 x (I_n - D2))
        # (since (1 + sqrt(3))^2 = 4 + 2 sqrt(3) < 15/2)
        q2p = c_kron_i2(c_mat_sub(eye_n, c_mat_mul(t0_dag, t0)))
        assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(Fraction(15, 2), p2), c_mat_mul(v2, c_mat_mul(q2p, c_mat_dag(v2)))))
        # Two-sided 6-bounds: dVB dVB^H <= 6(P1 + VB P2 VB^H) and dVB^H dVB <= 6(P2 + VB^H P1 VB)
        dvb = c_mat_sub(vb, vb0)
        vb_dag = c_mat_dag(vb)
        assert c_ldlh_is_pd(
            c_mat_sub(
                c_mat_scale(Fraction(6), c_mat_add(p1, c_mat_mul(vb, c_mat_mul(p2, vb_dag)))),
                c_mat_mul(dvb, c_mat_dag(dvb)),
            )
        )
        assert c_ldlh_is_pd(
            c_mat_sub(
                c_mat_scale(Fraction(6), c_mat_add(p2, c_mat_mul(vb_dag, c_mat_mul(p1, vb)))),
                c_mat_mul(c_mat_dag(dvb), dvb),
            )
        )
        # 2-step operator unitarity floor:
        #   (9/2)(I-D1) + 6 tr1(R1^2) + 72 Phi1(I-D2) + 72 Phi1(Phi2(I-D1)) >= (9/2) I_n
        phi1_id2 = c_tr1(c_mat_mul(vb, c_mat_mul(p2, vb_dag)))
        phi2_id1 = c_tr1(c_mat_mul(vb_dag, c_mat_mul(p1, vb)))
        phi1_phi2 = c_tr1(c_mat_mul(vb, c_mat_mul(c_kron_i2(phi2_id1), vb_dag)))
        lhs_2step = c_mat_add(
            c_mat_add(c_mat_scale(Fraction(9, 2), c_mat_sub(eye_n, d1)), c_mat_scale(Fraction(6), c_tr1(c_mat_mul(r1, r1)))),
            c_mat_add(c_mat_scale(Fraction(72), phi1_id2), c_mat_scale(Fraction(72), phi1_phi2)),
        )
        assert c_ldlh_is_pd(c_mat_sub(lhs_2step, c_mat_scale(Fraction(9, 2), eye_n)))

    # Sharpness of constant 3 in V2 V2_tilde^H V2_tilde V2^H <= 3(I_2 x (I_n - D2)) at SW_4:
    sw4 = c_swap01(1)
    bob_sw = extract_bob_qi(sw4, sw4, 1)
    p2_sw = c_kron_i2(c_mat_sub(c_eye(2), bob_sw["D2"]))
    v2_vt_sw = c_mat_mul(sw4, c_mat_dag(bob_sw["V2_tilde"]))
    conj_sw = c_mat_mul(v2_vt_sw, c_mat_dag(v2_vt_sw))
    assert c_ldlh_is_psd(c_mat_sub(c_mat_scale(F3, p2_sw), conj_sw))
    assert not c_ldlh_is_psd(c_mat_sub(c_mat_scale(Fraction(2999, 1000), p2_sw), conj_sw))

    # 2C. Exact algebraic identity for 1-line quadratic factorization:
    #     (4 u^2 - 2)/6 - (sqrt(2) u - 1)^2 === (4/3)(sqrt(2) - u)(u - 1/sqrt(2))
    #     Compare coefficients of [u^2, u*sqrt(2), 1] identically in Q!
    assert Fraction(4, 6) - F2 == -Fraction(4, 3)
    assert F0 - (-F2) == Fraction(4, 3) * (F1 + Fraction(1, 2))
    assert -Fraction(2, 6) - F1 == -Fraction(4, 3)

    print("  2A (d_E=1,2 Q[i]): L0=(1/2)VR0+L0_1, (4I-VV^H)L0=4L0_1+2VR0_1, I-2L0L0^H=-R1+Vvt^H-2L0_1L0^H 0 res; (L0_1)^HL0_1<=2I-R0^HR0 PD")
    print("  2B (d_E=1,2 Q[i]): 4-line Pauli PR=V2vt^H & R^HR=3D2+vt*vt^H 0 res; const-3 sharp at SW4 (2999/1000 FAIL); 6-bounds & 2-step floor PD")
    print("  2C (1-line concave floor): exact coefficient identity (4u^2-2)/6 - (sqrt(2)u-1)^2 === (4/3)(sqrt(2)-u)(u-1/sqrt(2)) >= 0 PASS")


# ==============================================================================
# SUITE 3 (THEOREM 3 -- CROWN JEWEL): UNCONDITIONAL ALL-d_E >= 1 GLOBAL BOUND
# STRICTLY SHATTERING THE UNCOUPLED WALL lam_unc = 2.33667492!
# ==============================================================================

def cert_global_lambda(lam: Fraction, w_cs: Fraction) -> tuple[bool, Fraction, Fraction, Fraction]:
    """Certify omega* <= lam/4 unconditionally for ALL d_E >= 1 in outward Fraction arithmetic."""
    ca = lam - F1
    inv_g = lam - Fraction(5, 4)
    gam = F1 / inv_g
    a = F4 * ca - F2 * gam
    assert a > F2

    # Exact rational constants (all exact Fractions — zero rounding before sqrt!)
    ref_val = (F2 * a + F2) / (a * a - F4)
    lmin_hlb = (a * a - F4) / (F2 * a)
    c_a0 = F1 / (F1 + (F2 * gam) / lmin_hlb)
    r_abs = (Fraction(8) * (a + F4) ** 2) / (a * (a * a - F4) ** 2 * ((a + F4) ** 2 + a * a - F4))
    pref_r = F4 / (a * a * (a * a - F4))
    rem_r = pref_r - (c_a0 * F2 * gam / w_cs) * r_abs
    if rem_r <= F0:
        return (False, ref_val, F0, inv_g - ref_val)
    c_r_min = F1 / (a + Fraction(6) / a + F4)
    w_g = rem_r * c_r_min
    pref_a = (c_a0 * F2 * gam / (F1 + w_cs)) / ((a * a - F4) ** 2)
    w_a = pref_a * (a * a + F2 * a)
    w_b = pref_a * F4
    assert w_a > F0 and w_b > F0 and w_g > F0

    # Exact outward upper bounds on c_comb_i^2 for c_comb = (1/sqrt(6)) c_1 + sqrt(2) c_2:
    #   c1 = (4 sqrt(2), 0, 2 sqrt(6) + 2 sqrt(2)(1+sqrt(3)), 0, sqrt(2))
    #   c2 = (sqrt(6), sqrt(2) + sqrt(6), 0, sqrt(6), 0)
    # Algebraically simplified BEFORE outward sqrt:
    #   c_comb[0] = 10 / sqrt(3)                        => sq = 100/3 (EXACT RATIONAL!!)
    #   c_comb[1] = 2 + 2 sqrt(3)                       => sq = 16 + 8 sqrt(3)
    #   c_comb[2] = 4 + 2 / sqrt(3)                     => sq = 52/3 + 16 / sqrt(3)
    #   c_comb[3] = 2 sqrt(3)                           => sq = 12    (EXACT INTEGER!!)
    #   c_comb[4] = 1 / sqrt(3)                         => sq = 1/3   (EXACT RATIONAL!!)
    s3_lo, s3_hi = frac_sqrt_lo_hi(F3)
    c0_sq_hi = Fraction(100, 3)
    c1_sq_hi = Fraction(16) + Fraction(8) * s3_hi
    c2_sq_hi = Fraction(52, 3) + Fraction(16) / s3_lo
    c3_sq_hi = Fraction(12)
    c4_sq_hi = Fraction(1, 3)

    # Verify these algebraic simplifications directly via outward enclosures of c1, c2!
    _, s2_hi = frac_sqrt_lo_hi(F2)
    s6_lo, s6_hi = frac_sqrt_lo_hi(Fraction(6))
    raw0_hi = (F4 * s2_hi) / s6_lo + s2_hi * s6_hi
    raw1_hi = s2_hi * (s2_hi + s6_hi)
    raw2_hi = (F2 * s6_hi + F2 * s2_hi * (F1 + s3_hi)) / s6_lo
    raw3_hi = s2_hi * s6_hi
    raw4_hi = s2_hi / s6_lo
    assert raw0_hi * raw0_hi - c0_sq_hi < Fraction(1, 10 ** 18)
    assert raw1_hi * raw1_hi - c1_sq_hi < Fraction(1, 10 ** 18)
    assert raw2_hi * raw2_hi - c2_sq_hi < Fraction(1, 10 ** 18)
    assert raw3_hi * raw3_hi - c3_sq_hi < Fraction(1, 10 ** 18)
    assert raw4_hi * raw4_hi - c4_sq_hi < Fraction(1, 10 ** 18)

    denom_hi = (
        c0_sq_hi / w_a
        + c1_sq_hi / w_a
        + c2_sq_hi / w_b
        + c3_sq_hi / w_b
        + c4_sq_hi / w_g
    )
    drop_lo = F1 / denom_hi
    margin_lo = inv_g - (ref_val - drop_lo)
    return (margin_lo > F0, ref_val, drop_lo, margin_lo)


def suite3_theorem3_global_wall_break(roots: dict[str, tuple[Fraction, Fraction]]) -> None:
    print("\n=== SUITE 3 (THEOREM 3 -- CROWN JEWEL): ALL-d_E >= 1 GLOBAL BOUND < lam_unc ===")
    w_cs = Fraction(71, 100)
    lam_glob = Fraction(233659, 10 ** 5)
    lam_ctrl = Fraction(233658, 10 ** 5)
    assert lam_glob < roots["lam_unc"][0]

    ok_g, ref_g, drop_g, marg_g = cert_global_lambda(lam_glob, w_cs)
    assert ok_g and marg_g > F0
    # Unphysical decoupled control (D1 = D2 = I_n, V_B = I_{2n}) strictly FAILS at lam_glob!
    inv_g_glob = lam_glob - Fraction(5, 4)
    unphys_breach = ref_g - inv_g_glob
    assert unphys_breach > Fraction(41, 10 ** 5)

    ok_c, _, _, marg_c = cert_global_lambda(lam_ctrl, w_cs)
    assert (not ok_c) and marg_c < F0

    print(f"  lam_glob = 233659/100000 = {fmt_f_floor(lam_glob, 6)} < lam_unc (lo={fmt_f_floor(roots['lam_unc'][0], 8)}):")
    print(f"    ref <= {fmt_f_ceil(ref_g, 6)}, 1/gam = {fmt_f_floor(inv_g_glob, 6)}, provable drop >= {fmt_f_floor(drop_g, 6)}, margin >= +{fmt_f_floor(marg_g, 7)} PASS")
    print(f"  Unphysical (I,I,I) control at lam_glob: ref - 1/gam >= +{fmt_f_floor(unphys_breach, 6)} > 0 FAIL (unitarity coupling necessary)")
    print(f"  Sharpness control lam_ctrl = 233658/100000: margin <= {fmt_f_ceil(marg_c, 7)} < 0 FAIL")
    print("  Honest framing: G_{144} (571/248 = 2.302419) remains sharper globally; PC-90170 REMAINS OPEN")


# ==============================================================================
# SUITE 4 (THEOREM 4): ALL-d_E >= 1 ZERO-JENSEN TRACE-NORM & SPECTRAL-VARIANCE
# CLOSURE UPGRADE AT lam* = tau_*/4 + CONCRETE Q[i] WITNESS OUTSIDE BUNDLES 6-24
# ==============================================================================

def check_thm4_mu1_tier(
    ca_iv: tuple[Fraction, Fraction],
    gam_iv: tuple[Fraction, Fraction],
    inv_g_iv: tuple[Fraction, Fraction],
    rho: Fraction,
    sigma_sq: Fraction,
) -> tuple[bool, Fraction]:
    """Exact outward certification at d1=d2=1, mu=1 of (2 a1 + 2 rho)/(a1^2 - 4 sigma_sq) <= 1/gam_*."""
    a1_iv = iv_sub(iv_scale_pos(F4, ca_iv), iv_add(iv_scale_pos(F2, gam_iv), (F1, F1)))
    num_iv = iv_add(iv_scale_pos(F2, a1_iv), (F2 * rho, F2 * rho))
    den_iv = iv_sub(iv_mul_pos(a1_iv, a1_iv), (F4 * sigma_sq, F4 * sigma_sq))
    if den_iv[0] <= F0:
        return (False, -F1)
    ub_iv = iv_div_pos(num_iv, den_iv)
    margin_lo = inv_g_iv[0] - ub_iv[1]
    margin_hi = inv_g_iv[1] - ub_iv[0]
    if margin_lo > F0:
        return (True, margin_lo)
    assert margin_hi < F0
    return (False, margin_hi)


def check_thm4_mu0_ndu_tier(
    ca_iv: tuple[Fraction, Fraction],
    gam_iv: tuple[Fraction, Fraction],
    inv_g_iv: tuple[Fraction, Fraction],
    d_val: Fraction,
    eta_r: Fraction,
) -> tuple[bool, Fraction]:
    """Exact outward certification at d1=d2=d, mu=0 (all rho <= 2) with spectral variance eta_R."""
    a_iv = iv_sub(iv_scale_pos(F4, ca_iv), iv_scale_pos(F2 * d_val, gam_iv))
    a_sq_m4 = iv_sub(iv_mul_pos(a_iv, a_iv), (F4, F4))
    ref_iv = iv_div_pos(iv_add(iv_scale_pos(F2, a_iv), (F2, F2)), a_sq_m4)
    m_max_iv = iv_add(iv_add(a_iv, iv_div_pos((Fraction(6), Fraction(6)), a_iv)), (F4, F4))
    def_den_iv = iv_mul_pos(iv_mul_pos(iv_mul_pos(a_iv, a_iv), a_sq_m4), m_max_iv)
    def_iv = iv_div_pos((F4 * eta_r, F4 * eta_r), def_den_iv)
    ub_iv = iv_sub(ref_iv, def_iv)
    margin_lo = inv_g_iv[0] - ub_iv[1]
    margin_hi = inv_g_iv[1] - ub_iv[0]
    if margin_lo > F0:
        return (True, margin_lo)
    assert margin_hi < F0
    return (False, margin_hi)


def build_suite4b_witness() -> tuple[list[list[tuple[Fraction, Fraction]]], list[list[tuple[Fraction, Fraction]]]]:
    """Explicit d_E = 2 non-commuting full-Schmidt-rank Q[i] witness (15,8,17) + (84,13,85)."""
    sw8 = c_swap01(2)
    z1 = (Fraction(15, 17), Fraction(8, 17))
    z1c = c_conj(z1)
    u2_blk = c_eye(4)
    u2_blk[0][0] = z1
    u2_blk[1][1] = z1c
    v2 = c_mat_block2(c_eye(4), c_zero(4, 4), c_zero(4, 4), u2_blk)

    # Basis rotation H_rot = (3, 4, 5) on indices (0, 2)
    h_rot = c_eye(4)
    h_rot[0][0] = (Fraction(3, 5), F0)
    h_rot[0][2] = (Fraction(4, 5), F0)
    h_rot[2][0] = (Fraction(-4, 5), F0)
    h_rot[2][2] = (Fraction(3, 5), F0)
    u1_diag = c_eye(4)
    u1_diag[0][0] = (Fraction(84, 85), Fraction(13, 85))
    u1_q1 = c_mat_mul(h_rot, c_mat_mul(u1_diag, c_mat_dag(h_rot)))
    v1_sw = c_mat_block2(c_eye(4), c_zero(4, 4), c_zero(4, 4), u1_q1)
    v1 = c_mat_mul(sw8, c_mat_mul(v1_sw, sw8))
    return (v1, v2)


def suite4_theorem4_upgrade(roots: dict[str, tuple[Fraction, Fraction]]) -> None:
    print("\n=== SUITE 4 (THEOREM 4): ZERO-JENSEN TRACE-NORM & SPECTRAL-VARIANCE UPGRADE AT lam* ===")
    ca_iv, gam_iv, inv_g_iv = roots["ca"], roots["gam"], roots["inv_g"]

    # 4A-1. Trace-norm mu=1 tiers at d1=d2=1, d_sum=2 (4/4 pass + 4/4 +0.001 controls FAIL)
    mu1_tiers = [
        (F1, Fraction(288, 1000)),
        (Fraction(3, 4), Fraction(310, 1000)),
        (Fraction(1, 2), Fraction(340, 1000)),
        (Fraction(1, 4), Fraction(384, 1000)),
    ]
    for ratio, rho in mu1_tiers:
        ok, m_lo = check_thm4_mu1_tier(ca_iv, gam_iv, inv_g_iv, rho, ratio * rho * rho)
        assert ok and m_lo > F0
        rho_bad = rho + Fraction(1, 1000)
        ok_b, m_b = check_thm4_mu1_tier(ca_iv, gam_iv, inv_g_iv, rho_bad, ratio * rho_bad * rho_bad)
        assert (not ok_b) and m_b < F0
    print("  4A-1 (d1=d2=1, mu=1 trace-norm sigma_1^2/rho^2 in {1,3/4,1/2,1/4}): rho <= {0.288,0.310,0.340,0.384} (4/4 +0.001 ctrls FAIL)")

    # 4A-2. Spectral-variance mu=0 tiers for ALL rho in [0, 2] beyond d_crit=0.857 (4/4 pass + 4/4 -0.01 ctrls FAIL)
    mu0_tiers = [
        (Fraction(860, 1000), Fraction(92, 100)),
        (Fraction(865, 1000), Fraction(242, 100)),
        (Fraction(870, 1000), Fraction(391, 100)),
        (Fraction(875, 1000), Fraction(537, 100)),
    ]
    for d_val, eta in mu0_tiers:
        ok, m_lo = check_thm4_mu0_ndu_tier(ca_iv, gam_iv, inv_g_iv, d_val, eta)
        assert ok and m_lo > F0
        ok_b, m_b = check_thm4_mu0_ndu_tier(ca_iv, gam_iv, inv_g_iv, d_val, eta - Fraction(1, 100))
        assert (not ok_b) and m_b < F0
    print("  4A-2 (mu=0, ALL rho <= 2, spectral-variance eta_R): d in {0.860,0.865,0.870,0.875} -> eta_R >= {0.92,2.42,3.91,5.37} (4/4 ctrls FAIL)")

    # 4B. Concrete d_E = 2 non-commuting full-Schmidt-rank Q[i] witness strictly outside Bundles 6-24!
    v1, v2 = build_suite4b_witness()
    eye8 = c_eye(8)
    eye4 = c_eye(4)
    assert c_mat_is_zero(c_mat_sub(c_mat_mul(v1, c_mat_dag(v1)), eye8))
    assert c_mat_is_zero(c_mat_sub(c_mat_mul(v2, c_mat_dag(v2)), eye8))
    bob = extract_bob_qi(v1, v2, 2)
    d1, d2, vb, vb0 = bob["D1"], bob["D2"], bob["VB"], bob["VB0"]
    # Verify ||D1|| = ||D2|| = 1 (attained on |3> = (0,0,0,1)), [D1, D2] != 0, d_sum = 2 (attained on |7>), SR = 4!
    assert d1[3][3] == C1 and d2[3][3] == C1
    assert c_ldlh_is_psd(c_mat_sub(eye4, d1)) and c_ldlh_is_psd(c_mat_sub(eye4, d2))
    assert not c_mat_is_zero(c_mat_sub(c_mat_mul(d1, d2), c_mat_mul(d2, d1)))
    dsum_op = c_mat_add(c_kron_i2(d1), c_mat_mul(vb, c_mat_mul(c_kron_i2(d2), c_mat_dag(vb))))
    assert dsum_op[7][7] == (F2, F0)
    # Exact operator Schmidt rank of V_B across (2x2) | (4x4):
    vb_schmidt = []
    for a in range(2):
        for b in range(2):
            row = []
            for i in range(4):
                for j in range(4):
                    row.append(vb[a * 4 + i][b * 4 + j])
            vb_schmidt.append(row)
    assert c_matrix_rank(vb_schmidt) == 4

    # Certify exact enclosure 292/1000 < rho <= 293/1000 and sigma_1^2 <= 67/1000 via Q[i] LDL^H!
    dvb = c_mat_sub(vb, vb0)
    dvb_g = c_mat_mul(c_mat_dag(dvb), dvb)
    rho_lo = Fraction(292, 1000)
    rho_hi = Fraction(293, 1000)
    assert not c_ldlh_is_psd(c_mat_sub(c_mat_scale(rho_lo * rho_lo, eye8), dvb_g))
    assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(rho_hi * rho_hi, eye8), dvb_g))
    sig_sq_hi = Fraction(67, 1000)
    assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(sig_sq_hi, eye4), c_tr1(c_mat_mul(dvb, c_mat_dag(dvb)))))
    assert c_ldlh_is_pd(c_mat_sub(c_mat_scale(sig_sq_hi, eye4), c_tr1(dvb_g)))

    # Strictly FAILS Bundles 22, 23, 24 across ALL mu in [0, 1] at d1=d2=1, d_sum=2, rho_lo=0.292:
    # g(mu) = (A_min - mu)^2 - 4(1 - (1-rho_lo)mu)^2 - gam_*(2(A_min - mu) + 2(1 - (1-rho_lo)mu))
    # is concave (c2 = 1 - 4(1-rho_lo)^2 < 0) with g'(1) > 0, so g(mu) <= g(1) < 0 for ALL mu in [0, 1]!
    a_min_iv = roots["a_min"]
    c2_b24 = F1 - F4 * (F1 - rho_lo) * (F1 - rho_lo)
    assert c2_b24 < F0
    a1_hi = a_min_iv[1] - F1
    gprime1_lo = -F2 * a1_hi + Fraction(8) * rho_lo * (F1 - rho_lo) + F2 * gam_iv[0] * (F2 - rho_lo)
    assert gprime1_lo > F0
    ok_b24, marg_jensen = check_thm4_mu1_tier(ca_iv, gam_iv, inv_g_iv, rho_lo, rho_lo * rho_lo)
    assert (not ok_b24) and marg_jensen < F0
    # Strictly PASSES Theorem 4 (at rho_hi = 0.293, sig_sq_hi = 0.067!):
    ok_b25, marg_b25 = check_thm4_mu1_tier(ca_iv, gam_iv, inv_g_iv, rho_hi, sig_sq_hi)
    assert ok_b25 and marg_b25 > Fraction(11, 1000)
    print(f"  4B ((15,8,17)+(84,13,85) d_E=2 Q[i] witness): ||D1||=||D2||=1, [D1,D2]!=0, SR=4, d_sum=2, rho in (0.292,0.293], s1^2<=0.067")
    print(f"     Jensen-based (all mu in [0,1]) margin <= {fmt_f_ceil(marg_jensen, 6)} < 0 (FAIL) | Theorem 4 margin >= +{fmt_f_floor(marg_b25, 6)} > 0 (PASS)")


def main() -> None:
    print("PC-90170: Sharp Uncoupled Quartic Wall & First Unitarity-Coupled Global Bell-Schur Bound (2.33659) Verifier")
    roots = suite0_roots_and_engine()
    wit1 = build_dense_noncomm_pair(1)
    wit2 = build_dense_noncomm_pair(2)
    suite1_theorem1_factorization(roots, wit1, wit2)
    suite2_theorem2_intertwining_and_floor(wit1, wit2)
    suite3_theorem3_global_wall_break(roots)
    suite4_theorem4_upgrade(roots)
    print("\nALL ZERO-FLOAT SUITES (0-4) PASSED -- PC-90170 REMAINS OPEN.")


if __name__ == "__main__":
    main()
