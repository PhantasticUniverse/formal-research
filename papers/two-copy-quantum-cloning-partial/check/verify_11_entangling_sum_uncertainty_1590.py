"""PC-90170: Universal 1.590 Entangling Sum-Uncertainty & Non-Commuting Dual C-U Zero-Float Verifier.

Pure-stdlib exact zero-float, zero-box verifier (`imports == ['__future__', 'fractions']`):
  * Suite 0: Exact 120-step Fraction root isolation for tau_* & engine self-tests.
  * Suite 2: All-d_E >= 1 non-commuting Dual C-U block-column unitarity coupling (up to ||U_0-U_1|| = 2).
  * Suite 3: All-d_E >= 1 non-commuting Dual C-U Woodbury parallel-sum & 1.347 channel-averaged closure.
  * Suite 4: All-d_E >= 1 universal entangling non-commuting sum-uncertainty 159/100 = 1.590
    via Q_1 Q_2 + Q_2 Q_1 === (1/2)(Q_1+Q_2)^2 - (1/2)(Q_1-Q_2)^2 (1591/1000 control FAILS) +
    full-Schmidt-rank d_E = 2 Q[i] witness.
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


def qtau_sym_ldlt_inertia(mat: list[list[QTau]], tau_iv: Iv) -> tuple[int, int, int]:
    """Exact diagonal-pivot symmetric LDL^T inertia over Q(tau_*).

    Handles zero diagonal pivots strictly: if a zero diagonal appears with a
    nonzero off-diagonal entry in its remaining row/column, performs a 2x2
    Bunch-Kaufman pivot (contributing 1 pos + 1 neg), so both PSD and
    indefinite matrices receive exact Sylvester inertia.
    """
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
            # All remaining diagonals are zero: search for any nonzero off-diag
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
            # 2x2 block [[0, b], [b, 0]] has det = -b^2 < 0 => 1 pos + 1 neg!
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


# ---------------------------------------------------------------------------
# Exact Q[i] Gaussian-Rational Matrix & LDL^H Engine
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
    """Exact Hermitian LDL^H PSD test over Q[i]. Returns (is_psd, n_pos, n_zero)."""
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
    v_pt = qmat_pt1(v_b)
    return {"T1": t1, "T0": t0, "D1": d1, "D2": d2, "VB": v_b, "V": v_pt}


def qmat_cayley_unitary(h: QMat, k: Fraction) -> QMat:
    n = len(h)
    ki = qmat_scale((k, F0), qmat_eye(n))
    ih = qmat_scale(QI_I, h)
    u = qmat_mul(qmat_inv(qmat_add(ki, ih)), qmat_sub(ki, ih))
    assert qmat_eq(qmat_mul(u, qmat_dag(u)), qmat_eye(n))
    return u


def qmat_rank_qi(mat: QMat) -> int:
    """Exact rank over Q[i] by Gaussian elimination."""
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
    rstar_qt = qtau_inv(qtau_mul(qtau_scale(F2, ca_qt), beta_qt))

    # Cubic field identity & interval self-tests
    p_tau = qtau_sub(
        qtau_add(qtau_mul(qtau_mul(QTAU_T, QTAU_T), QTAU_T), qtau_scale(Fraction(47), QTAU_T)),
        qtau_add(qtau_scale(Fraction(14), qtau_mul(QTAU_T, QTAU_T)), qtau_scalar(Fraction(26))),
    )
    assert p_tau == QTAU_ZERO
    assert qtau_mul(gam_qt, inv_g_qt) == QTAU_ONE
    assert qtau_mul(qtau_mul(qtau_scale(F2, ca_qt), beta_qt), rstar_qt) == QTAU_ONE

    # frac_sqrt_lo_hi & Q[i] LDL^H self-tests (pass PD + reject indefinite & non-Hermitian)
    s2 = frac_sqrt_lo_hi(F2, 80)
    assert s2[0] * s2[0] < F2 < s2[1] * s2[1]
    ok_pd, p_pd, z_pd = qmat_ldlh_psd([[(F2, F0), QI_I], [(F0, -F1), (F2, F0)]])
    assert ok_pd and p_pd == 2 and z_pd == 0
    ok_ind, _, _ = qmat_ldlh_psd([[(F1, F0), (F2, F0)], [(F2, F0), (F1, F0)]])
    assert not ok_ind
    ok_nh, _, _ = qmat_ldlh_psd([[(F2, F0), QI_I], [QI_I, (F2, F0)]])
    assert not ok_nh
    # Exact Q(tau_*) 2x2 indefinite Bunch-Kaufman inertia test
    assert qtau_sym_ldlt_inertia([[QTAU_ZERO, QTAU_ONE], [QTAU_ONE, QTAU_ZERO]], tau_iv) == (1, 0, 1)

    four_ca_iv = qtau_eval_iv(four_ca_qt, tau_iv)
    inv_g_iv = qtau_eval_iv(inv_g_qt, tau_iv)
    gam_iv = qtau_eval_iv(gam_qt, tau_iv)
    a_min_iv = iv_sub(four_ca_iv, iv_mul(iv_const(F2), gam_iv))
    beta_iv = qtau_eval_iv(beta_qt, tau_iv)
    rstar_iv = qtau_eval_iv(rstar_qt, tau_iv)

    print(f"  tau_*  in [{fmt_f(tau_iv[0], 10)}, {fmt_f(tau_iv[1], 10, True)}]")
    print(f"  1/gam  in [{fmt_f(inv_g_iv[0], 10)}, {fmt_f(inv_g_iv[1], 10, True)}]")
    print(f"  A_min  in [{fmt_f(a_min_iv[0], 10)}, {fmt_f(a_min_iv[1], 10, True)}]")
    print(f"  beta_* in [{fmt_f(beta_iv[0], 10)}, {fmt_f(beta_iv[1], 10, True)}]")
    print(f"  r_*    in [{fmt_f(rstar_iv[0], 10)}, {fmt_f(rstar_iv[1], 10, True)}]  (exact 1/(2 c_A beta_*))")
    print("  Self-tests (Q(tau_*), Bunch-Kaufman LDL^T, frac_sqrt_lo_hi, Q[i] LDL^H): ALL PASS")
    return {
        "tau_iv": tau_iv,
        "four_ca_qt": four_ca_qt,
        "inv_g_qt": inv_g_qt,
        "gam_qt": gam_qt,
        "beta_qt": beta_qt,
        "rstar_qt": rstar_qt,
        "four_ca_iv": four_ca_iv,
        "inv_g_iv": inv_g_iv,
        "gam_iv": gam_iv,
        "a_min_iv": a_min_iv,
    }


def dual_unitary_pm_margin(d1_iv: Iv, d2_iv: Iv, ctx: dict[str, object]) -> Iv:
    """Four-Line Constant-Determinant exact Dual-Unitary Polar-Mobius quadratic Q(d_1, d_2) >= 0."""
    four_ca_iv: Iv = ctx["four_ca_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    a1 = iv_sub(four_ca_iv, iv_mul(iv_const(F2), iv_mul(gam_iv, d1_iv)))
    a2 = iv_sub(four_ca_iv, iv_mul(iv_const(F2), iv_mul(gam_iv, d2_iv)))
    det = iv_sub(iv_mul(a1, a2), iv_const(F4))
    assert det[0] > F0
    lhs = iv_mul(inv_g_iv, det)
    rhs = iv_add(iv_add(a1, a2), iv_const(F2))
    return iv_sub(lhs, rhs)


def suite2_dual_cu_block_column_coupling(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 2: THEOREM 2 (NON-COMMUTING DUAL C-U BLOCK-COLUMN COUPLING, ZERO ||U_0-U_1|| BOUND, ALL d_E >= 1) ===")
    # 2A. Exact Q[i] verification of Cyc_q1/Cyc_q0 local-U(2)^2 gauge stripping & Block-Column identity T_{B,1} === (1/2)(U_0 A_0 + U_1 A_1)
    u2_l = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    u2_r = [[(Fraction(5, 13), F0), (Fraction(12, 13), F0)], [(Fraction(-12, 13), F0), (Fraction(5, 13), F0)]]
    for d_e in (1, 2):
        n = 2 * d_e
        sw = qmat_swap01(d_e)
        # Non-commuting Q[i] Cayley unitaries U_0, U_1 in U(n) and V_2 in U(2n)
        hu0 = qmat_zero(n, n)
        hu0[0][1] = QI_I
        hu0[1][0] = (F0, -F1)
        hu1 = qmat_zero(n, n)
        hu1[0][n - 1] = QI_ONE
        hu1[n - 1][0] = QI_ONE
        u0 = qmat_cayley_unitary(hu0, Fraction(2))
        u1 = qmat_cayley_unitary(hu1, Fraction(3))
        hv2 = qmat_zero(2 * n, 2 * n)
        hv2[0][n + 1] = QI_I
        hv2[n + 1][0] = (F0, -F1)
        hv2[1][n] = QI_ONE
        hv2[n][1] = QI_ONE
        v2 = qmat_cayley_unitary(hv2, Fraction(4))
        z_n = qmat_zero(n, n)
        vb_diag = qmat_block2(u0, z_n, z_n, u1)
        vb_dressed = qmat_mul(qmat_kron(u2_l, qmat_eye(n)), qmat_mul(vb_diag, qmat_kron(u2_r, qmat_eye(n))))
        v1_dressed = qmat_mul(sw, qmat_mul(vb_dressed, v2))
        b_dr = qmat_extract_bob(v1_dressed, v2, d_e)
        # Apply Cyc_q1/Cyc_q0 stripping: R = u_R^H x u_L x I_{dE}
        r_op = qmat_kron(qmat_kron(qmat_dag(u2_r), u2_l), qmat_eye(d_e))
        v1_st = qmat_mul(qmat_kron(qmat_kron(qmat_eye(2), qmat_dag(u2_l)), qmat_eye(d_e)), qmat_mul(v1_dressed, r_op))
        v2_st = qmat_mul(qmat_kron(u2_r, qmat_eye(n)), qmat_mul(v2, r_op))
        b_st = qmat_extract_bob(v1_st, v2_st, d_e)
        assert qmat_eq(b_st["D1"], b_dr["D1"]) and qmat_eq(b_st["D2"], b_dr["D2"])
        assert qmat_eq(b_st["VB"], vb_diag) and qmat_eq(b_st["V"], vb_diag)
        # Verify exact Block-Column identity T_{B,1} === (1/2)(U_0 A_0 + U_1 A_1) on (v1_st, v2_st)!
        m00 = [row[:n] for row in v2_st[:n]]
        m01 = [row[n:] for row in v2_st[:n]]
        m10 = [row[:n] for row in v2_st[n:]]
        m11 = [row[n:] for row in v2_st[n:]]
        j0 = [qmat_eye(d_e)[i] for i in range(d_e)] + [qmat_zero(d_e, d_e)[i] for i in range(d_e)]
        j1 = [qmat_zero(d_e, d_e)[i] for i in range(d_e)] + [qmat_eye(d_e)[i] for i in range(d_e)]
        a0_l, a0_r = qmat_mul(m00, j0), qmat_mul(m01, j0)
        a1_l, a1_r = qmat_mul(m10, j1), qmat_mul(m11, j1)
        a0_m = [a0_l[i] + a0_r[i] for i in range(n)]
        a1_m = [a1_l[i] + a1_r[i] for i in range(n)]
        t1_form = qmat_scale((FH, F0), qmat_add(qmat_mul(u0, a0_m), qmat_mul(u1, a1_m)))
        assert qmat_eq(b_st["T1"], t1_form)
        # Verify M01 M01^H + M10 M10^H <= 2 (I_n - D_2) directly in Q[i] LDL^H!
        lhs_m = qmat_add(qmat_mul(m01, qmat_dag(m01)), qmat_mul(m10, qmat_dag(m10)))
        rhs_m = qmat_scale((F2, F0), qmat_sub(qmat_eye(n), b_st["D2"]))
        ok_m, _, _ = qmat_ldlh_psd(qmat_sub(rhs_m, lhs_m))
        assert ok_m

    # Sharpness of r <= sqrt(2 delta_2): on V2 = [[diag(c,1), diag(s,0)], [diag(-s,0), diag(1,c)]],
    # c = 4/5, s = 3/5 => r^2 = 9/25, delta_2 = 1 - ((1+c)/2)^2 = 19/100 => r^2 / delta_2 = 36/19 -> 2 as c -> 1!
    c_sh, s_sh = Fraction(99, 101), Fraction(20, 101)
    r2_sh = s_sh * s_sh
    del2_sh = F1 - ((F1 + c_sh) / F2) ** 2
    assert r2_sh <= F2 * del2_sh and r2_sh * Fraction(100, 199) > del2_sh

    # 2B. Certify unconditional all-d_E >= 1 Dual C-U closure curve r^*(d_2) and single-sided lambda_min(D_2) >= 9798/10000!
    # Monotonicity check: on r in [0, 1/sqrt(2)], r -> r*sqrt(1-r^2) is strictly increasing!
    def d1_ub_from_r(r: Fraction) -> Iv:
        assert F0 <= r and F2 * r * r < F1
        sq = frac_sqrt_lo_hi(F1 - r * r, 80)
        return (FH + r * sq[0], FH + r * sq[1])

    curve = [
        (F1, Fraction(201, 1000), Fraction(202, 1000)),
        (Fraction(19, 20), Fraction(266, 1000), Fraction(267, 1000)),
        (Fraction(9, 10), Fraction(331, 1000), Fraction(332, 1000)),
        (Fraction(17, 20), Fraction(396, 1000), Fraction(397, 1000)),
        (Fraction(4, 5), Fraction(465, 1000), Fraction(466, 1000)),
    ]
    curve_logs: list[str] = []
    for d2_cap, r_ok, r_ctrl in curve:
        d1_ok = d1_ub_from_r(r_ok)
        q_ok = dual_unitary_pm_margin(d1_ok, iv_const(d2_cap), ctx)
        assert q_ok[0] > F0
        d1_ct = d1_ub_from_r(r_ctrl)
        q_ct = dual_unitary_pm_margin(d1_ct, iv_const(d2_cap), ctx)
        assert q_ct[1] < F0
        curve_logs.append(f"d_2<={fmt_f(d2_cap, 2)}: r<={fmt_f(r_ok, 3)} (Q>={fmt_f(q_ok[0], 4)}, ctrl {fmt_f(r_ctrl, 3)} FAILS)")

    # Single-sided high-lambda_min corner: lambda_min(D_2) >= 1 - delta_2 => r^2 <= 2 delta_2 => 2 r sqrt(1-r^2) <= 2 sqrt(2 delta_2 (1 - 2 delta_2))
    lam_ok = Fraction(9798, 10000)
    lam_ctrl = Fraction(9796, 10000)
    del_ok = F1 - lam_ok
    del_ctrl = F1 - lam_ctrl
    assert F4 * del_ok < F1 and F4 * del_ctrl < F1
    sq_ok = frac_sqrt_lo_hi(F2 * del_ok * (F1 - F2 * del_ok), 80)
    q_lam_ok = dual_unitary_pm_margin((FH + sq_ok[0], FH + sq_ok[1]), iv_const(F1), ctx)
    assert q_lam_ok[0] > F0
    sq_ct = frac_sqrt_lo_hi(F2 * del_ctrl * (F1 - F2 * del_ctrl), 80)
    q_lam_ct = dual_unitary_pm_margin((FH + sq_ct[0], FH + sq_ct[1]), iv_const(F1), ctx)
    assert q_lam_ct[1] < F0

    # 2C. Concrete physical d_E = 2 Q[i] non-commuting Dual C-U witness:
    #     ||U_0 - U_1||_op = 2, r = 20/101 <= 201/1000, ||D_2|| = 1, lambda_min(D_2) = 0, [D_1, D_2] != 0!
    c_w, s_w = Fraction(99, 101), Fraction(20, 101)
    assert c_w * c_w + s_w * s_w == F1
    m00_w = qmat_zero(4, 4)
    m11_w = qmat_zero(4, 4)
    m01_w = qmat_zero(4, 4)
    m10_w = qmat_zero(4, 4)
    for idx, (v00, v11, v01, v10) in enumerate(((F1, F1, F0, F0), (F1, -F1, F0, F0), (c_w, c_w, s_w, -s_w), (c_w, -c_w, s_w, s_w))):
        m00_w[idx][idx] = (v00, F0)
        m11_w[idx][idx] = (v11, F0)
        m01_w[idx][idx] = (v01, F0)
        m10_w[idx][idx] = (v10, F0)
    q4_w = qmat_kron(u2_l, u2_r)
    v2_w = qmat_mul(qmat_kron(qmat_eye(2), q4_w), qmat_mul(qmat_block2(m00_w, m01_w, m10_w, m11_w), qmat_kron(qmat_eye(2), qmat_dag(q4_w))))
    assert qmat_eq(qmat_mul(v2_w, qmat_dag(v2_w)), qmat_eye(8))
    # Verify ||M01||_op == 20/101 exactly (M01 M01^H <= (20/101)^2 I_4, tight on rank-2 subspace!)
    m01_rot = [row[4:] for row in v2_w[:4]]
    ok_r, p_r, z_r = qmat_ldlh_psd(qmat_sub(qmat_scale((s_w * s_w, F0), qmat_eye(4)), qmat_mul(m01_rot, qmat_dag(m01_rot))))
    assert ok_r and p_r == 2 and z_r == 2
    p4_a = qmat_block2(
        [[(Fraction(3, 5), F0), (Fraction(4, 5), F0)], [(Fraction(-4, 5), F0), (Fraction(3, 5), F0)]],
        qmat_zero(2, 2),
        qmat_zero(2, 2),
        u2_l,
    )
    perm_12 = qmat_eye(4)
    perm_12[1], perm_12[2] = perm_12[2], perm_12[1]
    p4_w = qmat_mul(p4_a, perm_12)
    diag_u1 = qmat_zero(4, 4)
    diag_u1[0][0] = (-F1, F0)
    diag_u1[1][1] = QI_ONE
    diag_u1[2][2] = QI_I
    diag_u1[3][3] = (F0, -F1)
    u0_w = qmat_eye(4)
    u1_w = qmat_mul(p4_w, qmat_mul(diag_u1, qmat_dag(p4_w)))
    # Certify ||U_0 - U_1||_op == 2 (2^2 I - (U_0 - U_1)(U_0 - U_1)^H PSD with zero eigenvalue!)
    du_w = qmat_sub(u0_w, u1_w)
    ok_du, p_du, z_du = qmat_ldlh_psd(qmat_sub(qmat_scale((F4, F0), qmat_eye(4)), qmat_mul(du_w, qmat_dag(du_w))))
    assert ok_du and p_du == 3 and z_du == 1
    vb_w = qmat_block2(u0_w, qmat_zero(4, 4), qmat_zero(4, 4), u1_w)
    v1_w = qmat_mul(qmat_swap01(2), qmat_mul(vb_w, v2_w))
    bw = qmat_extract_bob(v1_w, v2_w, 2)
    # Certify ||D_2|| == 1, lambda_min(D_2) == 0, [D_1, D_2] != 0, and D_1 <= (1/2 + r sqrt(1-r^2)) I_4 <= (6973/10000) I_4!
    ok_d2u, p_d2u, z_d2u = qmat_ldlh_psd(qmat_sub(qmat_eye(4), bw["D2"]))
    ok_d2l, p_d2l, z_d2l = qmat_ldlh_psd(bw["D2"])
    assert ok_d2u and p_d2u == 3 and z_d2u == 1 and ok_d2l and p_d2l == 2 and z_d2l == 2
    assert not qmat_eq(qmat_mul(bw["D1"], bw["D2"]), qmat_mul(bw["D2"], bw["D1"]))
    ok_d1, _, _ = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(6973, 10000), F0), qmat_eye(4)), bw["D1"]))
    assert ok_d1

    print("  2A. Exact Q[i] local-U(2)^2 gauge stripping & Block-Column T_{B,1} === (1/2)(U_0 A_0 + U_1 A_1) (d_E=1,2): EXACT (0)")
    print("      Exact sharpness of r <= sqrt(2 delta_2) (r^2/delta_2 = 1.9901 -> 2): VERIFIED")
    print("  2B. Unconditional all-d_E >= 1 Dual C-U closure curve (ZERO ||U_0 - U_1|| bound!):")
    for line in curve_logs:
        print(f"      {line}")
    print(f"      Single-sided high-lambda_min corner: lam_min(D_2) >= 9798/10000 (or D_1 >= 9798/10000) => Q >= +{fmt_f(q_lam_ok[0], 5)} (ctrl 9796/10000 FAILS)")
    print("  2C. Physical d_E = 2 Q[i] non-commuting Dual C-U witness (||U_0-U_1||=2, r=20/101, ||D_2||=1, lam_min(D_2)=0, [D_1,D_2]!=0): CLOSED (LDL^H PASS)")


# ---------------------------------------------------------------------------
# Suite 3 (Theorem 3 -- All d_E >= 1): Non-Commuting Dual C-U Exact Woodbury
# Parallel-Sum Identity & Channel-Averaged Sum-Uncertainty Closure
# ---------------------------------------------------------------------------

def check_woodbury_secant_conic(d_sum: Fraction, beta: Fraction, ctx: dict[str, object], outward: bool) -> Iv:
    """Explicit non-negative conic operator proof of non-commuting Dual C-U under
    D_1 + Phi_1(D_2) <= d_sum I_n and D_2 + Phi_2(D_1) <= d_sum I_n."""
    four_ca_iv: Iv = ctx["four_ca_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    eight_ca_iv = iv_mul(iv_const(F2), four_ca_iv)
    two_gam_iv = iv_mul(iv_const(F2), gam_iv)
    half_b = iv_const(FH * beta)

    # Verify non-negativity of EVERY conic multiplier!
    # 1. U = M10 + 2I in [u_lo, u_hi]
    assert iv_sub(two_gam_iv, iv_const(beta))[0] > F0
    u_lo_iv = iv_add(iv_sub(iv_add(four_ca_iv, iv_const(F2)), two_gam_iv), iv_const(beta * (F1 - d_sum)))
    u_hi_iv = iv_add(iv_add(four_ca_iv, iv_const(F2)), half_b)
    u_l = u_lo_iv[0] if outward else u_lo_iv[1]
    u_h = u_hi_iv[1] if outward else u_hi_iv[0]
    assert F0 < u_l < u_h
    a0 = (u_l + u_h) / (u_l * u_h)
    a1 = F1 / (u_l * u_h)

    # 2. S = M10 + M20 in [s_lo, s_hi]
    assert iv_sub(two_gam_iv, iv_const(F2 * beta))[0] > F0
    c_s_coef = iv_sub(two_gam_iv, half_b)
    s_lo_iv = iv_sub(eight_ca_iv, iv_mul(iv_div(c_s_coef, iv_const(F3)), iv_const(F4 * d_sum)))
    s_hi_iv = eight_ca_iv
    s_l = s_lo_iv[0] if outward else s_lo_iv[1]
    s_h = s_hi_iv[1] if outward else s_hi_iv[0]
    assert F0 < s_l < s_h
    r_sl = F2 * a0 - a1 * (s_l + F4)
    r_sh = F2 * a0 - a1 * (s_h + F4)
    assert F2 - F4 * r_sl > F0 and F2 - F4 * r_sh > F0
    f1_sl = r_sl / (F2 - F4 * r_sl)
    f1_sh = r_sh / (F2 - F4 * r_sh)
    b1 = (f1_sl - f1_sh) / (s_h - s_l)
    b0 = f1_sl + b1 * s_l
    assert b1 > F0

    # 3. Y2 = M21m in [y_lo, y_hi]
    y_lo_iv = iv_sub(iv_sub(four_ca_iv, two_gam_iv), half_b)
    y_hi_iv = four_ca_iv
    y_l = y_lo_iv[0] if outward else y_lo_iv[1]
    y_h = y_hi_iv[1] if outward else y_hi_iv[0]
    assert F0 < y_l < y_h
    c0 = (y_l + y_h) / (y_l * y_h)
    c1 = F1 / (y_l * y_h)

    # 4. Z2 = M11 - 4*(c0 - c1*Y2) = z0_c I - alpha_e E_0 - alpha_f F_0 - alpha_f1 F_1 in [z_lo, z_hi]
    z0_c_iv = iv_add(iv_sub(four_ca_iv, iv_const(F4 * c0)), iv_mul(iv_const(F4 * c1), iv_sub(four_ca_iv, half_b)))
    alpha_e_iv = iv_sub(two_gam_iv, iv_const(F2 * c1 * beta))
    alpha_f_iv = half_b
    alpha_f1_iv = iv_sub(iv_mul(iv_const(Fraction(8) * c1), gam_iv), half_b)
    # Conic multipliers for Z2 >= z_lo I: c_g1 = alpha_f > 0, (alpha_f - alpha_f1) > 0, (alpha_e - 2 alpha_f) > 0!
    assert alpha_e_iv[0] > F0 and alpha_f1_iv[0] > F0
    assert iv_sub(alpha_f_iv, alpha_f1_iv)[0] > F0
    assert iv_sub(alpha_e_iv, iv_const(beta))[0] > F0
    z_lo_iv = iv_sub(iv_sub(z0_c_iv, iv_mul(alpha_f_iv, iv_const(F2 * d_sum))), iv_sub(alpha_e_iv, iv_const(beta)))
    z_hi_iv = z0_c_iv
    z_l = z_lo_iv[0] if outward else z_lo_iv[1]
    z_h = z_hi_iv[1] if outward else z_hi_iv[0]
    assert F0 < z_l < z_h
    d0 = FH * (z_l + z_h) / (z_l * z_h)
    d1 = FH / (z_l * z_h)

    # 5. Final affine majorant K0 I + K_ef (E_0 + F_0) + K_fe (F_1 + E_1)
    k0_iv = iv_add(
        iv_sub(iv_const(b0), iv_mul(iv_const(b1), eight_ca_iv)),
        iv_mul(iv_const(F2), iv_sub(iv_const(d0), iv_mul(iv_const(d1), z0_c_iv))),
    )
    k_ef_iv = iv_add(iv_mul(iv_const(b1), c_s_coef), iv_mul(iv_const(d1), iv_add(alpha_e_iv, alpha_f_iv)))
    k_fe_iv = iv_add(iv_const(b1 * FH * beta), iv_mul(iv_const(d1), alpha_f1_iv))
    # Conic closure: K_ef / 3 >= K_fe => K_ef*(E_0+F_0) + K_fe*(F_1+E_1) <= (K_ef / 3)*(4 d_sum I)!
    assert iv_sub(iv_div(k_ef_iv, iv_const(F3)), k_fe_iv)[0] > F0
    ub_iv = iv_add(k0_iv, iv_mul(iv_div(k_ef_iv, iv_const(F3)), iv_const(F4 * d_sum)))
    return iv_sub(inv_g_iv, ub_iv)


def suite3_woodbury_nc_dual_cu(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 3: THEOREM 3 (NON-COMMUTING DUAL C-U WOODBURY PARALLEL-SUM & CHANNEL-AVERAGED CLOSURE, ALL d_E >= 1) ===")
    # 3A. Exact Q[i] verification of:
    #     (i)  2-block decoupling S_2n === (u_L x I)(S^(0) (+) S^(1))(u_L^H x I) on non-commuting local-U(2)^2-dressed Dual C-U!
    #     (ii) Non-commuting Woodbury parallel-sum identity T_1(X, Y) === (2((X+2I)^{-1} + (Y+2I)^{-1})^{-1} - 4I)^{-1}!
    u2_l = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    u2_r = [[(Fraction(5, 13), F0), (Fraction(12, 13), F0)], [(Fraction(-12, 13), F0), (Fraction(5, 13), F0)]]
    i2 = qmat_eye(2)
    # Dense non-commuting 4x4 X, Y > 2 I_4 in Q[i]
    hx = qmat_zero(4, 4)
    hx[0][1] = QI_I
    hx[1][0] = (F0, -F1)
    hx[2][3] = QI_ONE
    hx[3][2] = QI_ONE
    hy = qmat_zero(4, 4)
    hy[0][2] = QI_ONE
    hy[2][0] = QI_ONE
    hy[1][3] = QI_I
    hy[3][1] = (F0, -F1)
    x_nc = qmat_add(qmat_scale((Fraction(5), F0), qmat_eye(4)), hx)
    y_nc = qmat_add(qmat_scale((Fraction(6), F0), qmat_eye(4)), hy)
    assert not qmat_eq(qmat_mul(x_nc, y_nc), qmat_mul(y_nc, x_nc))
    h_xy = qmat_block2(x_nc, qmat_scale((-F2, F0), qmat_eye(4)), qmat_scale((-F2, F0), qmat_eye(4)), y_nc)
    h_xy_i = qmat_inv(h_xy)
    t1_dir = qmat_scale(
        (FH, F0),
        qmat_add(
            qmat_add([row[:4] for row in h_xy_i[:4]], [row[4:] for row in h_xy_i[4:]]),
            qmat_add([row[4:] for row in h_xy_i[:4]], [row[:4] for row in h_xy_i[4:]]),
        ),
    )
    ux_i = qmat_inv(qmat_add(x_nc, qmat_scale((F2, F0), qmat_eye(4))))
    uy_i = qmat_inv(qmat_add(y_nc, qmat_scale((F2, F0), qmat_eye(4))))
    par_sum = qmat_scale((F2, F0), qmat_inv(qmat_add(ux_i, uy_i)))
    t1_wood = qmat_inv(qmat_sub(par_sum, qmat_scale((F4, F0), qmat_eye(4))))
    assert qmat_eq(t1_dir, t1_wood)

    # Exact 2-block decoupling verification on d_E = 2 non-commuting dressed Dual C-U with rational (4c, g, beta) = (5, 1, 1)!
    u0_3 = qmat_cayley_unitary(hx, Fraction(2))
    u1_3 = qmat_cayley_unitary(hy, Fraction(3))
    vb_d = qmat_block2(u0_3, qmat_zero(4, 4), qmat_zero(4, 4), u1_3)
    vb_rot = qmat_mul(qmat_kron(u2_l, qmat_eye(4)), qmat_mul(vb_d, qmat_kron(u2_r, qmat_eye(4))))
    d1_3 = qmat_mul(qmat_scale((Fraction(1, 5), F0), qmat_add(qmat_scale((F2, F0), qmat_eye(4)), hx)), qmat_eye(4))
    d2_3 = qmat_mul(qmat_scale((Fraction(1, 5), F0), qmat_add(qmat_scale((F2, F0), qmat_eye(4)), hy)), qmat_eye(4))
    a1_3 = qmat_sub(qmat_scale((Fraction(5), F0), qmat_eye(4)), qmat_scale((F2, F0), d1_3))
    a2_3 = qmat_sub(qmat_scale((Fraction(5), F0), qmat_eye(4)), qmat_scale((F2, F0), d2_3))
    v_rot = qmat_pt1(vb_rot)
    vd2_r = qmat_mul(v_rot, qmat_mul(qmat_kron(i2, d2_3), qmat_dag(v_rot)))
    vd1_r = qmat_mul(qmat_dag(v_rot), qmat_mul(qmat_kron(i2, d1_3), v_rot))
    m1_r = qmat_add(qmat_kron(i2, a1_3), qmat_sub(vd2_r, qmat_kron(i2, qmat_tr1(vd2_r))))
    m2_r = qmat_add(qmat_kron(i2, a2_3), qmat_sub(vd1_r, qmat_kron(i2, qmat_tr1(vd1_r))))
    h_r = qmat_inv(qmat_block2(m1_r, qmat_scale((-F2, F0), v_rot), qmat_scale((-F2, F0), qmat_dag(v_rot)), m2_r))
    x1_r, y_r, x2_r = [r[:8] for r in h_r[:8]], [r[8:] for r in h_r[:8]], [r[8:] for r in h_r[8:]]
    cr_r = qmat_mul(qmat_pt1(y_r), qmat_dag(vb_rot))
    s_full_r = qmat_add(
        qmat_add(qmat_kron(i2, qmat_tr1(x1_r)), qmat_mul(vb_rot, qmat_mul(qmat_kron(i2, qmat_tr1(x2_r)), qmat_dag(vb_rot)))),
        qmat_scale((FH, F0), qmat_add(cr_r, qmat_dag(cr_r))),
    )
    # Direct 2-block formula using W = U_0 U_1^H!
    w_rel = qmat_mul(u0_3, qmat_dag(u1_3))
    f0_3 = qmat_mul(u0_3, qmat_mul(d2_3, qmat_dag(u0_3)))
    f1_3 = qmat_mul(u1_3, qmat_mul(d2_3, qmat_dag(u1_3)))
    a2_03 = qmat_mul(u0_3, qmat_mul(a2_3, qmat_dag(u0_3)))
    a2_13 = qmat_mul(u1_3, qmat_mul(a2_3, qmat_dag(u1_3)))
    m10_3 = qmat_add(a1_3, qmat_scale((FH, F0), qmat_sub(f0_3, f1_3)))
    m11_3 = qmat_add(a1_3, qmat_scale((FH, F0), qmat_sub(f1_3, f0_3)))
    mt20_3 = qmat_add(a2_03, qmat_scale((FH, F0), qmat_sub(d1_3, qmat_mul(w_rel, qmat_mul(d1_3, qmat_dag(w_rel))))))
    mt21_3 = qmat_add(a2_13, qmat_scale((FH, F0), qmat_sub(d1_3, qmat_mul(qmat_dag(w_rel), qmat_mul(d1_3, w_rel)))))
    h0_b = qmat_inv(qmat_block2(m10_3, qmat_scale((-F2, F0), qmat_eye(4)), qmat_scale((-F2, F0), qmat_eye(4)), mt20_3))
    h1_b = qmat_inv(qmat_block2(m11_3, qmat_scale((-F2, F0), qmat_eye(4)), qmat_scale((-F2, F0), qmat_eye(4)), mt21_3))
    x10_b, yt0_b, xt20_b = [r[:4] for r in h0_b[:4]], [r[4:] for r in h0_b[:4]], [r[4:] for r in h0_b[4:]]
    x11_b, yt1_b, xt21_b = [r[:4] for r in h1_b[:4]], [r[4:] for r in h1_b[:4]], [r[4:] for r in h1_b[4:]]
    s0_b = qmat_scale(
        (FH, F0),
        qmat_add(
            qmat_add(qmat_add(x10_b, xt20_b), qmat_add(yt0_b, qmat_dag(yt0_b))),
            qmat_add(x11_b, qmat_mul(w_rel, qmat_mul(xt21_b, qmat_dag(w_rel)))),
        ),
    )
    s1_b = qmat_scale(
        (FH, F0),
        qmat_add(
            qmat_add(qmat_add(x11_b, xt21_b), qmat_add(yt1_b, qmat_dag(yt1_b))),
            qmat_add(x10_b, qmat_mul(qmat_dag(w_rel), qmat_mul(xt20_b, w_rel))),
        ),
    )
    ul_i4 = qmat_kron(u2_l, qmat_eye(4))
    assert qmat_eq(s_full_r, qmat_mul(ul_i4, qmat_mul(qmat_block2(s0_b, qmat_zero(4, 4), qmat_zero(4, 4), s1_b), qmat_dag(ul_i4))))

    # 3B. Explicit non-negative conic Woodbury-Secant closure at beta = 17/20
    beta_ws = Fraction(17, 20)
    m_1345 = check_woodbury_secant_conic(Fraction(1345, 1000), beta_ws, ctx, True)
    m_1347 = check_woodbury_secant_conic(Fraction(1347, 1000), beta_ws, ctx, True)
    m_ctrl = check_woodbury_secant_conic(Fraction(1348, 1000), beta_ws, ctx, False)
    assert m_1345[0] > F0 and m_1347[0] > F0 and m_ctrl[1] < F0

    # 3C. Concrete non-commuting d_E = 2 Q[i] Dual C-U witness:
    #     ||U_0 - U_1|| = 2, [D_1, D_2] != 0, lam_max(I x D_1 + V_B(I x D_2)V_B^H) = 33/20 = 1.65 > 1.59,
    #     yet D_1 + Phi_1(D_2) <= 1345/1000 I_4 and D_2 + Phi_2(D_1) <= 1345/1000 I_4!
    u0_w3 = qmat_eye(4)
    u1_w3 = qmat_zero(4, 4)
    u1_w3[0][2] = (-F1, F0)
    u1_w3[1][3] = QI_ONE
    u1_w3[2][0] = QI_ONE
    u1_w3[3][1] = QI_ONE
    assert qmat_eq(qmat_mul(u1_w3, qmat_dag(u1_w3)), qmat_eye(4))
    du_w3 = qmat_sub(u0_w3, u1_w3)
    ok_du3, _, z_du3 = qmat_ldlh_psd(qmat_sub(qmat_scale((F4, F0), qmat_eye(4)), qmat_mul(du_w3, qmat_dag(du_w3))))
    assert ok_du3 and z_du3 >= 1
    # Non-commuting 2x2 block on {1, 3} via u2_l
    diag_35 = [[(Fraction(3, 5), F0), QI_ZERO], [QI_ZERO, QI_ZERO]]
    blk1_w3 = qmat_mul(u2_l, qmat_mul(diag_35, qmat_dag(u2_l)))
    d1_w3 = qmat_zero(4, 4)
    d1_w3[0][0] = QI_ONE
    d2_w3 = qmat_zero(4, 4)
    d2_w3[0][0] = (Fraction(13, 20), F0)
    d2_w3[1][1] = (Fraction(3, 5), F0)
    for a_i, r_i in enumerate((1, 3)):
        for b_i, c_i in enumerate((1, 3)):
            d1_w3[r_i][c_i] = blk1_w3[a_i][b_i]
    assert not qmat_eq(qmat_mul(d1_w3, d2_w3), qmat_mul(d2_w3, d1_w3))
    vb_w3 = qmat_block2(u0_w3, qmat_zero(4, 4), qmat_zero(4, 4), u1_w3)
    sum_full_w3 = qmat_add(qmat_kron(i2, d1_w3), qmat_mul(vb_w3, qmat_mul(qmat_kron(i2, d2_w3), qmat_dag(vb_w3))))
    # Certify max eig of I x D_1 + V_B(I x D_2)V_B^H is >= 33/20 = 1.65 > 1.59 (fails Theorem 4 & prior 1.57 sum bound!)
    ok_f4, _, _ = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(159, 100), F0), qmat_eye(8)), sum_full_w3))
    assert not ok_f4 and sum_full_w3[0][0] == (Fraction(33, 20), F0)
    # Certify D_1 + Phi_1(D_2) <= 1345/1000 I_4 and D_2 + Phi_2(D_1) <= 1345/1000 I_4 in exact Q[i] LDL^H!
    phi1_d2_w3 = qmat_scale((FH, F0), qmat_add(qmat_mul(u0_w3, qmat_mul(d2_w3, qmat_dag(u0_w3))), qmat_mul(u1_w3, qmat_mul(d2_w3, qmat_dag(u1_w3)))))
    phi2_d1_w3 = qmat_scale((FH, F0), qmat_add(qmat_mul(qmat_dag(u0_w3), qmat_mul(d1_w3, u0_w3)), qmat_mul(qmat_dag(u1_w3), qmat_mul(d1_w3, u1_w3))))
    ok_p1, _, _ = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(1345, 1000), F0), qmat_eye(4)), qmat_add(d1_w3, phi1_d2_w3)))
    ok_p2, _, _ = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(1345, 1000), F0), qmat_eye(4)), qmat_add(d2_w3, phi2_d1_w3)))
    assert ok_p1 and ok_p2

    print("  3A. Exact Q[i] non-commuting Woodbury parallel-sum identity & dressed 2-block S_2n decoupling: EXACT (0)")
    print(f"  3B. Explicit conic NC Dual C-U closure (beta = 17/20, 0 boxes, ZERO ||U_0-U_1|| or commutator bound):")
    print(f"      d_sum = 1345/1000: margin >= +{fmt_f(m_1345[0], 6)} | tight d_sum = 1347/1000: margin >= +{fmt_f(m_1347[0], 6)}")
    print(f"      Sharpness control d_sum = 1348/1000: margin <= {fmt_f(m_ctrl[1], 6, True)} < 0 (FAILS)")
    print("  3C. Concrete d_E = 2 Q[i] non-commuting Dual C-U witness (||U_0-U_1||=2, [D_1,D_2]!=0, full sum = 33/20 > 1.59, avg <= 1345/1000): CLOSED (LDL^H PASS)")


# ---------------------------------------------------------------------------
# Suite 4 (Theorem 4 -- All d_E >= 1): World-Record Sharpening of Universal
# Entangling Non-Commuting Sum-Uncertainty (1.57 -> 159/100 = 1.590)
# ---------------------------------------------------------------------------

def check_entangling_sum_v2(d_sum: Fraction, ctx: dict[str, object]) -> Iv:
    four_ca_iv: Iv = ctx["four_ca_iv"]  # type: ignore[assignment]
    gam_iv: Iv = ctx["gam_iv"]  # type: ignore[assignment]
    inv_g_iv: Iv = ctx["inv_g_iv"]  # type: ignore[assignment]
    a_iv: Iv = ctx["a_min_iv"]  # type: ignore[assignment]
    b_iv = four_ca_iv
    s_iv = iv_sub(iv_mul(iv_const(F2), four_ca_iv), iv_mul(iv_const(F2 * d_sum), gam_iv))
    # c_jen via non-commuting UCP secant: A_1^{-1/2} Phi_1(A_2^{-1}) A_1^{-1/2} <= (2a + b - S) / (a^2 b)
    assert iv_sub(iv_add(a_iv, b_iv), s_iv)[0] > F0
    phi_ub = iv_div(iv_sub(iv_add(iv_mul(iv_const(F2), a_iv), b_iv), s_iv), iv_mul(iv_mul(a_iv, a_iv), b_iv))
    c_jen = iv_sub(iv_const(F1), iv_mul(iv_const(F4), phi_ub))
    assert c_jen[0] > F0
    # Strict 1-line improvement: Q_1 + Q_2 + Q_1 Q_2 + Q_2 Q_1 === (Q_1+Q_2) + (1/2)(Q_1+Q_2)^2 - (1/2)(Q_1-Q_2)^2
    # <= q_max + (1/2) q_max^2 where Q_1 + Q_2 <= (2(a + b) - S) / (a b) =: q_max!
    q_max = iv_div(iv_sub(iv_mul(iv_const(F2), iv_add(a_iv, b_iv)), s_iv), iv_mul(a_iv, b_iv))
    assert q_max[0] > F0
    num = iv_add(q_max, iv_mul(iv_const(FH), iv_mul(q_max, q_max)))
    return iv_sub(inv_g_iv, iv_div(num, c_jen))


def suite4_entangling_sum_record(ctx: dict[str, object]) -> None:
    print("\n=== SUITE 4: THEOREM 4 (UNIVERSAL ENTANGLING NON-COMMUTING SUM-UNCERTAINTY 1.57 -> 159/100, ALL d_E >= 1) ===")
    # 4A. Exact Q[i] verification of Q_1 Q_2 + Q_2 Q_1 === (1/2)(Q_1+Q_2)^2 - (1/2)(Q_1-Q_2)^2 <= (1/2)(Q_1+Q_2)^2
    q1_t = [[(Fraction(1, 3), F0), (F0, Fraction(1, 10))], [(F0, Fraction(-1, 10)), (Fraction(1, 4), F0)]]
    q2_t = [[(Fraction(1, 4), F0), (Fraction(1, 10), F0)], [(Fraction(1, 10), F0), (Fraction(1, 3), F0)]]
    assert not qmat_eq(qmat_mul(q1_t, q2_t), qmat_mul(q2_t, q1_t))
    q_sum = qmat_add(q1_t, q2_t)
    q_diff = qmat_sub(q1_t, q2_t)
    lhs_id = qmat_add(qmat_mul(q1_t, q2_t), qmat_mul(q2_t, q1_t))
    rhs_id = qmat_scale((FH, F0), qmat_sub(qmat_mul(q_sum, q_sum), qmat_mul(q_diff, q_diff)))
    assert qmat_eq(lhs_id, rhs_id)
    # Verify strict improvement over prior 1.57 sum bound's Q_1^2 + Q_2^2 by (Q_1 - Q_2)^2 > 0!
    imp_mat = qmat_sub(qmat_add(qmat_mul(q1_t, q1_t), qmat_mul(q2_t, q2_t)), qmat_scale((FH, F0), qmat_mul(q_sum, q_sum)))
    assert qmat_eq(imp_mat, qmat_scale((FH, F0), qmat_mul(q_diff, q_diff)))
    ok_imp, p_imp, _ = qmat_ldlh_psd(imp_mat)
    assert ok_imp and p_imp == 2

    # 4B. Exact outward Fraction certification across 3/2, 157/100, 158/100, 159/100 + ctrl 1591/1000
    m_150 = check_entangling_sum_v2(Fraction(3, 2), ctx)
    m_157 = check_entangling_sum_v2(Fraction(157, 100), ctx)
    m_158 = check_entangling_sum_v2(Fraction(158, 100), ctx)
    m_159 = check_entangling_sum_v2(Fraction(159, 100), ctx)
    m_ct = check_entangling_sum_v2(Fraction(1591, 1000), ctx)
    assert m_150[0] > F0 and m_157[0] > F0 and m_158[0] > F0 and m_159[0] > F0 and m_ct[1] < F0

    # 4C. Concrete PHYSICAL d_E = 2 Q[i] full-Schmidt-rank entangling witness strictly inside (157/100, 159/100]!
    #     t = 8/9 => c = 17/145, s = 144/145 (17^2 + 144^2 = 145^2 exact Pythagorean triple!)
    c_p, s_p = Fraction(17, 145), Fraction(144, 145)
    assert c_p * c_p + s_p * s_p == F1
    v1_4 = qmat_eye(8)
    v1_4[1][1] = (c_p, F0)
    v1_4[1][4] = (F0, s_p)
    v1_4[4][1] = (F0, s_p)
    v1_4[4][4] = (c_p, F0)
    v1_4[3][3] = (Fraction(3, 5), F0)
    v1_4[3][5] = (Fraction(4, 5), F0)
    v1_4[5][3] = (Fraction(-4, 5), F0)
    v1_4[5][5] = (Fraction(3, 5), F0)
    v1_4[6][6] = QI_ZERO
    v1_4[7][7] = QI_ZERO
    v1_4[6][7] = QI_ONE
    v1_4[7][6] = QI_ONE

    v2_4 = qmat_eye(8)
    v2_4[0][0] = (c_p, F0)
    v2_4[0][4] = (F0, s_p)
    v2_4[4][0] = (F0, s_p)
    v2_4[4][4] = (c_p, F0)
    v2_4[2][2] = (Fraction(3, 5), F0)
    v2_4[2][6] = (Fraction(4, 5), F0)
    v2_4[6][2] = (Fraction(-4, 5), F0)
    v2_4[6][6] = (Fraction(3, 5), F0)
    v2_4[3][3] = QI_ZERO
    v2_4[7][7] = QI_ZERO
    v2_4[3][7] = QI_I
    v2_4[7][3] = QI_I

    assert qmat_eq(qmat_mul(v1_4, qmat_dag(v1_4)), qmat_eye(8))
    assert qmat_eq(qmat_mul(v2_4, qmat_dag(v2_4)), qmat_eye(8))
    b4 = qmat_extract_bob(v1_4, v2_4, 2)
    # Certify ||D_1|| == ||D_2|| == 1, [D_1, D_2] != 0, and full Schmidt rank 4 of V_B across C^2 x C^4!
    ok_d1_4, _, z_d1_4 = qmat_ldlh_psd(qmat_sub(qmat_eye(4), b4["D1"]))
    ok_d2_4, _, z_d2_4 = qmat_ldlh_psd(qmat_sub(qmat_eye(4), b4["D2"]))
    assert ok_d1_4 and z_d1_4 >= 1 and ok_d2_4 and z_d2_4 >= 1
    assert not qmat_eq(qmat_mul(b4["D1"], b4["D2"]), qmat_mul(b4["D2"], b4["D1"]))
    # Reshape V_B into 4 x 16 operator-Schmidt matrix (rows (q0', q0), cols (b', b)) and verify rank == 4!
    sch_mat = qmat_zero(4, 16)
    for r_q in range(2):
        for c_q in range(2):
            for i in range(4):
                for j in range(4):
                    sch_mat[r_q * 2 + c_q][i * 4 + j] = b4["VB"][r_q * 4 + i][c_q * 4 + j]
    assert qmat_rank_qi(sch_mat) == 4
    # Certify lambda_max(I_2 x D_1 + V_B(I_2 x D_2)V_B^H) STRICTLY in (157/100, 159/100]!
    sum_op4 = qmat_add(qmat_kron(qmat_eye(2), b4["D1"]), qmat_mul(b4["VB"], qmat_mul(qmat_kron(qmat_eye(2), b4["D2"]), qmat_dag(b4["VB"]))))
    ok_157, _, _ = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(157, 100), F0), qmat_eye(8)), sum_op4))
    ok_159, p_159, z_159 = qmat_ldlh_psd(qmat_sub(qmat_scale((Fraction(159, 100), F0), qmat_eye(8)), sum_op4))
    assert not ok_157 and ok_159 and p_159 == 8 and z_159 == 0

    print("  4A. Exact Q[i] operator identity Q_1 Q_2 + Q_2 Q_1 === (1/2)(Q_1+Q_2)^2 - (1/2)(Q_1-Q_2)^2: EXACT (0)")
    print(f"  4B. Universal entangling sum-uncertainty margins (all d_E >= 1, 0 boxes):")
    print(f"      3/2: >= +{fmt_f(m_150[0], 6)} | 157/100: >= +{fmt_f(m_157[0], 6)} | 158/100: >= +{fmt_f(m_158[0], 6)} | 159/100: >= +{fmt_f(m_159[0], 6)}")
    print(f"      Sharpness control 1591/1000: <= {fmt_f(m_ct[1], 6, True)} < 0 (FAILS)")
    print("  4C. Physical d_E = 2 Q[i] full-Schmidt-rank (4) witness (||D_1||=||D_2||=1, [D_1,D_2]!=0, sum in (1.57, 1.59]): CLOSED BY THM 4 (OUTSIDE 1.57 SUM BOUND!)")


def main() -> None:
    print("PC-90170: Universal 1.590 Entangling Sum-Uncertainty & Non-Commuting Dual C-U Zero-Float Verifier (PC-90170 REMAINS OPEN)")
    ctx = suite0_isolate_and_selftest()
    suite2_dual_cu_block_column_coupling(ctx)
    suite3_woodbury_nc_dual_cu(ctx)
    suite4_entangling_sum_record(ctx)
    print("\nALL 4 ZERO-FLOAT SUITES (SUITES 0, 2, 3, 4) PASSED WITH ZERO FLOATS, ZERO BOXES, ZERO SDP, ZERO SCIPY.")


if __name__ == "__main__":
    main()
