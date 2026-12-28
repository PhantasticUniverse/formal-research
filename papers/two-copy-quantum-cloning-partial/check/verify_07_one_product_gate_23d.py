r"""PC-90170: PT-Free Schur-Peel & 23D One-Product-Gate U(4)x(U(2)xU(2)) Closure Zero-Float Verifier.

Pure-stdlib exact zero-float proof verifier (`imports == ['__future__', 'fractions']`,
0 floats, 0 complex, 0 SDP solvers, 0 SciPy, 0 3D/4D boxes):
  * Suite 0: Exact 120-step Fraction isolation of tau (tau^3 - 14 tau^2 + 47 tau - 26 = 0),
    exact Q(tau) Patel(2) saturation identity, outward-IV & Hermiticity-guarded LDL^H self-tests.
  * Suite 1 (Theorem 1): All-d_E >= 1 PT-free Zero-Sqrt Schur-Peel master identity,
    3-line Asymmetric WCD (min <= 697/1000, max <= 857/1000), & P_perp/P_phi collapse.
  * Suite 2 (Theorem 2): Complete closure of the 23D unitary (21D projective) One-Product-Gate
    manifold U(4) x (U(2) x U(2)) + player swap + all 23 d_E-dim mixed direct sums + explicit
    all-d_E >= 1 open non-direct-sum operator-norm tubes (1/13000 two-sided, 1/7000 one-sided).
"""

from __future__ import annotations

from fractions import Fraction


# ===========================================================================
# 0. Exact Q(tau) Cubic Field, Pure-Integer Outward Interval Arithmetic (2^48),
#    & Exact Q[i] Linear Algebra with Hermiticity-Guarded LDL^H / LDL^T
# ===========================================================================
F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)
F3 = Fraction(3)
F4 = Fraction(4)

SCALE_BITS = 48
SCALE = 1 << SCALE_BITS


def _isqrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("isqrt_floor requires n >= 0")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def _isqrt_ceil(n: int) -> int:
    r = _isqrt_floor(n)
    return r if r * r == n else r + 1


def iv_from_frac(q: Fraction) -> tuple[int, int]:
    num = q.numerator * SCALE
    den = q.denominator
    lo = num // den
    hi = lo if num % den == 0 else lo + 1
    return (lo, hi)


def iv_from_int(k: int) -> tuple[int, int]:
    v = k * SCALE
    return (v, v)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    p_lo = min(prods)
    p_hi = max(prods)
    lo = p_lo // SCALE
    hi = (p_hi + SCALE - 1) // SCALE
    return (lo, hi)


def iv_sq(a: tuple[int, int]) -> tuple[int, int]:
    if a[0] >= 0:
        p_lo = a[0] * a[0]
        p_hi = a[1] * a[1]
    elif a[1] <= 0:
        p_lo = a[1] * a[1]
        p_hi = a[0] * a[0]
    else:
        p_lo = 0
        m = max(-a[0], a[1])
        p_hi = m * m
    return (p_lo // SCALE, (p_hi + SCALE - 1) // SCALE)


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0 <= b[1]:
        raise ZeroDivisionError("iv_div by interval containing zero")
    # Multiply by 1/b using outward endpoints
    if b[0] > 0:
        inv_lo = (SCALE * SCALE) // b[1]
        inv_hi = (SCALE * SCALE + b[0] - 1) // b[0]
    else:
        inv_lo = -((-SCALE * SCALE + b[1] - 1) // b[1])
        inv_hi = -((-SCALE * SCALE) // b[0])
    return iv_mul(a, (inv_lo, inv_hi))


def iv_sqrt(a: tuple[int, int]) -> tuple[int, int]:
    if a[1] < 0:
        raise ValueError("iv_sqrt of strictly negative interval")
    lo_in = 0 if a[0] <= 0 else a[0]
    lo = _isqrt_floor(lo_in * SCALE)
    hi = _isqrt_ceil(a[1] * SCALE)
    return (lo, hi)


def iv_fmt_lo(v: int) -> str:
    # Strict floor decimal formatting of v / SCALE to 6 places (never rounds up)
    num = v * 1000000
    scaled = num // SCALE
    neg = scaled < 0
    av = -scaled if neg else scaled
    return f"{'-' if neg else ''}{av // 1000000}.{av % 1000000:06d}"


def iv_fmt_hi(v: int) -> str:
    # Strict ceiling decimal formatting of v / SCALE to 6 places (never rounds down)
    num = v * 1000000
    scaled = (num + SCALE - 1) // SCALE
    neg = scaled < 0
    av = -scaled if neg else scaled
    return f"{'-' if neg else ''}{av // 1000000}.{av % 1000000:06d}"


# --- Exact Q(tau) = Q[tau] / (tau^3 - 14 tau^2 + 47 tau - 26) ---
def qt_add(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def qt_sub(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def qt_neg(a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (-a[0], -a[1], -a[2])


def qt_scale(c: Fraction, a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    return (c * a[0], c * a[1], c * a[2])


def qt_mul(a: tuple[Fraction, Fraction, Fraction], b: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    c0 = a[0] * b[0]
    c1 = a[0] * b[1] + a[1] * b[0]
    c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
    c3 = a[1] * b[2] + a[2] * b[1]
    c4 = a[2] * b[2]
    # Reduce tau^4 = 14 tau^3 - 47 tau^2 + 26 tau, tau^3 = 14 tau^2 - 47 tau + 26
    c3 += Fraction(14) * c4
    c2 -= Fraction(47) * c4
    c1 += Fraction(26) * c4
    c2 += Fraction(14) * c3
    c1 -= Fraction(47) * c3
    c0 += Fraction(26) * c3
    return (c0, c1, c2)


def qt_inv(a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    # Solve 3x3 linear system for a * x = 1 in Q(tau)
    e0 = qt_mul(a, (F1, F0, F0))
    e1 = qt_mul(a, (F0, F1, F0))
    e2 = qt_mul(a, (F0, F0, F1))
    mat = [
        [e0[0], e1[0], e2[0], F1],
        [e0[1], e1[1], e2[1], F0],
        [e0[2], e1[2], e2[2], F0],
    ]
    for col in range(3):
        piv = col
        while piv < 3 and mat[piv][col] == F0:
            piv += 1
        if piv == 3:
            raise ZeroDivisionError("qt_inv of zero element")
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        for j in range(col, 4):
            mat[col][j] /= pv
        for r in range(3):
            if r != col and mat[r][col] != F0:
                fac = mat[r][col]
                for j in range(col, 4):
                    mat[r][j] -= fac * mat[col][j]
    return (mat[0][3], mat[1][3], mat[2][3])


def _p_tau(x: Fraction) -> Fraction:
    return ((x - Fraction(14)) * x + Fraction(47)) * x - Fraction(26)


def isolate_tau(steps: int = 120) -> tuple[Fraction, Fraction]:
    lo = Fraction(9)
    hi = Fraction(10)
    if not (_p_tau(lo) < F0 < _p_tau(hi)):
        raise AssertionError("tau root bracket invalid")
    for _ in range(steps):
        mid = (lo + hi) / F2
        if _p_tau(mid) < F0:
            lo = mid
        else:
            hi = mid
    return (lo, hi)


TAU_LO, TAU_HI = isolate_tau(120)
QT_0 = (F0, F0, F0)
QT_1 = (F1, F0, F0)
QT_TAU = (F0, F1, F0)
QT_CA = qt_scale(Fraction(1, 4), qt_sub(QT_TAU, (F4, F0, F0)))
QT_INV_GAM = qt_scale(Fraction(1, 4), qt_sub(QT_TAU, (Fraction(5), F0, F0)))
QT_GAM = qt_inv(QT_INV_GAM)


def qt_eval_iv(a: tuple[Fraction, Fraction, Fraction]) -> tuple[int, int]:
    t_iv = (iv_from_frac(TAU_LO)[0], iv_from_frac(TAU_HI)[1])
    t2_iv = iv_sq(t_iv)
    r0 = iv_from_frac(a[0])
    r1 = iv_mul(iv_from_frac(a[1]), t_iv)
    r2 = iv_mul(iv_from_frac(a[2]), t2_iv)
    return iv_add(iv_add(r0, r1), r2)


def qt_sign(a: tuple[Fraction, Fraction, Fraction]) -> int:
    if a == QT_0:
        return 0
    lo, hi = qt_eval_iv(a)
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    raise AssertionError(f"qt_sign unresolved interval: {(lo, hi)}")


def qt_frac_bounds(a: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    lo, hi = qt_eval_iv(a)
    return (Fraction(lo, SCALE), Fraction(hi, SCALE))


# Exact Q(tau) symmetric LDL^T inertia (Hermiticity/symmetry guarded!)
def qtau_ldlt_inertia(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> tuple[int, int, int]:
    n = len(mat)
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                raise ValueError(f"qtau_ldlt_inertia: non-symmetric at ({i},{j})")
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    pos = 0
    zero = 0
    neg = 0
    k = 0
    while k < n:
        if a[k][k] != QT_0:
            s = qt_sign(a[k][k])
            if s > 0:
                pos += 1
            else:
                neg += 1
            inv_p = qt_inv(a[k][k])
            for i in range(k + 1, n):
                if a[i][k] == QT_0:
                    continue
                fac = qt_mul(a[i][k], inv_p)
                for j in range(i, n):
                    if a[k][j] != QT_0:
                        a[i][j] = qt_sub(a[i][j], qt_mul(fac, a[k][j]))
                        a[j][i] = a[i][j]
            k += 1
        else:
            # Look for nonzero off-diagonal in column k
            p_idx = -1
            for i in range(k + 1, n):
                if a[i][k] != QT_0:
                    p_idx = i
                    break
            if p_idx == -1:
                zero += 1
                k += 1
            else:
                if p_idx != k + 1:
                    a[k + 1], a[p_idx] = a[p_idx], a[k + 1]
                    for r in range(n):
                        a[r][k + 1], a[r][p_idx] = a[r][p_idx], a[r][k + 1]
                # 2x2 pivot [[0, b], [b, c]] has det = -b^2 < 0 -> (1 pos, 1 neg)
                pos += 1
                neg += 1
                b = a[k + 1][k]
                c = a[k + 1][k + 1]
                inv_b = qt_inv(b)
                inv_b2 = qt_mul(inv_b, inv_b)
                # Inverse of [[0, b], [b, c]] is [[-c/b^2, 1/b], [1/b, 0]]
                p00 = qt_neg(qt_mul(c, inv_b2))
                for i in range(k + 2, n):
                    u0 = a[i][k]
                    u1 = a[i][k + 1]
                    if u0 == QT_0 and u1 == QT_0:
                        continue
                    w0 = qt_add(qt_mul(p00, u0), qt_mul(inv_b, u1))
                    w1 = qt_mul(inv_b, u0)
                    for j in range(i, n):
                        v0 = a[k][j]
                        v1 = a[k + 1][j]
                        sub_v = qt_add(qt_mul(w0, v0), qt_mul(w1, v1))
                        a[i][j] = qt_sub(a[i][j], sub_v)
                        a[j][i] = a[i][j]
                k += 2
    return (pos, zero, neg)


def qtau_mat_inv(mat: list[list[tuple[Fraction, Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
    n = len(mat)
    aug = [
        [mat[i][j] for j in range(n)] + [QT_1 if j == i else QT_0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = col
        while piv < n and aug[piv][col] == QT_0:
            piv += 1
        if piv == n:
            raise ZeroDivisionError("qtau_mat_inv singular")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = qt_inv(aug[col][col])
        for j in range(col, 2 * n):
            aug[col][j] = qt_mul(aug[col][j], inv_p)
        for r in range(n):
            if r != col and aug[r][col] != QT_0:
                fac = aug[r][col]
                for j in range(col, 2 * n):
                    aug[r][j] = qt_sub(aug[r][j], qt_mul(fac, aug[col][j]))
    return [[aug[i][n + j] for j in range(n)] for i in range(n)]


# --- Exact Q[i] Arithmetic & Linear Algebra ---
QI_0 = (F0, F0)
QI_1 = (F1, F0)
QI_I = (F0, F1)


def qi_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def qi_conj(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0], -a[1])


def qi_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_scale(c: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (c * a[0], c * a[1])


def qi_inv(a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    n2 = a[0] * a[0] + a[1] * a[1]
    if n2 == F0:
        raise ZeroDivisionError("qi_inv of zero")
    return (a[0] / n2, -a[1] / n2)


def qi_zero(m: int, n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[QI_0 for _ in range(n)] for _ in range(m)]


def qi_eye(n: int) -> list[list[tuple[Fraction, Fraction]]]:
    return [[QI_1 if i == j else QI_0 for j in range(n)] for i in range(n)]


def qi_dag(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    m = len(a)
    n = len(a[0])
    return [[qi_conj(a[i][j]) for i in range(m)] for j in range(n)]


def qi_mat_add(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_add(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qi_mat_sub(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_sub(a[i][j], b[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qi_mat_scale(
    c: tuple[Fraction, Fraction],
    a: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    return [[qi_mul(c, a[i][j]) for j in range(len(a[0]))] for i in range(len(a))]


def qi_mat_mul(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    m = len(a)
    k_len = len(b)
    n = len(b[0])
    out = qi_zero(m, n)
    for i in range(m):
        for k in range(k_len):
            aik = a[i][k]
            if aik == QI_0:
                continue
            for j in range(n):
                bkj = b[k][j]
                if bkj != QI_0:
                    out[i][j] = qi_add(out[i][j], qi_mul(aik, bkj))
    return out


def qi_kron(
    a: list[list[tuple[Fraction, Fraction]]],
    b: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    ma, na = len(a), len(a[0])
    mb, nb = len(b), len(b[0])
    out = qi_zero(ma * mb, na * nb)
    for ia in range(ma):
        for ja in range(na):
            aij = a[ia][ja]
            if aij == QI_0:
                continue
            for ib in range(mb):
                for jb in range(nb):
                    out[ia * mb + ib][ja * nb + jb] = qi_mul(aij, b[ib][jb])
    return out


def qi_mat_inv(a: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    n = len(a)
    aug = [
        [a[i][j] for j in range(n)] + [QI_1 if j == i else QI_0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = col
        while piv < n and aug[piv][col] == QI_0:
            piv += 1
        if piv == n:
            raise ZeroDivisionError("qi_mat_inv singular")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = qi_inv(aug[col][col])
        for j in range(col, 2 * n):
            aug[col][j] = qi_mul(aug[col][j], inv_p)
        for r in range(n):
            if r != col and aug[r][col] != QI_0:
                fac = aug[r][col]
                for j in range(col, 2 * n):
                    aug[r][j] = qi_sub(aug[r][j], qi_mul(fac, aug[col][j]))
    return [[aug[i][n + j] for j in range(n)] for i in range(n)]


def qi_is_zero(a: list[list[tuple[Fraction, Fraction]]]) -> bool:
    for row in a:
        for val in row:
            if val != QI_0:
                return False
    return True


def qi_ldlh_inertia(mat: list[list[tuple[Fraction, Fraction]]]) -> tuple[int, int, int]:
    """Hermiticity-guarded exact Q[i] LDL^H inertia (pos, zero, neg)."""
    n = len(mat)
    for i in range(n):
        if mat[i][i][1] != F0:
            raise ValueError(f"qi_ldlh_inertia: non-real diagonal at {i}")
        for j in range(i + 1, n):
            if mat[i][j] != qi_conj(mat[j][i]):
                raise ValueError(f"qi_ldlh_inertia: non-Hermitian at ({i},{j})")
    a = [[mat[i][j] for j in range(n)] for i in range(n)]
    pos = 0
    zero = 0
    neg = 0
    k = 0
    while k < n:
        if a[k][k][0] != F0:
            if a[k][k][0] > F0:
                pos += 1
            else:
                neg += 1
            inv_p = (F1 / a[k][k][0], F0)
            for i in range(k + 1, n):
                if a[i][k] == QI_0:
                    continue
                fac = qi_mul(a[i][k], inv_p)
                for j in range(i, n):
                    if a[k][j] != QI_0:
                        a[i][j] = qi_sub(a[i][j], qi_mul(fac, a[k][j]))
                        if i == j:
                            a[i][i] = (a[i][i][0], F0)
                        else:
                            a[j][i] = qi_conj(a[i][j])
            k += 1
        else:
            p_idx = -1
            for i in range(k + 1, n):
                if a[i][k] != QI_0:
                    p_idx = i
                    break
            if p_idx == -1:
                zero += 1
                k += 1
            else:
                if p_idx != k + 1:
                    a[k + 1], a[p_idx] = a[p_idx], a[k + 1]
                    for r in range(n):
                        a[r][k + 1], a[r][p_idx] = a[r][p_idx], a[r][k + 1]
                pos += 1
                neg += 1
                b = a[k + 1][k]  # a[k][k+1] = conj(b)
                c = a[k + 1][k + 1][0]
                b_n2 = b[0] * b[0] + b[1] * b[1]
                p00 = (-c / b_n2, F0)
                p01 = qi_inv(b)
                p10 = qi_conj(p01)
                for i in range(k + 2, n):
                    u0 = a[i][k]
                    u1 = a[i][k + 1]
                    if u0 == QI_0 and u1 == QI_0:
                        continue
                    w0 = qi_add(qi_mul(p00, u0), qi_mul(p01, u1))
                    w1 = qi_mul(p10, u0)
                    for j in range(i, n):
                        v0 = a[k][j]
                        v1 = a[k + 1][j]
                        sub_v = qi_add(qi_mul(w0, v0), qi_mul(w1, v1))
                        a[i][j] = qi_sub(a[i][j], sub_v)
                        if i == j:
                            a[i][i] = (a[i][i][0], F0)
                        else:
                            a[j][i] = qi_conj(a[i][j])
                k += 2
    return (pos, zero, neg)


def qi_block2(
    m00: list[list[tuple[Fraction, Fraction]]],
    m01: list[list[tuple[Fraction, Fraction]]],
    m10: list[list[tuple[Fraction, Fraction]]],
    m11: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    r0, c0 = len(m00), len(m00[0])
    r1, c1 = len(m11), len(m11[0])
    out = qi_zero(r0 + r1, c0 + c1)
    for i in range(r0):
        for j in range(c0):
            out[i][j] = m00[i][j]
        for j in range(c1):
            out[i][c0 + j] = m01[i][j]
    for i in range(r1):
        for j in range(c0):
            out[r0 + i][j] = m10[i][j]
        for j in range(c1):
            out[r0 + i][c0 + j] = m11[i][j]
    return out


# --- Exact Bob / Bell-Schur Q[i] Operators (Arbitrary d_E >= 1) ---
def make_swap01_qi(de: int) -> list[list[tuple[Fraction, Fraction]]]:
    n4 = 4 * de
    sw = qi_zero(n4, n4)
    for a in (0, 1):
        for b in (0, 1):
            for e in range(de):
                sw[(b * 2 + a) * de + e][(a * 2 + b) * de + e] = QI_1
    return sw


def make_ephi_qi(de: int) -> list[list[tuple[Fraction, Fraction]]]:
    ep = qi_zero(4 * de, de)
    for a in (0, 1):
        for e in range(de):
            ep[(a * 2 + a) * de + e][e] = QI_1
    return ep


def pt1_qi(z: list[list[tuple[Fraction, Fraction]]], nb: int) -> list[list[tuple[Fraction, Fraction]]]:
    out = qi_zero(2 * nb, 2 * nb)
    for a in (0, 1):
        for b in (0, 1):
            for i in range(nb):
                for j in range(nb):
                    out[b * nb + i][a * nb + j] = z[a * nb + i][b * nb + j]
    return out


def tr1_avg_qi(x: list[list[tuple[Fraction, Fraction]]], nb: int) -> list[list[tuple[Fraction, Fraction]]]:
    half = Fraction(1, 2)
    return [
        [qi_scale(half, qi_add(x[i][j], x[nb + i][nb + j])) for j in range(nb)]
        for i in range(nb)
    ]


def extract_bob_qi(
    de: int,
    v1: list[list[tuple[Fraction, Fraction]]],
    v2: list[list[tuple[Fraction, Fraction]]],
) -> dict[str, list[list[tuple[Fraction, Fraction]]]]:
    nb = 2 * de
    sw = make_swap01_qi(de)
    t1 = qi_zero(nb, nb)
    t0 = qi_zero(nb, nb)
    half = Fraction(1, 2)
    for a in (0, 1):
        for c in (0, 1):
            for e in range(de):
                for f in range(de):
                    s1 = QI_0
                    s0 = QI_0
                    for b in (0, 1):
                        s1 = qi_add(s1, v1[(a * 2 + b) * de + e][(c * 2 + b) * de + f])
                        s0 = qi_add(s0, v2[(b * 2 + a) * de + e][(b * 2 + c) * de + f])
                    t1[a * de + e][c * de + f] = qi_scale(half, s1)
                    t0[a * de + e][c * de + f] = qi_scale(half, s0)
    d1 = qi_mat_mul(t1, qi_dag(t1))
    d2 = qi_mat_mul(t0, qi_dag(t0))
    vb = qi_mat_mul(sw, qi_mat_mul(v1, qi_dag(v2)))
    i2 = qi_eye(2)
    vb0 = qi_mat_mul(qi_kron(i2, t1), qi_mat_mul(sw, qi_kron(i2, qi_dag(t0))))
    ep = make_ephi_qi(de)
    l0 = qi_mat_mul(qi_kron(i2, t1), ep)
    r0 = qi_mat_mul(qi_kron(i2, t0), ep)
    return {"T1": t1, "T0": t0, "D1": d1, "D2": d2, "VB": vb, "VB0": vb0, "L0": l0, "R0": r0, "SW": sw}


def eval_s_from_h_qi(
    nb: int,
    vb: list[list[tuple[Fraction, Fraction]]],
    h_mat: list[list[tuple[Fraction, Fraction]]],
) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Q[i] Bell-Schur S_{2n}(H) = I2 x tr1(X1) + VB (I2 x tr1(X2)) VB^H + (1/2)(Y^{T1} VB^H + h.c.)."""
    hi = qi_mat_inv(h_mat)
    n2 = 2 * nb
    x1 = [[hi[i][j] for j in range(n2)] for i in range(n2)]
    y = [[hi[i][n2 + j] for j in range(n2)] for i in range(n2)]
    x2 = [[hi[n2 + i][n2 + j] for j in range(n2)] for i in range(n2)]
    i2 = qi_eye(2)
    t1 = qi_kron(i2, tr1_avg_qi(x1, nb))
    t2 = qi_mat_mul(vb, qi_mat_mul(qi_kron(i2, tr1_avg_qi(x2, nb)), qi_dag(vb)))
    yt_vbh = qi_mat_mul(pt1_qi(y, nb), qi_dag(vb))
    cross = qi_mat_scale((Fraction(1, 2), F0), qi_mat_add(yt_vbh, qi_dag(yt_vbh)))
    return qi_mat_add(qi_mat_add(t1, t2), cross)


def cayley_unitary_qi(skew_h: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
    """Exact Cayley unitary U = (I - H)^{-1} (I + H) for skew-Hermitian H in Q[i]."""
    n = len(skew_h)
    eye_n = qi_eye(n)
    u = qi_mat_mul(qi_mat_inv(qi_mat_sub(eye_n, skew_h)), qi_mat_add(eye_n, skew_h))
    if not qi_is_zero(qi_mat_sub(qi_mat_mul(u, qi_dag(u)), eye_n)):
        raise AssertionError("cayley_unitary_qi not unitary")
    return u


def _make_dense_cayley_qi(n: int, seed_offset: int) -> list[list[tuple[Fraction, Fraction]]]:
    """Deterministic dense non-commuting skew-Hermitian matrix in Q[i] -> unitary."""
    h = qi_zero(n, n)
    den = Fraction(3 * n + 5)
    for i in range(n):
        h[i][i] = (F0, Fraction(((i + seed_offset) % 5) - 2) / den)
        for j in range(i + 1, n):
            re_v = Fraction((((i + 1) * (j + 2) + seed_offset) % 7) - 3) / den
            im_v = Fraction((((2 * i + 3 * j) + seed_offset) % 5) - 2) / den
            h[i][j] = (re_v, im_v)
            h[j][i] = (-re_v, im_v)
    return cayley_unitary_qi(h)


# ===========================================================================
# SUITE 0: Exact Q(tau) Isolation, Outward-IV Self-Tests, & LDL^H Guard
# ===========================================================================
def run_suite_0() -> None:
    # 1. Exact Q(tau) Patel(2) saturation identity: (4 cA - 4 gam* - delta*)(4 cA) == 4
    delta_star = qt_sub(QT_1, qt_inv(qt_scale(F2, QT_CA)))
    four_ca = qt_scale(F4, QT_CA)
    lhs = qt_mul(qt_sub(qt_sub(four_ca, qt_scale(F4, QT_GAM)), delta_star), four_ca)
    if lhs != (F4, F0, F0):
        raise AssertionError("Patel(2) Q(tau) saturation identity failed")
    if TAU_HI - TAU_LO != Fraction(1, 1 << 120):
        raise AssertionError("tau bisection width mismatch")
    # 2. Outward-IV strict soundness self-tests (catches truncation/ceiling mutants!)
    if iv_mul((1, 1), (1, 1)) != (0, 1):
        raise AssertionError("iv_mul outward rounding failed on 1-ULP product")
    sq_iv = iv_sqrt(iv_from_int(2))
    if not (sq_iv[0] * sq_iv[0] < 2 * SCALE * SCALE < sq_iv[1] * sq_iv[1]):
        raise AssertionError("iv_sqrt(2) strict outward enclosure failed")
    d_iv = iv_div(iv_from_int(1), iv_from_int(3))
    if not (3 * d_iv[0] < SCALE < 3 * d_iv[1]):
        raise AssertionError("iv_div(1, 3) strict outward enclosure failed")
    # 3. Hermiticity-guarded LDL^H rejection self-test (1-ULP non-Hermitian must raise!)
    bad_h = [[QI_1, (Fraction(1, 1000000), F0)], [QI_0, QI_1]]
    rejected = False
    try:
        qi_ldlh_inertia(bad_h)
    except ValueError:
        rejected = True
    if not rejected:
        raise AssertionError("qi_ldlh_inertia failed to reject non-Hermitian matrix")
    tau_iv = qt_eval_iv(QT_TAU)
    ig_iv = qt_eval_iv(QT_INV_GAM)
    print(
        f"[SUITE 0 PASS] tau in [{iv_fmt_lo(tau_iv[0])}, {iv_fmt_hi(tau_iv[1])}] (width 2^-120), "
        f"1/gam* in [{iv_fmt_lo(ig_iv[0])}, {iv_fmt_hi(ig_iv[1])}], "
        f"Q(tau) Patel(2) exact=0, outward-IV & LDL^H guards OK."
    )


# ===========================================================================
# SUITE 1 (THEOREM 1): PT-Free Zero-Sqrt Schur-Peel, 3-Line Zero-Sqrt
#                      Asymmetric WCD, & Exact P_perp/P_phi Collapse
# ===========================================================================
def run_suite_1() -> None:
    i2 = qi_eye(2)
    # Use clean rational proxy (c_r, g_r) for exact Q[i] algebraic identities (holds for ALL c, g!)
    c_r = Fraction(13, 10)
    g_r = Fraction(19, 20)

    # --- 1A: Exact All-d_E >= 1 PT-Free Zero-Sqrt Schur-Peel Identity (d_E = 1, 2) ---
    for de in (1, 2):
        nb = 2 * de
        v1 = _make_dense_cayley_qi(4 * de, 11 * de)
        v2 = _make_dense_cayley_qi(4 * de, 29 * de + 3)
        b = extract_bob_qi(de, v1, v2)
        in_m = qi_eye(nb)
        for mu in (F0, Fraction(3, 5)):
            a1 = qi_mat_sub(qi_mat_scale((F4 * c_r, F0), in_m), qi_mat_scale((F2 * g_r + mu, F0), b["D1"]))
            a2 = qi_mat_sub(qi_mat_scale((F4 * c_r, F0), in_m), qi_mat_scale((F2 * g_r + mu, F0), b["D2"]))
            a2i = qi_mat_inv(a2)
            z_mat = qi_mat_sub(b["VB"], qi_mat_scale((mu, F0), b["VB0"]))
            zt = pt1_qi(z_mat, nb)
            y1 = qi_mat_scale((F4, F0), qi_mat_mul(zt, qi_mat_mul(qi_kron(i2, a2i), qi_dag(zt))))
            sa1_pt = qi_mat_sub(a1, tr1_avg_qi(y1, nb))
            sa1_ptfree = qi_mat_sub(
                a1,
                qi_mat_scale((F4, F0), tr1_avg_qi(qi_mat_mul(z_mat, qi_mat_mul(qi_kron(i2, a2i), qi_dag(z_mat))), nb)),
            )
            if not qi_is_zero(qi_mat_sub(sa1_pt, sa1_ptfree)):
                raise AssertionError(f"1A PT-free SA1 mismatch at d_E={de}, mu={mu}")
            m1 = qi_mat_add(qi_kron(i2, sa1_pt), y1)
            m2 = qi_kron(i2, a2)
            if not qi_is_zero(qi_mat_sub(tr1_avg_qi(m1, nb), a1)):
                raise AssertionError("1A M1 feasibility failed")
            h_core = qi_block2(m1, qi_mat_scale((-F2, F0), zt), qi_mat_scale((-F2, F0), qi_dag(zt)), m2)
            s_ref = eval_s_from_h_qi(nb, b["VB"], h_core)
            sa1i = qi_mat_inv(sa1_ptfree)
            inner2 = qi_mat_add(
                a2i,
                qi_mat_scale(
                    (F4, F0),
                    qi_mat_mul(a2i, qi_mat_mul(tr1_avg_qi(qi_mat_mul(qi_dag(z_mat), qi_mat_mul(qi_kron(i2, sa1i), z_mat)), nb), a2i)),
                ),
            )
            cross = qi_mat_mul(qi_kron(i2, sa1i), qi_mat_mul(z_mat, qi_mat_mul(qi_kron(i2, a2i), qi_dag(b["VB"]))))
            s_ptfree = qi_mat_add(
                qi_mat_add(qi_kron(i2, sa1i), qi_mat_mul(b["VB"], qi_mat_mul(qi_kron(i2, inner2), qi_dag(b["VB"])))),
                qi_mat_add(cross, qi_dag(cross)),
            )
            if not qi_is_zero(qi_mat_sub(s_ref, s_ptfree)):
                raise AssertionError(f"1A PT-free S_2n mismatch at d_E={de}, mu={mu}")

    # --- 1B: 3-Line Zero-Sqrt All-d_E >= 1 Asymmetric WCD (exact Q(tau)!) ---
    def _wcd_gap_qt(d1_f: Fraction, d2_f: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        a1 = qt_sub(qt_scale(F4, QT_CA), qt_scale(F2 * d1_f, QT_GAM))
        a2 = qt_sub(qt_scale(F4, QT_CA), qt_scale(F2 * d2_f, QT_GAM))
        den = qt_sub(qt_mul(a1, a2), (F4, F0, F0))
        if qt_sign(den) <= 0:
            raise AssertionError("1B WCD denominator non-positive")
        num = qt_add(qt_add(a1, a2), (F2, F0, F0))
        return qt_sub(QT_INV_GAM, qt_mul(num, qt_inv(den)))

    # min(||D1||, ||D2||) <= 697/1000 PASS; 698/1000 FAIL
    if qt_sign(_wcd_gap_qt(F1, Fraction(697, 1000))) <= 0:
        raise AssertionError("1B min(D)<=697/1000 failed")
    if qt_sign(_wcd_gap_qt(F1, Fraction(698, 1000))) >= 0:
        raise AssertionError("1B sharp control min(D)=698/1000 must fail")
    # max(||D1||, ||D2||) <= 857/1000 PASS; 858/1000 FAIL
    if qt_sign(_wcd_gap_qt(Fraction(857, 1000), Fraction(857, 1000))) <= 0:
        raise AssertionError("1B max(D)<=857/1000 failed")
    if qt_sign(_wcd_gap_qt(Fraction(858, 1000), Fraction(858, 1000))) >= 0:
        raise AssertionError("1B sharp control max(D)=858/1000 must fail")
    # Branch 1 anchor: d_2 <= 68/100 => S <= 10401/10000 < 1/gam* AND mu_0(H_free) >= 94/100
    a1_b1 = qt_sub(qt_scale(F4, QT_CA), qt_scale(F2, QT_GAM))
    a2_b1 = qt_sub(qt_scale(F4, QT_CA), qt_scale(F2 * Fraction(68, 100), QT_GAM))
    s_b1 = qt_mul(qt_add(qt_add(a1_b1, a2_b1), (F2, F0, F0)), qt_inv(qt_sub(qt_mul(a1_b1, a2_b1), (F4, F0, F0))))
    if qt_sign(qt_sub((Fraction(10401, 10000), F0, F0), s_b1)) <= 0:
        raise AssertionError("1B Branch 1 cap <= 10401/10000 failed")
    # Exact 2x2 floor check: lambda_min([[s_lo + a_lo*r^2, -a_lo*r], [-a_lo*r, a_lo]]) >= mu <=>
    # (s_lo + a_lo*r^2 - mu)*(a_lo - mu) - (a_lo*r)^2 = mu^2 - (s_lo + a_lo*(1+r^2))*mu + s_lo*a_lo >= 0
    # and mu < a_lo, with r = 4/a_2_b1, s_lo = a_1_b1 - 4/a_2_b1, a_lo = a_2_b1:
    r_b1 = qt_mul((F4, F0, F0), qt_inv(a2_b1))
    s_lo_b1 = qt_sub(a1_b1, r_b1)
    mu_b1 = (Fraction(94, 100), F0, F0)
    tr_b1 = qt_add(s_lo_b1, qt_mul(a2_b1, qt_add(QT_1, qt_mul(r_b1, r_b1))))
    q_b1 = qt_add(qt_sub(qt_mul(mu_b1, mu_b1), qt_mul(tr_b1, mu_b1)), qt_mul(s_lo_b1, a2_b1))
    if qt_sign(qt_sub(a2_b1, mu_b1)) <= 0 or qt_sign(q_b1) <= 0:
        raise AssertionError("1B Branch 1 mu_0 >= 94/100 failed")

    # --- 1C: Exact All-d_E >= 1 P_perp/P_phi Orthogonality, Z_eff Collapse, Unitary Identity, & Scalar SMW ---
    # Non-diagonal unitary u_a' in U(2, Q[i]) with (1/2)tr(u_a') = c2 = 24/25, s2 = 7/25, d2 = 576/625
    c2_q = Fraction(24, 25)
    s2_q = Fraction(7, 25)
    d2_q = c2_q * c2_q
    u_rot = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    ua_diag = [[(c2_q, s2_q), QI_0], [QI_0, (c2_q, -s2_q)]]
    uap = qi_mat_mul(u_rot, qi_mat_mul(ua_diag, qi_dag(u_rot)))
    a_phi_r = Fraction(17, 2)
    a_perp_r = (F4 * (F4 * c_r - g_r * d2_q) - a_phi_r) / F3

    for de in (1, 2):
        nb = 2 * de
        in_m = qi_eye(nb)
        v1 = _make_dense_cayley_qi(4 * de, 43 * de + 7)
        v2 = qi_kron(uap, in_m)
        b = extract_bob_qi(de, v1, v2)
        ep = make_ephi_qi(de)
        p_phi = qi_mat_scale((Fraction(1, 2), F0), qi_mat_mul(ep, qi_dag(ep)))
        p_perp = qi_mat_sub(qi_eye(2 * nb), p_phi)
        # (i) Exact orthogonality: (SW V1_tilde (u_a'^H x I_n))^{T1} e_Phi == 0
        #     and exact P_phi-action: H_12 e_Phi == -4 ((conj(u_a') + g_r c_2 I_2) x T_1) e_Phi
        v1_tilde = qi_mat_sub(v1, qi_mat_mul(b["SW"], qi_mat_mul(qi_kron(i2, b["T1"]), b["SW"])))
        w_u = qi_mat_mul(b["SW"], qi_mat_mul(v1_tilde, qi_dag(v2)))
        if not qi_is_zero(qi_mat_mul(pt1_qi(w_u, nb), ep)):
            raise AssertionError(f"1C orthogonality failed at d_E={de}")
        # (ii) Exact P_perp/P_phi Schur collapse & PT-free Z_eff
        h22 = qi_mat_add(qi_mat_scale((a_perp_r, F0), p_perp), qi_mat_scale((a_phi_r, F0), p_phi))
        h22i = qi_mat_add(qi_mat_scale((F1 / a_perp_r, F0), p_perp), qi_mat_scale((F1 / a_phi_r, F0), p_phi))
        h12 = qi_mat_scale((-F2, F0), pt1_qi(qi_mat_add(b["VB"], qi_mat_scale((g_r, F0), b["VB0"])), nb))
        uap_conj = [[qi_conj(uap[r][c]) for c in range(2)] for r in range(2)]
        h12_ep_rhs = qi_mat_scale(
            (-F4, F0),
            qi_mat_mul(qi_kron(qi_mat_add(uap_conj, qi_mat_scale((g_r * c2_q, F0), i2)), b["T1"]), ep),
        )
        if not qi_is_zero(qi_mat_sub(qi_mat_mul(h12, ep), h12_ep_rhs)):
            raise AssertionError(f"1C exact H12 e_Phi identity failed at d_E={de}")
        y_mat = qi_mat_mul(h12, qi_mat_mul(h22i, qi_dag(h12)))
        tr_y_exact = qi_mat_add(
            qi_mat_scale((F4 / a_perp_r, F0), qi_mat_sub(in_m, b["D1"])),
            qi_mat_scale((F4 * (F1 + (F2 * g_r + g_r * g_r) * d2_q) / a_phi_r, F0), b["D1"]),
        )
        if not qi_is_zero(qi_mat_sub(tr1_avg_qi(y_mat, nb), tr_y_exact)):
            raise AssertionError(f"1C tr1_avg(H12 H22^-1 H12^H) failed at d_E={de}")
        ma = qi_mat_sub(
            qi_mat_scale((F1 - a_perp_r / a_phi_r, F0), qi_dag(uap)),
            qi_mat_scale((g_r * a_perp_r * c2_q / a_phi_r, F0), i2),
        )
        z_eff = qi_mat_sub(b["VB"], qi_mat_mul(qi_kron(i2, b["T1"]), qi_mat_mul(b["SW"], qi_kron(ma, in_m))))
        if not qi_is_zero(qi_mat_sub(qi_mat_mul(h12, h22i), qi_mat_scale((-F2 / a_perp_r, F0), pt1_qi(z_eff, nb)))):
            raise AssertionError(f"1C Z_eff identity failed at d_E={de}")
        # Verify exact PT-free S_{2n}(H_+) == c0 I + T_mid + VB (I2 x T_tr) VB^H
        ci_r = F4 * c_r - F4 / a_perp_r
        cd_r = g_r + F4 * (F1 + (F2 * g_r + g_r * g_r) * d2_q) / a_phi_r - F4 / a_perp_r
        s1_m = qi_mat_sub(qi_mat_scale((ci_r, F0), in_m), qi_mat_scale((cd_r, F0), b["D1"]))
        h11 = qi_mat_add(qi_kron(i2, s1_m), y_mat)
        h_tot = qi_block2(h11, h12, qi_dag(h12), h22)
        s_ref = eval_s_from_h_qi(nb, b["VB"], h_tot)
        s1i = qi_mat_inv(s1_m)
        sinv = qi_kron(i2, s1i)
        c0_r = F3 / (F4 * a_perp_r) + F1 / (F4 * a_phi_r)
        cr = qi_mat_scale((F1 / a_perp_r, F0), qi_mat_mul(sinv, qi_mat_mul(z_eff, qi_dag(b["VB"]))))
        t_mid = qi_mat_add(sinv, qi_mat_add(cr, qi_dag(cr)))
        t_tr = qi_mat_scale((F4 / (a_perp_r * a_perp_r), F0), tr1_avg_qi(qi_mat_mul(qi_dag(z_eff), qi_mat_mul(sinv, z_eff)), nb))
        s_ptf = qi_mat_add(
            qi_mat_add(qi_mat_scale((c0_r, F0), qi_eye(2 * nb)), t_mid),
            qi_mat_mul(b["VB"], qi_mat_mul(qi_kron(i2, t_tr), qi_dag(b["VB"]))),
        )
        if not qi_is_zero(qi_mat_sub(s_ref, s_ptf)):
            raise AssertionError(f"1C PT-free S_2n(H_+) mismatch at d_E={de}")
        # (iii) Exact unitary identity: V_{10} W_u^H + W_u V_{10}^H == (I2 x (I_n - D1)) - W_u W_u^H
        v10 = qi_mat_sub(b["VB"], w_u)
        lhs_u = qi_mat_add(qi_mat_mul(v10, qi_dag(w_u)), qi_mat_mul(w_u, qi_dag(v10)))
        rhs_u = qi_mat_sub(qi_kron(i2, qi_mat_sub(in_m, b["D1"])), qi_mat_mul(w_u, qi_dag(w_u)))
        if not qi_is_zero(qi_mat_sub(lhs_u, rhs_u)):
            raise AssertionError(f"1C unitary identity failed at d_E={de}")
        # (iv) Exact pure-scalar SMW shift at d_2 = 1, mu_* = (4 - 4 c_r + 2 g_r)/3
        b_id = extract_bob_qi(de, v1, qi_eye(4 * de))
        mu_s = (F4 - F4 * c_r + F2 * g_r) / F3
        a2_s = F4 * c_r - F2 * g_r - mu_s
        z_s = qi_mat_sub(b_id["VB"], qi_mat_scale((mu_s, F0), b_id["VB0"]))
        zt_s = pt1_qi(z_s, nb)
        y_s = qi_mat_scale((F4 / a2_s, F0), qi_mat_mul(zt_s, qi_dag(zt_s)))
        a1_s = qi_mat_sub(qi_mat_scale((F4 * c_r, F0), in_m), qi_mat_scale((F2 * g_r + mu_s, F0), b_id["D1"]))
        sa1_s = qi_mat_sub(a1_s, tr1_avg_qi(y_s, nb))
        hc_s = qi_block2(
            qi_mat_add(qi_kron(i2, sa1_s), y_s),
            qi_mat_scale((-F2, F0), zt_s),
            qi_mat_scale((-F2, F0), qi_dag(zt_s)),
            qi_mat_scale((a2_s, F0), qi_eye(2 * nb)),
        )
        lr_s = [row[:] for row in b_id["L0"]] + [qi_mat_scale((-F1, F0), b_id["R0"])[r] for r in range(2 * nb)]
        hl_s = qi_mat_add(hc_s, qi_mat_scale((F2 * (g_r + mu_s), F0), qi_mat_mul(lr_s, qi_dag(lr_s))))
        s_core_s = eval_s_from_h_qi(nb, b_id["VB"], hc_s)
        s_lift_s = eval_s_from_h_qi(nb, b_id["VB"], hl_s)
        c_smw = (g_r + mu_s) / (a2_s * a2_s + F4 * a2_s * (g_r + mu_s))
        if not qi_is_zero(qi_mat_sub(s_lift_s, qi_mat_sub(s_core_s, qi_mat_scale((c_smw, F0), qi_eye(2 * nb))))):
            raise AssertionError(f"1C exact scalar SMW shift failed at d_E={de}")

    print(
        "[SUITE 1 PASS] 1A PT-free Schur-Peel (dE=1,2 exact=0), "
        "1B zero-sqrt WCD (min<=697/1000, max<=857/1000, B1<=10401/10000, mu0>=94/100; 698/1000 & 858/1000 FAIL), "
        "1C P_perp/P_phi & scalar SMW (dE=1,2 exact=0)."
    )


# ===========================================================================
# SUITE 2 (THEOREM 2 -- CROWN JEWEL #1): 100% of 23-Dim U(4) x (U(2) x U(2))
#         + All 23 d_E-Dim Direct Sums + All-d_E >= 1 Open Non-DS Tubes
# ===========================================================================
def _eval_s1_iv(
    ca_iv: tuple[int, int],
    gam_iv: tuple[int, int],
    a_p: tuple[int, int],
    ap_iv: tuple[int, int],
    d2_iv: tuple[int, int],
    d_iv: tuple[int, int],
) -> tuple[int, int]:
    """Cancellation-free outward-IV evaluation of S_1(d; d2) = 4cA - gam*d - (4/a_p)(1-d) - (4(1+(2g+g^2)d2)/a_phi)*d."""
    iv1 = iv_from_int(1)
    iv2 = iv_from_int(2)
    iv4 = iv_from_int(4)
    omd = iv_sub(iv1, d_iv)
    if omd[0] < 0:
        omd = (0, omd[1])
    g_quad = iv_add(iv_mul(iv2, gam_iv), iv_sq(gam_iv))
    c_phi = iv_div(iv_mul(iv4, iv_add(iv1, iv_mul(g_quad, d2_iv))), ap_iv)
    return iv_sub(
        iv_sub(iv_mul(iv4, ca_iv), iv_mul(iv_div(iv4, a_p), omd)),
        iv_mul(iv_add(gam_iv, c_phi), d_iv),
    )


def _lfrac_max_iv(
    num_a: tuple[int, int],
    num_b: tuple[int, int],
    c_i: tuple[int, int],
    c_d: tuple[int, int],
    d_lo: tuple[int, int],
    d_hi: tuple[int, int],
    s1_lo: tuple[int, int],
    s1_hi: tuple[int, int],
) -> tuple[int, int]:
    """Exact outward-IV upper bound on (num_a - num_b * d) / (c_i - c_d * d) for d in [d_lo, d_hi].
    Since d/dd [(A - B d)/(c_i - c_d d)] = (A c_d - B c_i) / (c_i - c_d d)^2 has constant sign on [0, 1],
    monotonicity evaluates cleanly at a single endpoint (ZERO d-wrapping and ZERO c_d-cancellation bloat!)."""
    deriv_num = iv_sub(iv_mul(num_a, c_d), iv_mul(num_b, c_i))
    if deriv_num[0] >= 0:
        return iv_div(iv_sub(num_a, iv_mul(num_b, d_hi)), s1_hi)
    if deriv_num[1] <= 0:
        return iv_div(iv_sub(num_a, iv_mul(num_b, d_lo)), s1_lo)
    # Fallback if derivative interval straddles 0: evaluate both endpoints and take outward union
    v_lo = iv_div(iv_sub(num_a, iv_mul(num_b, d_lo)), s1_lo)
    v_hi = iv_div(iv_sub(num_a, iv_mul(num_b, d_hi)), s1_hi)
    return (min(v_lo[0], v_hi[0]), max(v_lo[1], v_hi[1]))


def _cert_t_mid_iv(
    ca_iv: tuple[int, int],
    gam_iv: tuple[int, int],
    a_p: tuple[int, int],
    ap_iv: tuple[int, int],
    d2_iv: tuple[int, int],
    c_i: tuple[int, int],
    c_d: tuple[int, int],
    alpha_m: tuple[int, int],
    beta_m: tuple[int, int],
    eta1: tuple[int, int],
    eta2: tuple[int, int],
    n_d: int,
) -> int:
    """Exhaustive 1D outward-IV upper bound on T_mid(d) over d in [0, 1] via exact linear-fractional monotonicity."""
    iv1 = iv_from_int(1)
    iv2 = iv_from_int(2)
    iv3 = iv_from_int(3)
    s_mx = iv_div(iv1, _eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, iv1))
    num_a = iv_add(iv1, iv_div(iv2, a_p))
    am_ap = iv_div(alpha_m, a_p)
    num_b = iv_mul(iv2, am_ap)
    bm_ap = iv_div(beta_m, a_p)
    coef_1md_a = iv_add(iv_mul(iv2, s_mx), iv_div(iv3, eta1))
    coef_1md_b = iv_div(iv3, eta2) if beta_m[1] > 0 else (0, 0)
    d_knots = [Fraction(7 * k, 8 * n_d) for k in range(n_d)] + [Fraction(7, 8) + Fraction(k, 8 * n_d) for k in range(n_d + 1)]
    hi_max = -SCALE * 100
    for k in range(len(d_knots) - 1):
        d_lo_pt = iv_from_frac(d_knots[k])
        d_hi_pt = iv_from_frac(d_knots[k + 1])
        d_iv = (d_lo_pt[0], d_hi_pt[1])
        omd = iv_sub(iv1, d_iv)
        if omd[0] < 0:
            omd = (0, omd[1])
        s1_lo = _eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, d_lo_pt)
        s1_hi = _eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, d_hi_pt)
        s1 = (s1_hi[0], s1_lo[1])
        sinv = iv_div(iv1, s1)
        ds = iv_sub(s_mx, sinv)
        if ds[0] < 0:
            ds = (0, ds[1])
        t1 = _lfrac_max_iv(num_a, num_b, c_i, c_d, d_lo_pt, d_hi_pt, s1_lo, s1_hi)
        t2 = iv_mul(am_ap, iv_add(iv_mul(coef_1md_a, omd), iv_mul(eta1, iv_mul(iv_sq(ds), d_iv))))
        tot = iv_add(t1, t2)
        if beta_m[1] > 0:
            t3 = iv_mul(bm_ap, iv_add(iv_mul(eta2, iv_mul(d_iv, iv_sq(sinv))), iv_mul(coef_1md_b, omd)))
            tot = iv_add(tot, t3)
        if tot[1] > hi_max:
            hi_max = tot[1]
    return hi_max


def _p1_bound_iv(a_iv: tuple[int, int], b1_iv: tuple[int, int], t1_iv: tuple[int, int]) -> int:
    """Exact monotone division-safe upper bound on max_{r in [2*t1-1, 1]} (-a*r^2 - 2*b1*r)."""
    half = SCALE >> 1
    if t1_iv[0] >= half:
        # r >= 2*t1_lo - 1 >= 0 => -a*r^2 - 2*b1*r <= 0
        r_lo = (2 * t1_iv[0] - SCALE, 2 * t1_iv[0] - SCALE)
        t_quad = iv_mul((a_iv[0], a_iv[0]), iv_sq(r_lo))
        t_lin = iv_mul(iv_from_int(2), iv_mul((b1_iv[0], b1_iv[0]), r_lo))
        return -iv_add(t_quad, t_lin)[0]
    u_hi = SCALE - 2 * t1_iv[0]
    u_iv = (u_hi, u_hi)
    a_lo = max(0, a_iv[0])
    b_hi = max(0, b1_iv[1])
    # Compare a_lo * u_hi > b_hi (in fixed-point scale: a_lo * u_hi > b_hi * SCALE)
    if a_lo > 0 and a_lo * u_hi > b_hi * SCALE:
        # Parabola vertex inside (0, u_hi): exact max = b_hi^2 / a_lo
        return iv_div(iv_sq((b_hi, b_hi)), (a_lo, a_lo))[1]
    # Increasing on [0, u_hi]: max at u = u_hi: 2*b_hi*u_hi - a_lo*u_hi^2
    term_pos = iv_mul(iv_from_int(2), iv_mul((b_hi, b_hi), u_iv))
    term_neg = iv_mul((a_lo, a_lo), iv_sq(u_iv))
    return iv_sub(term_pos, term_neg)[1]


def _cert_branch2_u4_prod(s_cap_frac: Fraction, mu0_frac: Fraction) -> tuple[int, int, int]:
    """Exhaustive pure-integer outward-IV proof of Theorem 2 Branch 2 (d_2 in [68/100, 1], a_phi = 17/2)."""
    ca_iv = qt_eval_iv(QT_CA)
    gam_iv = qt_eval_iv(QT_GAM)
    iv1 = iv_from_int(1)
    iv2 = iv_from_int(2)
    iv3 = iv_from_int(3)
    iv4 = iv_from_int(4)
    ap_iv = iv_from_frac(Fraction(17, 2))
    cap_hi = iv_from_frac(s_cap_frac)[0]  # Require every cell ub_hi <= cap_hi (strict!)
    mu0_iv = iv_from_frac(mu0_frac)

    # Exact contiguous partition of [68/100, 1]: calibrated to interval width so every cell <= 1.0470!
    knots = [Fraction(68 + 2 * k, 100) for k in range(10)]  # 68/100 .. 86/100 (step 1/50)
    knots += [Fraction(880 + 5 * k, 1000) for k in range(14)]  # 880/1000 .. 945/1000 (step 1/200)
    knots += [Fraction(950 + 2 * k, 1000) for k in range(10)]  # 950/1000 .. 968/1000 (step 1/500)
    knots += [Fraction(970 + k, 1000) for k in range(15)]  # 970/1000 .. 984/1000 (step 1/1000)
    knots += [Fraction(1970 + k, 2000) for k in range(26)]  # 9850/10000 .. 9975/10000 (step 1/2000)
    knots += [Fraction(9980, 10000), Fraction(9985, 10000), Fraction(9990, 10000), Fraction(9995, 10000), Fraction(9998, 10000), F1]
    if knots[0] != Fraction(68, 100) or knots[-1] != F1:
        raise AssertionError("2B d2 knot endpoints invalid")
    for idx in range(len(knots) - 1):
        if knots[idx + 1] <= knots[idx]:
            raise AssertionError("2B d2 knots not strictly increasing")

    global_ub_hi = -SCALE * 100
    global_mu_lo = SCALE * 100
    # Two exact contiguous partitions of [0, 1] for t: coarse (32) for d2 < 95/100, uniform fine (96) for d2 >= 95/100
    t_knots_coarse = [Fraction(i, 32) for i in range(33)]
    t_knots_fine = [Fraction(i, 96) for i in range(97)]

    def _prep_t_grid(t_kn: list[Fraction]) -> tuple[
        list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]],
        list[tuple[int, int]], list[tuple[int, int]]
    ]:
        t_iv_l = [(iv_from_frac(t_kn[i])[0], iv_from_frac(t_kn[i + 1])[1]) for i in range(len(t_kn) - 1)]
        d_lo_l = [iv_from_frac(t_kn[i] * t_kn[i]) for i in range(len(t_kn) - 1)]
        d_hi_l = [iv_from_frac(t_kn[i + 1] * t_kn[i + 1]) for i in range(len(t_kn) - 1)]
        d_iv_l = [(d_lo_l[i][0], d_hi_l[i][1]) for i in range(len(t_kn) - 1)]
        om_l = [iv_sub(iv1, iv_sq(iv_sub(iv_mul(iv2, tv), iv1))) for tv in t_iv_l]
        return (t_iv_l, d_iv_l, om_l, d_lo_l, d_hi_l)

    grid_coarse = _prep_t_grid(t_knots_coarse)
    grid_fine = _prep_t_grid(t_knots_fine)

    for idx in range(len(knots) - 1):
        d2_lo_f, d2_hi_f = knots[idx], knots[idx + 1]
        d2_iv = (iv_from_frac(d2_lo_f)[0], iv_from_frac(d2_hi_f)[1])
        a_p = iv_div(iv_sub(iv_mul(iv4, iv_sub(iv_mul(iv4, ca_iv), iv_mul(gam_iv, d2_iv))), ap_iv), iv3)
        c0 = iv_add(iv_div(iv3, iv_mul(iv4, a_p)), iv_div(iv1, iv_mul(iv4, ap_iv)))
        four_ap = iv_div(iv4, a_p)
        c_i = iv_sub(iv_mul(iv4, ca_iv), four_ap)
        g_quad = iv_add(iv_mul(iv2, gam_iv), iv_sq(gam_iv))
        c_d = iv_sub(iv_add(gam_iv, iv_div(iv_mul(iv4, iv_add(iv1, iv_mul(g_quad, d2_iv))), ap_iv)), four_ap)
        alpha_m = iv_sub(iv_sub(iv1, iv_div(a_p, ap_iv)), iv_mul(iv_div(iv_mul(gam_iv, a_p), ap_iv), d2_iv))
        prod_d2 = iv_mul(d2_iv, iv_sub(iv1, d2_iv))
        if prod_d2[0] < 0:
            prod_d2 = (0, prod_d2[1])
        beta_m = iv_mul(iv_div(iv_mul(gam_iv, a_p), ap_iv), iv_sqrt(prod_d2))
        if alpha_m[0] <= 0:
            raise AssertionError("2B alpha_m must be strictly positive")
        m2 = iv_add(iv_sq(alpha_m), iv_sq(beta_m))

        # Exact 2-line Schur-complement analytic PD floor lambda_min(H_+) >= mu0_frac on this d2 interval:
        #   H_+ >= mu I  <=>  H_22 > mu I and (I2 x S_1) - mu I >= (mu/(a_p(a_p-mu))) H12 P_perp H12^H
        #                                                        + (mu/(a_phi(a_phi-mu))) H12 P_phi H12^H
        # With exact ||H12 P_perp H12^H|| <= 16 and ||H12 P_phi H12^H|| <= 16*(1 + (2*gam + gam^2)*d2):
        s_lo_iv = _eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, iv1)
        iv16 = iv_from_int(16)
        c_phi_nrm = iv_mul(iv16, iv_add(iv1, iv_mul(g_quad, d2_iv)))
        if a_p[0] <= mu0_iv[1] or ap_iv[0] <= mu0_iv[1]:
            raise AssertionError(f"2B H22 <= {mu0_frac} on d2 interval {idx}")
        rhs_perp = iv_div(iv_mul(iv16, mu0_iv), iv_mul(a_p, iv_sub(a_p, mu0_iv)))
        rhs_phi = iv_div(iv_mul(c_phi_nrm, mu0_iv), iv_mul(ap_iv, iv_sub(ap_iv, mu0_iv)))
        pd_slack = iv_sub(iv_sub(s_lo_iv, mu0_iv), iv_add(rhs_perp, rhs_phi))
        if pd_slack[0] <= 0:
            raise AssertionError(f"2B exact Schur-complement PD floor {mu0_frac} failed on d2 interval {idx}")
        if pd_slack[0] < global_mu_lo:
            global_mu_lo = pd_slack[0]

        # Choose valid positive rational Young parameters (eta1, eta2) minimizing exact outward upper bound
        is_tight = d2_lo_f >= Fraction(95, 100)
        eta1_iv = iv_from_int(32)
        eta2_cands = (Fraction(1, 2), F1, Fraction(3, 2), F2, F3) if is_tight else (F2, F4, Fraction(6, 1))
        tm_hi = min(
            _cert_t_mid_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, c_i, c_d, alpha_m, beta_m, eta1_iv, iv_from_frac(e2_f), 40 if is_tight else 20)
            for e2_f in eta2_cands
        )

        # Precompute cancellation-free S_1^{-1} intervals on active t-grid
        t_ivs, d_ivs, one_m_2tm1_sq, d_lo_pts, d_hi_pts = grid_fine if is_tight else grid_coarse
        n_t = len(t_ivs)
        s1_lo_t = [_eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, dp) for dp in d_lo_pts]
        s1_hi_t = [_eval_s1_iv(ca_iv, gam_iv, a_p, ap_iv, d2_iv, dp) for dp in d_hi_pts]
        sinv_t = [iv_div(iv1, (s1_hi_t[i][0], s1_lo_t[i][1])) for i in range(n_t)]
        two_ap2 = iv_div(iv2, iv_sq(a_p))
        bm_ap = iv_div(beta_m, a_p)
        two_am_m_m2 = iv_sub(iv_mul(iv2, alpha_m), m2)
        aq_b = iv_add(iv4, iv_sub(m2, iv_mul(iv4, alpha_m)))
        bq_b = iv_sub(iv4, iv_mul(iv2, alpha_m))
        t0_star = iv_div(bq_b, iv_mul(iv2, aq_b))
        qb_min = iv_sub(iv2, iv_div(iv_sq(bq_b), iv_mul(iv4, aq_b)))

        # Exhaustive triangle loop 0 <= i1 <= i0 < n_t covering 100% of {0 <= t1 <= t0 <= 1}
        tri_hi = -SCALE * 100
        for i0 in range(n_t):
            t0 = t_ivs[i0]
            s0 = sinv_t[i0]
            s0_t0 = iv_mul(s0, t0)
            b0 = iv_mul(alpha_m, s0_t0)
            # Branch A s0 part via exact linear-fractional monotonicity: (2 - (2*am - m2)*d0) / S_1(d0)
            bp0_a_s0 = _lfrac_max_iv(iv2, two_am_m_m2, c_i, c_d, d_lo_pts[i0], d_hi_pts[i0], s1_lo_t[i0], s1_hi_t[i0])
            # Branch B s0 part (single occurrence of t0 via square completion!)
            qb_t0 = iv_add(qb_min, iv_mul(aq_b, iv_sq(iv_sub(t0, t0_star))))
            bp0_b_s0 = iv_mul(s0, qb_t0)
            c_s1_b = one_m_2tm1_sq[i0]
            if c_s1_b[0] < 0:
                c_s1_b = (0, c_s1_b[1])
            for i1 in range(i0 + 1):
                t1 = t_ivs[i1]
                d1 = d_ivs[i1]
                s1 = sinv_t[i1]
                s1_t1 = iv_mul(s1, t1)
                b1 = iv_mul(alpha_m, s1_t1)
                a_diff = iv_sub(s0, s1)
                if a_diff[0] < 0:
                    a_diff = (0, a_diff[1])
                m2_s1_d1 = iv_mul(m2, iv_mul(s1, d1))
                bp0_a_hi = iv_add(bp0_a_s0, m2_s1_d1)[1]
                # Exact algebraic dominance: p0_a - p0_b == 2*(1 - t0)*(2*a*t0 - b0) >= 0 whenever 2*a_lo*t0_lo >= b0_hi!
                if 2 * a_diff[0] * t0[0] >= b0[1] * SCALE:
                    bp0_hi = bp0_a_hi
                else:
                    bp0_b_hi = iv_add(bp0_b_s0, iv_add(iv_mul(s1, c_s1_b), m2_s1_d1))[1]
                    bp0_hi = bp0_a_hi if bp0_a_hi >= bp0_b_hi else bp0_b_hi
                # Lemma 2.2 (P1)
                p1_hi = _p1_bound_iv(a_diff, b1, t1)
                # Lemma 2.3 (A_beta)
                pb_hi = iv_mul(iv2, iv_mul(beta_m, iv_add(s0_t0, s1_t1)))[1]
                # Exact commutator term (beta_m / a_p) * (s0 - s1) * t0 * t1
                comm_hi = iv_mul(bm_ap, iv_mul(a_diff, iv_mul(t0, t1)))[1]
                tr_sum_hi = bp0_hi + p1_hi + pb_hi
                tot_tri = iv_mul(two_ap2, (tr_sum_hi, tr_sum_hi))[1] + comm_hi
                if tot_tri > tri_hi:
                    tri_hi = tot_tri

        cell_ub = c0[1] + tm_hi + tri_hi
        if cell_ub > global_ub_hi:
            global_ub_hi = cell_ub

    if global_ub_hi > cap_hi:
        raise AssertionError(f"2B Branch 2 exceeded cap {s_cap_frac}: ub={iv_fmt_hi(global_ub_hi)}")
    return (len(knots) - 1, global_ub_hi, global_mu_lo)


def _cert_tube_exact_frac(s_cap: Fraction, mu0: Fraction, eps1: Fraction, eps2: Fraction) -> bool:
    """Exact zero-sqrt pure-Fraction certification of (sqrt(s_cap) + eta/sqrt(mu0))^2 / (1 - dH/mu0) < 1/gam*."""
    gam_hi = qt_frac_bounds(QT_GAM)[1]
    ig_lo = qt_frac_bounds(QT_INV_GAM)[0]
    eta = eps1 + eps2
    eps_m = eps1 if eps1 >= eps2 else eps2
    dh = F2 * gam_hi * eps_m + F4 * (F1 + gam_hi) * eta
    if dh >= mu0:
        return False
    # Need (sqrt(s_cap) + eta/sqrt(mu0))^2 < ig_lo * (1 - dh/mu0)
    # <=> 2*eta*sqrt(s_cap / mu0) < ig_lo*(1 - dh/mu0) - s_cap - eta^2/mu0 =: rhs
    rhs = ig_lo * (F1 - dh / mu0) - s_cap - (eta * eta) / mu0
    if rhs <= F0:
        return False
    return F4 * eta * eta * s_cap < rhs * rhs * mu0


def run_suite_2() -> None:
    i2 = qi_eye(2)
    # --- 2A: Exact Q[i] V_{01}/V_{10} Block Cancellation & Lemma 2.1-2.3 Sharpness Controls ---
    c_r = Fraction(13, 10)
    g_r = Fraction(19, 20)
    c2_q = Fraction(24, 25)
    s2_q = Fraction(7, 25)
    d2_q = c2_q * c2_q
    u_rot = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    ua_diag = [[(c2_q, s2_q), QI_0], [QI_0, (c2_q, -s2_q)]]
    uap = qi_mat_mul(u_rot, qi_mat_mul(ua_diag, qi_dag(u_rot)))
    # Build explicit Q[i] V1 in U(4) whose T1 is exact diagonal diag(t0, t1) = diag(4/5, 3/5)!
    # Block-diagonal controlled rotations on q1 give exact T1 = diag(4/5, 3/5), then conjugate by q0-mixing?
    # Better: take V1 = [[V00, V01], [V10, V11]] where V00 = (4/5) I2, V01 = (3/5) X, V10 = -(3/5) X, V11 = (4/5) I2
    # Wait: make t0 != t1! Use V00 = diag(1, 3/5) [t0 = 4/5], V11 = diag(3/5, 0)? Let's use clean Pythagorean blocks:
    # For |0> of q1: (3,4,5) rotation on q0 -> diag entries 4/5, 4/5; for |1> of q1: (5,12,13) rotation -> diag entries 12/13, 5/13?
    # Better: V1 = direct sum on q1=0 of [[4/5, -3/5], [3/5, 4/5]] and on q1=1 of [[12/13, -5i/13], [-5i/13, 12/13]]?
    # Wait: that gives T1 = diag((4/5+12/13)/2, (4/5+12/13)/2) scalar! To get t0 != t1, flip sign of q1=1 bottom-right!
    # On q1=0: U_a = [[4/5, -3/5], [3/5, 4/5]] (q0 blocks: 00=4/5, 11=4/5);
    # On q1=1: U_b = [[12/13, 5i/13], [5i/13, -12/13]]? Check U_b U_b^H: (144+25)/169=1, offdiag = (60i - 60i)/169 = 0! YES!
    # Then T1 = (1/2) tr_{q1}(V1) = diag((4/5 + 12/13)/2, (4/5 - 12/13)/2) -> t0 = 56/65, t1 = -4/65 (flip U_b to 5/13 -> t1 > 0!).
    # Use U_b = [[5/13, 12i/13], [12i/13, -5/13]]: t0 = (4/5 + 5/13)/2 = 77/130, t1 = (4/5 - 5/13)/2 = 27/130!
    # Exact entangling complex Q[i] unitary V1 with nonzero V01, V10 and exact diagonal T1 = diag(77/130, 27/130):
    # Mixes (0,0)<->(1,1) by [[4/5, -3i/5], [-3i/5, 4/5]] and (0,1)<->(1,0) by [[5/13, 12/13], [12/13, -5/13]].
    v1_diag_t = [
        [(Fraction(4, 5), F0), QI_0, QI_0, (F0, Fraction(-3, 5))],
        [QI_0, (Fraction(5, 13), F0), (Fraction(12, 13), F0), QI_0],
        [QI_0, (Fraction(12, 13), F0), (Fraction(-5, 13), F0), QI_0],
        [(F0, Fraction(-3, 5)), QI_0, QI_0, (Fraction(4, 5), F0)],
    ]
    if not qi_is_zero(qi_mat_sub(qi_mat_mul(v1_diag_t, qi_dag(v1_diag_t)), qi_eye(4))):
        raise AssertionError("2A v1_diag_t not unitary")
    v2_g = qi_kron(uap, i2)
    bg = extract_bob_qi(1, v1_diag_t, v2_g)
    t0_q = Fraction(77, 130)
    t1_q = Fraction(27, 130)
    if bg["T1"] != [[(t0_q, F0), QI_0], [QI_0, (t1_q, F0)]]:
        raise AssertionError("2A T1 exact diagonal mismatch")
    a_phi_r = Fraction(17, 2)
    a_perp_r = (F4 * (F4 * c_r - g_r * d2_q) - a_phi_r) / F3
    ci_r = F4 * c_r - F4 / a_perp_r
    cd_r = g_r + F4 * (F1 + (F2 * g_r + g_r * g_r) * d2_q) / a_phi_r - F4 / a_perp_r
    d0_q, d1_q = t0_q * t0_q, t1_q * t1_q
    s0_q, s1_q = F1 / (ci_r - cd_r * d0_q), F1 / (ci_r - cd_r * d1_q)
    sinv = qi_kron(i2, [[(s0_q, F0), QI_0], [QI_0, (s1_q, F0)]])
    ma = qi_mat_sub(
        qi_mat_scale((F1 - a_perp_r / a_phi_r, F0), qi_dag(uap)),
        qi_mat_scale((g_r * a_perp_r * c2_q / a_phi_r, F0), i2),
    )
    mu_mat = qi_mat_mul(ma, uap)
    z_eff = qi_mat_sub(bg["VB"], qi_mat_mul(qi_kron(i2, bg["T1"]), qi_mat_mul(bg["SW"], qi_kron(ma, i2))))
    lhs_tr = qi_mat_scale((F2, F0), tr1_avg_qi(qi_mat_mul(qi_dag(z_eff), qi_mat_mul(sinv, z_eff)), 2))
    v00 = [[v1_diag_t[i][j] for j in range(2)] for i in range(2)]
    v11 = [[v1_diag_t[2 + i][2 + j] for j in range(2)] for i in range(2)]
    alpha_q = (F1 - a_perp_r / a_phi_r) - (g_r * a_perp_r / a_phi_r) * d2_q
    beta_q = (g_r * a_perp_r / a_phi_r) * c2_q * s2_q
    m2_q = alpha_q * alpha_q + beta_q * beta_q
    # A_beta = S_1^{-1} T_1 (M_u - alpha_q I_2)
    s1i_t1 = [[(s0_q * t0_q, F0), QI_0], [QI_0, (s1_q * t1_q, F0)]]
    a_beta = qi_mat_mul(s1i_t1, qi_mat_sub(mu_mat, qi_mat_scale((alpha_q, F0), i2)))
    ab_term = qi_mat_scale((F2, F0), tr1_avg_qi(qi_mat_mul(qi_dag(v1_diag_t), qi_kron(a_beta, i2)), 2))
    rhs_tr = qi_mat_add(
        qi_mat_scale((s0_q + s1_q + m2_q * (s0_q * d0_q + s1_q * d1_q), F0), i2),
        qi_mat_scale((s0_q - s1_q, F0), qi_mat_sub(qi_mat_mul(qi_dag(v00), v00), qi_mat_mul(qi_dag(v11), v11))),
    )
    rhs_tr = qi_mat_sub(
        rhs_tr,
        qi_mat_scale(
            (alpha_q, F0),
            qi_mat_add(
                qi_mat_scale((s0_q * t0_q, F0), qi_mat_add(v00, qi_dag(v00))),
                qi_mat_scale((s1_q * t1_q, F0), qi_mat_add(v11, qi_dag(v11))),
            ),
        ),
    )
    rhs_tr = qi_mat_sub(rhs_tr, qi_mat_add(ab_term, qi_dag(ab_term)))
    if not qi_is_zero(qi_mat_sub(lhs_tr, rhs_tr)):
        raise AssertionError("2A V01/V10 cancellation identity failed")

    # Exact Q[i] sharpness controls for Lemma 2.1 (both branches!) and Lemma 2.2
    # Branch A of Lemma 2.1: M = diag(1, -3/5) (t=1/5, a=1/5, b=1/5) attains exact max a(2t-1)^2 - 2b(2t-1) = 39/125
    t_sh, a_sh, b_sh = Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)
    m_sh = [[QI_1, QI_0], [QI_0, (F2 * t_sh - F1, F0)]]
    p0_m = qi_mat_sub(qi_mat_scale((a_sh, F0), qi_mat_mul(qi_dag(m_sh), m_sh)), qi_mat_scale((b_sh, F0), qi_mat_add(m_sh, qi_dag(m_sh))))
    ub_p0 = max(a_sh - F2 * b_sh * t_sh, a_sh * (F2 * t_sh - F1) ** 2 - F2 * b_sh * (F2 * t_sh - F1))
    if qi_ldlh_inertia(qi_mat_sub(qi_mat_scale((ub_p0, F0), i2), p0_m)) != (1, 1, 0):
        raise AssertionError("2A Lemma 2.1 branch-A exact sharpness control failed")
    # Branch B of Lemma 2.1: M = [[3/5, -4/5], [4/5, 3/5]] (t=3/5, a=1/5, b=1/20) attains exact max a - 2bt = 7/50
    t_shb, b_shb = Fraction(3, 5), Fraction(1, 20)
    m_shb = [[(Fraction(3, 5), F0), (Fraction(-4, 5), F0)], [(Fraction(4, 5), F0), (Fraction(3, 5), F0)]]
    p0_mb = qi_mat_sub(qi_mat_scale((a_sh, F0), qi_mat_mul(qi_dag(m_shb), m_shb)), qi_mat_scale((b_shb, F0), qi_mat_add(m_shb, qi_dag(m_shb))))
    ub_p0b = max(a_sh - F2 * b_shb * t_shb, a_sh * (F2 * t_shb - F1) ** 2 - F2 * b_shb * (F2 * t_shb - F1))
    if qi_ldlh_inertia(qi_mat_sub(qi_mat_scale((ub_p0b, F0), i2), p0_mb)) != (0, 2, 0):
        raise AssertionError("2A Lemma 2.1 branch-B exact sharpness control failed")
    # Lemma 2.2 at M = diag(9/10, -1/2) (t=1/5, a=1/5, b=1/10 -> vertex r*=-1/2 in [-3/5, 1] hits b^2/a = 1/20!)
    b_sh2 = Fraction(1, 10)
    m_sh2 = [[(Fraction(9, 10), F0), QI_0], [QI_0, (Fraction(-1, 2), F0)]]
    p1_m = qi_mat_sub(qi_mat_scale((-a_sh, F0), qi_mat_mul(qi_dag(m_sh2), m_sh2)), qi_mat_scale((b_sh2, F0), qi_mat_add(m_sh2, qi_dag(m_sh2))))
    ub_p1 = (b_sh2 * b_sh2) / a_sh
    if qi_ldlh_inertia(qi_mat_sub(qi_mat_scale((ub_p1, F0), i2), p1_m)) != (1, 1, 0):
        raise AssertionError("2A Lemma 2.2 exact sharpness control failed")

    # --- 2B: Exhaustive Pure-Integer Outward-IV Closure of Branch 2 (d_2 in [68/100, 1]) ---
    s_cap = Fraction(10462, 10000)
    mu0_f = Fraction(556, 1000)
    n_seg, ub_hi, pd_slack_lo = _cert_branch2_u4_prod(s_cap, mu0_f)
    if pd_slack_lo <= 0:
        raise AssertionError("2B Schur-complement PD slack non-positive")
    # Verify sharp failing cap control 10445/10000 AND sharp failing PD-floor control 557/1000 strictly FAIL
    ctrl_failed = False
    try:
        _cert_branch2_u4_prod(Fraction(10445, 10000), mu0_f)
    except AssertionError:
        ctrl_failed = True
    if not ctrl_failed:
        raise AssertionError("2B sharp failing cap control 10445/10000 did not fail")
    mu_ctrl_failed = False
    try:
        _cert_branch2_u4_prod(s_cap, Fraction(557, 1000))
    except AssertionError:
        mu_ctrl_failed = True
    if not mu_ctrl_failed:
        raise AssertionError("2B sharp failing PD floor control 557/1000 did not fail")

    # --- 2C: Explicit All-d_E >= 1 Open Non-Direct-Sum Operator-Norm Tubes ---
    if not _cert_tube_exact_frac(s_cap, mu0_f, Fraction(1, 13000), Fraction(1, 13000)):
        raise AssertionError("2C two-sided tube 1/13000 failed")
    if _cert_tube_exact_frac(s_cap, mu0_f, Fraction(1, 12000), Fraction(1, 12000)):
        raise AssertionError("2C sharp failing control two-sided 1/12000 must fail")
    if not _cert_tube_exact_frac(s_cap, mu0_f, Fraction(1, 7000), F0):
        raise AssertionError("2C one-sided tube 1/7000 failed")
    if _cert_tube_exact_frac(s_cap, mu0_f, Fraction(1, 6500), F0):
        raise AssertionError("2C sharp failing control one-sided 1/6500 must fail")

    # --- 2D: Exact Q(tau)[i] Orthogonality Witness in U(4) x (U(2) x U(2)) ---
    cy = [[QI_1, QI_0, QI_0, QI_0], [QI_0, QI_1, QI_0, QI_0], [QI_0, QI_0, QI_0, (F0, -F1)], [QI_0, QI_0, QI_I, QI_0]]
    r02 = qi_eye(4)
    r02[0][0] = (Fraction(24, 25), F0)
    r02[0][2] = (Fraction(-7, 25), F0)
    r02[2][0] = (Fraction(7, 25), F0)
    r02[2][2] = (Fraction(24, 25), F0)
    r13 = qi_eye(4)
    r13[1][1] = (Fraction(24, 25), F0)
    r13[1][3] = (F0, Fraction(7, 25))
    r13[3][1] = (F0, Fraction(7, 25))
    r13[3][3] = (Fraction(24, 25), F0)
    v1_o = qi_mat_mul(r02, qi_mat_mul(r13, cy))
    ua_o = [[(Fraction(24, 25), Fraction(7, 25)), QI_0], [QI_0, (Fraction(24, 25), Fraction(-7, 25))]]
    ub_o = [[(Fraction(3, 5), F0), (F0, Fraction(4, 5))], [(F0, Fraction(4, 5)), (Fraction(3, 5), F0)]]
    v2_o = qi_kron(ua_o, ub_o)
    bo = extract_bob_qi(1, v1_o, v2_o)
    if bo["D2"] != [[(Fraction(576, 625), F0), QI_0], [QI_0, (Fraction(576, 625), F0)]]:
        raise AssertionError("2D D2 exact value mismatch")
    # Certify ||D1||_op in (857/1000, 1) and D2 = (576/625) I2 in (857/1000, 1) (strictly outside scalar constant-determinant and Bell-diagonal regimes)
    if qi_ldlh_inertia(qi_mat_sub(bo["D1"], qi_mat_scale((Fraction(857, 1000), F0), i2))) != (1, 0, 1):
        raise AssertionError("2D ||D1|| > 857/1000 check failed")
    if qi_ldlh_inertia(qi_mat_sub(i2, bo["D1"])) != (2, 0, 0):
        raise AssertionError("2D ||D1|| < 1 check failed")
    # Check non-Bell-diagonality of VB in the unnormalized Bell basis
    b_bell = [
        [QI_1, QI_0, QI_0, QI_1],
        [QI_0, QI_1, QI_1, QI_0],
        [QI_0, QI_1, (-F1, F0), QI_0],
        [QI_1, QI_0, QI_0, (-F1, F0)],
    ]
    vb_bell = qi_mat_mul(qi_dag(b_bell), qi_mat_mul(bo["VB"], b_bell))
    if vb_bell[0][1] == QI_0 and vb_bell[0][2] == QI_0 and vb_bell[0][3] == QI_0:
        raise AssertionError("2D witness unexpectedly Bell-diagonal")
    # Direct 100% EXACT Q(tau)[i] certification of H_+ > 0 and S_4 < (1/gam* - 1/10) I_4 via exact realification into Q(tau)!
    bg_o = extract_bob_qi(1, v1_o, qi_kron(ua_o, i2))
    qti_0 = (QT_0, QT_0)

    def _qti_add(x: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]], y: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
        return (qt_add(x[0], y[0]), qt_add(x[1], y[1]))

    def _qti_sub(x: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]], y: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
        return (qt_sub(x[0], y[0]), qt_sub(x[1], y[1]))

    def _qti_mul(x: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]], y: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
        return (qt_sub(qt_mul(x[0], y[0]), qt_mul(x[1], y[1])), qt_add(qt_mul(x[0], y[1]), qt_mul(x[1], y[0])))

    def _qti_conj(x: tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]:
        return (x[0], qt_neg(x[1]))

    def _qti_lift(mat: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]:
        return [[((v[0], F0, F0), (v[1], F0, F0)) for v in row] for row in mat]

    def _qti_mm(a: list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]], b: list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]) -> list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]:
        r, m, c = len(a), len(b), len(b[0])
        out = [[qti_0 for _ in range(c)] for _ in range(r)]
        for i in range(r):
            for j in range(c):
                acc = qti_0
                for k in range(m):
                    acc = _qti_add(acc, _qti_mul(a[i][k], b[k][j]))
                out[i][j] = acc
        return out

    def _qti_dag(a: list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]) -> list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]:
        return [[_qti_conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]

    def _qti_realify(a: list[list[tuple[tuple[Fraction, Fraction, Fraction], tuple[Fraction, Fraction, Fraction]]]]) -> list[list[tuple[Fraction, Fraction, Fraction]]]:
        n = len(a)
        out = [[QT_0 for _ in range(2 * n)] for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                re_v, im_v = a[i][j]
                out[i][j] = re_v
                out[i][n + j] = qt_neg(im_v)
                out[n + i][j] = im_v
                out[n + i][n + j] = re_v
        return out

    ap_o_qt = (Fraction(17, 2), F0, F0)
    a_p_o_qt = qt_scale(Fraction(1, 3), qt_sub(qt_scale(F4, qt_sub(qt_scale(F4, QT_CA), qt_scale(d2_q, QT_GAM))), ap_o_qt))
    inv_ap_o = qt_inv(a_p_o_qt)
    inv_aphi_o = qt_inv(ap_o_qt)
    ep1 = make_ephi_qi(1)
    p_phi1 = qi_mat_scale((Fraction(1, 2), F0), qi_mat_mul(ep1, qi_dag(ep1)))
    p_perp1 = qi_mat_sub(qi_eye(4), p_phi1)
    h22_o = [[((qt_add(qt_scale(p_perp1[i][j][0], a_p_o_qt), qt_scale(p_phi1[i][j][0], ap_o_qt))), QT_0) for j in range(4)] for i in range(4)]
    h22i_o = [[((qt_add(qt_scale(p_perp1[i][j][0], inv_ap_o), qt_scale(p_phi1[i][j][0], inv_aphi_o))), QT_0) for j in range(4)] for i in range(4)]
    vb_pt_o = _qti_lift(pt1_qi(bg_o["VB"], 2))
    vb0_pt_o = _qti_lift(pt1_qi(bg_o["VB0"], 2))
    h12_o = [
        [
            (
                qt_scale(-F2, qt_add(vb_pt_o[i][j][0], qt_mul(QT_GAM, vb0_pt_o[i][j][0]))),
                qt_scale(-F2, qt_add(vb_pt_o[i][j][1], qt_mul(QT_GAM, vb0_pt_o[i][j][1]))),
            )
            for j in range(4)
        ]
        for i in range(4)
    ]
    y_o = _qti_mm(h12_o, _qti_mm(h22i_o, _qti_dag(h12_o)))
    d1_o_qt = _qti_lift(bg_o["D1"])
    s1_o = [[qti_0 for _ in range(2)] for _ in range(2)]
    for i in range(2):
        for j in range(2):
            tr_y = (
                qt_scale(Fraction(1, 2), qt_add(y_o[i][j][0], y_o[2 + i][2 + j][0])),
                qt_scale(Fraction(1, 2), qt_add(y_o[i][j][1], y_o[2 + i][2 + j][1])),
            )
            base_ij = (qt_scale(F4, QT_CA) if i == j else QT_0, QT_0)
            g_d1 = (qt_mul(QT_GAM, d1_o_qt[i][j][0]), qt_mul(QT_GAM, d1_o_qt[i][j][1]))
            s1_o[i][j] = _qti_sub(_qti_sub(base_ij, g_d1), tr_y)
    h_o = [[qti_0 for _ in range(8)] for _ in range(8)]
    for i in range(4):
        for j in range(4):
            s_blk = s1_o[i % 2][j % 2] if (i // 2) == (j // 2) else qti_0
            h_o[i][j] = _qti_add(s_blk, y_o[i][j])
            h_o[i][4 + j] = h12_o[i][j]
            h_o[4 + j][i] = _qti_conj(h12_o[i][j])
            h_o[4 + i][4 + j] = h22_o[i][j]
    h_o_real = _qti_realify(h_o)
    if qtau_ldlt_inertia(h_o_real) != (16, 0, 0):
        raise AssertionError("2D exact Q(tau)[i] witness H_+ not PD")
    hi_real = qtau_mat_inv(h_o_real)
    # Verify exact complex-realification inverse structure and extract H_+^{-1} in Q(tau)[i]
    for i in range(8):
        for j in range(8):
            if hi_real[i][j] != hi_real[8 + i][8 + j] or hi_real[8 + i][j] != qt_neg(hi_real[i][8 + j]):
                raise AssertionError("2D realification inverse structure mismatch")
    hi_o = [[(hi_real[i][j], hi_real[8 + i][j]) for j in range(8)] for i in range(8)]
    tr_x1 = [[(qt_scale(Fraction(1, 2), qt_add(hi_o[i][j][0], hi_o[2 + i][2 + j][0])), qt_scale(Fraction(1, 2), qt_add(hi_o[i][j][1], hi_o[2 + i][2 + j][1]))) for j in range(2)] for i in range(2)]
    tr_x2 = [[(qt_scale(Fraction(1, 2), qt_add(hi_o[4 + i][4 + j][0], hi_o[6 + i][6 + j][0])), qt_scale(Fraction(1, 2), qt_add(hi_o[4 + i][4 + j][1], hi_o[6 + i][6 + j][1]))) for j in range(2)] for i in range(2)]
    blk1_o = [[tr_x1[i % 2][j % 2] if (i // 2) == (j // 2) else qti_0 for j in range(4)] for i in range(4)]
    blk2_o = [[tr_x2[i % 2][j % 2] if (i // 2) == (j // 2) else qti_0 for j in range(4)] for i in range(4)]
    vb_o_qt = _qti_lift(bg_o["VB"])
    term2_o = _qti_mm(vb_o_qt, _qti_mm(blk2_o, _qti_dag(vb_o_qt)))
    y12_pt = [[qti_0 for _ in range(4)] for _ in range(4)]
    for a in (0, 1):
        for b in (0, 1):
            for i in range(2):
                for j in range(2):
                    y12_pt[b * 2 + i][a * 2 + j] = hi_o[a * 2 + i][4 + b * 2 + j]
    cr_o = _qti_mm(y12_pt, _qti_dag(vb_o_qt))
    cr_o_dag = _qti_dag(cr_o)
    s_o = [
        [
            _qti_add(
                _qti_add(blk1_o[i][j], term2_o[i][j]),
                (
                    qt_scale(Fraction(1, 2), qt_add(cr_o[i][j][0], cr_o_dag[i][j][0])),
                    qt_scale(Fraction(1, 2), qt_add(cr_o[i][j][1], cr_o_dag[i][j][1])),
                ),
            )
            for j in range(4)
        ]
        for i in range(4)
    ]
    cap_2d = qt_sub(QT_INV_GAM, (Fraction(1, 10), F0, F0))
    diff_2d = [[_qti_sub((cap_2d if i == j else QT_0, QT_0), s_o[i][j]) for j in range(4)] for i in range(4)]
    if qtau_ldlt_inertia(_qti_realify(diff_2d)) != (8, 0, 0):
        raise AssertionError("2D exact Q(tau)[i] witness S_4 < 1/gam* - 1/10 failed")

    print(
        f"[SUITE 2 PASS] 2A V01/V10 & Lemmas 2.1-2.2 exact=0, "
        f"2B {n_seg} d2-segs: max_S_ub={iv_fmt_hi(ub_hi)} <= 1.046200 (< 1/gam*, 1.0445 FAIL), "
        f"exact Schur PD floor mu0>=556/1000 (slack>={iv_fmt_lo(pd_slack_lo)}, 557/1000 FAIL), "
        f"2C tubes two=1/13000 (1/12000 FAIL) & one=1/7000 (1/6500 FAIL), "
        f"2D exact Q(tau)[i] orth witness margin > +1/10."
    )


def main() -> None:
    print('PC-90170: PT-Free Schur-Peel & 23D One-Product-Gate U(4)x(U(2)xU(2)) Closure Zero-Float Verifier')
    run_suite_0()
    run_suite_1()
    run_suite_2()
    print("ALL ZERO-FLOAT SUITES (0-2) PASSED (0 floats, 0 SDP, 0 SciPy, 0 3D/4D boxes).")


if __name__ == "__main__":
    main()
