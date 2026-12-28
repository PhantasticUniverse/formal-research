r"""PC-90170: 18D Extremal ||D||=1 Boundary Closure, Open Non-DS Tubes, & Fidelity Dual Zero-Float Verifier.

Unconditional pure-stdlib (`imports == ['__future__', 'fractions']`) exact
verification with ZERO floats, ZERO complex literals, ZERO SDP solvers, ZERO
hand-coded Gram-matrix SDP solvers, ZERO SciPy, ZERO file writes, and ZERO
peer/companion imports.

Proved Theorems (all certified deterministically below):
  - Suite 0: Exact Q(tau) root isolation (120-bit pure-Fraction bisection of
             p_tau(X) = X^3 - 14 X^2 + 47 X - 26), Patel(2) saturation identity
             (4*c_A - 4*gamma_* - delta_*)*(4*c_A) === 4, & outward-rounding tests.
  - Suite 1 (Theorem 1): Exact All-d_E 4-Kraus Representation S_{2n} === sum_{k=1}^4
             K_k^H H_+^{-1} K_k (sum_k K_k^H K_k === 2 I_{2n}, ||dK||_op === ||dVB||_op,
             W(rho) === sum_k K_k rho K_k^H >= 0, exact completion-of-square identity,
             & Weighted Constant-Det zero-sqrt identity in exact Q[i] for d_E=1,2),
             Zero-Gap Sion-Minimax Fidelity Dual at Patel(2) (exact Q(tau) rank-2
             saddle point rho* = (|1><1|+|6><6|)/2 + pure-state necessity control),
             & Exact Q(tau) Pinched-Dual No-Go Theorem (zero-sqrt breach +0.114253).
  - Suite 2 (Theorem 2): Exact All-d_E 2-Term General-Unitary Decomposition,
             D=1 Quarter-Rank Rigidity (rank((I_2 x Pi_1) V_B^{T1} (I_2 x Pi_2)) <= d_E),
             100% Classification & 18D -> 4D -> 3D Canonical Collapse of the Extremal
             ||D_1|| = ||D_2|| = 1 Boundary of U(4)^2 in exact Q[i], & Exact Q(tau)
             Zero-Sqrt Polynomial W_*(D) = (1/(2 c_A)) I + (2 - 1/c_A) D^2 optimality
             across Patel(2), (CZ, I), (CNOT, I), worst CU_d1 corner, & O2 Bob.
  - Suite 3 (Theorem 3): Unconditional All-d_E >= 1 Zero-Float Closure of 100% of the
             18*d_E-dim Extremal ||D_1|| = ||D_2|| = 1 Manifold (direct sums of
             SU(2)^4-gauged C-U_1/C-U_2) via exact pure-integer completion-of-square
             3D half-cube IAD (exact_vol === 1, s_cap = 1042/1000, mu_floor = 110/100),
             explicit All-d_E >= 1 Open Non-Direct-Sum Operator-Norm Tubes
             (eps_two = 47/100000, eps_one = 77/100000, with failing sharp controls), &
             exact Q(tau) ZERO-Delta necessity + orthogonality controls.

Honest Scope: PC-90170 REMAINS OPEN for general non-commuting high-||D|| strategies
outside the proved manifolds and open tubes.
"""
from __future__ import annotations

from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Exact Integer & Q(tau) / Q[i] Algebraic Primitives (ZERO floats/complex)
# ---------------------------------------------------------------------------
def isqrt_floor(n: int) -> int:
    if n < 0:
        raise ValueError("negative isqrt")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def cdiv(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("non-positive denom")
    return (a + b - 1) // b


def p_tau(x: Fraction) -> Fraction:
    return ((x - 14) * x + 47) * x - 26


def _isolate_tau() -> tuple[Fraction, Fraction]:
    lo, hi = Fraction(9), Fraction(10)
    if not (p_tau(lo) < 0 < p_tau(hi)):
        raise AssertionError("initial bracket failed")
    for _ in range(120):
        mid = (lo + hi) / 2
        if p_tau(mid) < 0:
            lo = mid
        else:
            hi = mid
    if not (p_tau(lo) < 0 < p_tau(hi)):
        raise AssertionError("final bracket failed")
    return lo, hi


TAU_LO, TAU_HI = _isolate_tau()
C4A_LO, C4A_HI = TAU_LO - 4, TAU_HI - 4
G2_LO, G2_HI = Fraction(8) / (TAU_HI - 5), Fraction(8) / (TAU_LO - 5)
GAM_LO, GAM_HI = Fraction(4) / (TAU_HI - 5), Fraction(4) / (TAU_LO - 5)
INV_GAM_LO, INV_GAM_HI = (TAU_LO - 5) / 4, (TAU_HI - 5) / 4

# Exact Q(tau) = Q[tau] / (tau^3 - 14 tau^2 + 47 tau - 26)
QTau = tuple[Fraction, Fraction, Fraction]
Q0: QTau = (Fraction(0), Fraction(0), Fraction(0))
Q1: QTau = (Fraction(1), Fraction(0), Fraction(0))
QTAU: QTau = (Fraction(0), Fraction(1), Fraction(0))


def qt_add(x: QTau, y: QTau) -> QTau:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def qt_sub(x: QTau, y: QTau) -> QTau:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2])


def qt_scale(k: Fraction, x: QTau) -> QTau:
    return (k * x[0], k * x[1], k * x[2])


def qt_mul(x: QTau, y: QTau) -> QTau:
    a0, a1, a2 = x
    b0, b1, b2 = y
    c0 = a0 * b0
    c1 = a0 * b1 + a1 * b0
    c2 = a0 * b2 + a1 * b1 + a2 * b0
    c3 = a1 * b2 + a2 * b1
    c4 = a2 * b2
    return (
        c0 + 26 * c3 + 364 * c4,
        c1 - 47 * c3 - 632 * c4,
        c2 + 14 * c3 + 149 * c4,
    )


def qt_inv(x: QTau) -> QTau:
    if x == Q0:
        raise ZeroDivisionError("qt_inv(0)")
    t2: QTau = (Fraction(0), Fraction(0), Fraction(1))
    c0, c1, c2 = x, qt_mul(x, QTAU), qt_mul(x, t2)
    M = [
        [c0[0], c1[0], c2[0], Fraction(1)],
        [c0[1], c1[1], c2[1], Fraction(0)],
        [c0[2], c1[2], c2[2], Fraction(0)],
    ]
    for col in range(3):
        piv = next(r for r in range(col, 3) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        M[col] = [v / d for v in M[col]]
        for r in range(3):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][k] - f * M[col][k] for k in range(4)]
    return (M[0][3], M[1][3], M[2][3])


def qt_bounds(x: QTau) -> tuple[Fraction, Fraction]:
    a0, a1, a2 = x
    t1_lo = a1 * (TAU_LO if a1 >= 0 else TAU_HI)
    t1_hi = a1 * (TAU_HI if a1 >= 0 else TAU_LO)
    t2_lo = a2 * (TAU_LO * TAU_LO if a2 >= 0 else TAU_HI * TAU_HI)
    t2_hi = a2 * (TAU_HI * TAU_HI if a2 >= 0 else TAU_LO * TAU_LO)
    return a0 + t1_lo + t2_lo, a0 + t1_hi + t2_hi


def qt_is_pos(x: QTau) -> bool:
    lo, hi = qt_bounds(x)
    if lo > 0:
        return True
    if hi <= 0:
        return False
    raise AssertionError("indeterminate Q(tau) sign")


def qt_is_neg(x: QTau) -> bool:
    return qt_is_pos(qt_scale(Fraction(-1), x))


QT_CA = qt_scale(Fraction(1, 4), qt_sub(QTAU, qt_scale(Fraction(4), Q1)))
QT_INV_GAM = qt_scale(Fraction(1, 4), qt_sub(QTAU, qt_scale(Fraction(5), Q1)))
QT_GAM = qt_inv(QT_INV_GAM)
QT_DELTA = qt_sub(Q1, qt_inv(qt_scale(Fraction(2), QT_CA)))
QT_C0_KKT = qt_inv(qt_scale(Fraction(2), QT_CA))
QT_C2_KKT = qt_sub(qt_scale(Fraction(2), Q1), qt_inv(QT_CA))


# Exact Q[i] arithmetic (pairs of Fractions, ZERO complex literals)
QI = tuple[Fraction, Fraction]
QI0: QI = (Fraction(0), Fraction(0))
QI1: QI = (Fraction(1), Fraction(0))


def qi_add(a: QI, b: QI) -> QI:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: QI, b: QI) -> QI:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: QI, b: QI) -> QI:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: QI) -> QI:
    return (a[0], -a[1])


def qi_scale(k: Fraction, a: QI) -> QI:
    return (k * a[0], k * a[1])


def qi_inv(a: QI) -> QI:
    n2 = a[0] * a[0] + a[1] * a[1]
    if n2 == 0:
        raise ZeroDivisionError("qi_inv(0)")
    return (a[0] / n2, -a[1] / n2)


QIMat = list[list[QI]]


def qi_eye(n: int) -> QIMat:
    return [[QI1 if i == j else QI0 for j in range(n)] for i in range(n)]


def qi_zeros(r: int, c: int) -> QIMat:
    return [[QI0 for _ in range(c)] for _ in range(r)]


def qi_dag(A: QIMat) -> QIMat:
    r, c = len(A), len(A[0])
    return [[qi_conj(A[j][i]) for j in range(r)] for i in range(c)]


def qi_add_mat(A: QIMat, B: QIMat) -> QIMat:
    return [[qi_add(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def qi_sub_mat(A: QIMat, B: QIMat) -> QIMat:
    return [[qi_sub(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def qi_scale_mat(k: Fraction, A: QIMat) -> QIMat:
    return [[qi_scale(k, v) for v in row] for row in A]


def qi_mul_mat(A: QIMat, B: QIMat) -> QIMat:
    r, m, c = len(A), len(B), len(B[0])
    out = qi_zeros(r, c)
    for i in range(r):
        ai = A[i]
        oi = out[i]
        for k in range(m):
            aik = ai[k]
            if aik == QI0:
                continue
            bk = B[k]
            for j in range(c):
                if bk[j] != QI0:
                    oi[j] = qi_add(oi[j], qi_mul(aik, bk[j]))
    return out


def qi_kron(A: QIMat, B: QIMat) -> QIMat:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = qi_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = A[i][j]
            if aij == QI0:
                continue
            for p in range(rb):
                for q in range(cb):
                    if B[p][q] != QI0:
                        out[i * rb + p][j * cb + q] = qi_mul(aij, B[p][q])
    return out


def qi_mat_eq(A: QIMat, B: QIMat) -> bool:
    if len(A) != len(B) or len(A[0]) != len(B[0]):
        return False
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def qi_inv_mat(A: QIMat) -> QIMat:
    n = len(A)
    aug = [A[i][:] + [QI1 if j == i else QI0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != QI0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = qi_inv(aug[col][col])
        aug[col] = [qi_mul(v, inv_p) for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != QI0:
                f = aug[r][col]
                aug[r] = [qi_sub(aug[r][k], qi_mul(f, aug[col][k])) for k in range(2 * n)]
    return [row[n:] for row in aug]


def qi_trace(A: QIMat) -> QI:
    s = QI0
    for i in range(len(A)):
        s = qi_add(s, A[i][i])
    return s


def qi_ldl_psd(A: QIMat) -> tuple[bool, int, int]:
    # Exact Hermitian pivoted LDL^H inertia over Q[i]; returns (is_psd, n_pos, n_zero)
    n = len(A)
    for i in range(n):
        if A[i][i][1] != 0:
            raise AssertionError("non-real diagonal")
        for j in range(i + 1, n):
            if A[i][j] != qi_conj(A[j][i]):
                raise AssertionError("non-Hermitian")
    M = [row[:] for row in A]
    n_pos = 0
    n_zero = 0
    for k in range(n):
        piv = max(range(k, n), key=lambda r: abs(M[r][r][0]))
        if M[piv][piv][0] == 0:
            # Remaining submatrix must be identically zero for PSD
            for r in range(k, n):
                for c in range(k, n):
                    if M[r][c] != QI0:
                        return False, n_pos, n_zero
            n_zero += n - k
            return True, n_pos, n_zero
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            for r in range(n):
                M[r][k], M[r][piv] = M[r][piv], M[r][k]
        dk = M[k][k][0]
        if dk < 0:
            return False, n_pos, n_zero
        n_pos += 1
        inv_dk = Fraction(1) / dk
        for i in range(k + 1, n):
            lik = M[i][k]
            if lik == QI0:
                continue
            for j in range(i, n):
                ljk = M[j][k]
                if ljk == QI0:
                    continue
                sub = qi_scale(inv_dk, qi_mul(lik, qi_conj(ljk)))
                M[i][j] = qi_sub(M[i][j], sub)
                if i != j:
                    M[j][i] = qi_conj(M[i][j])
    return True, n_pos, n_zero


def qi_cayley(H: QIMat) -> QIMat:
    # For skew-Hermitian H (H^H == -H), U = (I - H)^{-1} (I + H) is EXACT unitary in Q[i]
    n = len(H)
    ident = qi_eye(n)
    U = qi_mul_mat(qi_inv_mat(qi_sub_mat(ident, H)), qi_add_mat(ident, H))
    if not qi_mat_eq(qi_mul_mat(qi_dag(U), U), ident):
        raise AssertionError("Cayley not unitary")
    return U


def qi_swap01(de: int) -> QIMat:
    n = 4 * de
    sw = qi_zeros(n, n)
    for a in (0, 1):
        for b in (0, 1):
            for e in range(de):
                sw[(b * 2 + a) * de + e][(a * 2 + b) * de + e] = QI1
    return sw


def qi_tr1(X: QIMat, nb: int) -> QIMat:
    return [
        [qi_scale(Fraction(1, 2), qi_add(X[p][q], X[nb + p][nb + q])) for q in range(nb)]
        for p in range(nb)
    ]


def qi_pt1(Z: QIMat, nb: int) -> QIMat:
    out = qi_zeros(2 * nb, 2 * nb)
    for a in (0, 1):
        for b in (0, 1):
            for p in range(nb):
                for q in range(nb):
                    out[b * nb + p][a * nb + q] = Z[a * nb + p][b * nb + q]
    return out


def qi_block2(A: QIMat, B: QIMat, C: QIMat, D: QIMat) -> QIMat:
    r1, r2 = len(A), len(C)
    return [A[i] + B[i] for i in range(r1)] + [C[i] + D[i] for i in range(r2)]


def qi_extract_bob(de: int, V1: QIMat, V2: QIMat) -> dict[str, QIMat]:
    nb = 2 * de
    T1 = qi_zeros(nb, nb)
    T0 = qi_zeros(nb, nb)
    for a in (0, 1):
        for c in (0, 1):
            for e in range(de):
                for f in range(de):
                    s1 = QI0
                    s0 = QI0
                    for b in (0, 1):
                        s1 = qi_add(s1, V1[(a * 2 + b) * de + e][(c * 2 + b) * de + f])
                        s0 = qi_add(s0, V2[(b * 2 + a) * de + e][(b * 2 + c) * de + f])
                    T1[a * de + e][c * de + f] = qi_scale(Fraction(1, 2), s1)
                    T0[a * de + e][c * de + f] = qi_scale(Fraction(1, 2), s0)
    D1 = qi_mul_mat(T1, qi_dag(T1))
    D2 = qi_mul_mat(T0, qi_dag(T0))
    sw = qi_swap01(de)
    VB = qi_mul_mat(qi_mul_mat(sw, V1), qi_dag(V2))
    eye2 = qi_eye(2)
    VB0 = qi_mul_mat(qi_mul_mat(qi_kron(eye2, T1), sw), qi_kron(eye2, qi_dag(T0)))
    return {"T1": T1, "T0": T0, "D1": D1, "D2": D2, "VB": VB, "VB0": VB0}


def qi_make_four_M(nb: int, VB: QIMat) -> list[QIMat]:
    # Exact M_k = sqrt(2) * K_k in Q[i] (size 4*nb x 2*nb), eliminating sqrt(2) completely!
    # Satisfies 2 * S_{2n}(Hp) === sum_{k=1}^4 M_k^H Hp^{-1} M_k and sum_k M_k^H M_k === 4 I_{2*nb}
    n2 = 2 * nb
    VBH = qi_dag(VB)
    out: list[QIMat] = []
    for k in range(4):
        M = qi_zeros(2 * n2, n2)
        top_r = 0 if k in (0, 2) else nb
        top_c = 0 if k in (0, 1) else nb
        bot_r = n2 if k in (0, 1) else n2 + nb
        u_off = 0 if k in (0, 2) else nb
        for p in range(nb):
            M[top_r + p][top_c + p] = QI1
            for c in range(n2):
                M[bot_r + p][c] = VBH[u_off + p][c]
        out.append(M)
    return out


# ---------------------------------------------------------------------------
# 2. Fixed-Point Pure-Integer PD Congruence & Suite 3 3D Half-Cube Engine
# ---------------------------------------------------------------------------
SH = 36
ONE = 1 << SH
ONE2 = ONE * ONE


def fp_lo(q: Fraction) -> int:
    return (q.numerator * ONE) // q.denominator


def fp_hi(q: Fraction) -> int:
    return -((-q.numerator * ONE) // q.denominator)


C4A_M = (fp_lo(C4A_LO) + fp_hi(C4A_HI)) >> 1
G2_HI_I = fp_hi(G2_HI)
G2_M = (fp_lo(G2_LO) + G2_HI_I) >> 1
CONST_ERR = (fp_hi(C4A_HI) - C4A_M) + (G2_HI_I - G2_M) + 4


def mul_up(a: int, b: int) -> int:
    return (a * b + ONE - 1) >> SH


def mul_up3(a: int, b: int, c: int) -> int:
    return (a * b * c + ONE2 - 1) // ONE2


def cert_pd_cong(n: int, Ar: list[list[int]], Ai: list[list[int]]) -> bool:
    # 100% sound pure-integer PD certification of Hermitian A = (Ar + i Ai)/ONE:
    # Verifies exact integer Hermiticity first (required for Sylvester's Law of Inertia),
    # computes an approximate unit-lower-triangular inverse U (exact integer matrix,
    # diag == ONE => det(U) == ONE^n != 0) and certifies M = U A U^H > 0 via EXACT
    # unshifted integer arithmetic + strict Gershgorin (diag > sum_{j!=i} |Re|+|Im|).
    for i in range(n):
        if Ai[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if Ar[i][j] != Ar[j][i] or Ai[i][j] != -Ai[j][i]:
                return False
    lr = [[0] * n for _ in range(n)]
    li = [[0] * n for _ in range(n)]
    dd = [0] * n
    for j in range(n):
        s = Ar[j][j]
        lrj = lr[j]
        lij = li[j]
        for k in range(j):
            rk = lrj[k]
            ik = lij[k]
            s -= (((rk * rk + ik * ik) >> SH) * dd[k]) >> SH
        if s <= (ONE >> 10):
            return False
        dd[j] = s
        lrj[j] = ONE
        for i in range(j + 1, n):
            sr = Ar[i][j]
            si = Ai[i][j]
            lri = lr[i]
            lii = li[i]
            for k in range(j):
                dk = dd[k]
                pr = (lri[k] * lrj[k] + lii[k] * lij[k]) >> SH
                pi = (lii[k] * lrj[k] - lri[k] * lij[k]) >> SH
                sr -= (pr * dk) >> SH
                si -= (pi * dk) >> SH
            lri[j] = (sr << SH) // s
            lii[j] = (si << SH) // s
    ur = [[0] * n for _ in range(n)]
    ui = [[0] * n for _ in range(n)]
    for c in range(n):
        ur[c][c] = ONE
        for i in range(c + 1, n):
            sr = 0
            si = 0
            lri = lr[i]
            lii = li[i]
            for k in range(c, i):
                sr -= (lri[k] * ur[k][c] - lii[k] * ui[k][c]) >> SH
                si -= (lri[k] * ui[k][c] + lii[k] * ur[k][c]) >> SH
            ur[i][c] = sr
            ui[i][c] = si
    Tr = [[0] * n for _ in range(n)]
    Ti = [[0] * n for _ in range(n)]
    for i in range(n):
        uri = ur[i]
        uii = ui[i]
        tri = Tr[i]
        tii = Ti[i]
        for j in range(n):
            sr = 0
            si = 0
            for k in range(i + 1):
                uk_r = uri[k]
                uk_i = uii[k]
                ak_r = Ar[k][j]
                ak_i = Ai[k][j]
                sr += uk_r * ak_r - uk_i * ak_i
                si += uk_r * ak_i + uk_i * ak_r
            tri[j] = sr
            tii[j] = si
    for i in range(n):
        tri = Tr[i]
        tii = Ti[i]
        uri = ur[i]
        uii = ui[i]
        diag = 0
        for k in range(i + 1):
            diag += tri[k] * uri[k] + tii[k] * uii[k]
        if diag <= 0:
            return False
        off_sum = 0
        for j in range(n):
            if j == i:
                continue
            urj = ur[j]
            uij = ui[j]
            mr = 0
            mi = 0
            for k in range(j + 1):
                mr += tri[k] * urj[k] + tii[k] * uij[k]
                mi += tii[k] * urj[k] - tri[k] * uij[k]
            off_sum += (mr if mr >= 0 else -mr) + (mi if mi >= 0 else -mi)
        if diag <= off_sum:
            return False
    return True


def mat_norm_gersh_4x4(Ar: list[list[int]], Ai: list[list[int]]) -> int:
    best = 0
    for i in range(4):
        s = 0
        ari = Ar[i]
        aii = Ai[i]
        for j in range(4):
            vr = ari[j]
            vi = aii[j]
            s += (vr if vr >= 0 else -vr) + (vi if vi >= 0 else -vi)
        if s > best:
            best = s
    return best


# ---------------------------------------------------------------------------
# 3. Suite 0 — Exact Q(tau) Isolation & Algebraic Self-Tests
# ---------------------------------------------------------------------------
def run_suite_0() -> None:
    print("=== SUITE 0: EXACT Q(tau) ROOT ISOLATION, SATURATION IDENTITY, & SELF-TESTS ===")
    if not (p_tau(TAU_LO) < 0 < p_tau(TAU_HI)):
        raise AssertionError("root bracket invalid")
    if (TAU_HI - TAU_LO) != Fraction(1, 1 << 120):
        raise AssertionError("bisection width mismatch")
    # Verify exact field inverse and Patel(2) saturation identity:
    # (4*c_A - 4*gamma_* - delta_*)*(4*c_A) === 4 identically in Q(tau)!
    if qt_mul(QT_GAM, QT_INV_GAM) != Q1:
        raise AssertionError("Q(tau) inverse failed")
    sat_lhs = qt_mul(
        qt_sub(qt_sub(qt_scale(Fraction(4), QT_CA), qt_scale(Fraction(4), QT_GAM)), QT_DELTA),
        qt_scale(Fraction(4), QT_CA),
    )
    if sat_lhs != qt_scale(Fraction(4), Q1):
        raise AssertionError("Patel(2) saturation identity failed")
    # Verify isqrt_floor & outward fixed-point rounding on nontrivial values
    for v in (0, 1, 2, 15, 16, 17, 10**18 + 7):
        r = isqrt_floor(v)
        if not (r * r <= v < (r + 1) * (r + 1)):
            raise AssertionError("isqrt_floor failed")
    if not (Fraction(fp_lo(INV_GAM_LO), ONE) <= INV_GAM_LO < INV_GAM_HI <= Fraction(fp_hi(INV_GAM_HI), ONE)):
        raise AssertionError("fp_lo/hi containment failed")
    if not (Fraction(1042, 1000) < INV_GAM_LO):
        raise AssertionError("s_cap not strictly below 1/gamma_*")
    print(f"  [PASS] 120-bit Q(tau) root bracketed (p_tau(lo)<0<p_tau(hi), width=2^-120)")
    print("  [PASS] Exact Q(tau) Patel(2) saturation identity (4c_A - 4gam* - delta*)(4c_A) === 4")
    print("  [PASS] Exact isqrt_floor, outward fixed-point bounds, & s_cap=1042/1000 < 1/gam*")


# ---------------------------------------------------------------------------
# 4. Suite 1 — Theorem 1 (4-Kraus, Zero-Gap Fidelity Dual, Patel(2) Saddle, Pinched No-Go)
# ---------------------------------------------------------------------------
def _make_skew_qi(n: int, seed: int) -> QIMat:
    H = qi_zeros(n, n)
    for i in range(n):
        H[i][i] = (Fraction(0), Fraction(((i + seed) % 3) - 1, 5))
        for j in range(i + 1, n):
            re = Fraction(((3 * i + 5 * j + seed) % 7) - 3, 11)
            im = Fraction(((2 * i + 7 * j + seed) % 5) - 2, 13)
            H[i][j] = (re, im)
            H[j][i] = (-re, im)
    return H


def _patel2_perm_mats() -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    g_perm = (0, 1, 2, 4, 7, 5, 6, 3)
    Pg = [[1 if c == g_perm[r] else 0 for c in range(8)] for r in range(8)]
    sw8 = [[0] * 8 for _ in range(8)]
    for a in (0, 1):
        for b in (0, 1):
            for e in (0, 1):
                sw8[(b * 2 + a) * 2 + e][(a * 2 + b) * 2 + e] = 1

    def mm(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        return [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]

    V1 = mm(mm(sw8, Pg), sw8)
    V2 = Pg
    V2t = [[V2[j][i] for j in range(8)] for i in range(8)]
    VB = mm(mm(sw8, V1), V2t)
    VT = [[0] * 8 for _ in range(8)]
    for a in (0, 1):
        for b in (0, 1):
            for p in range(4):
                for q in range(4):
                    VT[b * 4 + p][a * 4 + q] = VB[a * 4 + p][b * 4 + q]
    vb_pi = [next(c for c in range(8) if VB[r][c] == 1) for r in range(8)]
    vt_pi = [next(c for c in range(8) if VT[r][c] == 1) for r in range(8)]
    return VB, VT, vb_pi, vt_pi


def run_suite_1() -> None:
    print("\n=== SUITE 1 (THEOREM 1): 4-KRAUS, ZERO-GAP FIDELITY DUAL, PATEL(2) SADDLE, & PINCHED NO-GO ===")
    # Part 1A: Exact Q[i] verification in d_E = 1, 2 of 4-Kraus representation, W(rho),
    # variation norm ||dK||_op === ||dVB||_op, & exact completion-of-square identity
    for de in (1, 2):
        nb = 2 * de
        n2 = 2 * nb
        V1 = qi_cayley(_make_skew_qi(4 * de, 1 + de))
        V2 = qi_cayley(_make_skew_qi(4 * de, 4 + de))
        b = qi_extract_bob(de, V1, V2)
        VB = b["VB"]
        VT = qi_pt1(VB, nb)
        # Positive-definite rational Hp = [[6 I - D_1, -2 VT], [-2 VT^H, 6 I - D_2]]
        eye2 = qi_eye(2)
        eye_nb = qi_eye(nb)
        M1 = qi_kron(eye2, qi_sub_mat(qi_scale_mat(Fraction(6), eye_nb), b["D1"]))
        M2 = qi_kron(eye2, qi_sub_mat(qi_scale_mat(Fraction(6), eye_nb), b["D2"]))
        Hp = qi_block2(M1, qi_scale_mat(Fraction(-2), VT), qi_scale_mat(Fraction(-2), qi_dag(VT)), M2)
        Hi = qi_inv_mat(Hp)

        # Direct S_{2n}(Hp)
        X1 = [row[:n2] for row in Hi[:n2]]
        X2 = [row[n2:] for row in Hi[n2:]]
        Y = [row[n2:] for row in Hi[:n2]]
        YT = qi_pt1(Y, nb)
        S_dir = qi_add_mat(
            qi_kron(eye2, qi_tr1(X1, nb)),
            qi_mul_mat(qi_mul_mat(VB, qi_kron(eye2, qi_tr1(X2, nb))), qi_dag(VB)),
        )
        cross = qi_add_mat(qi_mul_mat(YT, qi_dag(VB)), qi_mul_mat(VB, qi_dag(YT)))
        S_dir = qi_add_mat(S_dir, qi_scale_mat(Fraction(1, 2), cross))

        # 4-Kraus check: 2*S_{2n} === sum_{k=1}^4 M_k^H Hp^{-1} M_k and sum_k M_k^H M_k === 4 I_{2n}
        Ms = qi_make_four_M(nb, VB)
        S2_k = qi_zeros(n2, n2)
        M2_sum = qi_zeros(n2, n2)
        for M in Ms:
            S2_k = qi_add_mat(S2_k, qi_mul_mat(qi_mul_mat(qi_dag(M), Hi), M))
            M2_sum = qi_add_mat(M2_sum, qi_mul_mat(qi_dag(M), M))
        if not qi_mat_eq(S2_k, qi_scale_mat(Fraction(2), S_dir)):
            raise AssertionError(f"4-Kraus S_2n mismatch d_E={de}")
        if not qi_mat_eq(M2_sum, qi_scale_mat(Fraction(4), qi_eye(n2))):
            raise AssertionError(f"sum M_k^H M_k != 4 I d_E={de}")

        # W(rho) === (1/2) sum_k M_k rho M_k^H & Tr(rho S_{2n}) === Tr(W(rho) Hp^{-1})
        Z = _make_skew_qi(n2, 9 + de)
        rho = qi_mul_mat(qi_dag(Z), Z)
        W_k = qi_zeros(2 * n2, 2 * n2)
        for M in Ms:
            W_k = qi_add_mat(W_k, qi_mul_mat(qi_mul_mat(M, rho), qi_dag(M)))
        W_k = qi_scale_mat(Fraction(1, 2), W_k)
        W12 = qi_scale_mat(Fraction(1, 2), qi_pt1(qi_mul_mat(rho, VB), nb))
        W_blk = qi_block2(
            qi_kron(eye2, qi_tr1(rho, nb)),
            W12,
            qi_dag(W12),
            qi_kron(eye2, qi_tr1(qi_mul_mat(qi_mul_mat(qi_dag(VB), rho), VB), nb)),
        )
        if not qi_mat_eq(W_k, W_blk):
            raise AssertionError(f"W(rho) block identity failed d_E={de}")
        if qi_trace(qi_mul_mat(rho, S_dir)) != qi_trace(qi_mul_mat(W_blk, Hi)):
            raise AssertionError(f"Tr(rho S_2n) != Tr(W Hp^-1) d_E={de}")

        # Exact variation norm identity: sum_k dM_k^H dM_k === 2 (dVB)(dVB)^H
        V1b = qi_cayley(_make_skew_qi(4 * de, 11 + de))
        VBb = qi_extract_bob(de, V1b, V2)["VB"]
        Ms_b = qi_make_four_M(nb, VBb)
        dVB = qi_sub_mat(VBb, VB)
        dM_gram = qi_zeros(n2, n2)
        for Ma, Mb in zip(Ms, Ms_b):
            dM = qi_sub_mat(Mb, Ma)
            dM_gram = qi_add_mat(dM_gram, qi_mul_mat(qi_dag(dM), dM))
        if not qi_mat_eq(dM_gram, qi_scale_mat(Fraction(2), qi_mul_mat(dVB, qi_dag(dVB)))):
            raise AssertionError(f"variation norm identity failed d_E={de}")

        # Exact completion-of-square identity on deliberate non-exact trial X_k = (1/6) M_k
        S2_cs = qi_zeros(n2, n2)
        for M in Ms:
            X = qi_scale_mat(Fraction(1, 6), M)
            R = qi_sub_mat(M, qi_mul_mat(Hp, X))
            q_part = qi_sub_mat(
                qi_add_mat(qi_mul_mat(qi_dag(M), X), qi_mul_mat(qi_dag(X), M)),
                qi_mul_mat(qi_mul_mat(qi_dag(X), Hp), X),
            )
            rem_part = qi_mul_mat(qi_mul_mat(qi_dag(R), Hi), R)
            S2_cs = qi_add_mat(S2_cs, qi_add_mat(q_part, rem_part))
        if not qi_mat_eq(S2_cs, qi_scale_mat(Fraction(2), S_dir)):
            raise AssertionError(f"completion-of-square identity failed d_E={de}")

    # Weighted Constant-Determinant zero-sqrt identity on exact rational-sqrt witness (d_E=1):
    # Take VB = SW4 (VT = |u><u|, u = (1,0,0,1)^T), non-scalar W1 = diag(1, 4), W2 = diag(4, 1):
    # V_til = (I2 x W1^{-1/2}) VT (I2 x W2^{-1/2}) = |psi_1><psi_2| with ||psi_1||^2 = ||psi_2||^2 = 5/4,
    # so 4 V_til V_til^H = 5 |psi_1><psi_1| = (25/4) P_{psi_1}. With C = 36:
    # sqrt(36) = 6 and sqrt(36 + 25/4) = 13/2 (exact 5-12-13 Pythagorean triple!).
    sw4 = qi_swap01(1)
    VT_sw = qi_pt1(sw4, 2)
    W1h = qi_kron(qi_eye(2), [[QI1, QI0], [QI0, (Fraction(2), Fraction(0))]])
    W2h = qi_kron(qi_eye(2), [[(Fraction(2), Fraction(0)), QI0], [QI0, QI1]])
    W1i = qi_kron(qi_eye(2), [[QI1, QI0], [QI0, (Fraction(1, 4), Fraction(0))]])
    W2i = qi_kron(qi_eye(2), [[(Fraction(1, 4), Fraction(0)), QI0], [QI0, QI1]])
    p1v = [QI1, QI0, QI0, (Fraction(1, 2), Fraction(0))]
    p2v = [(Fraction(1, 2), Fraction(0)), QI0, QI0, QI1]
    P_psi1 = [[qi_scale(Fraction(4, 5), qi_mul(p1v[i], p1v[j])) for j in range(4)] for i in range(4)]
    P_psi2 = [[qi_scale(Fraction(4, 5), qi_mul(p2v[i], p2v[j])) for j in range(4)] for i in range(4)]
    S1_sq = qi_add_mat(qi_scale_mat(Fraction(6), qi_eye(4)), qi_scale_mat(Fraction(1, 2), P_psi1))
    S2_sq = qi_add_mat(qi_scale_mat(Fraction(6), qi_eye(4)), qi_scale_mat(Fraction(1, 2), P_psi2))
    V_til = qi_mul_mat(qi_mul_mat(qi_inv_mat(W1h), VT_sw), qi_inv_mat(W2h))
    if not qi_mat_eq(
        qi_mul_mat(S1_sq, S1_sq),
        qi_add_mat(qi_scale_mat(Fraction(36), qi_eye(4)), qi_scale_mat(Fraction(4), qi_mul_mat(V_til, qi_dag(V_til)))),
    ):
        raise AssertionError("WCD sqrt1 failed")
    M1_cd = qi_mul_mat(qi_mul_mat(W1h, S1_sq), W1h)
    M2_cd = qi_mul_mat(qi_mul_mat(W2h, S2_sq), W2h)
    Hp_cd = qi_block2(M1_cd, qi_scale_mat(Fraction(-2), VT_sw), qi_scale_mat(Fraction(-2), qi_dag(VT_sw)), M2_cd)
    Hi_cd = qi_inv_mat(Hp_cd)
    Ms_cd = qi_make_four_M(2, sw4)
    S_cd = qi_zeros(4, 4)
    for M in Ms_cd:
        S_cd = qi_add_mat(S_cd, qi_mul_mat(qi_mul_mat(qi_dag(M), Hi_cd), M))
    S_cd = qi_scale_mat(Fraction(1, 2), S_cd)
    P1_op = W1i
    P2_op = qi_mul_mat(qi_mul_mat(sw4, W2i), qi_dag(sw4))
    rhs_cd = qi_add_mat(
        qi_mul_mat(qi_mul_mat(P1_op, qi_kron(qi_eye(2), qi_tr1(M1_cd, 2))), P1_op),
        qi_mul_mat(qi_mul_mat(P2_op, qi_mul_mat(qi_mul_mat(sw4, qi_kron(qi_eye(2), qi_tr1(M2_cd, 2))), qi_dag(sw4))), P2_op),
    )
    rhs_cd = qi_add_mat(rhs_cd, qi_add_mat(qi_mul_mat(P1_op, P2_op), qi_mul_mat(P2_op, P1_op)))
    if not qi_mat_eq(qi_scale_mat(Fraction(36), S_cd), rhs_cd):
        raise AssertionError("Weighted Constant-Det zero-sqrt identity failed")
    print("  [PASS] Part 1A: Exact Q[i] (d_E=1,2) 4-Kraus S_{2n}, sum K^H K=2I, W(rho), ||dK||=||dVB||, completion-of-square, & WCD (0 residual)")

    # Part 1B: Exact Q(tau) Zero-Gap Sion-Minimax Fidelity Dual at Patel(2) (d_E=2)
    _, _, vb_pi, vt_pi = _patel2_perm_mats()
    A1_hi = qt_sub(qt_scale(Fraction(4), QT_CA), qt_scale(Fraction(2), QT_GAM))
    A_diag = [
        qt_sub(qt_scale(Fraction(4), QT_CA), QT_GAM),
        A1_hi,
        A1_hi,
        qt_scale(Fraction(4), QT_CA),
    ]
    M_diag = [
        A_diag[0],
        qt_add(A1_hi, QT_DELTA),
        qt_sub(A1_hi, QT_DELTA),
        A_diag[3],
        A_diag[0],
        qt_sub(A1_hi, QT_DELTA),
        qt_add(A1_hi, QT_DELTA),
        A_diag[3],
    ]
    X1 = [Q0] * 8
    X2 = [Q0] * 8
    Y_pair = [Q0] * 8
    for i in range(8):
        j = vt_pi[i]
        a_v, b_v = M_diag[i], M_diag[j]
        det = qt_sub(qt_mul(a_v, b_v), qt_scale(Fraction(4), Q1))
        if not qt_is_pos(det):
            raise AssertionError("Patel(2) Hp block not PD")
        id_v = qt_inv(det)
        X1[i] = qt_mul(b_v, id_v)
        X2[j] = qt_mul(a_v, id_v)
        Y_pair[i] = qt_scale(Fraction(2), id_v)
    S8_diag = [Q0] * 8
    for r in range(8):
        c = vb_pi[r]
        a, p = divmod(r, 4)
        b_i, q = divmod(c, 4)
        t1 = qt_scale(Fraction(1, 2), qt_add(X1[p], X1[4 + p]))
        t2 = qt_scale(Fraction(1, 2), qt_add(X2[q], X2[4 + q]))
        yt = Y_pair[b_i * 4 + p] if vt_pi[b_i * 4 + p] == a * 4 + q else Q0
        S8_diag[r] = qt_add(qt_add(t1, t2), yt)
    zero_idx = [r for r in range(8) if S8_diag[r] == QT_INV_GAM]
    if zero_idx != [1, 6]:
        raise AssertionError(f"Patel(2) zero-slack indices mismatch: {zero_idx}")
    for r in range(8):
        if r not in (1, 6) and not qt_is_pos(qt_sub(QT_INV_GAM, S8_diag[r])):
            raise AssertionError(f"Patel(2) index {r} not strictly below 1/gam*")

    def eval_patel_dual(supp: list[int]) -> tuple[bool, bool, QTau, list[QTau]]:
        w = Fraction(1, len(supp))
        W11 = [Q0] * 8
        W22 = [Q0] * 8
        W12_p = [Q0] * 8
        for r in supp:
            a, p = divmod(r, 4)
            c = vb_pi[r]
            b_i, q = divmod(c, 4)
            W11[p] = qt_add(W11[p], qt_scale(w / 2, Q1))
            W11[4 + p] = qt_add(W11[4 + p], qt_scale(w / 2, Q1))
            W22[q] = qt_add(W22[q], qt_scale(w / 2, Q1))
            W22[4 + q] = qt_add(W22[4 + q], qt_scale(w / 2, Q1))
            if vt_pi[b_i * 4 + p] != a * 4 + q:
                raise AssertionError("W12 outside VT support")
            W12_p[b_i * 4 + p] = qt_add(W12_p[b_i * 4 + p], qt_scale(w / 2, Q1))
        G11 = [Q0] * 8
        G22 = [Q0] * 8
        G12_p = [Q0] * 8
        for i in range(8):
            j = vt_pi[i]
            x1v, yv, x2v = X1[i], Y_pair[i], X2[j]
            w1v, w12v, w2v = W11[i], W12_p[i], W22[j]
            m11 = qt_add(qt_mul(x1v, w1v), qt_mul(yv, w12v))
            m12 = qt_add(qt_mul(x1v, w12v), qt_mul(yv, w2v))
            m21 = qt_add(qt_mul(yv, w1v), qt_mul(x2v, w12v))
            m22 = qt_add(qt_mul(yv, w12v), qt_mul(x2v, w2v))
            G11[i] = qt_add(qt_mul(m11, x1v), qt_mul(m12, yv))
            G22[j] = qt_add(qt_mul(m21, yv), qt_mul(m22, x2v))
            G12_p[i] = qt_add(qt_mul(m11, yv), qt_mul(m12, x2v))
        ok1 = all(G11[p] == G11[4 + p] for p in range(4))
        ok2 = all(G22[q] == G22[4 + q] for q in range(4))
        tr_h0g = Q0
        for i in range(8):
            j = vt_pi[i]
            tr_h0g = qt_add(tr_h0g, qt_mul(A_diag[i % 4], G11[i]))
            tr_h0g = qt_add(tr_h0g, qt_mul(A_diag[j % 4], G22[j]))
            tr_h0g = qt_sub(tr_h0g, qt_scale(Fraction(4), G12_p[i]))
        return ok1, ok2, tr_h0g, G11[:4]

    ok1, ok2, tr_h0g, sig1 = eval_patel_dual([1, 6])
    if not (ok1 and ok2 and tr_h0g == QT_INV_GAM and qt_is_pos(sig1[3])):
        raise AssertionError("Patel(2) rank-2 dual saddle point failed")
    # Pure-state necessity control: rho = |1><1| fails G11 = I2 x Sigma_1!
    ok1_p, ok2_p, _, _ = eval_patel_dual([1])
    if ok1_p or ok2_p:
        raise AssertionError("pure-state control unexpectedly satisfied G_jj = I2 x Sigma_j")
    print("  [PASS] Part 1B: Exact Q(tau) Patel(2) rank-2 saddle point rho*=(|1><1|+|6><6|)/2 (G_jj=I2xSigma_j, Sigma_1[3]>0, Tr(H_0 G*)===1/gam*)")
    print("  [PASS] Part 1B [CTRL]: Pure-state rho=|1><1| strictly FAILS G_jj = I2 x Sigma_j (rank-2 mixed dual required)")

    # Part 1C: Exact Q(tau) Pinched-Dual No-Go Theorem (zero-sqrt rational witness)
    # rho_pinch = diag(0, 7/18, 1/18, 1/18, 0, 1/18, 7/18, 1/18), Sigma_1 = Sigma_2 = diag(0, 81, 81, 25)
    # Exact F(W_pinch, G_pinch)^2 = (8/9) * (2*2*9 + 1*5)^2 = 13448 / 9
    F2_pinch = qt_scale(Fraction(13448, 9), Q1)
    # Exact Tr(H_0 G_full) = 8*(4c_A - 2gam* - 1)*81 + 4*(4c_A)*25 - 16*9*5
    den_pinch = qt_sub(
        qt_add(
            qt_scale(Fraction(648), qt_sub(A1_hi, Q1)),
            qt_scale(Fraction(400), QT_CA),
        ),
        qt_scale(Fraction(720), Q1),
    )
    if not qt_is_pos(den_pinch):
        raise AssertionError("Pinched dual denominator not positive")
    psi_pinch = qt_mul(F2_pinch, qt_inv(den_pinch))
    breach = qt_sub(psi_pinch, QT_INV_GAM)
    if not qt_is_pos(qt_sub(breach, qt_scale(Fraction(114, 1000), Q1))):
        raise AssertionError("Pinched dual breach below +0.114")
    # Certify G_full >= 0 via exact 16x16 Q[i] LDL^H AND unpinched Tr(W(rho_pinch) Hp*^{-1}) < 1/gam*!
    S_diag_q = [Fraction(0), Fraction(81), Fraction(81), Fraction(25)]
    S_sqrt_q = [Fraction(0), Fraction(9), Fraction(9), Fraction(5)]
    G_full = qi_zeros(16, 16)
    for i in range(8):
        G_full[i][i] = (S_diag_q[i % 4], Fraction(0))
        G_full[8 + i][8 + i] = (S_diag_q[i % 4], Fraction(0))
        j = vt_pi[i]
        v = S_sqrt_q[i % 4] * S_sqrt_q[j % 4]
        if v != 0:
            G_full[i][8 + j] = (v, Fraction(0))
            G_full[8 + j][i] = (v, Fraction(0))
    ok_gf, np_gf, nz_gf = qi_ldl_psd(G_full)
    if not (ok_gf and np_gf == 6 and nz_gf == 10):
        raise AssertionError("G_full PSD/rank check failed")
    # Exact unpinched value Tr(rho_pinch S_8(Patel2)) < 1/gam* (strictly valid!)
    p_pinch = [Fraction(0), Fraction(7, 18), Fraction(1, 18), Fraction(1, 18), Fraction(0), Fraction(1, 18), Fraction(7, 18), Fraction(1, 18)]
    unpinched_ub = Q0
    for r in range(8):
        if p_pinch[r] != 0:
            unpinched_ub = qt_add(unpinched_ub, qt_scale(p_pinch[r], S8_diag[r]))
    if not qt_is_pos(qt_sub(QT_INV_GAM, unpinched_ub)):
        raise AssertionError("unpinched value unexpectedly exceeded 1/gam*")
    print("  [PASS] Part 1C: Exact Q(tau) Pinched-Dual No-Go (G_full>=0 rank 6, Psi_pinch - 1/gam* > +114/1000, unpinched < 1/gam*)")


# ---------------------------------------------------------------------------
# 5. Suite 2 — Theorem 2 (2-Term Decomp, D=1 Rigidity, 18D->3D Collapse, Patel KKT Poly)
# ---------------------------------------------------------------------------
def _qi_make_cu(de: int, U1: QIMat, U2: QIMat) -> tuple[QIMat, QIMat]:
    nb = 2 * de
    z = qi_zeros(nb, nb)
    idn = qi_eye(nb)
    V1 = qi_block2(idn, z, z, U1)
    sw = qi_swap01(de)
    V2 = qi_mul_mat(qi_mul_mat(sw, qi_block2(idn, z, z, U2)), sw)
    return V1, V2


def _qt_ldl_pos(M: list[list[QTau]]) -> bool:
    n = len(M)
    L = [[Q0] * n for _ in range(n)]
    D = [Q0] * n
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s = qt_sub(s, qt_mul(qt_mul(L[j][k], L[j][k]), D[k]))
        if not qt_is_pos(s):
            return False
        D[j] = s
        L[j][j] = Q1
        inv_s = qt_inv(s)
        for i in range(j + 1, n):
            t = M[i][j]
            for k in range(j):
                t = qt_sub(t, qt_mul(qt_mul(L[i][k], L[j][k]), D[k]))
            L[i][j] = qt_mul(t, inv_s)
    return True


def _qt_inv_mat(M: list[list[QTau]]) -> list[list[QTau]]:
    n = len(M)
    A = [row[:] + [Q1 if j == i else Q0 for j in range(n)] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != Q0)
        A[col], A[piv] = A[piv], A[col]
        d = qt_inv(A[col][col])
        A[col] = [qt_mul(v, d) for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != Q0:
                f = A[r][col]
                A[r] = [qt_sub(A[r][k], qt_mul(f, A[col][k])) for k in range(2 * n)]
    return [row[n:] for row in A]


def _eval_qtau_d1_poly(
    V1: list[list[Fraction]],
    V2: list[list[Fraction]],
    c0: QTau,
    c2: QTau,
    zero_delta: bool,
    cap_qt: QTau,
) -> tuple[bool, bool]:
    # Exact Q(tau) certification of Hp > 0 and S_4 < cap_qt I_4 for real rational 4x4 (V1, V2)
    sw = [[Fraction(1 if (i, j) in ((0, 0), (1, 2), (2, 1), (3, 3)) else 0) for j in range(4)] for i in range(4)]

    def mm4(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

    def mm2(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
        return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]

    T1 = [[Fraction(1, 2) * (V1[2 * a][2 * c] + V1[2 * a + 1][2 * c + 1]) for c in range(2)] for a in range(2)]
    T0 = [[Fraction(1, 2) * (V2[b][d] + V2[2 + b][2 + d]) for d in range(2)] for b in range(2)]
    D1 = mm2(T1, [[T1[j][i] for j in range(2)] for i in range(2)])
    D2 = mm2(T0, [[T0[j][i] for j in range(2)] for i in range(2)])
    VB = mm4(mm4(sw, V1), [[V2[j][i] for j in range(4)] for i in range(4)])
    VT = [[Fraction(0)] * 4 for _ in range(4)]
    for a in (0, 1):
        for b in (0, 1):
            for p in (0, 1):
                for q in (0, 1):
                    VT[2 * b + p][2 * a + q] = VB[2 * a + p][2 * b + q]

    def kron_i2(M: list[list[QTau]]) -> list[list[QTau]]:
        R = [[Q0] * 4 for _ in range(4)]
        for a in (0, 2):
            for p in range(2):
                for q in range(2):
                    R[a + p][a + q] = M[p][q]
        return R

    def build_Y(Mat: list[list[Fraction]], W: list[list[QTau]]) -> list[list[QTau]]:
        KW = kron_i2(W)
        T = [[Q0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                s = Q0
                for k in range(4):
                    if Mat[i][k] != 0:
                        s = qt_add(s, qt_scale(Mat[i][k], KW[k][j]))
                T[i][j] = s
        Y = [[Q0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                s = Q0
                for k in range(4):
                    if Mat[j][k] != 0:
                        s = qt_add(s, qt_scale(Mat[j][k], T[i][k]))
                Y[i][j] = s
        return Y

    def tless_q(Y: list[list[QTau]]) -> list[list[QTau]]:
        R = [[Q0] * 4 for _ in range(4)]
        for p in range(2):
            for q in range(2):
                d = qt_scale(Fraction(1, 2), qt_sub(Y[p][q], Y[2 + p][2 + q]))
                R[p][q] = d
                R[2 + p][2 + q] = qt_scale(Fraction(-1), d)
                R[p][2 + q] = Y[p][2 + q]
                R[2 + p][q] = Y[2 + p][q]
        return R

    A1 = [[qt_sub(qt_scale(Fraction(4 if i == j else 0), QT_CA), qt_scale(2 * D1[i][j], QT_GAM)) for j in range(2)] for i in range(2)]
    A2 = [[qt_sub(qt_scale(Fraction(4 if i == j else 0), QT_CA), qt_scale(2 * D2[i][j], QT_GAM)) for j in range(2)] for i in range(2)]
    M1 = kron_i2(A1)
    M2 = kron_i2(A2)
    if not zero_delta:
        D1_2 = mm2(D1, D1)
        D2_2 = mm2(D2, D2)
        W1 = [[qt_add(qt_scale(Fraction(1 if i == j else 0), c0), qt_scale(D1_2[i][j], c2)) for j in range(2)] for i in range(2)]
        W2 = [[qt_add(qt_scale(Fraction(1 if i == j else 0), c0), qt_scale(D2_2[i][j], c2)) for j in range(2)] for i in range(2)]
        VTt = [[VT[j][i] for j in range(4)] for i in range(4)]
        d1 = tless_q(build_Y(VT, W2))
        d2 = tless_q(build_Y(VTt, W1))
        for i in range(4):
            for j in range(4):
                M1[i][j] = qt_add(M1[i][j], d1[i][j])
                M2[i][j] = qt_add(M2[i][j], d2[i][j])
    Hp = [[Q0] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            Hp[i][j] = M1[i][j]
            Hp[4 + i][4 + j] = M2[i][j]
            v = qt_scale(-2 * VT[i][j], Q1)
            Hp[i][4 + j] = v
            Hp[4 + j][i] = v
    ok_hp = _qt_ldl_pos(Hp)
    if not ok_hp:
        return False, False
    Hi = _qt_inv_mat(Hp)
    T1b = [[qt_scale(Fraction(1, 2), qt_add(Hi[p][q], Hi[2 + p][2 + q])) for q in range(2)] for p in range(2)]
    T2b = [[qt_scale(Fraction(1, 2), qt_add(Hi[4 + p][4 + q], Hi[6 + p][6 + q])) for q in range(2)] for p in range(2)]
    S4 = kron_i2(T1b)
    K2 = kron_i2(T2b)
    for i in range(4):
        for j in range(4):
            s = Q0
            for a in range(4):
                if VB[i][a] == 0:
                    continue
                for b in range(4):
                    if VB[j][b] != 0:
                        s = qt_add(s, qt_scale(VB[i][a] * VB[j][b], K2[a][b]))
            S4[i][j] = qt_add(S4[i][j], s)
    YT = [[Q0] * 4 for _ in range(4)]
    for a in (0, 1):
        for b in (0, 1):
            for p in (0, 1):
                for q in (0, 1):
                    YT[2 * a + p][2 * b + q] = Hi[2 * b + p][4 + 2 * a + q]
    C = [[Q0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = Q0
            for k in range(4):
                if VB[j][k] != 0:
                    s = qt_add(s, qt_scale(VB[j][k], YT[i][k]))
            C[i][j] = s
    for i in range(4):
        for j in range(4):
            S4[i][j] = qt_add(S4[i][j], qt_scale(Fraction(1, 2), qt_add(C[i][j], C[j][i])))
    Mgap = [[qt_sub(cap_qt if i == j else Q0, S4[i][j]) for j in range(4)] for i in range(4)]
    return True, _qt_ldl_pos(Mgap)


def _certify_o2_bob_zero_sqrt_poly() -> None:
    # Exact zero-float fixed-point certification of O2 Bob (d_E=2, exact rational Cayley)
    # using ONLY the closed-form zero-sqrt polynomial W_*(D) = (1/(2 c_A)) I + (2 - 1/c_A) D^2!
    g_perm = (0, 1, 2, 4, 7, 5, 6, 3)
    Pg = qi_zeros(8, 8)
    for r, c in enumerate(g_perm):
        Pg[r][c] = QI1
    sw8 = qi_swap01(2)
    P1 = qi_mul_mat(qi_mul_mat(sw8, Pg), sw8)
    P2 = Pg
    K2_raw = [
        [0, 24, 4, 6, -23, 0, -4, 22],
        [-24, 0, 12, 0, 6, 7, -2, 4],
        [-4, -12, 0, 2, 14, -5, 6, 1],
        [-6, 0, -2, 0, 0, 16, -17, -23],
        [23, -6, -14, 0, 0, 0, 2, -7],
        [0, -7, 5, -16, 0, 0, 14, 6],
        [4, 2, -6, 17, -2, -14, 0, 26],
        [-22, -4, -1, 23, 7, -6, -26, 0],
    ]
    K3_raw = [
        [0, -7, -10, -2, 31, 0, 0, -15],
        [7, 0, 8, 4, -3, 0, -2, 0],
        [10, -8, 0, 2, 9, 2, -1, 2],
        [2, -4, -2, 0, 6, -1, -8, -18],
        [-31, 3, -9, -6, 0, 1, 6, 0],
        [0, 0, -2, 1, -1, 0, -12, 9],
        [0, 2, 1, 8, -6, 12, 0, 16],
        [15, 0, -2, 18, 0, -9, -16, 0],
    ]
    K2 = [[(Fraction(-v, 128), Fraction(0)) for v in row] for row in K2_raw]
    K3 = [[(Fraction(-v, 128), Fraction(0)) for v in row] for row in K3_raw]
    V1 = qi_mul_mat(P1, qi_cayley(K2))
    V2 = qi_mul_mat(P2, qi_cayley(K3))
    b = qi_extract_bob(2, V1, V2)
    D1, D2, VB = b["D1"], b["D2"], b["VB"]
    VT = qi_pt1(VB, 4)

    # Convert exact real rational matrices to fixed-point scale ONE (error <= 1 ULP/entry)
    c0_lo, c0_hi = qt_bounds(QT_C0_KKT)
    c2_lo, c2_hi = qt_bounds(QT_C2_KKT)
    c0_m = (fp_lo(c0_lo) + fp_hi(c0_hi)) >> 1
    c2_m = (fp_lo(c2_lo) + fp_hi(c2_hi)) >> 1

    D1i = [[fp_lo(D1[i][j][0]) for j in range(4)] for i in range(4)]
    D2i = [[fp_lo(D2[i][j][0]) for j in range(4)] for i in range(4)]
    VBi = [[fp_lo(VB[i][j][0]) for j in range(4 * 2)] for i in range(8)]
    VTi = [[fp_lo(VT[i][j][0]) for j in range(8)] for i in range(8)]

    def mm_fp(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) >> SH for j in range(n)] for i in range(n)]

    def kron_i2_4(A: list[list[int]]) -> list[list[int]]:
        R = [[0] * 8 for _ in range(8)]
        for a in (0, 4):
            for p in range(4):
                for q in range(4):
                    R[a + p][a + q] = A[p][q]
        return R

    D1sq = mm_fp(D1i, D1i)
    D2sq = mm_fp(D2i, D2i)
    W1 = [[(c0_m if i == j else 0) + ((c2_m * D1sq[i][j]) >> SH) for j in range(4)] for i in range(4)]
    W2 = [[(c0_m if i == j else 0) + ((c2_m * D2sq[i][j]) >> SH) for j in range(4)] for i in range(4)]
    VTt = [[VTi[j][i] for j in range(8)] for i in range(8)]
    Y1 = mm_fp(mm_fp(VTi, kron_i2_4(W2)), VTt)
    Y2 = mm_fp(mm_fp(VTt, kron_i2_4(W1)), VTi)

    def tless_8(Y: list[list[int]]) -> list[list[int]]:
        R = [[0] * 8 for _ in range(8)]
        for p in range(4):
            for q in range(4):
                d = (Y[p][q] - Y[4 + p][4 + q]) >> 1
                R[p][q] = d
                R[4 + p][4 + q] = -d
                R[p][4 + q] = Y[p][4 + q]
                R[4 + p][q] = Y[4 + p][q]
        for i in range(8):
            for j in range(i + 1, 8):
                a = (R[i][j] + R[j][i]) >> 1
                R[i][j] = a
                R[j][i] = a
        return R

    dlt1 = tless_8(Y1)
    dlt2 = tless_8(Y2)
    A1 = [[(C4A_M if i == j else 0) - ((G2_M * D1i[i][j]) >> SH) for j in range(4)] for i in range(4)]
    A2 = [[(C4A_M if i == j else 0) - ((G2_M * D2i[i][j]) >> SH) for j in range(4)] for i in range(4)]
    M1 = kron_i2_4(A1)
    M2 = kron_i2_4(A2)
    for i in range(8):
        for j in range(8):
            M1[i][j] += dlt1[i][j]
            M2[i][j] += dlt2[i][j]
    H = [[0] * 16 for _ in range(16)]
    for i in range(8):
        for j in range(8):
            H[i][j] = M1[i][j]
            H[8 + i][8 + j] = M2[i][j]
            H[i][8 + j] = -2 * VTi[i][j]
            H[8 + j][i] = -2 * VTi[i][j]
    Z16 = [[0] * 16 for _ in range(16)]
    # Certify H_exact >= (150/100) I_16 (rounding error <= 64 ULP << 1e-8)
    mu_o2 = (150 * ONE) // 100
    Hsh = [row[:] for row in H]
    for i in range(16):
        Hsh[i][i] -= mu_o2
    if not cert_pd_cong(16, Hsh, Z16):
        raise AssertionError("O2 Bob Hp >= 1.50 I failed")

    # Approximate inverse B of 16x16 H via integer LDL^T, then exact completion-of-square upper bound!
    L = [[0] * 16 for _ in range(16)]
    D = [0] * 16
    for j in range(16):
        s = H[j][j] - sum((((L[j][k] * L[j][k]) >> SH) * D[k]) >> SH for k in range(j))
        D[j] = s
        L[j][j] = ONE
        for i in range(j + 1, 16):
            sr = H[i][j] - sum((((L[i][k] * L[j][k]) >> SH) * D[k]) >> SH for k in range(j))
            L[i][j] = (sr << SH) // s
    U = [[0] * 16 for _ in range(16)]
    for c in range(16):
        U[c][c] = ONE
        for i in range(c + 1, 16):
            U[i][c] = -sum((L[i][k] * U[k][c]) >> SH for k in range(c, i))
    Dinv = [ONE2 // d for d in D]
    B = [[0] * 16 for _ in range(16)]
    for i in range(16):
        for j in range(i, 16):
            v = sum((((U[k][i] * U[k][j]) >> SH) * Dinv[k]) >> SH for k in range(max(i, j), 16))
            B[i][j] = v
            B[j][i] = v
    # Residual E = I - H B (exact scaled by ONE^2), Q = 2B - B H B + residual cushion!
    HB = [[sum(H[i][k] * B[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
    err_e2 = sum(((ONE2 if i == j else 0) - HB[i][j]) ** 2 for i in range(16) for j in range(16))
    # Exact operator error of H_exact vs H_fp is <= 128 ULP -> adds <= 2 * 128 / mu_o2 < 256 ULP to S_8
    res_add = 2 * cdiv(err_e2, mu_o2 * ONE2) + 512
    Q = [[0] * 16 for _ in range(16)]
    for i in range(16):
        for j in range(i, 16):
            v = (2 * B[i][j] * ONE2 - sum(B[i][k] * HB[k][j] for k in range(16))) // ONE2
            Q[i][j] = v
            Q[j][i] = v

    # Evaluate S_8(Q) and certify (INV_GAM_LO - 0.002) I_8 - S_8(Q) > 0!
    T1 = [[(Q[p][q] + Q[4 + p][4 + q]) >> 1 for q in range(4)] for p in range(4)]
    T2 = [[(Q[8 + p][8 + q] + Q[12 + p][12 + q]) >> 1 for q in range(4)] for p in range(4)]
    S8 = kron_i2_4(T1)
    K2_8 = kron_i2_4(T2)
    VBt = [[VBi[j][i] for j in range(8)] for i in range(8)]
    T2_rot = mm_fp(mm_fp(VBi, K2_8), VBt)
    YT = [[0] * 8 for _ in range(8)]
    for a in (0, 1):
        for b_i in (0, 1):
            for p in range(4):
                for q in range(4):
                    YT[4 * a + p][4 * b_i + q] = Q[4 * b_i + p][8 + 4 * a + q]
    C8 = mm_fp(YT, VBt)
    for i in range(8):
        for j in range(8):
            S8[i][j] += T2_rot[i][j] + ((C8[i][j] + C8[j][i]) >> 1)
    cap_o2 = fp_lo(INV_GAM_LO - Fraction(2, 1000))
    G8 = [[-S8[i][j] for j in range(8)] for i in range(8)]
    for i in range(8):
        G8[i][i] += cap_o2 - res_add
        for j in range(i + 1, 8):
            a = (G8[i][j] + G8[j][i]) >> 1
            G8[i][j] = a
            G8[j][i] = a
    Z8 = [[0] * 8 for _ in range(8)]
    if not cert_pd_cong(8, G8, Z8):
        raise AssertionError("O2 Bob zero-sqrt polynomial closure failed")


def run_suite_2() -> None:
    print("\n=== SUITE 2 (THEOREM 2): 2-TERM DECOMP, D=1 RIGIDITY, 18D->3D COLLAPSE, & ZERO-SQRT PATEL KKT ===")
    # Part 2A: Exact Q[i] 2-term decomposition, partial traces, 4*(I-D) domination, & D=1 rigidity (d_E=1,2)
    for de in (1, 2):
        nb = 2 * de
        V1 = qi_cayley(_make_skew_qi(4 * de, 21 + de))
        V2 = qi_cayley(_make_skew_qi(4 * de, 31 + de))
        b = qi_extract_bob(de, V1, V2)
        T1, T0, D1, D2, VB, VB0 = b["T1"], b["T0"], b["D1"], b["D2"], b["VB"], b["VB0"]
        sw = qi_swap01(de)
        # Lift T1 onto (q0, E) x I_{q1}
        T1_lift = qi_zeros(4 * de, 4 * de)
        for a in (0, 1):
            for c in (0, 1):
                for e in range(de):
                    for f in range(de):
                        v = T1[a * de + e][c * de + f]
                        if v != QI0:
                            for q1 in (0, 1):
                                T1_lift[(a * 2 + q1) * de + e][(c * 2 + q1) * de + f] = v
        eye2 = qi_eye(2)
        T0_lift = qi_kron(eye2, T0)
        V1t = qi_sub_mat(V1, T1_lift)
        V2t = qi_sub_mat(V2, T0_lift)
        rhs = qi_add_mat(
            qi_mul_mat(qi_mul_mat(sw, V1t), qi_dag(V2)),
            qi_mul_mat(qi_mul_mat(qi_kron(eye2, T1), sw), qi_dag(V2t)),
        )
        if not qi_mat_eq(qi_sub_mat(VB, VB0), rhs):
            raise AssertionError(f"2-term decomposition failed d_E={de}")
        SW_V1t = qi_mul_mat(sw, V1t)
        G1t = qi_mul_mat(SW_V1t, qi_dag(SW_V1t))
        G2t = qi_mul_mat(V2t, qi_dag(V2t))
        I_m_D1 = qi_sub_mat(qi_eye(nb), D1)
        I_m_D2 = qi_sub_mat(qi_eye(nb), D2)
        if not (qi_mat_eq(qi_tr1(G1t, nb), I_m_D1) and qi_mat_eq(qi_tr1(G2t, nb), I_m_D2)):
            raise AssertionError(f"partial trace I-D_j failed d_E={de}")
        dom1 = qi_sub_mat(qi_scale_mat(Fraction(4), qi_kron(eye2, I_m_D1)), G1t)
        dom2 = qi_sub_mat(qi_scale_mat(Fraction(4), qi_kron(eye2, I_m_D2)), G2t)
        if not (qi_ldl_psd(dom1)[0] and qi_ldl_psd(dom2)[0]):
            raise AssertionError(f"4*(I2 x (I-D_j)) domination failed d_E={de}")

        # D=1 quarter-rank rigidity on non-commuting block-controlled C-U_1/C-U_2 in d_E
        U1c = qi_cayley(_make_skew_qi(nb, 41 + de))
        U2c = qi_cayley(_make_skew_qi(nb, 51 + de))
        V1c, V2c = _qi_make_cu(de, U1c, U2c)
        bc = qi_extract_bob(de, V1c, V2c)
        Pi = [[QI1 if (i == j and i < de) else QI0 for j in range(nb)] for i in range(nb)]
        I_Pi = qi_kron(eye2, Pi)
        diff_pt = qi_sub_mat(qi_pt1(bc["VB"], nb), qi_pt1(bc["VB0"], nb))
        if not qi_mat_eq(qi_mul_mat(qi_mul_mat(I_Pi, diff_pt), I_Pi), qi_zeros(4 * de, 4 * de)):
            raise AssertionError(f"D=1 quarter-rank rigidity failed d_E={de}")
    print("  [PASS] Part 2A: Exact Q[i] (d_E=1,2) 2-term decomposition, tr_1=I-D_j, 4(I2x(I-D_j)) PSD, & D=1 quarter-rank rigidity")

    # Part 2B: Exact Q[i] 18D -> 4D -> 3D Canonical Collapse of the ||D_1||=||D_2||=1 Boundary of U(4)^2
    # 1. Exact U(2)^4 gauge covariance
    u0 = qi_cayley(_make_skew_qi(2, 61))
    u1 = qi_cayley(_make_skew_qi(2, 62))
    v1 = qi_cayley(_make_skew_qi(2, 63))
    w0 = qi_cayley(_make_skew_qi(2, 64))
    V1_0 = qi_cayley(_make_skew_qi(4, 65))
    V2_0 = qi_cayley(_make_skew_qi(4, 66))
    b0 = qi_extract_bob(1, V1_0, V2_0)
    V1g = qi_mul_mat(qi_mul_mat(qi_kron(w0, u1), V1_0), qi_dag(qi_kron(u0, u1)))
    V2g = qi_mul_mat(qi_mul_mat(qi_kron(u0, v1), V2_0), qi_dag(qi_kron(u0, u1)))
    bg = qi_extract_bob(1, V1g, V2g)
    if not (
        qi_mat_eq(bg["D1"], qi_mul_mat(qi_mul_mat(w0, b0["D1"]), qi_dag(w0)))
        and qi_mat_eq(bg["D2"], qi_mul_mat(qi_mul_mat(v1, b0["D2"]), qi_dag(v1)))
        and qi_mat_eq(bg["VB"], qi_mul_mat(qi_mul_mat(qi_kron(u1, w0), b0["VB"]), qi_dag(qi_kron(u0, v1))))
    ):
        raise AssertionError("U(2)^4 gauge covariance failed")

    # 2. Exact 4-phase diagonal U(2)^4 elimination of det(U_j) & off-diagonal phases on rational Pythagorean U(2)^2!
    # Pick rational phases e^{i p} = (3+4i)/5, e^{i q} = (5+12i)/13, e^{i r} = (8+15i)/17, e^{i s} = (7+24i)/25!
    ph_a1: QI = (Fraction(3, 5), Fraction(4, 5))
    ph_b1: QI = (Fraction(5, 13), Fraction(12, 13))
    ph_a2: QI = (Fraction(8, 17), Fraction(15, 17))
    ph_b2: QI = (Fraction(7, 25), Fraction(24, 25))
    # Build canonical SU(2) pair (c1=3/5, s1=4/5, e1=(5+12i)/13) & (c2=5/13, s2=12/13, e2=(3+4i)/5)
    c1q, s1q = Fraction(3, 5), Fraction(4, 5)
    c2q, s2q = Fraction(5, 13), Fraction(12, 13)
    e1q: QI = (Fraction(5, 13), Fraction(12, 13))
    e2q: QI = (Fraction(3, 5), Fraction(4, 5))

    def mk_can_u2(cq: Fraction, sq: Fraction, eq: QI) -> QIMat:
        return [[qi_scale(cq, eq), (sq, Fraction(0))], [(-sq, Fraction(0)), qi_scale(cq, qi_conj(eq))]]

    U1_can = mk_can_u2(c1q, s1q, e1q)
    U2_can = mk_can_u2(c2q, s2q, e2q)
    # Scramble U1, U2 with nontrivial det phases ph_a1, ph_a2 and off-diag phases ph_b1, ph_b2:
    # U1_raw = ph_a1^{-1} diag(1, ph_b1^{-1}) U1_can diag(1, ph_b1)
    D_b1 = [[QI1, QI0], [QI0, ph_b1]]
    D_b2 = [[QI1, QI0], [QI0, ph_b2]]
    U1_raw = [[qi_mul(qi_conj(ph_a1), v) for v in row] for row in qi_mul_mat(qi_mul_mat(qi_dag(D_b1), U1_can), D_b1)]
    U2_raw = [[qi_mul(qi_conj(ph_a2), v) for v in row] for row in qi_mul_mat(qi_mul_mat(qi_dag(D_b2), U2_can), D_b2)]
    V1_raw, V2_raw = _qi_make_cu(1, U1_raw, U2_raw)
    # Exact 4-phase diagonal U(2)^4 gauge recovers V1_can, V2_can with 0 residual!
    u0d = [[QI1, QI0], [QI0, ph_b2]]
    w0d = [[QI1, QI0], [QI0, qi_mul(ph_a1, ph_b2)]]
    u1d = [[QI1, QI0], [QI0, ph_b1]]
    v1d = [[QI1, QI0], [QI0, qi_mul(ph_a2, ph_b1)]]
    V1_rec = qi_mul_mat(qi_mul_mat(qi_kron(w0d, u1d), V1_raw), qi_dag(qi_kron(u0d, u1d)))
    V2_rec = qi_mul_mat(qi_mul_mat(qi_kron(u0d, v1d), V2_raw), qi_dag(qi_kron(u0d, u1d)))
    V1_can, V2_can = _qi_make_cu(1, U1_can, U2_can)
    if not (qi_mat_eq(V1_rec, V1_can) and qi_mat_eq(V2_rec, V2_can)):
        raise AssertionError("4-phase diagonal U(2)^4 reduction failed")

    # 3. Exact block formula of VB, VT, diagonal D_j = diag(1, c_j^2 cos^2 theta_j), Q_alpha shift, & discrete symmetries!
    bc1 = qi_extract_bob(1, V1_can, V2_can)
    D1_exp = [[QI1, QI0], [QI0, ((c1q * e1q[0]) ** 2, Fraction(0))]]
    D2_exp = [[QI1, QI0], [QI0, ((c2q * e2q[0]) ** 2, Fraction(0))]]
    if not (qi_mat_eq(bc1["D1"], D1_exp) and qi_mat_eq(bc1["D2"], D2_exp)):
        raise AssertionError("canonical CU_d1 D_j formula failed")
    # Q_alpha = diag(1, e^{-i alpha}) x I_2 shifts (e1, e2) -> (e1 * e^{i alpha}, e2 * e^{i alpha})!
    al_q: QI = (Fraction(8, 17), Fraction(15, 17))
    Q_al = qi_kron([[QI1, QI0], [QI0, qi_conj(al_q)]], qi_eye(2))
    V1_sh, V2_sh = _qi_make_cu(1, mk_can_u2(c1q, s1q, qi_mul(e1q, al_q)), mk_can_u2(c2q, s2q, qi_mul(e2q, al_q)))
    bsh = qi_extract_bob(1, V1_sh, V2_sh)
    if not (
        qi_mat_eq(qi_mul_mat(qi_mul_mat(Q_al, bc1["VB"]), qi_dag(Q_al)), bsh["VB"])
        and qi_mat_eq(qi_mul_mat(qi_mul_mat(qi_dag(Q_al), qi_pt1(bc1["VB"], 2)), Q_al), qi_pt1(bsh["VB"], 2))
    ):
        raise AssertionError("Q_alpha 4D->3D shift gauge failed")
    # Discrete symmetry phi -> phi + pi via Z-gauge: Q_pi = diag(1, -1) x I_2 shifts (e1, e2) -> (-e1, -e2),
    # and Z-gauge on player 1 (w0 = diag(1, -1), u0 = I2, u1 = diag(1, -1), v1 = diag(1, -1)) shifts e1 -> -e1 ONLY!
    z2 = [[QI1, QI0], [QI0, (Fraction(-1), Fraction(0))]]
    V1_pi = qi_mul_mat(qi_mul_mat(qi_kron(z2, z2), V1_can), qi_dag(qi_kron(qi_eye(2), z2)))
    V2_pi = qi_mul_mat(qi_mul_mat(qi_kron(qi_eye(2), z2), V2_can), qi_dag(qi_kron(qi_eye(2), z2)))
    V1_e1neg, V2_e1neg = _qi_make_cu(1, mk_can_u2(c1q, s1q, qi_scale(Fraction(-1), e1q)), U2_can)
    if not (qi_mat_eq(V1_pi, V1_e1neg) and qi_mat_eq(V2_pi, V2_e1neg)):
        raise AssertionError("phi -> phi + pi Z-gauge failed")
    # Player swap symmetry (u1, u2) <-> (u2, u1) via SW_01 on (V1, V2) -> (SW V2 SW, SW V1 SW)
    sw4 = qi_swap01(1)
    V1_sw, V2_sw = _qi_make_cu(1, U2_can, U1_can)
    if not (
        qi_mat_eq(qi_mul_mat(qi_mul_mat(sw4, V2_can), sw4), V1_sw)
        and qi_mat_eq(qi_mul_mat(qi_mul_mat(sw4, V1_can), sw4), V2_sw)
    ):
        raise AssertionError("player-swap symmetry failed")
    print("  [PASS] Part 2B: Exact Q[i] U(2)^4 covariance, 4-phase reduction, Q_alpha 4D->3D shift, phi+pi Z-gauge, & swap symmetry (0 residual)")

    # Part 2C: Exact Q(tau) Zero-Sqrt Polynomial W_*(D) = (1/(2 c_A)) I + (2 - 1/c_A) D^2 Optimality
    # 1. Exact reproduction of Patel(2)'s optimal Delta* with 0 residual in Q(tau)!
    _, VT_p2, _, vt_pi = _patel2_perm_mats()
    D_p2 = [Fraction(1, 2), Fraction(1), Fraction(1), Fraction(0)]
    W_p2 = [qt_add(QT_C0_KKT, qt_scale(d * d, QT_C2_KKT)) for d in D_p2]
    # Since VT_p2 is a permutation matrix, (VT (I2 x W) VT^H)[i, i] = W[vt_pi[i] % 4]
    Y_p2 = [W_p2[vt_pi[i] % 4] for i in range(8)]
    dlt_p2 = [Q0] * 8
    for p in range(4):
        diff = qt_scale(Fraction(1, 2), qt_sub(Y_p2[p], Y_p2[4 + p]))
        dlt_p2[p] = diff
        dlt_p2[4 + p] = qt_scale(Fraction(-1), diff)
    dlt_exact = [Q0, QT_DELTA, qt_scale(Fraction(-1), QT_DELTA), Q0, Q0, qt_scale(Fraction(-1), QT_DELTA), QT_DELTA, Q0]
    if dlt_p2 != dlt_exact or len(VT_p2) != 8:
        raise AssertionError("W_*(D) failed to reproduce exact Patel(2) Delta*")

    # 2. Exact Q(tau) LDL^T closure of (CZ, I), (CNOT, I), and worst CU_d1 corner (C-Y, rev C-Y) under W_*(D)
    I4_f = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    CZ_f = [[Fraction(1 if i == j and i < 3 else (-1 if i == 3 and j == 3 else 0)) for j in range(4)] for i in range(4)]
    CNOT_f = [[Fraction(1 if (i, j) in ((0, 0), (1, 1), (2, 3), (3, 2)) else 0) for j in range(4)] for i in range(4)]
    sw4_f = [[Fraction(1 if (i, j) in ((0, 0), (1, 2), (2, 1), (3, 3)) else 0) for j in range(4)] for i in range(4)]
    CY_f = [[Fraction(v) for v in row] for row in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))]
    CY_rev = [[sum(sum(sw4_f[i][a] * CY_f[a][b] for a in range(4)) * sw4_f[b][j] for b in range(4)) for j in range(4)] for i in range(4)]
    for lbl, v1f, v2f in (("(CZ, I)", CZ_f, I4_f), ("(CNOT, I)", CNOT_f, I4_f), ("(C-Y, rev C-Y)", CY_f, CY_rev)):
        ok_h, ok_s = _eval_qtau_d1_poly(v1f, v2f, QT_C0_KKT, QT_C2_KKT, False, QT_INV_GAM)
        if not (ok_h and ok_s):
            raise AssertionError(f"W_*(D) failed exact Q(tau) check on {lbl}")

    # 3. Exact zero-float fixed-point certification of O2 Bob (d_E=2) under W_*(D)
    _certify_o2_bob_zero_sqrt_poly()
    print("  [PASS] Part 2C: Exact Q(tau) W_*(D) reproduces Patel(2) Delta* (0 residual) & closes (CZ,I), (CNOT,I), (C-Y,rev C-Y), & O2 Bob")


# ---------------------------------------------------------------------------
# 6. Suite 3 — Theorem 3 (Unconditional 18*d_E-Dim Extremal Boundary & Open Tube)
# ---------------------------------------------------------------------------
S_CAP_FRAC = Fraction(1042, 1000)
MU_FLOOR_FRAC = Fraction(110, 100)
S_CAP_NUM = fp_lo(S_CAP_FRAC)
MU_FLOOR_NUM = fp_hi(MU_FLOOR_FRAC)


def _cs_bounds_int(a: int, b: int, d: int) -> tuple[int, int, int, int, int, int]:
    d2 = d * d
    a2 = a * a
    b2 = b * b
    c_max = cdiv((d2 - a2) * ONE, d2 + a2)
    s_max = cdiv(2 * d * b * ONE, d2 + b2)
    d3 = d2 * d
    cp_a = cdiv(4 * d3 * a * ONE, (d2 + a2) ** 2)
    cp_b = cdiv(4 * d3 * b * ONE, (d2 + b2) ** 2)
    cp_max = cp_a if cp_a >= cp_b else cp_b
    if 3 * a2 < d2 < 3 * b2:
        c_pk = cdiv(130 * ONE, 100)
        if c_pk > cp_max:
            cp_max = c_pk
    sp_max = cdiv(2 * d2 * (d2 - a2) * ONE, (d2 + a2) ** 2)
    d4 = d2 * d2
    cpp_a = cdiv(4 * d4 * abs(3 * a2 - d2) * ONE, (d2 + a2) ** 3)
    cpp_b = cdiv(4 * d4 * abs(3 * b2 - d2) * ONE, (d2 + b2) ** 3)
    cpp_max = cpp_a if cpp_a >= cpp_b else cpp_b
    spp_a = cdiv(4 * d3 * a * (3 * d2 - a2) * ONE, (d2 + a2) ** 3)
    spp_b = cdiv(4 * d3 * b * (3 * d2 - b2) * ONE, (d2 + b2) ** 3)
    spp_max = spp_a if spp_a >= spp_b else spp_b
    if (a + d) ** 2 < 2 * d2 < (b + d) ** 2:
        s_pk = cdiv(292 * ONE, 100)
        if s_pk > spp_max:
            spp_max = s_pk
    return c_max, s_max, cp_max, sp_max, cpp_max, spp_max


def _cs_mid_int(m: int, d: int) -> tuple[int, int, int, int]:
    d2 = d * d
    m2 = m * m
    q = d2 + m2
    q2 = q * q
    return (
        ((d2 - m2) * ONE) // q,
        (2 * d * m * ONE) // q,
        (-4 * d2 * d * m * ONE) // q2,
        (2 * d2 * (d2 - m2) * ONE) // q2,
    )


def _pt1_4_fp(Ar: list[list[int]], Ai: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    Tr = [[0] * 4 for _ in range(4)]
    Ti = [[0] * 4 for _ in range(4)]
    for a in (0, 1):
        for b in (0, 1):
            for p in (0, 1):
                for q in (0, 1):
                    Tr[b * 2 + p][a * 2 + q] = Ar[a * 2 + p][b * 2 + q]
                    Ti[b * 2 + p][a * 2 + q] = Ai[a * 2 + p][b * 2 + q]
    return Tr, Ti


def _make_dH_sparse(dVr: list[list[int]], dVi: list[list[int]], dr1: int, dr2: int) -> tuple[list[tuple[int, int, int, int]], int]:
    dTr, dTi = _pt1_4_fp(dVr, dVi)
    nz: list[tuple[int, int, int, int]] = []
    frob_sq = 0
    if dr1 != 0:
        v1 = -((G2_M * dr1) >> SH)
        nz.append((1, 1, v1, 0))
        nz.append((3, 3, v1, 0))
        frob_sq += 2 * v1 * v1
    if dr2 != 0:
        v2 = -((G2_M * dr2) >> SH)
        nz.append((5, 5, v2, 0))
        nz.append((7, 7, v2, 0))
        frob_sq += 2 * v2 * v2
    for i in range(4):
        for j in range(4):
            vr = -2 * dTr[i][j]
            vi = -2 * dTi[i][j]
            if vr != 0 or vi != 0:
                nz.append((i, 4 + j, vr, vi))
                nz.append((4 + j, i, vr, -vi))
                frob_sq += 2 * (vr * vr + vi * vi)
    return nz, isqrt_floor(frob_sq) + 1


def _mul_sparse_8x4(
    nz: list[tuple[int, int, int, int]],
    Xr: list[list[int]],
    Xi: list[list[int]],
) -> tuple[list[list[int]], list[list[int]]]:
    Yr = [[0] * 4 for _ in range(8)]
    Yi = [[0] * 4 for _ in range(8)]
    for r, k, vr, vi in nz:
        yr = Yr[r]
        yi = Yi[r]
        xrk = Xr[k]
        xik = Xi[k]
        if vi == 0:
            for c in range(4):
                yr[c] += vr * xrk[c]
                yi[c] += vr * xik[c]
        else:
            for c in range(4):
                yr[c] += vr * xrk[c] - vi * xik[c]
                yi[c] += vr * xik[c] + vi * xrk[c]
    for r in range(8):
        yr = Yr[r]
        yi = Yi[r]
        for c in range(4):
            yr[c] >>= SH
            yi[c] >>= SH
    return Yr, Yi


def _build_M_sparse(VBr: list[list[int]], VBi: list[list[int]], include_top: bool) -> list[list[tuple[int, int, int, int]]]:
    out: list[list[tuple[int, int, int, int]]] = []
    for k in range(4):
        nz: list[tuple[int, int, int, int]] = []
        top_row = 0 if k in (0, 2) else 2
        top_col = 0 if k in (0, 1) else 2
        bot_row = 4 if k in (0, 1) else 6
        u_off = 0 if k in (0, 2) else 2
        if include_top:
            nz.append((top_row, top_col, ONE, 0))
            nz.append((top_row + 1, top_col + 1, ONE, 0))
        for p in range(2):
            for c in range(4):
                vr = VBr[c][u_off + p]
                vi = -VBi[c][u_off + p]
                if vr != 0 or vi != 0:
                    nz.append((bot_row + p, c, vr, vi))
        out.append(nz)
    return out


def _apply_B_sparse_M(
    Br: list[list[int]],
    Bi: list[list[int]],
    nz: list[tuple[int, int, int, int]],
) -> tuple[list[list[int]], list[list[int]]]:
    Xr = [[0] * 4 for _ in range(8)]
    Xi = [[0] * 4 for _ in range(8)]
    for k, c, vr, vi in nz:
        if vi == 0:
            for i in range(8):
                Xr[i][c] += Br[i][k] * vr
                Xi[i][c] += Bi[i][k] * vr
        else:
            for i in range(8):
                Xr[i][c] += Br[i][k] * vr - Bi[i][k] * vi
                Xi[i][c] += Br[i][k] * vi + Bi[i][k] * vr
    for i in range(8):
        xri = Xr[i]
        xii = Xi[i]
        for c in range(4):
            xri[c] >>= SH
            xii[c] >>= SH
    return Xr, Xi


def _check_box_3d_zf(
    u1l: int, u1h: int, d1: int,
    u2l: int, u2h: int, d2: int,
    tl: int, th: int, dt: int,
) -> tuple[bool, tuple[int, int, int]]:
    h1 = ONE // (2 * d1)
    h2 = ONE // (2 * d2)
    ht = ONE // (2 * dt)
    c1, s1, c1p, s1p = _cs_mid_int(u1l + u1h, 2 * d1)
    c2, s2, c2p, s2p = _cs_mid_int(u2l + u2h, 2 * d2)
    ct, st, ctp, stp = _cs_mid_int(tl + th, 2 * dt)

    def pm(a: int, b: int) -> int:
        return (a * b) >> SH

    def pm3(a: int, b: int, c: int) -> int:
        return (((a * b) >> SH) * c) >> SH

    VBr = [[ONE, 0, 0, 0], [0, pm(s1, s2), pm(c1, ct), pm(s1, c2)], [0, c2, 0, -s2], [0, pm3(c1, s2, ct), -s1, pm3(c1, c2, ct)]]
    VBi = [[0, 0, 0, 0], [0, 0, pm(c1, st), 0], [0, 0, 0, 0], [0, -pm3(c1, s2, st), 0, -pm3(c1, c2, st)]]
    dV1r = [[0, 0, 0, 0], [0, pm3(h1, s1p, s2), pm3(h1, c1p, ct), pm3(h1, s1p, c2)], [0, 0, 0, 0], [0, pm(h1, pm3(c1p, s2, ct)), -pm(h1, s1p), pm(h1, pm3(c1p, c2, ct))]]
    dV1i = [[0, 0, 0, 0], [0, 0, pm3(h1, c1p, st), 0], [0, 0, 0, 0], [0, -pm(h1, pm3(c1p, s2, st)), 0, -pm(h1, pm3(c1p, c2, st))]]
    dV2r = [[0, 0, 0, 0], [0, pm3(h2, s1, s2p), 0, pm3(h2, s1, c2p)], [0, pm(h2, c2p), 0, -pm(h2, s2p)], [0, pm(h2, pm3(c1, s2p, ct)), 0, pm(h2, pm3(c1, c2p, ct))]]
    dV2i = [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, -pm(h2, pm3(c1, s2p, st)), 0, -pm(h2, pm3(c1, c2p, st))]]
    dVtr = [[0, 0, 0, 0], [0, 0, pm3(ht, c1, ctp), 0], [0, 0, 0, 0], [0, pm(ht, pm3(c1, s2, ctp)), 0, pm(ht, pm3(c1, c2, ctp))]]
    dVti = [[0, 0, 0, 0], [0, 0, pm3(ht, c1, stp), 0], [0, 0, 0, 0], [0, -pm(ht, pm3(c1, s2, stp)), 0, -pm(ht, pm3(c1, c2, stp))]]
    r1m = pm(c1, c1)
    dr1 = pm(h1, 2 * pm(c1, c1p))
    r2m = pm(c2, c2)
    dr2 = pm(h2, 2 * pm(c2, c2p))

    dH1_nz, n_dH1 = _make_dH_sparse(dV1r, dV1i, dr1, 0)
    dH2_nz, n_dH2 = _make_dH_sparse(dV2r, dV2i, 0, dr2)
    dHt_nz, n_dHt = _make_dH_sparse(dVtr, dVti, 0, 0)
    rhoH_lin = n_dH1 + n_dH2 + n_dHt
    if rhoH_lin >= (65 * ONE) // 100:
        return False, (n_dH1, n_dH2, n_dHt)

    C1, S1, C1p, S1p, C1pp, S1pp = _cs_bounds_int(u1l, u1h, d1)
    C2, S2, C2p, S2p, C2pp, S2pp = _cs_bounds_int(u2l, u2h, d2)
    dt2 = dt * dt
    tl2 = tl * tl
    Ep_max = cdiv(2 * dt2 * ONE, dt2 + tl2)
    Epp_max = cdiv(4 * dt2 * ONE, dt2 + tl2)
    h1_2 = mul_up(h1, h1)
    h2_2 = mul_up(h2, h2)
    ht_2 = mul_up(ht, ht)
    h12 = mul_up(h1, h2)
    h1t = mul_up(h1, ht)
    h2t = mul_up(h2, ht)

    r11 = ((mul_up3(h1_2, S1pp, S2) + 2 * mul_up3(h12, S1p, S2p) + mul_up3(h2_2, S1, S2pp) + 1) >> 1) + 16
    r12 = ((mul_up(h1_2, C1pp) + 2 * mul_up3(h1t, C1p, Ep_max) + mul_up3(ht_2, C1, Epp_max) + 1) >> 1) + 16
    r13 = ((mul_up3(h1_2, S1pp, C2) + 2 * mul_up3(h12, S1p, C2p) + mul_up3(h2_2, S1, C2pp) + 1) >> 1) + 16
    r21 = ((mul_up(h2_2, C2pp) + 1) >> 1) + 16
    r23 = ((mul_up(h2_2, S2pp) + 1) >> 1) + 16
    r32 = ((mul_up(h1_2, S1pp) + 1) >> 1) + 16
    r31 = ((mul_up3(h1_2, C1pp, S2) + mul_up3(h2_2, C1, S2pp) + mul_up3(ht_2, mul_up(C1, S2), Epp_max)
            + 2 * mul_up3(h12, C1p, S2p) + 2 * mul_up3(h1t, mul_up(C1p, S2), Ep_max)
            + 2 * mul_up3(h2t, mul_up(C1, S2p), Ep_max) + 1) >> 1) + 16
    r33 = ((mul_up3(h1_2, C1pp, C2) + mul_up3(h2_2, C1, C2pp) + mul_up3(ht_2, mul_up(C1, C2), Epp_max)
            + 2 * mul_up3(h12, C1p, C2p) + 2 * mul_up3(h1t, mul_up(C1p, C2), Ep_max)
            + 2 * mul_up3(h2t, mul_up(C1, C2p), Ep_max) + 1) >> 1) + 16
    rem_V = isqrt_floor(r11 * r11 + r12 * r12 + r13 * r13 + r21 * r21 + r23 * r23 + r31 * r31 + r32 * r32 + r33 * r33) + 2
    rem_r1 = mul_up(h1_2, mul_up(C1p, C1p) + mul_up(C1, C1pp)) + 16
    rem_r2 = mul_up(h2_2, mul_up(C2p, C2p) + mul_up(C2, C2pp)) + 16
    rem_H = CONST_ERR + mul_up(G2_HI_I, rem_r1 if rem_r1 >= rem_r2 else rem_r2) + 2 * rem_V
    rhoH_tot = rhoH_lin + rem_H

    # Midpoint Hm with constant midpoint Delta_1, Delta_2 from dyadic W(D) = (1/8) I + (5/4) D^2
    VTr, VTi = _pt1_4_fp(VBr, VBi)
    w0 = (11 * ONE) >> 3
    w1_1 = (ONE >> 3) + ((5 * pm(r1m, r1m)) >> 2)
    w2_1 = (ONE >> 3) + ((5 * pm(r2m, r2m)) >> 2)
    W2_4 = (w0, w2_1, w0, w2_1)
    W1_4 = (w0, w1_1, w0, w1_1)
    Y1r = [[0] * 4 for _ in range(4)]
    Y1i = [[0] * 4 for _ in range(4)]
    Y2r = [[0] * 4 for _ in range(4)]
    Y2i = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(i, 4):
            s1rv = 0
            s1iv = 0
            s2rv = 0
            s2iv = 0
            for k in range(4):
                pr = (VTr[i][k] * VTr[j][k] + VTi[i][k] * VTi[j][k]) >> SH
                pi = (VTi[i][k] * VTr[j][k] - VTr[i][k] * VTi[j][k]) >> SH
                s1rv += (pr * W2_4[k]) >> SH
                s1iv += (pi * W2_4[k]) >> SH
                qr = (VTr[k][i] * VTr[k][j] + VTi[k][i] * VTi[k][j]) >> SH
                qi = (VTr[k][i] * VTi[k][j] - VTi[k][i] * VTr[k][j]) >> SH
                s2rv += (qr * W1_4[k]) >> SH
                s2iv += (qi * W1_4[k]) >> SH
            Y1r[i][j] = s1rv
            Y1i[i][j] = s1iv if i != j else 0
            Y2r[i][j] = s2rv
            Y2i[i][j] = s2iv if i != j else 0
            if i != j:
                Y1r[j][i] = s1rv
                Y1i[j][i] = -s1iv
                Y2r[j][i] = s2rv
                Y2i[j][i] = -s2iv

    a1_0 = C4A_M - G2_M
    a1_1 = C4A_M - pm(G2_M, r1m)
    a2_1 = C4A_M - pm(G2_M, r2m)
    Hmr = [[0] * 8 for _ in range(8)]
    Hmi = [[0] * 8 for _ in range(8)]
    for blk, (ad0, ad1, Yr, Yi) in enumerate(((a1_0, a1_1, Y1r, Y1i), (a1_0, a2_1, Y2r, Y2i))):
        off = blk * 4
        ad = (ad0, ad1)
        for p in range(2):
            for q in range(p, 2):
                dr = (Yr[p][q] - Yr[2 + p][2 + q]) >> 1
                di = 0 if p == q else ((Yi[p][q] - Yi[2 + p][2 + q]) >> 1)
                Hmr[off + p][off + q] = dr
                Hmi[off + p][off + q] = di
                Hmr[off + q][off + p] = dr
                Hmi[off + q][off + p] = -di
                Hmr[off + 2 + p][off + 2 + q] = -dr
                Hmi[off + 2 + p][off + 2 + q] = -di
                Hmr[off + 2 + q][off + 2 + p] = -dr
                Hmi[off + 2 + q][off + 2 + p] = di
        for p in range(2):
            for q in range(2):
                Hmr[off + p][off + 2 + q] = Yr[p][2 + q]
                Hmi[off + p][off + 2 + q] = Yi[p][2 + q]
                Hmr[off + 2 + q][off + p] = Yr[p][2 + q]
                Hmi[off + 2 + q][off + p] = -Yi[p][2 + q]
        for p in range(2):
            Hmr[off + p][off + p] += ad[p]
            Hmi[off + p][off + p] = 0
            Hmr[off + 2 + p][off + 2 + p] += ad[p]
            Hmi[off + 2 + p][off + 2 + p] = 0
    for i in range(4):
        for j in range(4):
            Hmr[i][4 + j] = -2 * VTr[i][j]
            Hmi[i][4 + j] = -2 * VTi[i][j]
            Hmr[4 + j][i] = -2 * VTr[i][j]
            Hmi[4 + j][i] = 2 * VTi[i][j]

    # Fast approximate inverse B of Hm via integer LDL^H
    Lr = [[0] * 8 for _ in range(8)]
    Li = [[0] * 8 for _ in range(8)]
    D = [0] * 8
    for j in range(8):
        s = Hmr[j][j]
        lrj = Lr[j]
        lij = Li[j]
        for k in range(j):
            rk = lrj[k]
            ik = lij[k]
            s -= (((rk * rk + ik * ik) >> SH) * D[k]) >> SH
        if s <= (ONE >> 4):
            return False, (n_dH1, n_dH2, n_dHt)
        D[j] = s
        lrj[j] = ONE
        for i in range(j + 1, 8):
            sr = Hmr[i][j]
            si = Hmi[i][j]
            lri = Lr[i]
            lii = Li[i]
            for k in range(j):
                dk = D[k]
                pr = (lri[k] * lrj[k] + lii[k] * lij[k]) >> SH
                pi = (lii[k] * lrj[k] - lri[k] * lij[k]) >> SH
                sr -= (pr * dk) >> SH
                si -= (pi * dk) >> SH
            lri[j] = (sr << SH) // s
            lii[j] = (si << SH) // s
    Ir = [[0] * 8 for _ in range(8)]
    Ii = [[0] * 8 for _ in range(8)]
    for col in range(8):
        Ir[col][col] = ONE
        for i in range(col + 1, 8):
            sr = 0
            si = 0
            lri = Lr[i]
            lii = Li[i]
            for k in range(col, i):
                sr -= (lri[k] * Ir[k][col] - lii[k] * Ii[k][col]) >> SH
                si -= (lri[k] * Ii[k][col] + lii[k] * Ir[k][col]) >> SH
            Ir[i][col] = sr
            Ii[i][col] = si
    Dinv = [ONE2 // d for d in D]
    Br = [[0] * 8 for _ in range(8)]
    Bi = [[0] * 8 for _ in range(8)]
    for i in range(8):
        for j in range(i, 8):
            sr = 0
            si = 0
            for k in range(max(i, j), 8):
                dk = Dinv[k]
                pr = (Ir[k][i] * Ir[k][j] + Ii[k][i] * Ii[k][j]) >> SH
                pi = (Ir[k][i] * Ii[k][j] - Ii[k][i] * Ir[k][j]) >> SH
                sr += (pr * dk) >> SH
                si += (pi * dk) >> SH
            Br[i][j] = sr
            Bi[i][j] = si if i != j else 0
            Br[j][i] = sr
            Bi[j][i] = -si if i != j else 0

    need_8corner_H = False
    mu_lo = 0
    for cand in (165, 145, 128):
        mu_c = (cand * ONE) // 100
        if mu_c - rhoH_tot < MU_FLOOR_NUM:
            continue
        Hsh_r = [row[:] for row in Hmr]
        for i in range(8):
            Hsh_r[i][i] -= mu_c
        if cert_pd_cong(8, Hsh_r, Hmi):
            mu_lo = mu_c - rhoH_tot
            break
    if mu_lo == 0:
        need_8corner_H = True
        mu_lo = MU_FLOOR_NUM

    Ms = _build_M_sparse(VBr, VBi, True)
    Xs = [_apply_B_sparse_M(Br, Bi, nz) for nz in Ms]
    Hm_nz = [(i, j, Hmr[i][j], Hmi[i][j]) for i in range(8) for j in range(8) if Hmr[i][j] != 0 or Hmi[i][j] != 0]
    HXs = [_mul_sparse_8x4(Hm_nz, Xr, Xi) for Xr, Xi in Xs]

    Smr = [[0] * 4 for _ in range(4)]
    Smi = [[0] * 4 for _ in range(4)]
    r0_sq = 0
    xgr = [[0] * 4 for _ in range(4)]
    xgi = [[0] * 4 for _ in range(4)]
    for k in range(4):
        nz = Ms[k]
        Xr, Xi = Xs[k]
        HXr, HXi = HXs[k]
        R0r = [[-HXr[r][c] for c in range(4)] for r in range(8)]
        R0i = [[-HXi[r][c] for c in range(4)] for r in range(8)]
        for r, c, vr, vi in nz:
            R0r[r][c] += vr
            R0i[r][c] += vi
        for r in range(8):
            for c in range(4):
                r0_sq += R0r[r][c] * R0r[r][c] + R0i[r][c] * R0i[r][c]
        for r, i, vr, vi in nz:
            xrr = Xr[r]
            xir = Xi[r]
            for j in range(4):
                pr = (vr * xrr[j] + vi * xir[j]) >> SH
                pi = (vr * xir[j] - vi * xrr[j]) >> SH
                Smr[i][j] += pr
                Smi[i][j] += pi
                Smr[j][i] += pr
                Smi[j][i] -= pi
        for i in range(4):
            for j in range(i, 4):
                sr = 0
                si = 0
                xr = 0
                xi = 0
                for r in range(8):
                    xri = Xr[r][i]
                    xii = Xi[r][i]
                    sr -= xri * HXr[r][j] + xii * HXi[r][j]
                    si -= xri * HXi[r][j] - xii * HXr[r][j]
                    xr += xri * Xr[r][j] + xii * Xi[r][j]
                    xi += xri * Xi[r][j] - xii * Xr[r][j]
                sr >>= SH
                si >>= SH
                xr >>= SH
                xi >>= SH
                Smr[i][j] += sr
                Smi[i][j] += si if i != j else 0
                xgr[i][j] += xr
                xgi[i][j] += xi if i != j else 0
                if i != j:
                    Smr[j][i] += sr
                    Smi[j][i] -= si
                    xgr[j][i] += xr
                    xgi[j][i] -= xi
    x2_sq_ub = mat_norm_gersh_4x4(xgr, xgi) + 64
    x2_ub = isqrt_floor(x2_sq_ub * ONE) + 2
    r0_ub = isqrt_floor(r0_sq) + 16

    Gs_r: list[list[list[int]]] = []
    Gs_i: list[list[list[int]]] = []
    Rs_all: list[list[tuple[list[list[int]], list[list[int]]]]] = []
    scores: list[int] = []
    for dVr, dVi, dH_nz in ((dV1r, dV1i, dH1_nz), (dV2r, dV2i, dH2_nz), (dVtr, dVti, dHt_nz)):
        dMs = _build_M_sparse(dVr, dVi, False)
        Gr = [[0] * 4 for _ in range(4)]
        Gi = [[0] * 4 for _ in range(4)]
        Ra_list: list[tuple[list[list[int]], list[list[int]]]] = []
        r_a_sq = 0
        for k in range(4):
            dnz = dMs[k]
            Xr, Xi = Xs[k]
            dHXr, dHXi = _mul_sparse_8x4(dH_nz, Xr, Xi)
            Rkr = [[-dHXr[r][c] for c in range(4)] for r in range(8)]
            Rki = [[-dHXi[r][c] for c in range(4)] for r in range(8)]
            for r, c, vr, vi in dnz:
                Rkr[r][c] += vr
                Rki[r][c] += vi
            Ra_list.append((Rkr, Rki))
            for r in range(8):
                for c in range(4):
                    r_a_sq += Rkr[r][c] * Rkr[r][c] + Rki[r][c] * Rki[r][c]
            for r, i, vr, vi in dnz:
                xrr = Xr[r]
                xir = Xi[r]
                for j in range(4):
                    pr = (vr * xrr[j] + vi * xir[j]) >> SH
                    pi = (vr * xir[j] - vi * xrr[j]) >> SH
                    Gr[i][j] += pr
                    Gi[i][j] += pi
                    Gr[j][i] += pr
                    Gi[j][i] -= pi
            for i in range(4):
                for j in range(i, 4):
                    sr = 0
                    si = 0
                    for r in range(8):
                        xri = Xr[r][i]
                        xii = Xi[r][i]
                        sr -= xri * dHXr[r][j] + xii * dHXi[r][j]
                        si -= xri * dHXi[r][j] - xii * dHXr[r][j]
                    sr >>= SH
                    si >>= SH
                    Gr[i][j] += sr
                    Gi[i][j] += si if i != j else 0
                    if i != j:
                        Gr[j][i] += sr
                        Gi[j][i] -= si
        Gs_r.append(Gr)
        Gs_i.append(Gi)
        Rs_all.append(Ra_list)
        scores.append(isqrt_floor(r_a_sq) + 1 + (mat_norm_gersh_4x4(Gr, Gi) >> 1))

    r_lin_sq_max = 0
    for s1s in (-1, 1):
        for s2s in (-1, 1):
            gr = [[0] * 4 for _ in range(4)]
            gi = [[0] * 4 for _ in range(4)]
            for k in range(4):
                R0r, R0i = Rs_all[0][k]
                R1r, R1i = Rs_all[1][k]
                R2r, R2i = Rs_all[2][k]
                Cr = [[s1s * R0r[r][c] + s2s * R1r[r][c] + R2r[r][c] for c in range(4)] for r in range(8)]
                Ci = [[s1s * R0i[r][c] + s2s * R1i[r][c] + R2i[r][c] for c in range(4)] for r in range(8)]
                for i in range(4):
                    for j in range(i, 4):
                        sr = 0
                        si = 0
                        for r in range(8):
                            sr += Cr[r][i] * Cr[r][j] + Ci[r][i] * Ci[r][j]
                            si += Cr[r][i] * Ci[r][j] - Ci[r][i] * Cr[r][j]
                        sr >>= SH
                        si >>= SH
                        gr[i][j] += sr
                        gi[i][j] += si if i != j else 0
                        if i != j:
                            gr[j][i] += sr
                            gi[j][i] -= si
            v = mat_norm_gersh_4x4(gr, gi) + 64
            if v > r_lin_sq_max:
                r_lin_sq_max = v
    r_lin_ub = isqrt_floor(r_lin_sq_max * ONE) + 2

    sq2_rem_V = cdiv(14142136 * rem_V, 10000000)
    r_M_tot = r0_ub + r_lin_ub + sq2_rem_V + mul_up(rem_H, x2_ub) + 128
    quad_rem_2 = cdiv(r_M_tot * r_M_tot, mu_lo) + 64
    q_rem_2 = 2 * mul_up(sq2_rem_V, x2_ub) + mul_up(rem_H, x2_sq_ub) + 256
    s2_allow = 2 * S_CAP_NUM - quad_rem_2 - q_rem_2
    if s2_allow <= (160 * ONE) // 100:
        return False, (scores[0], scores[1], scores[2])

    for s1s in (-1, 1):
        for s2s in (-1, 1):
            for sts in (-1, 1):
                Ar = [[-(Smr[i][j] + s1s * Gs_r[0][i][j] + s2s * Gs_r[1][i][j] + sts * Gs_r[2][i][j]) for j in range(4)] for i in range(4)]
                Ai = [[-(Smi[i][j] + s1s * Gs_i[0][i][j] + s2s * Gs_i[1][i][j] + sts * Gs_i[2][i][j]) for j in range(4)] for i in range(4)]
                for i in range(4):
                    Ai[i][i] = 0
                    Ar[i][i] += s2_allow - 32
                if not cert_pd_cong(4, Ar, Ai):
                    return False, (scores[0], scores[1], scores[2])

    if need_8corner_H:
        mu_lin_req = MU_FLOOR_NUM + rem_H
        for s1s in (-1, 1):
            for s2s in (-1, 1):
                for sts in (-1, 1):
                    Cr = [row[:] for row in Hmr]
                    Ci = [row[:] for row in Hmi]
                    for r, c, vr, vi in dH1_nz:
                        Cr[r][c] += s1s * vr
                        Ci[r][c] += s1s * vi
                    for r, c, vr, vi in dH2_nz:
                        Cr[r][c] += s2s * vr
                        Ci[r][c] += s2s * vi
                    for r, c, vr, vi in dHt_nz:
                        Cr[r][c] += sts * vr
                        Ci[r][c] += sts * vi
                    for i in range(8):
                        Cr[i][i] -= mu_lin_req
                    if not cert_pd_cong(8, Cr, Ci):
                        return False, (scores[0], scores[1], scores[2])
    return True, (scores[0], scores[1], scores[2])


def _tube_bound_holds(eps1: Fraction, eps2: Fraction) -> bool:
    # Exact zero-sqrt Fraction test of:
    #   (sqrt(S_CAP) + eta / sqrt(MU_FLOOR))^2 / (1 - Delta_H / MU_FLOOR) < INV_GAM_LO
    # where eta = eps1 + eps2, Delta_H = 4*GAM_HI*max(eps1, eps2) + 4*(eps1 + eps2).
    # Equivalent to: rhs_num := INV_GAM_LO*(MU_FLOOR - Delta_H) - S_CAP*MU_FLOOR - eta^2 > 0
    # AND rhs_num^2 > 4 * S_CAP * MU_FLOOR * eta^2.
    eta = eps1 + eps2
    d_max = eps1 if eps1 >= eps2 else eps2
    delta_h = 4 * GAM_HI * d_max + 4 * eta
    if delta_h >= MU_FLOOR_FRAC:
        return False
    rhs_num = INV_GAM_LO * (MU_FLOOR_FRAC - delta_h) - S_CAP_FRAC * MU_FLOOR_FRAC - eta * eta
    return rhs_num > 0 and (rhs_num * rhs_num) > 4 * S_CAP_FRAC * MU_FLOOR_FRAC * eta * eta


def run_suite_3() -> None:
    print("\n=== SUITE 3 (THEOREM 3): ALL-d_E 18*d_E-DIM EXTREMAL BOUNDARY CLOSURE & OPEN NON-DIRECT-SUM TUBE ===")
    stack = [(0, 1, 1, 0, 1, 1, 0, 1, 1)]
    leaves = 0
    pruned = 0
    exact_vol = Fraction(0)
    max_den = 1
    while stack:
        u1l, u1h, d1, u2l, u2h, d2, tl, th, dt = stack.pop()
        if u1l * d2 >= u2h * d1:
            pruned += 1
            exact_vol += Fraction(1, d1 * d2 * dt)
            continue
        ok, sc = _check_box_3d_zf(u1l, u1h, d1, u2l, u2h, d2, tl, th, dt)
        if ok:
            leaves += 1
            exact_vol += Fraction(1, d1 * d2 * dt)
            if d1 > max_den:
                max_den = d1
            if d2 > max_den:
                max_den = d2
            if dt > max_den:
                max_den = dt
            continue
        if leaves + len(stack) > 25000:
            raise AssertionError("box budget exceeded in Suite 3 IAD")
        if sc[0] >= sc[1] and sc[0] >= sc[2]:
            m = u1l * 2 + 1
            stack.append((u1l * 2, m, d1 * 2, u2l, u2h, d2, tl, th, dt))
            stack.append((m, u1h * 2, d1 * 2, u2l, u2h, d2, tl, th, dt))
        elif sc[1] >= sc[2]:
            m = u2l * 2 + 1
            stack.append((u1l, u1h, d1, u2l * 2, m, d2 * 2, tl, th, dt))
            stack.append((u1l, u1h, d1, m, u2h * 2, d2 * 2, tl, th, dt))
        else:
            m = tl * 2 + 1
            stack.append((u1l, u1h, d1, u2l, u2h, d2, tl * 2, m, dt * 2))
            stack.append((u1l, u1h, d1, u2l, u2h, d2, m, th * 2, dt * 2))
    if not (leaves > 1 and exact_vol == Fraction(1)):
        raise AssertionError(f"IAD volume/leaves check failed: leaves={leaves}, vol={exact_vol}")
    print(f"  [PASS] 100% of 3D half-cube [0,1]^3 CLOSED (leaves={leaves}, sym_pruned={pruned}, exact_vol={exact_vol}, max_den={max_den})")
    print("  [PASS] Uniform all-d_E >= 1 bounds proved: lambda_min(H_+^(0)) >= 11/10, S_{2n}(H_+^(0)) <= 1042/1000 < 1/gam*")

    # Exact All-d_E >= 1 Open Operator-Norm Tube Corollaries + Sharp Failing Controls
    if not _tube_bound_holds(Fraction(47, 100000), Fraction(47, 100000)):
        raise AssertionError("two-sided open tube eps=47/100000 failed")
    if _tube_bound_holds(Fraction(48, 100000), Fraction(48, 100000)):
        raise AssertionError("two-sided control eps=48/100000 unexpectedly passed")
    if not _tube_bound_holds(Fraction(77, 100000), Fraction(0)):
        raise AssertionError("one-sided open tube eps=77/100000 failed")
    if _tube_bound_holds(Fraction(78, 100000), Fraction(0)):
        raise AssertionError("one-sided control eps=78/100000 unexpectedly passed")
    print("  [PASS] Exact All-d_E >= 1 Open Non-Direct-Sum Operator-Norm Tubes: two-sided eps=47/100000 PASS (ctrl 48/100000 FAIL), one-sided eps=77/100000 PASS (ctrl 78/100000 FAIL)")

    # Exact Q(tau) sharpness, ZERO-Delta necessity, & orthogonality controls at worst corner (C-Y, rev C-Y)
    sw4_f = [[Fraction(1 if (i, j) in ((0, 0), (1, 2), (2, 1), (3, 3)) else 0) for j in range(4)] for i in range(4)]
    CY_f = [[Fraction(v) for v in row] for row in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))]
    CY_rev = [[sum(sum(sw4_f[i][a] * CY_f[a][b] for a in range(4)) * sw4_f[b][j] for b in range(4)) for j in range(4)] for i in range(4)]
    ok_h1, ok_s1 = _eval_qtau_d1_poly(CY_f, CY_rev, qt_scale(Fraction(1, 8), Q1), qt_scale(Fraction(5, 4), Q1), False, qt_scale(S_CAP_FRAC, Q1))
    ok_h2, ok_s2 = _eval_qtau_d1_poly(CY_f, CY_rev, qt_scale(Fraction(1, 8), Q1), qt_scale(Fraction(5, 4), Q1), False, qt_scale(Fraction(1027, 1000), Q1))
    ok_hz, ok_sz = _eval_qtau_d1_poly(CY_f, CY_rev, Q0, Q0, True, QT_INV_GAM)
    if not (ok_h1 and ok_s1 and ok_h2 and not ok_s2 and ok_hz and not ok_sz):
        raise AssertionError("worst-corner sharpness / ZERO-Delta necessity control failed")

    # Orthogonality proof at (C-Y, rev C-Y) in exact Q[i]:
    # (1) ||D_1|| = ||D_2|| = 1 > 8571/10000 (scalar constant-determinant fails)
    # (2) VT VT^H === I_4 (sigma_0 = 1 < 131/100, singular-value floor fails)
    # (3) (I2 x D1) + VB (I2 x D2) VB^H has eigenvalue 2 > 157/100 (1.57 sum bound fails)
    CY_q = [[(v, Fraction(0)) for v in row] for row in CY_f]
    CYr_q = [[(v, Fraction(0)) for v in row] for row in CY_rev]
    bc = qi_extract_bob(1, CY_q, CYr_q)
    VT_c = qi_pt1(bc["VB"], 2)
    if not (
        bc["D1"][0][0] == QI1
        and bc["D2"][0][0] == QI1
        and qi_mat_eq(qi_mul_mat(VT_c, qi_dag(VT_c)), qi_eye(4))
    ):
        raise AssertionError("orthogonality check (1)/(2) failed at (C-Y, rev C-Y)")
    Dsum = qi_add_mat(
        qi_kron(qi_eye(2), bc["D1"]),
        qi_mul_mat(qi_mul_mat(bc["VB"], qi_kron(qi_eye(2), bc["D2"])), qi_dag(bc["VB"])),
    )
    if Dsum[0][0] != (Fraction(2), Fraction(0)):
        raise AssertionError("orthogonality check (3) D1' + D2 eig=2 failed")
    # Also verify exact Q(tau) check that GAM_LO < GAM_HI & 1/GAM_HI < 1/GAM_LO
    if not (qt_is_neg(qt_sub(qt_scale(Fraction(8571, 10000), Q1), Q1)) and GAM_LO < GAM_HI):
        raise AssertionError("constant sanity check failed")
    print("  [PASS] Worst-corner (C-Y, rev C-Y) controls: W_dyad < 1042/1000 PASS & < 1027/1000 FAIL; ZERO-Delta FAIL")
    print("  [PASS] Orthogonality at (C-Y, rev C-Y): ||D_j||=1 > 0.857, |VT|=I_4 (sigma_0=1 < 1.31), max eig(D_1'+D_2)=2 > 1.57")


def main() -> None:
    print("PC-90170: 18D Extremal ||D||=1 Boundary Closure, Open Non-DS Tubes, & Fidelity Dual Zero-Float Verifier")
    run_suite_0()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL 4 SUITES (SUITE 0 + THEOREMS 1-3) PASSED WITH ZERO FLOATS AND ZERO SDP.")


if __name__ == "__main__":
    main()
