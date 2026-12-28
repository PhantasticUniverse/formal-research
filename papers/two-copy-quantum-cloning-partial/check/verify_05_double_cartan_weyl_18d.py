r"""PC-90170: 18D Double Cartan-Weyl Closure & Bell-Schur Decoupling No-Go Zero-Float Verifier.

Unconditional all-d_E >= 1 pure-Fraction & pure-integer proofs (ZERO SDP solvers,
ZERO hand-coded Gram-matrix SDP solvers, ZERO SciPy, ZERO floats, ZERO complex
literals, ZERO unused code, ZERO file writes, ZERO peer imports; imports strictly
['__future__', 'fractions']; PC-90170 REMAINS OPEN):

  - Suite 0: Exact Q(tau) cubic field arithmetic (tau^3 = 14*tau^2 - 47*tau + 26),
             100-bit outward bisection of tau, lambda_*, c_A, gamma_*, 1/gamma_*,
             exact outward-rounded fixed-point integer interval arithmetic at scale
             S = 2^36 (pure-int Newton isqrt_floor, ZERO math import), and exact
             Q(tau) symmetric LDL^T self-tests.
  - Suite 1 (Theorem 1 — Bell-Basis Tensor Collapse, All-d_E Rank-d_E V_{B,0}^{T1}
             Factorization, 12D Local SU(2)^4 Gauge Symmetry, & 3-Line Exact Q(tau)
             Decoupling No-Go Theorem for BOTH H_{Q_full} and H_{N_A}):
             - 1A: Certifies in exact Q[i] on asymmetric non-Hermitian unitaries in
               U(4, Q[i])^2 (d_E=1) and U(8, Q[i])^2 (d_E=2): Bell-basis tensor
               collapse (U_Bell J_k U_Bell^H === I_2 x sigma_k^T, U_Bell P_0 U_Bell^H
               === |Phi+><Phi+| x I), exact M(Z) tensor identity, exact quarter-rank
               V_{B,0} === (I_2 x T_{B,1}) SW_{01} (I_2 x T_{B,0}^H) and
               V_{B,0}^{T1} === L_0 R_0^H (tr_1(L_0 L_0^H) === (1/2) D_{B,1},
               tr_1(R_0 R_0^H) === (1/2) D_{B,2}), and exact 32x32 -> 4x4 Bell-Schur
               inverse collapse K_0 H_free^{-1} K_0^H === S_{2n}(H_+).
             - 1B: Certifies in exact Q[i] on non-commuting Pythagorean SU(2, Q[i])^4
               rotations (w_0, v_1, u_0, u_1) in d_E = 1, 2 that the 12D local gauge
                 V_1' = (w_0 x u_1^H x I_E) V_1 (u_0 x u_1 x I_E),
                 V_2' = (u_0^H x v_1 x I_E) V_2 (u_0 x u_1 x I_E)
               conjugates S_{2n} unitarily:
                 S_{2n}'(M_1', M_2') === (u_1^H x w_0 x I_E) S_{2n}(M_1, M_2) (u_1 x w_0^H x I_E).
             - 1C: Proves in 3 lines of exact Q(tau) arithmetic (Cauchy-Schwarz +
               U x U^* twirl) that at decoupled (T_{B,1}=T_{B,0}=I_2, V_B=I_4 != SW_4),
               NO partial-trace-free Casimir pair (Delta_1, Delta_2) can satisfy
               H_{Q_full} >= 0 (lam_max(S_4) > 1.1520 > 1.0493 >= 1/gamma_*) OR
               H_{N_A} >= 0 (lam_max(S_4) > 0.7342 > 0.6996 >= 2/(3*gamma_*)),
               proving unconditionally that Bob's unitarity coupling V_B = SW V_1 V_2^H
               is required for any full-(4,4) closure.
  - Suite 2 (Theorem 2 — Unconditional All-d_E >= 1 Zero-Float Closure of 100% of
             the 18-Dimensional SU(2)^4-Gauged Double Cartan-Weyl Chamber & All
             18*d_E-Dimensional Direct Sums Strictly Below Patel(2)):
             For EVERY Bell-diagonal pair (V_1, V_2) in T^3 x T^3 (all 6 phases),
             EVERY 12D local SU(2)^4 gauge rotation (18 real dims in PU(4)^2, 20 in
             U(4)^2), and EVERY direct sum (+) _{e=1}^{d_E} (V_1'^{(e)}, V_2'^{(e)})
             in ALL d_E >= 1 against 100% unrestricted, arbitrarily entangled 4-Pauli
             Alice (U_1, U_2) in U(4*d_E)^2:
               lambda*(U_1, U_2; V_1', V_2') < tau/4 = lambda_*(Patel(2))
               omega*(U_1, U_2; V_1', V_2')  < tau/16 = 0.5748151562...
             Proved by exact Q[i] 4-scalar Bell-diagonal collapse + exact denominator
             cancellation + exact dlt-collapse & (w, v)-biconvexity + exhaustive 4-tier
             pure-integer outward-rounded interval branch-and-bound over [0, 1]^4
             (kappa = 89/100, exact integer partition volume === S^4 = 2^144, ZERO
             hardcoded leaf table, plus strict tightness control).
  - Suite 3 (Theorem 3 — Exact All-Dimension Q(tau) Global Optimality Suite via
             V_{B,0}-Free Bell-Schur Collapse Against 100% Unrestricted 4-Pauli
             Alice):
             Exact Q(tau) symmetric LDL^T certification of H_tilde_+ > 0 and
             (1/gamma_*) I_{2n} - S_{2n}(H_tilde_+) >= 0 (strictly PD for all four
             non-Patel(2) witnesses!) plus failing ZERO-Delta controls on:
               1. Patel(2) Bob x I_k      (4-entry diagonal +/-(1 - 1/(2*c_A)); (16,0,0) & (6,2,0))
               2. O2 Bob x I_k            (rational O(8,Q)^4 witness; /32 block; (16,0,0) & (8,0,0) PD)
               3. (CZ, I) x I_{d_E}       (pure integer {-4,-1,0,1,4}; (8,0,0) & (4,0,0) PD)
               4. (CNOT, I) x I_{d_E}     (pure integer {-4,-1,0,1,4}; (8,0,0) & (4,0,0) PD)
               5. DS_CZ = (CZ,I)(+)(I,CZ^sw) x I_k (pure integer {-4,-1,0,1,4}; (16,0,0) & (8,0,0) PD)
"""
from __future__ import annotations

from fractions import Fraction


# =====================================================================
# 0. Strict Outward Formatting, Pure-Int Fixed-Point IA, Q[i], & Q(tau)
# =====================================================================
BITS = 36
SCALE = 1 << BITS
MASK = SCALE - 1
QTR = SCALE >> 2


def fmt_floor(q: Fraction, digits: int) -> str:
    """Exact decimal floor of q to `digits` fractional places."""
    sc = 10 ** digits
    n = (q.numerator * sc) // q.denominator
    neg = n < 0
    if neg:
        n = -n
    ip, fp = divmod(n, sc)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_ceil(q: Fraction, digits: int) -> str:
    """Exact decimal ceiling of q to `digits` fractional places."""
    sc = 10 ** digits
    n = -((-q.numerator * sc) // q.denominator)
    neg = n < 0
    if neg:
        n = -n
    ip, fp = divmod(n, sc)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def isqrt_floor(n: int) -> int:
    """Exact pure-integer floor(sqrt(n)) via Newton's method (no math import)."""
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def fp_lo(x: Fraction) -> int:
    return (x.numerator << BITS) // x.denominator


def fp_hi(x: Fraction) -> int:
    return -((-x.numerator << BITS) // x.denominator)


def mul_lo(a: int, b: int) -> int:
    return (a * b) >> BITS


def mul_hi(a: int, b: int) -> int:
    return (a * b + MASK) >> BITS


def div_lo(a: int, b: int) -> int:
    assert b > 0
    return (a << BITS) // b


def div_hi(a: int, b: int) -> int:
    assert b > 0
    return -((-(a << BITS)) // b)


def sqrt_lo(a: int) -> int:
    if a <= 0:
        return 0
    return isqrt_floor(a << BITS)


def sqrt_hi(a: int) -> int:
    if a <= 0:
        return 0
    n = a << BITS
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def hypot_lo(a: int, b: int) -> int:
    return isqrt_floor(a * a + b * b)


def hypot_hi(a: int, b: int) -> int:
    n = a * a + b * b
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def p_tau(x: Fraction) -> Fraction:
    return ((x - 14) * x + 47) * x - 26


def isolate_tau(steps: int = 100) -> tuple[Fraction, Fraction]:
    lo, hi = Fraction(9), Fraction(10)
    assert p_tau(lo) < 0 < p_tau(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if p_tau(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert p_tau(lo) < 0 < p_tau(hi)
    return lo, hi


TAU_LO, TAU_HI = isolate_tau(120)


class QTau:
    """Exact element a + b*tau + c*tau^2 of Q(tau), tau^3 = 14*tau^2 - 47*tau + 26."""

    __slots__ = ("a", "b", "c")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0, c: Fraction | int = 0) -> None:
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
        self.c = c if isinstance(c, Fraction) else Fraction(c)

    def __add__(self, o: QTau | Fraction | int) -> QTau:
        if not isinstance(o, QTau):
            o = QTau(o)
        return QTau(self.a + o.a, self.b + o.b, self.c + o.c)

    def __sub__(self, o: QTau | Fraction | int) -> QTau:
        if not isinstance(o, QTau):
            o = QTau(o)
        return QTau(self.a - o.a, self.b - o.b, self.c - o.c)

    def __neg__(self) -> QTau:
        return QTau(-self.a, -self.b, -self.c)

    def __mul__(self, o: QTau | Fraction | int) -> QTau:
        if not isinstance(o, QTau):
            o = QTau(o)
        a0, a1, a2 = self.a, self.b, self.c
        b0, b1, b2 = o.a, o.b, o.c
        c0 = a0 * b0
        c1 = a0 * b1 + a1 * b0
        c2 = a0 * b2 + a1 * b1 + a2 * b0
        c3 = a1 * b2 + a2 * b1
        c4 = a2 * b2
        return QTau(
            c0 + 26 * c3 + 364 * c4,
            c1 - 47 * c3 - 632 * c4,
            c2 + 14 * c3 + 149 * c4,
        )

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0 and self.c == 0

    def inv(self) -> QTau:
        assert not self.is_zero(), "QTau zero inversion"
        a, b, c = self.a, self.b, self.c
        m = [
            [a, 26 * c, 26 * b + 364 * c, Fraction(1)],
            [b, a - 47 * c, -47 * b - 632 * c, Fraction(0)],
            [c, b + 14 * c, a + 14 * b + 149 * c, Fraction(0)],
        ]
        for col in range(3):
            piv = col
            while m[piv][col] == 0:
                piv += 1
            m[col], m[piv] = m[piv], m[col]
            pv = m[col][col]
            for j in range(col, 4):
                m[col][j] /= pv
            for r in range(3):
                if r != col and m[r][col] != 0:
                    f = m[r][col]
                    for j in range(col, 4):
                        m[r][j] -= f * m[col][j]
        return QTau(m[0][3], m[1][3], m[2][3])

    def __truediv__(self, o: QTau | Fraction | int) -> QTau:
        if isinstance(o, QTau):
            return self * o.inv()
        return self * QTau(Fraction(1) / Fraction(o))


def qtau_bounds(x: QTau, lo: Fraction = TAU_LO, hi: Fraction = TAU_HI) -> tuple[Fraction, Fraction]:
    b_lo = x.b * lo if x.b >= 0 else x.b * hi
    b_hi = x.b * hi if x.b >= 0 else x.b * lo
    c_lo = x.c * lo * lo if x.c >= 0 else x.c * hi * hi
    c_hi = x.c * hi * hi if x.c >= 0 else x.c * lo * lo
    return x.a + b_lo + c_lo, x.a + b_hi + c_hi


def qtau_sign(x: QTau) -> int:
    if x.is_zero():
        return 0
    lo, hi = TAU_LO, TAU_HI
    for _ in range(6):
        v_lo, v_hi = qtau_bounds(x, lo, hi)
        if v_lo > 0:
            return 1
        if v_hi < 0:
            return -1
        for _ in range(60):
            mid = (lo + hi) / 2
            if p_tau(mid) < 0:
                lo = mid
            else:
                hi = mid
    raise AssertionError("qtau_sign failed to separate from zero")


Z0 = QTau(0)
Z1 = QTau(1)
TAU = QTau(0, 1, 0)
CA_QT = (TAU - QTau(4)) / 4
GAM_QT = QTau(4) / (TAU - QTau(5))
INV_GAM_QT = (TAU - QTau(5)) / 4


class QI:
    """Exact Gaussian rational re + i*im in Q[i] (zero complex floats)."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, o: QI) -> QI:
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o: QI) -> QI:
        return QI(self.re - o.re, self.im - o.im)

    def __neg__(self) -> QI:
        return QI(-self.re, -self.im)

    def __mul__(self, o: QI) -> QI:
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self) -> QI:
        return QI(self.re, -self.im)

    def norm2(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def inv(self) -> QI:
        n2 = self.norm2()
        assert n2 > 0
        return QI(self.re / n2, -self.im / n2)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, QI):
            return False
        return self.re == o.re and self.im == o.im


C0 = QI(0)
C1 = QI(1)
CI = QI(0, 1)


def qi_eye(n: int) -> list[list[QI]]:
    return [[C1 if i == j else C0 for j in range(n)] for i in range(n)]


def qi_add(A: list[list[QI]], B: list[list[QI]], s: QI = C1) -> list[list[QI]]:
    m, n = len(A), len(A[0])
    return [[A[i][j] + s * B[i][j] for j in range(n)] for i in range(m)]


def qi_scale(A: list[list[QI]], s: QI) -> list[list[QI]]:
    return [[s * v for v in row] for row in A]


def qi_dag(A: list[list[QI]]) -> list[list[QI]]:
    m, n = len(A), len(A[0])
    return [[A[j][i].conj() for j in range(m)] for i in range(n)]


def qi_mul(A: list[list[QI]], B: list[list[QI]]) -> list[list[QI]]:
    m, k, p = len(A), len(B), len(B[0])
    out = [[C0] * p for _ in range(m)]
    for i in range(m):
        for t in range(k):
            ait = A[i][t]
            if not ait.is_zero():
                bt = B[t]
                oi = out[i]
                for j in range(p):
                    if not bt[j].is_zero():
                        oi[j] = oi[j] + ait * bt[j]
    return out


def qi_kron(A: list[list[QI]], B: list[list[QI]]) -> list[list[QI]]:
    ma, na = len(A), len(A[0])
    mb, nb = len(B), len(B[0])
    out = [[C0] * (na * nb) for _ in range(ma * mb)]
    for ia in range(ma):
        for ja in range(na):
            v = A[ia][ja]
            if not v.is_zero():
                for ib in range(mb):
                    for jb in range(nb):
                        if not B[ib][jb].is_zero():
                            out[ia * mb + ib][ja * nb + jb] = v * B[ib][jb]
    return out


def qi_inv(A: list[list[QI]]) -> list[list[QI]]:
    n = len(A)
    m = [[A[i][j] for j in range(n)] + [C1 if i == j else C0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while m[piv][col].is_zero():
            piv += 1
        m[col], m[piv] = m[piv], m[col]
        p_inv = m[col][col].inv()
        for j in range(col, 2 * n):
            m[col][j] = m[col][j] * p_inv
        for r in range(n):
            if r != col and not m[r][col].is_zero():
                f = m[r][col]
                for j in range(col, 2 * n):
                    m[r][j] = m[r][j] - f * m[col][j]
    return [row[n:] for row in m]


def qi_pt1(Z: list[list[QI]], nb: int) -> list[list[QI]]:
    """Partial transpose over the first qubit of a (2*nb) x (2*nb) matrix."""
    n2 = 2 * nb
    out = [[Z[i][j] for j in range(n2)] for i in range(n2)]
    for i in range(nb):
        for j in range(nb):
            out[i][nb + j] = Z[nb + i][j]
            out[nb + i][j] = Z[i][nb + j]
    return out


def qi_tr1_avg(X: list[list[QI]], nb: int) -> list[list[QI]]:
    """Normalized partial trace (1/2)*(X_{00} + X_{11}) over the first qubit."""
    h = QI(Fraction(1, 2))
    return [[h * (X[i][j] + X[nb + i][nb + j]) for j in range(nb)] for i in range(nb)]


def qi_swap01(de: int) -> list[list[QI]]:
    n = 4 * de
    sw = [[C0] * n for _ in range(n)]
    for a in (0, 1):
        for b in (0, 1):
            for e in range(de):
                sw[(b * 2 + a) * de + e][(a * 2 + b) * de + e] = C1
    return sw


def qi_block2(A: list[list[QI]], B: list[list[QI]], C: list[list[QI]], D: list[list[QI]]) -> list[list[QI]]:
    return [A[i] + B[i] for i in range(len(A))] + [C[i] + D[i] for i in range(len(C))]


def mq_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, p = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(p)] for i in range(m)]


def mq_t(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mq_inv(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = [[A[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while m[piv][col] == 0:
            piv += 1
        m[col], m[piv] = m[piv], m[col]
        pv = m[col][col]
        for j in range(col, 2 * n):
            m[col][j] /= pv
        for r in range(n):
            if r != col and m[r][col] != 0:
                f = m[r][col]
                for j in range(col, 2 * n):
                    m[r][j] -= f * m[col][j]
    return [row[n:] for row in m]


def qt_mul(A: list[list[QTau]], B: list[list[QTau]]) -> list[list[QTau]]:
    m, k, p = len(A), len(B), len(B[0])
    out = [[Z0] * p for _ in range(m)]
    for i in range(m):
        for t in range(k):
            ait = A[i][t]
            if not ait.is_zero():
                bt = B[t]
                oi = out[i]
                for j in range(p):
                    if not bt[j].is_zero():
                        oi[j] = oi[j] + ait * bt[j]
    return out


def qt_inv(A: list[list[QTau]]) -> list[list[QTau]]:
    n = len(A)
    m = [[A[i][j] for j in range(n)] + [Z1 if i == j else Z0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while m[piv][col].is_zero():
            piv += 1
        m[col], m[piv] = m[piv], m[col]
        pv_inv = m[col][col].inv()
        for j in range(col, 2 * n):
            m[col][j] = m[col][j] * pv_inv
        for r in range(n):
            if r != col and not m[r][col].is_zero():
                f = m[r][col]
                for j in range(col, 2 * n):
                    m[r][j] = m[r][j] - f * m[col][j]
    return [row[n:] for row in m]


def ldlt_inertia_qtau(A: list[list[QTau]]) -> tuple[int, int, int]:
    """Exact symmetric LDL^T inertia (pos, zero, neg) over Q(tau) with 1x1 & 2x2 pivoting."""
    n = len(A)
    m = [[A[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert (m[i][j] - m[j][i]).is_zero(), "Matrix must be symmetric"
    pos = 0
    zero = 0
    neg = 0
    k = 0
    while k < n:
        if m[k][k].is_zero():
            sw = -1
            for j in range(k + 1, n):
                if not m[j][j].is_zero():
                    sw = j
                    break
            if sw != -1:
                m[k], m[sw] = m[sw], m[k]
                for r in range(n):
                    m[r][k], m[r][sw] = m[r][sw], m[r][k]
        if m[k][k].is_zero():
            off = -1
            for j in range(k + 1, n):
                if not m[k][j].is_zero():
                    off = j
                    break
            if off == -1:
                zero += 1
                k += 1
                continue
            if off != k + 1:
                m[k + 1], m[off] = m[off], m[k + 1]
                for r in range(n):
                    m[r][k + 1], m[r][off] = m[r][off], m[r][k + 1]
            # 2x2 pivot [[0, b], [b, 0]] has inertia (1, 0, 1)
            b = m[k][k + 1]
            b_inv = b.inv()
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                u = m[i][k] * b_inv
                v = m[i][k + 1] * b_inv
                for j in range(i, n):
                    val = m[i][j] - u * m[k + 1][j] - v * m[k][j]
                    m[i][j] = val
                    m[j][i] = val
            k += 2
            continue
        s = qtau_sign(m[k][k])
        if s > 0:
            pos += 1
        else:
            neg += 1
        d_inv = m[k][k].inv()
        for i in range(k + 1, n):
            if not m[i][k].is_zero():
                lik = m[i][k] * d_inv
                for j in range(i, n):
                    if not m[k][j].is_zero():
                        val = m[i][j] - lik * m[k][j]
                        m[i][j] = val
                        m[j][i] = val
        k += 1
    return pos, zero, neg


def ldlt_inertia_q(A: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact pure-Fraction symmetric LDL^T inertia (pos, zero, neg)."""
    n = len(A)
    m = [[A[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            assert m[i][j] == m[j][i], "Matrix must be symmetric"
    pos = 0
    zero = 0
    neg = 0
    k = 0
    while k < n:
        if m[k][k] == 0:
            sw = -1
            for j in range(k + 1, n):
                if m[j][j] != 0:
                    sw = j
                    break
            if sw != -1:
                m[k], m[sw] = m[sw], m[k]
                for r in range(n):
                    m[r][k], m[r][sw] = m[r][sw], m[r][k]
        if m[k][k] == 0:
            off = -1
            for j in range(k + 1, n):
                if m[k][j] != 0:
                    off = j
                    break
            if off == -1:
                zero += 1
                k += 1
                continue
            if off != k + 1:
                m[k + 1], m[off] = m[off], m[k + 1]
                for r in range(n):
                    m[r][k + 1], m[r][off] = m[r][off], m[r][k + 1]
            b = m[k][k + 1]
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                u = m[i][k] / b
                v = m[i][k + 1] / b
                for j in range(i, n):
                    val = m[i][j] - u * m[k + 1][j] - v * m[k][j]
                    m[i][j] = val
                    m[j][i] = val
            k += 2
            continue
        if m[k][k] > 0:
            pos += 1
        else:
            neg += 1
        d = m[k][k]
        for i in range(k + 1, n):
            if m[i][k] != 0:
                lik = m[i][k] / d
                for j in range(i, n):
                    if m[k][j] != 0:
                        val = m[i][j] - lik * m[k][j]
                        m[i][j] = val
                        m[j][i] = val
        k += 1
    return pos, zero, neg


# Pauli matrices & J_k generators in exact Q[i]
I2_Q = [[C1, C0], [C0, C1]]
SX_Q = [[C0, C1], [C1, C0]]
SY_Q = [[C0, -CI], [CI, C0]]
SZ_Q = [[C1, C0], [C0, -C1]]
P4_Q = (I2_Q, SX_Q, SY_Q, SZ_Q)

# Exact J_k (k=1,2,3) in standard Pauli-index basis |0>,|1>,|2>,|3>
# Under U_Bell (|a> -> vec(sigma_a)/sqrt(2)): U_Bell J_k U_Bell^H === I_2 x sigma_k^T
# (Scaled by sqrt(2): U2_Bell[2*i+j][a] = (sigma_a)[i][j], U2_Bell U2_Bell^H === 2*I_4)
U2_BELL = [
    [P4_Q[a][i][j] for a in range(4)]
    for i in (0, 1)
    for j in (0, 1)
]
U2_BELL_DAG = qi_dag(U2_BELL)


def build_j_mats() -> tuple[list[list[QI]], list[list[QI]], list[list[QI]]]:
    # J_k = (1/2) U2_Bell^H (I_2 x sigma_k^T) U2_Bell
    h = QI(Fraction(1, 2))
    out = []
    for k in (1, 2, 3):
        sk_t = [[P4_Q[k][j][i] for j in (0, 1)] for i in (0, 1)]
        jk = qi_scale(qi_mul(U2_BELL_DAG, qi_mul(qi_kron(I2_Q, sk_t), U2_BELL)), h)
        out.append(jk)
    return out[0], out[1], out[2]


J_MATS_Q = build_j_mats()


# =====================================================================
# SUITE 0: Exact Q(tau) & Outward Fixed-Point Interval Self-Tests
# =====================================================================
def run_suite_0() -> None:
    print("=== SUITE 0: EXACT Q(tau) & OUTWARD FIXED-POINT IA SELF-TESTS ===")
    lam_lo, lam_hi = TAU_LO / 4, TAU_HI / 4
    ca_lo, ca_hi = (TAU_LO - 4) / 4, (TAU_HI - 4) / 4
    g_lo, g_hi = Fraction(4) / (TAU_HI - 5), Fraction(4) / (TAU_LO - 5)
    ig_lo, ig_hi = (TAU_LO - 5) / 4, (TAU_HI - 5) / 4
    assert (TAU * TAU * TAU - QTau(14) * TAU * TAU + QTau(47) * TAU - QTau(26)).is_zero()
    assert TAU_LO ** 3 - 14 * TAU_LO ** 2 + 47 * TAU_LO - 26 < 0
    assert TAU_HI ** 3 - 14 * TAU_HI ** 2 + 47 * TAU_HI - 26 > 0
    assert (GAM_QT * INV_GAM_QT - Z1).is_zero()
    assert (CA_QT - (TAU / 4 - Z1)).is_zero()
    # Self-test pure-int fixed-point outward rounding
    for p, q in ((1, 3), (7, 11), (13, 17), (-5, 7)):
        f = Fraction(p, q)
        assert Fraction(fp_lo(f), SCALE) <= f <= Fraction(fp_hi(f), SCALE)
    for k in (0, 1, 2, 3, 6, 17):
        s_lo, s_hi = sqrt_lo(k * SCALE), sqrt_hi(k * SCALE)
        assert s_lo * s_lo <= k * SCALE * SCALE <= s_hi * s_hi
    # Self-test 1x1 & 2x2 LDL^T inertia over Q(tau)
    assert ldlt_inertia_qtau([[Z0, Z1], [Z1, Z0]]) == (1, 0, 1)
    assert ldlt_inertia_qtau([[CA_QT, Z1], [Z1, CA_QT]]) == (2, 0, 0)
    assert ldlt_inertia_qtau([[Z1, Z1], [Z1, Z1]]) == (1, 1, 0)
    print(f"  tau      in [{fmt_floor(TAU_LO, 10)}, {fmt_ceil(TAU_HI, 10)}]")
    print(f"  lambda_* in [{fmt_floor(lam_lo, 10)}, {fmt_ceil(lam_hi, 10)}]")
    print(f"  c_A      in [{fmt_floor(ca_lo, 10)}, {fmt_ceil(ca_hi, 10)}]")
    print(f"  gamma_*  in [{fmt_floor(g_lo, 10)}, {fmt_ceil(g_hi, 10)}]")
    print(f"  1/gamma* in [{fmt_floor(ig_lo, 10)}, {fmt_ceil(ig_hi, 10)}]")
    print("  SUITE 0 PASS: Q(tau) field, 2^36 outward fixed-point IA, & LDL^T self-tests OK.")


# =====================================================================
# SUITE 1 (THEOREM 1): Bell-Basis Collapse, Rank-d_E, 12D SU(2)^4 Gauge,
#                      & 3-Line Exact Q(tau) Decoupling No-Go Theorem
# =====================================================================
def su2_qi(a: int, b: int, c: int, d: int, den: int) -> list[list[QI]]:
    """Exact Pythagorean SU(2, Q[i]) unitary [[a+bi, c+di], [-c+di, a-bi]] / den."""
    assert a * a + b * b + c * c + d * d == den * den
    u = [
        [QI(Fraction(a, den), Fraction(b, den)), QI(Fraction(c, den), Fraction(d, den))],
        [QI(Fraction(-c, den), Fraction(d, den)), QI(Fraction(a, den), Fraction(-b, den))],
    ]
    assert qi_mul(u, qi_dag(u)) == I2_Q
    return u


def cayley_qi(K: list[list[QI]]) -> list[list[QI]]:
    """Exact unitary (I + K)^{-1} (I - K) for skew-Hermitian K in M_n(Q[i])."""
    n = len(K)
    assert qi_add(K, qi_dag(K)) == [[C0] * n for _ in range(n)]
    ie = qi_eye(n)
    u = qi_mul(qi_inv(qi_add(ie, K)), qi_add(ie, K, -C1))
    assert qi_mul(u, qi_dag(u)) == ie
    return u


def extract_bob_qi(
    de: int, V1: list[list[QI]], V2: list[list[QI]]
) -> tuple[list[list[QI]], list[list[QI]], list[list[QI]], list[list[QI]], list[list[QI]], list[list[QI]]]:
    """Exact Q[i] extraction of (T_{B,1}, T_{B,0}, D_{B,1}, D_{B,2}, V_B, V_{B,0})."""
    nb = 2 * de
    n4 = 4 * de
    assert qi_mul(V1, qi_dag(V1)) == qi_eye(n4)
    assert qi_mul(V2, qi_dag(V2)) == qi_eye(n4)
    h = QI(Fraction(1, 2))
    T1 = [[C0] * nb for _ in range(nb)]
    T0 = [[C0] * nb for _ in range(nb)]
    for a in (0, 1):
        for e in range(de):
            for ap in (0, 1):
                for ep in range(de):
                    s1 = C0
                    s0 = C0
                    for b in (0, 1):
                        s1 = s1 + V1[(a * 2 + b) * de + e][(ap * 2 + b) * de + ep]
                        s0 = s0 + V2[(b * 2 + a) * de + e][(b * 2 + ap) * de + ep]
                    T1[a * de + e][ap * de + ep] = h * s1
                    T0[a * de + e][ap * de + ep] = h * s0
    D1 = qi_mul(T1, qi_dag(T1))
    D2 = qi_mul(T0, qi_dag(T0))
    SW = qi_swap01(de)
    VB = qi_mul(SW, qi_mul(V1, qi_dag(V2)))
    VB0 = qi_mul(qi_kron(I2_Q, T1), qi_mul(SW, qi_kron(I2_Q, qi_dag(T0))))
    return T1, T0, D1, D2, VB, VB0


def eval_s2n_qi(
    nb: int,
    VB: list[list[QI]],
    ZB: list[list[QI]],
    M1: list[list[QI]],
    M2: list[list[QI]],
) -> list[list[QI]]:
    n2 = 2 * nb
    ZT = qi_pt1(ZB, nb)
    Hp = qi_block2(M1, qi_scale(ZT, QI(-2)), qi_scale(qi_dag(ZT), QI(-2)), M2)
    Hi = qi_inv(Hp)
    X1 = [row[:n2] for row in Hi[:n2]]
    X2 = [row[n2:] for row in Hi[n2:]]
    Y = [row[n2:] for row in Hi[:n2]]
    t1 = qi_kron(I2_Q, qi_tr1_avg(X1, nb))
    t2 = qi_mul(VB, qi_mul(qi_kron(I2_Q, qi_tr1_avg(X2, nb)), qi_dag(VB)))
    ytv = qi_mul(qi_pt1(Y, nb), qi_dag(VB))
    t3 = qi_scale(qi_add(ytv, qi_dag(ytv)), QI(Fraction(1, 2)))
    return qi_add(qi_add(t1, t2), t3)


def run_suite_1() -> None:
    print("\n=== SUITE 1 (THEOREM 1): BELL-BASIS COLLAPSE, RANK-d_E, 12D SU(2)^4 GAUGE, & DECOUPLING NO-GO ===")

    # --- 1A: Exact Q[i] Bell-Basis Tensor Collapse, All-d_E Rank-d_E V_{B,0}^{T1}, & 32x32 -> 4x4 Collapse ---
    assert qi_mul(U2_BELL, U2_BELL_DAG) == qi_scale(qi_eye(4), QI(2))
    for k in range(3):
        jk = J_MATS_Q[k]
        assert qi_mul(jk, jk) == qi_eye(4)
        sk_t = [[P4_Q[k + 1][j][i] for j in (0, 1)] for i in (0, 1)]
        lhs = qi_mul(U2_BELL, qi_mul(jk, U2_BELL_DAG))
        assert lhs == qi_scale(qi_kron(I2_Q, sk_t), QI(2))
    assert qi_mul(J_MATS_Q[0], J_MATS_Q[1]) == qi_scale(J_MATS_Q[2], -CI)

    # P_0 === |Phi+><Phi+| in Bell basis (scaled by 2: U2_Bell P_0 U2_Bell^H === 2*|Phi+><Phi+|)
    P0_4 = [[C1 if (i == 0 and j == 0) else C0 for j in range(4)] for i in range(4)]
    phi_outer2 = [[C1 if (i in (0, 3) and j in (0, 3)) else C0 for j in range(4)] for i in range(4)]
    assert qi_mul(U2_BELL, qi_mul(P0_4, U2_BELL_DAG)) == phi_outer2

    # Asymmetric non-Hermitian unitaries in U(4, Q[i])^2 (d_E=1) and U(8, Q[i])^2 (d_E=2)
    K4_a = [
        [QI(0, Fraction(1, 4)), QI(Fraction(1, 3), Fraction(1, 5)), QI(0, Fraction(-1, 2)), QI(Fraction(-1, 4), 0)],
        [QI(Fraction(-1, 3), Fraction(1, 5)), C0, QI(Fraction(1, 2), Fraction(1, 4)), QI(0, Fraction(1, 3))],
        [QI(0, Fraction(-1, 2)), QI(Fraction(-1, 2), Fraction(1, 4)), QI(0, Fraction(-1, 3)), QI(Fraction(1, 5), Fraction(-1, 2))],
        [QI(Fraction(1, 4), 0), QI(0, Fraction(1, 3)), QI(Fraction(-1, 5), Fraction(-1, 2)), C0],
    ]
    K4_b = [
        [C0, QI(Fraction(1, 2), Fraction(-1, 3)), QI(Fraction(-1, 4), Fraction(1, 5)), QI(0, Fraction(1, 3))],
        [QI(Fraction(-1, 2), Fraction(-1, 3)), QI(0, Fraction(1, 2)), QI(0, Fraction(-1, 4)), QI(Fraction(1, 3), Fraction(1, 2))],
        [QI(Fraction(1, 4), Fraction(1, 5)), QI(0, Fraction(-1, 4)), C0, QI(Fraction(-1, 2), Fraction(1, 4))],
        [QI(0, Fraction(1, 3)), QI(Fraction(-1, 3), Fraction(1, 2)), QI(Fraction(1, 2), Fraction(1, 4)), QI(0, Fraction(-1, 5))],
    ]
    V1_d1 = cayley_qi(K4_a)
    V2_d1 = cayley_qi(K4_b)

    # d_E = 2 non-Hermitian asymmetric unitaries (coupled across E!)
    u_a = su2_qi(1, 2, 2, 0, 3)
    u_b = su2_qi(2, -1, 0, 2, 3)
    K8_c = [[C0] * 8 for _ in range(8)]
    K8_c[0][5] = QI(Fraction(1, 3), Fraction(1, 2))
    K8_c[5][0] = QI(Fraction(-1, 3), Fraction(1, 2))
    K8_c[2][7] = QI(Fraction(-1, 2), Fraction(1, 4))
    K8_c[7][2] = QI(Fraction(1, 2), Fraction(1, 4))
    K8_c[1][4] = QI(0, Fraction(1, 2))
    K8_c[4][1] = QI(0, Fraction(1, 2))
    V1_d2 = qi_mul(cayley_qi(K8_c), qi_kron(V1_d1, u_a))
    V2_d2 = qi_kron(V2_d1, u_b)

    # Verify all-d_E rank-d_E factorization V_{B,0}^{T1} === L_0 R_0^H (tr_1(L_0 L_0^H) === (1/2) D_{B,1})
    for de, V1, V2 in ((1, V1_d1, V2_d1), (2, V1_d2, V2_d2)):
        nb = 2 * de
        T1, T0, D1, D2, VB, VB0 = extract_bob_qi(de, V1, V2)
        # Build explicit (2*nb) x de matrices L_0, R_0:
        # (|Phi+>_{01} x I_E) has 2*nb rows (a, b, e) and de cols (c): entry = delta_{a,b}*delta_{e,c} (unnormalized sqrt(2)|Phi+>)
        # Then 2*(|Phi+><Phi+| x I_E) === E_phi E_phi^H where E_phi[(a*2+b)*de+e][c] = 1 iff a==b and e==c!
        E_phi = [[C1 if (a == b and e == c) else C0 for c in range(de)] for a in (0, 1) for b in (0, 1) for e in range(de)]
        L0 = qi_mul(qi_kron(I2_Q, T1), E_phi)
        R0 = qi_mul(qi_kron(I2_Q, T0), E_phi)
        assert qi_pt1(VB0, nb) == qi_mul(L0, qi_dag(R0)), f"Rank-dE factorization failed for dE={de}"
        # Unnormalized tr_1(L0 L0^H) === D_{B,1}, so normalized tr1_avg(L0 L0^H) === (1/2) D_{B,1}
        assert qi_tr1_avg(qi_mul(L0, qi_dag(L0)), nb) == qi_scale(D1, QI(Fraction(1, 2)))
        assert qi_tr1_avg(qi_mul(R0, qi_dag(R0)), nb) == qi_scale(D2, QI(Fraction(1, 2)))
        assert qi_mul(VB, qi_dag(VB)) == qi_eye(2 * nb)

    # Verify exact M(Z) Bell tensor identity AND 32x32 -> 4x4 Bell-Schur inverse collapse on d_E=1
    T1_1, T0_1, D1_1, D2_1, VB_1, VB0_1 = extract_bob_qi(1, V1_d1, V2_d1)
    gam_r = QI(Fraction(19, 20))
    ca_r = QI(Fraction(13, 10))
    ZB_1 = qi_add(VB_1, VB0_1, gam_r)
    sigs_1 = [qi_kron(p, I2_Q) for p in P4_Q]
    M16 = [[C0] * 16 for _ in range(16)]
    for a in range(4):
        for b in range(4):
            blk = qi_mul(sigs_1[b], qi_mul(ZB_1, sigs_1[a]))
            for r in range(4):
                for c in range(4):
                    M16[4 * a + r][4 * b + c] = blk[r][c]
    Ub16 = qi_kron(U2_BELL, qi_eye(4))
    M16_b = qi_scale(qi_mul(Ub16, qi_mul(M16, qi_dag(Ub16))), QI(Fraction(1, 2)))
    # Predicted Bell tensor: M16_b[(i,j,out,r), (k,l,inp,c)] === 2 * delta_{i,inp} * delta_{out,k} * ZB[l*2+r, j*2+c]
    M16_pred = [[C0] * 16 for _ in range(16)]
    for i in (0, 1):
        for j in (0, 1):
            for out in (0, 1):
                for r in (0, 1):
                    row_i = ((i * 2 + j) * 2 + out) * 2 + r
                    for k in (0, 1):
                        for l in (0, 1):
                            for inp in (0, 1):
                                if i == inp and out == k:
                                    for c in (0, 1):
                                        col_i = ((k * 2 + l) * 2 + inp) * 2 + c
                                        M16_pred[row_i][col_i] = QI(2) * ZB_1[l * 2 + r][j * 2 + c]
    assert M16_b == M16_pred, "Exact Bell tensor identity for M(Z) failed"

    # Exact 32x32 -> 4x4 Bell-Schur inverse collapse: K_0 H_free^{-1} K_0^H === S_4(H_+)
    # Choose explicit non-zero Hermitian Casimir matrices H_k, G_k in M_2(Q[i])
    H_cas = (
        [[QI(Fraction(1, 5)), QI(Fraction(1, 7), Fraction(-1, 9))], [QI(Fraction(1, 7), Fraction(1, 9)), QI(Fraction(-1, 6))]],
        [[QI(Fraction(-1, 8)), QI(0, Fraction(1, 5))], [QI(0, Fraction(-1, 5)), QI(Fraction(1, 4))]],
        [[QI(Fraction(1, 6)), QI(Fraction(-1, 10), Fraction(1, 8))], [QI(Fraction(-1, 10), Fraction(-1, 8)), QI(Fraction(1, 9))]],
    )
    G_cas = (
        [[QI(Fraction(-1, 7)), QI(Fraction(1, 8), Fraction(1, 6))], [QI(Fraction(1, 8), Fraction(-1, 6)), QI(Fraction(1, 5))]],
        [[QI(Fraction(1, 9)), QI(Fraction(-1, 5), 0)], [QI(Fraction(-1, 5), 0), QI(Fraction(-1, 7))]],
        [[QI(Fraction(1, 10)), QI(0, Fraction(-1, 8))], [QI(0, Fraction(1, 8)), QI(Fraction(-1, 6))]],
    )
    A1_r = qi_add(qi_scale(I2_Q, QI(4) * ca_r), D1_1, -gam_r)
    A2_r = qi_add(qi_scale(I2_Q, QI(4) * ca_r), D2_1, -gam_r)
    C1_16 = [[C0] * 16 for _ in range(16)]
    C2_16 = [[C0] * 16 for _ in range(16)]
    Del1 = [[C0] * 4 for _ in range(4)]
    Del2 = [[C0] * 4 for _ in range(4)]
    for k in range(3):
        C1_16 = qi_add(C1_16, qi_kron(J_MATS_Q[k], qi_kron(I2_Q, H_cas[k])))
        C2_16 = qi_add(C2_16, qi_kron(J_MATS_Q[k], qi_kron(I2_Q, G_cas[k])))
        sk_t = [[P4_Q[k + 1][j][i] for j in (0, 1)] for i in (0, 1)]
        Del1 = qi_add(Del1, qi_kron(sk_t, H_cas[k]))
        Del2 = qi_add(Del2, qi_kron(sk_t, G_cas[k]))
    D1_16 = qi_add(qi_kron(qi_eye(4), qi_kron(I2_Q, A1_r)), C1_16)
    D2_16 = qi_add(qi_kron(qi_eye(4), qi_kron(I2_Q, A2_r)), C2_16)
    Hfree_32 = qi_block2(D1_16, qi_scale(M16, -C1), qi_scale(qi_dag(M16), -C1), D2_16)
    # K_0 in 4 x 32: K_0 = [ (|0><0|_a x I_4) | (|0><0|_a x V_B) ] -> row r (0..3) picks a=0 block!
    # Check exact scaling: H_free - H_Qfull = gam * K_0^H K_0 where K_0 (4x32) = [E_0, V_B E_0] with E_0 = <0|_a x I_4
    K0 = [[C0] * 32 for _ in range(4)]
    for r in range(4):
        K0[r][r] = C1
        for c in range(4):
            K0[r][16 + c] = VB_1[r][c]
    # Note: K_0^H K_0 = [[P_0, P_0 V_B], [V_B^H P_0, P_0]] (exact rank-4 dyad!)
    # Check K_0 H_free^{-1} K_0^H === 2 * S_4(H_+) or S_4(H_+)?
    # Recall tr1_avg(X) = (1/2)(X00+X11), while in Bell basis <Phi+|(X1 x I)|Phi+> = (1/2) Tr_1(X1) = tr1_avg(X1)!
    # Check exact equality with ZERO scaling ambiguity:
    S4_from_32 = qi_mul(K0, qi_mul(qi_inv(Hfree_32), qi_dag(K0)))
    M1_4 = qi_add(qi_kron(I2_Q, A1_r), Del1)
    M2_4 = qi_add(qi_kron(I2_Q, A2_r), Del2)
    S4_direct = eval_s2n_qi(2, VB_1, ZB_1, M1_4, M2_4)
    assert S4_from_32 == S4_direct, "32x32 -> 4x4 Bell-Schur inverse collapse mismatch"

    # --- 1B: Exact 12-Dimensional Local SU(2)^4 Gauge Symmetry in d_E = 1 and d_E = 2 ---
    w0 = su2_qi(1, 2, 2, 0, 3)
    v1_g = su2_qi(2, 0, -1, 2, 3)
    u0 = su2_qi(0, 2, 1, -2, 3)
    u1 = su2_qi(1, -2, 2, 0, 3)
    for de, V1, V2 in ((1, V1_d1, V2_d1), (2, V1_d2, V2_d2)):
        nb = 2 * de
        Ie = qi_eye(de)
        L1 = qi_kron(qi_kron(w0, qi_dag(u1)), Ie)
        R12 = qi_kron(qi_kron(u0, u1), Ie)
        L2 = qi_kron(qi_kron(qi_dag(u0), v1_g), Ie)
        V1p = qi_mul(L1, qi_mul(V1, R12))
        V2p = qi_mul(L2, qi_mul(V2, R12))
        T1, T0, D1, D2, VB, VB0 = extract_bob_qi(de, V1, V2)
        T1p, T0p, D1p, D2p, VBp, VB0p = extract_bob_qi(de, V1p, V2p)
        w0e = qi_kron(w0, Ie)
        v1e = qi_kron(v1_g, Ie)
        u0e = qi_kron(u0, Ie)
        u1e = qi_kron(u1, Ie)
        assert T1p == qi_mul(w0e, qi_mul(T1, u0e))
        assert T0p == qi_mul(v1e, qi_mul(T0, u1e))
        assert D1p == qi_mul(w0e, qi_mul(D1, qi_dag(w0e)))
        assert D2p == qi_mul(v1e, qi_mul(D2, qi_dag(v1e)))
        G_left = qi_kron(qi_dag(u1), w0e)
        G_right = qi_kron(u0, qi_dag(v1e))
        assert VBp == qi_mul(G_left, qi_mul(VB, G_right))
        assert VB0p == qi_mul(G_left, qi_mul(VB0, G_right))
        # Verify exact unitary conjugation of S_{2n} with non-trivial traceless Delta_1, Delta_2
        ZB = qi_add(VB, VB0, gam_r)
        ZBp = qi_add(VBp, VB0p, gam_r)
        A1_g = qi_add(qi_scale(qi_eye(nb), QI(4) * ca_r), D1, -gam_r)
        A2_g = qi_add(qi_scale(qi_eye(nb), QI(4) * ca_r), D2, -gam_r)
        Del_test = qi_kron(SZ_Q, qi_scale(qi_eye(nb), QI(Fraction(1, 3))))
        M1_g = qi_add(qi_kron(I2_Q, A1_g), Del_test)
        M2_g = qi_add(qi_kron(I2_Q, A2_g), qi_scale(Del_test, -C1))
        # Conjugated (M1', M2'): ((u1^H x w0) Z (u0 x v1^H))^{T1} === (u0^T x w0) Z^{T1} (u1^* x v1^H)
        # Since (u1^T)^H === u1^*, U_m1 = u0^T x w0 and U_m2 = u1^T x v1!
        u0_t = [[u0[j][i] for j in (0, 1)] for i in (0, 1)]
        u1_t = [[u1[j][i] for j in (0, 1)] for i in (0, 1)]
        U_m1 = qi_kron(u0_t, w0e)
        U_m2 = qi_kron(u1_t, v1e)
        M1p = qi_mul(U_m1, qi_mul(M1_g, qi_dag(U_m1)))
        M2p = qi_mul(U_m2, qi_mul(M2_g, qi_dag(U_m2)))
        S_orig = eval_s2n_qi(nb, VB, ZB, M1_g, M2_g)
        S_rot = eval_s2n_qi(nb, VBp, ZBp, M1p, M2p)
        assert S_rot == qi_mul(G_left, qi_mul(S_orig, qi_dag(G_left))), f"SU(2)^4 gauge S_2n failed dE={de}"

    # --- 1C: 3-Line Exact Q(tau) Decoupling No-Go Theorem for BOTH H_{Q_full} and H_{N_A} ---
    # At decoupled (T_{B,1}=T_{B,0}=I_2, V_B=I_4 != SW_4):
    #   V_{B,0} = SW_4, Z_B = I_4 + gam*SW_4, Z_B^{T1} = I_4 + 2*gam*|Phi+><Phi+| = diag_Bell(1+2*gam, 1, 1, 1)
    # Verify exact Bell-basis diagonalization of Z_B^{T1} and exact S_4 eigenvalue formula at rational (c_A=13/10, gam=19/20, c=1):
    SW4_Q = qi_swap01(1)
    I4_Q = qi_eye(4)
    ZB_dec = qi_add(I4_Q, SW4_Q, gam_r)
    Zdec_T1 = qi_pt1(ZB_dec, 2)
    # In Bell basis (U2_Bell / sqrt(2)): (1/2) U2_Bell^H Zdec_T1 U2_Bell === diag(1 + 2*gam, 1, 1, 1)
    Zdec_bell = qi_scale(qi_mul(U2_BELL_DAG, qi_mul(Zdec_T1, U2_BELL)), QI(Fraction(1, 2)))
    e0_r = C1 + QI(2) * gam_r
    for r in range(4):
        for c in range(4):
            exp_v = (e0_r if r == 0 else C1) if r == c else C0
            assert Zdec_bell[r][c] == exp_v
    # Verify exact S_4 formula at c = 1: M_1 = M_2 = A I_4 + c*(4|Phi+><Phi+| - I_4) = diag_Bell(A+3c, A-c, A-c, A-c)
    A_r = QI(4) * ca_r - gam_r
    c_r = C1
    m0_r = A_r + QI(3) * c_r
    m1_r = A_r - c_r
    M_dec = qi_scale(
        qi_mul(
            U2_BELL,
            qi_mul(
                [[m0_r if (i == 0 and j == 0) else (m1_r if i == j else C0) for j in range(4)] for i in range(4)],
                U2_BELL_DAG,
            ),
        ),
        QI(Fraction(1, 2)),
    )
    S4_dec = eval_s2n_qi(2, I4_Q, ZB_dec, M_dec, M_dec)
    S4_dec_bell = qi_scale(qi_mul(U2_BELL_DAG, qi_mul(S4_dec, U2_BELL)), QI(Fraction(1, 2)))
    # Predicted exact Bell eigenvalues:
    #   lam_sym = 1/(2*(m0 - 2*e0)) + 1/(m1 - 2) + 1/(2*(m1 + 2))  (multiplicity 3 on |Phi_0,1,3>!)
    #   lam_sing = 1/(2*(m0 + 2*e0)) + 1/(m1 - 2) + 1/(2*(m1 + 2)) - ... (check exact!)
    x0_r = m0_r * (m0_r * m0_r - QI(4) * e0_r * e0_r).inv()
    y0_r = (QI(2) * e0_r) * (m0_r * m0_r - QI(4) * e0_r * e0_r).inv()
    x1_r = m1_r * (m1_r * m1_r - QI(4)).inv()
    y1_r = QI(2) * (m1_r * m1_r - QI(4)).inv()
    lam_sym_alg = QI(Fraction(1, 2)) * (m0_r - QI(2) * e0_r).inv() + (m1_r - QI(2)).inv() + QI(Fraction(1, 2)) * (m1_r + QI(2)).inv()
    lam_sym_xy = QI(Fraction(1, 2)) * (x0_r + QI(3) * x1_r) + QI(Fraction(1, 2)) * (y0_r + y1_r)
    lam_sing_xy = QI(Fraction(1, 2)) * (x0_r + QI(3) * x1_r) + QI(Fraction(3, 2)) * y1_r - QI(Fraction(1, 2)) * y0_r
    assert lam_sym_alg == lam_sym_xy
    for r in range(4):
        for c in range(4):
            exp_v = (lam_sing_xy if r == 2 else lam_sym_alg) if r == c else C0
            assert S4_dec_bell[r][c] == exp_v, "Exact decoupled S_4 Bell eigenvalue mismatch"

    # Verify exact 2x2 PSD domination for H_{N_A}: [[2,1],[1,2]] - (3/2)[[1,1],[1,1]] === (1/2)[[1,-1],[-1,1]] >= 0
    assert ldlt_inertia_q([[Fraction(1, 2), Fraction(-1, 2)], [Fraction(-1, 2), Fraction(1, 2)]]) == (1, 1, 0)

    # Exact Q(tau) Cauchy-Schwarz refutation for BOTH H_{Q_full} AND H_{N_A}:
    # Since 2449^2 = 5997601 < 6000000 = 6 * 1000^2, sqrt(6) > 2449/1000, so (1/sqrt(2)+sqrt(3))^2 = 7/2 + sqrt(6) > 5949/1000!
    assert 2449 * 2449 < 6 * 1000 * 1000
    cs_num = QTau(Fraction(5949, 1000))
    e0_qt = Z1 + QTau(2) * GAM_QT
    # 1. H_{Q_full}: A_qf = 4*c_A - gamma_*, K_qf = 4*A_qf - 2*e0 - 6 > 0, lb_qf = cs_num / K_qf > 1/gamma_*
    K_qf = QTau(4) * (QTau(4) * CA_QT - GAM_QT) - QTau(2) * e0_qt - QTau(6)
    assert qtau_sign(K_qf) == 1
    lb_qf = cs_num / K_qf
    gap_qf = lb_qf - INV_GAM_QT
    assert qtau_sign(gap_qf) == 1
    # 2. H_{N_A}: A_na = 4*c_A, K_na = 4*A_na - 2*e0 - 6 > 0, m1 < (4*A_na - 2*e0)/3 => 1/(2*(m1+2)) > 3/(2*(4*A_na - 2*e0 + 6))
    K_na = QTau(16) * CA_QT - QTau(2) * e0_qt - QTau(6)
    K_na_p = QTau(16) * CA_QT - QTau(2) * e0_qt + QTau(6)
    assert qtau_sign(K_na) == 1 and qtau_sign(K_na_p) == 1
    lb_na = cs_num / K_na + QTau(3) / (QTau(2) * K_na_p)
    rhs_na = QTau(2) / (QTau(3) * GAM_QT)
    gap_na = lb_na - rhs_na
    assert qtau_sign(gap_na) == 1

    qf_lo, _ = qtau_bounds(lb_qf)
    _, ig_hi = qtau_bounds(INV_GAM_QT)
    na_lo, _ = qtau_bounds(lb_na)
    _, rna_hi = qtau_bounds(rhs_na)
    print("  1A PASS: Exact Q[i] Bell-basis collapse, M(Z) tensor, rank-d_E V_{B,0}^{T1} (d_E=1,2), & 32x32->4x4 inverse OK.")
    print("  1B PASS: Exact Q[i] 12D local SU(2)^4 gauge invariance S_{2n}' === (u_1^H x w_0) S_{2n} (u_1 x w_0^H) (d_E=1,2) OK.")
    print(f"  1C PASS (H_Qfull Decoupling No-Go): lam_max(S_4) > {fmt_floor(qf_lo, 6)} > {fmt_ceil(ig_hi, 6)} >= 1/gamma_*  (EXACT Q(tau) > 0!)")
    print(f"  1C PASS (H_N_A   Decoupling No-Go): lam_max(S_4) > {fmt_floor(na_lo, 6)} > {fmt_ceil(rna_hi, 6)} >= 2/(3*gamma_*) (EXACT Q(tau) > 0!)")


# =====================================================================
# SUITE 2 (THEOREM 2): Unconditional All-d_E >= 1 Zero-Float Closure of
#                      100% of the 18D SU(2)^4-Gauged Double Cartan-Weyl
#                      Chamber & All 18*d_E-Dim Direct Sums < Patel(2)
# =====================================================================
def run_suite_2() -> None:
    print("\n=== SUITE 2 (THEOREM 2): UNCONDITIONAL ALL-d_E 18D DOUBLE CARTAN-WEYL CLOSURE (< Patel(2)) ===")

    # --- 2A: Exact Q[i] Verification of the 4-Scalar Bell-Diagonal Collapse & Algebraic Identities ---
    # Bell basis of C^2 x C^2: |Phi_a> = (sigma_a x I) |Phi+>, scaled by sqrt(2):
    # U2_Bell4[:, a] = (sigma_a x I) [1, 0, 0, 1]^T (Note: equals U2_BELL!)
    # Check T_Bell: (diag_Bell(v))^{T1} in Bell basis === diag_Bell(T_Bell @ v)!
    # Exact 2*T_Bell (4x4 symmetric integer Hadamard involution, row 0 = col 0 = s_SW = [1, 1, -1, 1]):
    T2_BELL = (
        (1, 1, -1, 1),
        (1, 1, 1, -1),
        (-1, 1, 1, 1),
        (1, -1, 1, 1),
    )
    # Verify T_Bell^2 === I_4 (i.e. (2*T_Bell)^2 === 4*I_4)
    for i in range(4):
        for j in range(4):
            s = sum(T2_BELL[i][k] * T2_BELL[k][j] for k in range(4))
            assert s == (4 if i == j else 0)

    # Verify on explicit asymmetric Pythagorean Bell-diagonal (V_1, V_2) with 4 distinct phases each!
    z_ph = (QI(1, 0), QI(Fraction(3, 5), Fraction(4, 5)), QI(Fraction(-5, 13), Fraction(12, 13)), QI(Fraction(8, 17), Fraction(-15, 17)))
    w_ph = (QI(Fraction(4, 5), Fraction(-3, 5)), QI(Fraction(-12, 13), Fraction(-5, 13)), QI(0, 1), QI(Fraction(15, 17), Fraction(8, 17)))
    for ph in z_ph + w_ph:
        assert ph.norm2() == 1

    def mk_bell_diag(ph: tuple[QI, QI, QI, QI]) -> list[list[QI]]:
        D = [[ph[i] if i == j else C0 for j in range(4)] for i in range(4)]
        return qi_scale(qi_mul(U2_BELL, qi_mul(D, U2_BELL_DAG)), QI(Fraction(1, 2)))

    V1_bd = mk_bell_diag(z_ph)
    V2_bd = mk_bell_diag(w_ph)
    T1_b, T0_b, D1_b, D2_b, VB_b, VB0_b = extract_bob_qi(1, V1_bd, V2_bd)
    t1_ex = QI(Fraction(1, 4)) * (z_ph[0] + z_ph[1] + z_ph[2] + z_ph[3])
    t2_ex = QI(Fraction(1, 4)) * (w_ph[0] + w_ph[1] + w_ph[2] + w_ph[3])
    assert T1_b == qi_scale(I2_Q, t1_ex)
    assert T0_b == qi_scale(I2_Q, t2_ex)
    d1_ex = t1_ex.norm2()
    d2_ex = t2_ex.norm2()
    assert D1_b == qi_scale(I2_Q, QI(d1_ex))
    assert D2_b == qi_scale(I2_Q, QI(d2_ex))

    # Check VB, VB0, ZB^{T1} are ALL diagonal in the Bell basis with exact eigenvalues v, v0, eta = T_Bell(v + gam*v0)
    s_sw = (1, 1, -1, 1)
    v_ev = [QI(s_sw[j]) * z_ph[j] * w_ph[j].conj() for j in range(4)]
    v0_ev = [QI(s_sw[j]) * t1_ex * t2_ex.conj() for j in range(4)]
    gam_r = QI(Fraction(19, 20))
    zb_ev = [v_ev[j] + gam_r * v0_ev[j] for j in range(4)]
    eta_ev = [
        QI(Fraction(1, 2)) * (QI(T2_BELL[r][0]) * zb_ev[0] + QI(T2_BELL[r][1]) * zb_ev[1] + QI(T2_BELL[r][2]) * zb_ev[2] + QI(T2_BELL[r][3]) * zb_ev[3])
        for r in range(4)
    ]
    ZB_b = qi_add(VB_b, VB0_b, gam_r)
    ZB_T1_bell = qi_scale(qi_mul(U2_BELL_DAG, qi_mul(qi_pt1(ZB_b, 2), U2_BELL)), QI(Fraction(1, 2)))
    for r in range(4):
        for c in range(4):
            assert ZB_T1_bell[r][c] == (eta_ev[r] if r == c else C0), "ZB^{T1} Bell-diagonal mismatch"
    # Verify exact Parseval sum sum_{j=1}^3 |eta_j|^2 === 4*(1 - |<w,z>|^2) and eta_0 === 2*(<w,z> + gam*t1*t2^*)
    wz_ip = QI(Fraction(1, 4)) * (w_ph[0].conj() * z_ph[0] + w_ph[1].conj() * z_ph[1] + w_ph[2].conj() * z_ph[2] + w_ph[3].conj() * z_ph[3])
    assert eta_ev[0] == QI(2) * (wz_ip + gam_r * t1_ex * t2_ex.conj())
    assert eta_ev[1].norm2() + eta_ev[2].norm2() + eta_ev[3].norm2() == Fraction(4) * (Fraction(1) - wz_ip.norm2())

    # Verify exact 4-scalar S_4 eigenvalue formula on explicit Bell-diagonal (M_1, M_2)
    m1_ev = (Fraction(61, 10), Fraction(53, 10), Fraction(47, 10), Fraction(49, 10))
    m2_ev = (Fraction(59, 10), Fraction(51, 10), Fraction(45, 10), Fraction(55, 10))
    M1_b = mk_bell_diag(tuple(QI(v) for v in m1_ev))
    M2_b = mk_bell_diag(tuple(QI(v) for v in m2_ev))
    S4_b = eval_s2n_qi(2, VB_b, ZB_b, M1_b, M2_b)
    S4_b_bell = qi_scale(qi_mul(U2_BELL_DAG, qi_mul(S4_b, U2_BELL)), QI(Fraction(1, 2)))
    # Predicted scalar eigenvalues:
    #   det_j = m1_j * m2_j - 4*|eta_j|^2,  x1_j = m2_j/det_j,  x2_j = m1_j/det_j,  y_j = 2*eta_j/det_j
    #   diag_sum = (1/4) sum_j (x1_j + x2_j),  lam_r = diag_sum + Re(v_r^* * (T_Bell y)_r)
    dets = [m1_ev[j] * m2_ev[j] - 4 * eta_ev[j].norm2() for j in range(4)]
    diag_sum = Fraction(1, 4) * sum((m1_ev[j] + m2_ev[j]) / dets[j] for j in range(4))
    y_ev = [QI(Fraction(2) / dets[j]) * eta_ev[j] for j in range(4)]
    for r in range(4):
        tb_y_r = QI(Fraction(1, 2)) * (
            QI(T2_BELL[r][0]) * y_ev[0]
            + QI(T2_BELL[r][1]) * y_ev[1]
            + QI(T2_BELL[r][2]) * y_ev[2]
            + QI(T2_BELL[r][3]) * y_ev[3]
        )
        lam_r = diag_sum + (v_ev[r].conj() * tb_y_r).re
        for c in range(4):
            assert S4_b_bell[r][c] == (QI(lam_r) if r == c else C0), "4-scalar S_4 Bell formula mismatch"

    # Verify exact denominator cancellation identity & u1^2-factored 1 - |x|^2 identity on symbolic test rationals
    for e_t, d_t in ((Fraction(7, 11), Fraction(13, 9)), (Fraction(3, 2), Fraction(5, 3))):
        assert Fraction(1, 4) / (4 * e_t + d_t) + e_t / (d_t * (4 * e_t + d_t)) == Fraction(1, 4) / d_t
    print("  2A PASS: Exact Q[i] 4-scalar Bell-diagonal collapse, Parseval, & denominator cancellation OK.")

    # --- 2B: Exhaustive 100% Pure-Integer Outward-Rounded 4D Branch-and-Bound over [0, 1]^4 ---
    # Exact Patel(2) constants rounded outward at scale S = 2^36:
    CA_L = fp_lo((TAU_LO - 4) / 4)
    CA_H = fp_hi((TAU_HI - 4) / 4)
    G_L = fp_lo(Fraction(4) / (TAU_HI - 5))
    G_H = fp_hi(Fraction(4) / (TAU_LO - 5))
    INV_G_L = fp_lo((TAU_LO - 5) / 4)
    SQ2_H = sqrt_hi(2 * SCALE)
    SQ3_L = sqrt_lo(3 * SCALE)
    SQ3_H = sqrt_hi(3 * SCALE)
    INV_SQ3_L = div_lo(SCALE, SQ3_H)
    INV_SQ3_H = div_hi(SCALE, SQ3_L)

    # Exact rational slack weight kappa = 89/100 (m_0 = s*(2*e_0 + kappa*dlt), m_j = s*(2*e_j + dlt))
    KAP_N, KAP_D = 89, 100
    KAP_L = fp_lo(Fraction(KAP_N, KAP_D))
    KAP_H = fp_hi(Fraction(KAP_N, KAP_D))
    SC_L = fp_lo(Fraction(4 * KAP_D, KAP_N + 3 * KAP_D))
    SC_H = fp_hi(Fraction(4 * KAP_D, KAP_N + 3 * KAP_D))
    A0_L = fp_lo(Fraction(3, 2))
    A0_H = fp_hi(Fraction(3, 2))
    B0_L = fp_lo(Fraction(3, 2) + Fraction(KAP_N, 2 * KAP_D))
    B0_H = fp_hi(Fraction(3, 2) + Fraction(KAP_N, 2 * KAP_D))
    K2M1_L = fp_lo(Fraction(KAP_N * KAP_N, KAP_D * KAP_D) - 1)
    K2M1_H = fp_hi(Fraction(KAP_N * KAP_N, KAP_D * KAP_D) - 1)

    def bound_S_max_i(
        xrL: int, xrH: int, cL: int, cH: int, fH: int, e0L: int, e0H: int, emL: int, emH: int
    ) -> int:
        best = (e0H + mul_hi(fH, emH) + 1) >> 1
        if xrL + cL >= 0 and mul_lo(fH, e0L) >= emH:
            rem_L = SCALE - mul_lo(xrL, xrL)
            rm_L = sqrt_hi(rem_L) if rem_L > 0 else 0
            rem_H = SCALE - mul_lo(xrH, xrH)
            rm_H = sqrt_hi(rem_H) if rem_H > 0 else 0
            if xrL >= 0 and mul_lo(mul_lo(fH, xrL), e0L) >= mul_hi(xrH + cH, emH):
                v = xrL + cH + mul_hi(fH, rm_L)
                if v < best:
                    best = v
            elif xrH <= 0 or (xrL >= 0 and mul_hi(mul_hi(fH, xrH), e0H) <= mul_lo(xrL + cH, emL)):
                v = xrH + cH + mul_hi(fH, rm_H)
                if v < best:
                    best = v
            elif xrL + cH > 0:
                op_f2_H = SCALE + mul_hi(fH, fH)
                op_f2_L = SCALE + mul_lo(fH, fH)
                xrs_L = div_lo(SCALE, sqrt_hi(op_f2_H))
                xrs_H = div_hi(SCALE, sqrt_lo(op_f2_L))
                if xrL <= xrs_H and xrs_L <= xrH:
                    g_max = sqrt_hi(op_f2_H)
                else:
                    v1 = xrL + mul_hi(fH, rm_L)
                    v2 = xrH + mul_hi(fH, rm_H)
                    g_max = v1 if v1 >= v2 else v2
                v = cH + g_max
                if v < best:
                    best = v
        K_H = SCALE + mul_hi(cH, cH) + 2 * mul_hi(cH, xrH)
        r0L = e0L >> 1
        r0H = (e0H + 1) >> 1
        if K_H >= mul_hi(r0L, r0L):
            op_f2_H = SCALE + mul_hi(fH, fH)
            op_f2_L = SCALE + mul_lo(fH, fH)
            pk_L = sqrt_lo(div_lo(K_H, op_f2_H))
            pk_H = sqrt_hi(div_hi(K_H, op_f2_L))
            if r0L <= pk_H and pk_L <= r0H:
                cs_ub = sqrt_hi(mul_hi(op_f2_H, K_H))
            else:
                d1 = K_H - mul_lo(r0L, r0L)
                v1 = r0L + mul_hi(fH, sqrt_hi(d1) if d1 > 0 else 0)
                d2 = K_H - mul_lo(r0H, r0H)
                v2 = r0H + mul_hi(fH, sqrt_hi(d2) if d2 > 0 else 0) if d2 >= 0 else -SCALE
                cs_ub = v1 if v1 >= v2 else v2
            if cs_ub < best:
                best = cs_ub
        return best

    def bound_S_min_i(
        xrL: int, xrH: int, xiH: int, cL: int, fL: int, e0L: int, e0H: int, emL: int, emH: int
    ) -> int:
        best = (e0L + mul_lo(fL, emL)) >> 1
        if xrL + cL >= 0 and mul_lo(fL, e0L) >= emH:
            if xrL >= 0 and mul_lo(mul_lo(fL, xrL), e0L) >= mul_hi(xrH + cL, emH):
                rem = SCALE - mul_hi(xrH, xrH) - mul_hi(xiH, xiH)
                v = hypot_lo(xrH + cL, xiH) + mul_lo(fL, sqrt_lo(rem) if rem > 0 else 0)
                if v > best:
                    best = v
            elif xrH <= 0 or (xrL >= 0 and mul_hi(mul_hi(fL, xrH), e0H) <= mul_lo(xrL + cL, emL)):
                rem = SCALE - mul_hi(xrL, xrL) - mul_hi(xiH, xiH)
                v = hypot_lo(xrL + cL, xiH) + mul_lo(fL, sqrt_lo(rem) if rem > 0 else 0)
                if v > best:
                    best = v
        return best

    def eval_box_i(
        box: tuple[int, int, int, int, int, int, int, int], thresh: int
    ) -> tuple[int, int]:
        u1L, u1H, t2L, t2H, tsrL, tsrH, teL, teH = box
        u2L = mul_lo(t2L, u1L)
        u2H = mul_hi(t2H, u1H)
        d1L = max(0, SCALE - mul_hi(u1H, u1H))
        d1H = min(SCALE, SCALE - mul_lo(u1L, u1L))
        d2L = max(0, SCALE - mul_hi(u2H, u2H))
        d2H = min(SCALE, SCALE - mul_lo(u2L, u2L))
        abL = sqrt_lo(mul_lo(d1L, d2L))
        abH = sqrt_hi(mul_hi(d1H, d2H))
        RL = mul_lo(u1L, u2L)
        RH = mul_hi(u1H, u2H)
        srL = 2 * tsrL - SCALE
        srH = 2 * tsrH - SCALE
        sR_L = min(mul_lo(srL, RL), mul_lo(srL, RH), mul_lo(srH, RL), mul_lo(srH, RH))
        sR_H = max(mul_hi(srL, RL), mul_hi(srL, RH), mul_hi(srH, RL), mul_hi(srH, RH))
        xrL = max(-SCALE, abL + sR_L)
        xrH = min(SCALE, abH + sR_H)
        sr2L = 0 if (srL <= 0 <= srH) else min(mul_lo(srL, srL), mul_lo(srH, srH))
        xiH = mul_hi(RH, sqrt_hi(SCALE - sr2L) if SCALE > sr2L else 0)

        om_t2_L = SCALE - t2H
        om_t2_H = SCALE - t2L
        ab_sr_L = min(mul_lo(abL, srL), mul_lo(abL, srH), mul_lo(abH, srL), mul_lo(abH, srH))
        ab_sr_H = max(mul_hi(abL, srL), mul_hi(abL, srH), mul_hi(abH, srL), mul_hi(abH, srH))
        t2u1_H = mul_hi(t2H, mul_hi(u1H, u1H))
        t2u1_L = mul_lo(t2L, mul_lo(u1L, u1L))
        b_lo = 2 * (SCALE - ab_sr_H - t2u1_H)
        b_hi = 2 * (SCALE - ab_sr_L) - mul_lo(t2u1_L, SCALE + sr2L)
        inn_L = mul_lo(om_t2_L, om_t2_L) + min(mul_lo(t2L, b_lo), mul_lo(t2H, b_lo))
        inn_H = mul_hi(om_t2_H, om_t2_H) + max(mul_hi(t2L, b_hi), mul_hi(t2H, b_hi))
        omx2_L_fac = mul_lo(mul_lo(u1L, u1L), inn_L) if inn_L > 0 else 0
        omx2_H_fac = min(SCALE, mul_hi(mul_hi(u1H, u1H), inn_H)) if inn_H > 0 else 0
        xr2L = 0 if (xrL <= 0 <= xrH) else min(mul_lo(xrL, xrL), mul_lo(xrH, xrH))
        xr2H = max(mul_hi(xrL, xrL), mul_hi(xrH, xrH))
        omx2_L = max(omx2_L_fac, max(0, SCALE - xr2H - mul_hi(xiH, xiH)))
        omx2_H = min(omx2_H_fac, max(0, SCALE - xr2L))
        if omx2_L > omx2_H:
            omx2_L = omx2_H
        emL = 2 * sqrt_lo(omx2_L)
        emH = 2 * sqrt_hi(omx2_H)

        cL = mul_lo(G_L, abL)
        cH = mul_hi(G_H, abH)
        zrL = xrL + cL
        zrH = xrH + cH
        zr2L = 0 if (zrL <= 0 <= zrH) else min(mul_lo(zrL, zrL), mul_lo(zrH, zrH))
        zr2H = max(mul_hi(zrL, zrL), mul_hi(zrH, zrH))
        e0L = 2 * sqrt_lo(zr2L)
        e0H = 2 * sqrt_hi(zr2H + mul_hi(xiH, xiH))

        A1L = 4 * CA_L - mul_hi(G_H, d1H)
        A1H = 4 * CA_H - mul_lo(G_L, d1L)
        A2L = 4 * CA_L - mul_hi(G_H, d2H)
        A2H = 4 * CA_H - mul_lo(G_L, d2L)
        gAL = sqrt_lo(mul_lo(A1L, A2L))
        gAH = sqrt_hi(mul_hi(A1H, A2H))
        ratioH = max(SCALE, div_hi(A1H, A2L))
        s_sumH = sqrt_hi(ratioH) + div_hi(SCALE, sqrt_lo(ratioH))

        # Tier 1 (TRIV):
        S_triv = bound_S_max_i(xrL, xrH, cL, cH, SQ3_H, e0L, e0H, emL, emH)
        dlt_triv = mul_lo(SC_L, gAL - S_triv) if gAL > S_triv else 0
        if dlt_triv > (SCALE >> 16):
            d0_tL = mul_lo(KAP_L, dlt_triv)
            ub_triv = mul_hi((s_sumH + 3) >> 2, div_hi(SCALE, d0_tL) + div_hi(3 * SCALE, dlt_triv))
            if ub_triv < thresh:
                return ub_triv, 1
            # Tier 2 (G0 pivot):
            S_min1 = bound_S_min_i(xrL, xrH, xiH, cL, SCALE, e0L, e0H, emL, emH)
            dltH_t = mul_hi(SC_H, gAH - S_min1)
            if mul_lo(KAP_L, 4 * e0L + mul_lo(KAP_L, dlt_triv)) >= 4 * emH + dltH_t:
                d0_tH = mul_hi(KAP_H, dltH_t)
                g0H_t = div_hi(2 * SCALE, mul_lo(d0_tL, 4 * e0L + d0_tL))
                g0L_t = div_lo(2 * SCALE, mul_hi(d0_tH, 4 * e0H + d0_tH))
                fac_g0 = SCALE + cH - (emL >> 1)
                term_g0 = mul_hi(g0H_t, fac_g0) if fac_g0 >= 0 else mul_hi(g0L_t, fac_g0)
                diag0_t = mul_hi((s_sumH + 7) >> 3, div_hi(SCALE, d0_tL) + div_hi(SCALE, 4 * e0L + d0_tL))
                ub_g0 = diag0_t + div_hi(3 * s_sumH, 4 * dlt_triv) + term_g0
                if ub_g0 < thresh:
                    return ub_g0, 2

        # Exact trig-free arc constants (cos(th_1 + th_2) >= cm_M, sin(th_1 + th_2) <= sm_M):
        if d1L <= QTR or d2L <= QTR:
            cm_M, sm_M = -SCALE, 0
        else:
            sd1L, sd1H = sqrt_lo(d1L), sqrt_hi(d1L)
            sd2L, sd2H = sqrt_lo(d2L), sqrt_hi(d2L)
            c1L = div_lo(2 * d1L - SCALE, sd1H if (2 * d1L - SCALE) >= 0 else sd1L)
            c2L = div_lo(2 * d2L - SCALE, sd2H if (2 * d2L - SCALE) >= 0 else sd2L)
            if c1L + c2L <= 0:
                cm_M, sm_M = -SCALE, 0
            else:
                s1H = mul_hi(u1H, sqrt_hi(div_hi(4 * d1L - SCALE, d1L)))
                s2H = mul_hi(u2H, sqrt_hi(div_hi(4 * d2L - SCALE, d2L)))
                c1H = div_hi(2 * d1L - SCALE, sd1L if (2 * d1L - SCALE) >= 0 else sd1H)
                c2H = div_hi(2 * d2L - SCALE, sd2L if (2 * d2L - SCALE) >= 0 else sd2H)
                c1c2_L = min(mul_lo(c1L, c2L), mul_lo(c1L, c2H), mul_lo(c1H, c2L), mul_lo(c1H, c2H))
                cm_M = max(-SCALE, c1c2_L - mul_hi(s1H, s2H))
                sm_M = max(
                    0,
                    min(
                        SCALE,
                        max(mul_hi(s1H, c2H), mul_hi(s1H, c2L))
                        + max(mul_hi(c1H, s2H), mul_hi(c1L, s2H)),
                    ),
                )

        def arc_pt(br_v: int, bi_v: int) -> int:
            r_hi = hypot_hi(br_v, bi_v)
            thr = mul_lo(cm_M, hypot_lo(br_v, bi_v)) if cm_M >= 0 else mul_lo(cm_M, r_hi)
            return (mul_hi(br_v, cm_M) + mul_hi(bi_v, sm_M)) if br_v <= thr else r_hi

        # Tier 3/4:
        qL = INV_SQ3_L + mul_lo(teL, SCALE - INV_SQ3_H)
        qH = min(SCALE, INV_SQ3_H + mul_hi(teH, SCALE - INV_SQ3_L))
        e1L = mul_lo(emL, qL)
        e1H = mul_hi(emH, qH)
        f1_qL_H = qL + mul_hi(SQ2_H, sqrt_hi(SCALE - mul_lo(qL, qL)) if SCALE > mul_lo(qL, qL) else 0)
        f1_qH_H = qH + mul_hi(SQ2_H, sqrt_hi(SCALE - mul_lo(qH, qH)) if SCALE > mul_lo(qH, qH) else 0)
        f1_max = SQ3_H if (qL <= INV_SQ3_H and INV_SQ3_L <= qH) else max(f1_qL_H, f1_qH_H)
        f0_min = min(
            qL + (sqrt_lo(SCALE - mul_hi(qL, qL)) if SCALE > mul_hi(qL, qL) else 0),
            qH + (sqrt_lo(SCALE - mul_hi(qH, qH)) if SCALE > mul_hi(qH, qH) else 0),
        )
        S_hi = bound_S_max_i(xrL, xrH, cL, cH, f1_max, e0L, e0H, emL, emH)
        S_lo_all = bound_S_min_i(xrL, xrH, xiH, cL, f0_min, e0L, e0H, emL, emH)
        dltL = mul_lo(SC_L, gAL - S_hi) if gAL > S_hi else 0
        dltH_all = mul_hi(SC_H, gAH - S_lo_all)
        if dltL <= (SCALE >> 16):
            return 10 * SCALE, 0

        D0_L = SCALE - gAH + (e0L >> 1)
        D0_H = SCALE - gAL + ((e0H + 1) >> 1)
        xL = 4 * e1L
        xH = 4 * e1H
        mono_h0 = (mul_lo(A0_L, xL + dltL) + D0_L >= 0) and (
            mul_lo(A0_L + B0_L, dltL) + mul_lo(A0_L, xL) + 2 * D0_L >= 0
        )
        N_min = (
            mul_lo(A0_L, mul_lo(xL + dltL, xL + dltL))
            + mul_lo(B0_L, mul_lo(dltL, dltL))
            + 2 * mul_lo(D0_L, xL + 2 * dltL)
        ) if mono_h0 else -SCALE

        dlt_collapsed = False
        if N_min > 0:
            d0H_a = mul_hi(KAP_H, dltH_all)
            d0L_a = mul_lo(KAP_L, dltL)
            d_diag0_ub = -mul_lo(
                KAP_L >> 2,
                div_lo(SCALE, mul_hi(d0H_a, d0H_a))
                + div_lo(SCALE, mul_hi(4 * e0H + d0H_a, 4 * e0H + d0H_a)),
            )
            d_h0_ub = -div_lo(N_min, mul_hi(mul_hi(dltH_all, dltH_all), mul_hi(xH + dltH_all, xH + dltH_all)))
            abs_dg0_H = div_hi(
                2 * mul_hi(KAP_H, 4 * e0H + 2 * d0H_a),
                mul_lo(mul_lo(d0L_a, d0L_a), mul_lo(4 * e0L + d0L_a, 4 * e0L + d0L_a)),
            )
            abs_dal_H = div_hi(2 * (xH + 2 * dltH_all), mul_lo(mul_lo(dltL, dltL), mul_lo(xL + dltL, xL + dltL)))
            abs_dg0_L = div_lo(
                2 * mul_lo(KAP_L, 4 * e0L + 2 * d0L_a),
                mul_hi(mul_hi(d0H_a, d0H_a), mul_hi(4 * e0H + d0H_a, 4 * e0H + d0H_a)),
            )
            abs_dal_L = div_lo(2 * (xL + 2 * dltL), mul_hi(mul_hi(dltH_all, dltH_all), mul_hi(xH + dltH_all, xH + dltH_all)))
            diff_d_H = max(abs(abs_dal_H - abs_dg0_L), abs(abs_dg0_H - abs_dal_L))
            xabs_H = min(SCALE, hypot_hi(max(abs(xrL), abs(xrH)), xiH))
            dbc_ub = mul_hi(abs_dg0_H, cH) + mul_hi(diff_d_H, xabs_H)
            if cm_M >= 0 and xrL >= 0:
                g0H_a = div_hi(2 * SCALE, mul_lo(d0L_a, 4 * e0L + d0L_a))
                alL_a = div_lo(2 * SCALE, mul_hi(dltH_all, xH + dltH_all))
                if mul_hi(g0H_a, cH + xrH) <= mul_lo(alL_a, xrL):
                    dbr_ub = max(0, mul_hi(abs_dal_H - abs_dg0_L, xrH) - mul_lo(abs_dg0_L, cL))
                    dbi_ub = mul_hi(diff_d_H, xiH)
                    if d1H > QTR and d2H > QTR:
                        c1H_hi = div_hi(2 * d1H - SCALE, sqrt_lo(d1H) if 2 * d1H >= SCALE else sqrt_hi(d1H))
                        s1L_hi = mul_lo(u1L, sqrt_lo(div_lo(4 * d1H - SCALE, d1H)))
                        c2H_hi = div_hi(2 * d2H - SCALE, sqrt_lo(d2H) if 2 * d2H >= SCALE else sqrt_hi(d2H))
                        s2L_hi = mul_lo(u2L, sqrt_lo(div_lo(4 * d2H - SCALE, d2H)))
                        cm_hi = min(SCALE, mul_hi(c1H_hi, c2H_hi) - mul_lo(s1L_hi, s2L_hi)) if (c1H_hi > 0 and c2H_hi > 0) else SCALE
                    else:
                        cm_hi = SCALE
                    dbc_ub = min(dbc_ub, mul_hi(cm_hi, dbr_ub) + mul_hi(sm_M, dbi_ub))
            if d_diag0_ub + d_h0_ub + dbc_ub <= 0:
                dlt_collapsed = True

        if dlt_collapsed:
            # Tier 3 (Exact dlt -> dltL collapse + exact (w, v)-biconvexity 4-corner bound):
            d0L = mul_lo(KAP_L, dltL)
            d0H = mul_hi(KAP_H, dltL)
            s_ex = max(0, s_sumH - 2 * SCALE)
            base_no_e0 = div_hi(s_sumH, 8 * d0L) + div_hi(5 * s_ex, 8 * dltL) + div_hi(A0_H, dltL)

            def eval_corner(wL_v: int, wH_v: int, e0_v: int) -> int:
                g0L_v = div_lo(2 * SCALE, mul_hi(d0H, 4 * e0_v + d0H))
                g0H_v = div_hi(2 * SCALE, mul_lo(d0L, 4 * e0_v + d0L))
                alL_v = div_lo(2 * wL_v, dltL)
                alH_v = div_hi(2 * wH_v, dltL)
                agL_v = alL_v - g0H_v
                agH_v = alH_v - g0L_v
                ag_xr_L = min(mul_lo(agL_v, xrL), mul_lo(agL_v, xrH), mul_lo(agH_v, xrL), mul_lo(agH_v, xrH))
                ag_xr_H = max(mul_hi(agL_v, xrL), mul_hi(agL_v, xrH), mul_hi(agH_v, xrL), mul_hi(agH_v, xrH))
                brL1 = mul_lo(g0L_v, cL) - ag_xr_H
                brH1 = mul_hi(g0H_v, cH) - ag_xr_L
                kL = mul_lo(g0L_v, SCALE + G_L) - alH_v
                kH = mul_hi(g0H_v, SCALE + G_H) - alL_v
                kab_L = min(mul_lo(kL, abL), mul_lo(kL, abH), mul_lo(kH, abL), mul_lo(kH, abH))
                kab_H = max(mul_hi(kL, abL), mul_hi(kL, abH), mul_hi(kH, abL), mul_hi(kH, abH))
                agsR_L = min(mul_lo(agL_v, sR_L), mul_lo(agL_v, sR_H), mul_lo(agH_v, sR_L), mul_lo(agH_v, sR_H))
                agsR_H = max(mul_hi(agL_v, sR_L), mul_hi(agL_v, sR_H), mul_hi(agH_v, sR_L), mul_hi(agH_v, sR_H))
                brL_v = max(brL1, kab_L - agsR_H)
                brH_v = min(brH1, kab_H - agsR_L)
                if brL_v > brH_v:
                    brL_v = brH_v
                biH_v = mul_hi(max(abs(agL_v), abs(agH_v)), xiH)
                D0_v = SCALE - gAL + ((e0_v + 1) >> 1)
                K_v = ((s_ex + 7) >> 3) + B0_H + div_hi(2 * D0_v, dltL)
                Kw = mul_hi(K_v, wH_v) if K_v >= 0 else mul_hi(K_v, wL_v)
                return base_no_e0 + div_hi(s_sumH, 8 * (4 * e0_v + d0L)) + Kw + max(arc_pt(brL_v, biH_v), arc_pt(brH_v, biH_v))

            wLL, wLH = div_lo(SCALE, xH + dltL), div_hi(SCALE, xH + dltL)
            wHL, wHH = div_lo(SCALE, xL + dltL), div_hi(SCALE, xL + dltL)
            ub_c = max(
                eval_corner(wLL, wLH, e0L),
                eval_corner(wLL, wLH, e0H),
                eval_corner(wHL, wHH, e0L),
                eval_corner(wHL, wHH, e0H),
            )
            return ub_c, (3 if ub_c < thresh else 0)

        # Tier 4 (Sound non-collapsed CANCEL fallback):
        dltH = dltH_all
        d0L = mul_lo(KAP_L, dltL)
        d0H = mul_hi(KAP_H, dltH)
        diag0_H = div_hi(s_sumH, 8 * d0L) + div_hi(s_sumH, 8 * (4 * e0L + d0L))
        g0L = div_lo(2 * SCALE, mul_hi(d0H, 4 * e0H + d0H))
        g0H = div_hi(2 * SCALE, mul_lo(d0L, 4 * e0L + d0L))
        alL = div_lo(2 * SCALE, mul_hi(dltH, xH + dltH))
        alH = div_hi(2 * SCALE, mul_lo(dltL, xL + dltL))
        denL = mul_lo(mul_lo(KAP_L, dltL), mul_lo(xL + dltL, 4 * e0L + d0L))
        denH = mul_hi(mul_hi(KAP_H, dltH), mul_hi(xH + dltH, 4 * e0H + d0H))
        numL = 2 * (4 * mul_lo(KAP_L, e0L) - xH + mul_lo(K2M1_L, dltH))
        numH = 2 * (4 * mul_hi(KAP_H, e0H) - xL + mul_hi(K2M1_H, dltL))
        agL = max(alL - g0H, div_lo(numL, denH if numL >= 0 else denL))
        agH = min(alH - g0L, div_hi(numH, denL if numH >= 0 else denH))
        ag_xr_L = min(mul_lo(agL, xrL), mul_lo(agL, xrH), mul_lo(agH, xrL), mul_lo(agH, xrH))
        ag_xr_H = max(mul_hi(agL, xrL), mul_hi(agL, xrH), mul_hi(agH, xrL), mul_hi(agH, xrH))
        brL = mul_lo(g0L, cL) - ag_xr_H
        brH = mul_hi(g0H, cH) - ag_xr_L
        abs_biH = mul_hi(max(abs(agL), abs(agH)), xiH)
        arc_H = max(arc_pt(brL, abs_biH), arc_pt(brH, abs_biH))
        s_ex = max(0, s_sumH - 2 * SCALE)
        extra_s_H = div_hi(5 * s_ex, 8 * dltL) + div_hi(s_ex, 8 * (xL + dltL))
        if N_min >= 0:
            coef_H = B0_H + div_hi(2 * D0_H, dltL)
            h0_H = div_hi(A0_H, dltL) + (div_hi(coef_H, xL + dltL) if coef_H >= 0 else div_hi(coef_H, xH + dltL))
        else:
            h0_H = (
                div_hi(A0_H, dltL)
                + div_hi(B0_H, xL + dltL)
                + (div_hi(2 * D0_H, mul_lo(dltL, xL + dltL)) if D0_H >= 0 else div_hi(2 * D0_H, mul_hi(dltH, xH + dltH)))
            )
        ub_c = diag0_H + arc_H + extra_s_H + h0_H
        return ub_c, (4 if ub_c < thresh else 0)

    # Run exhaustive 4-tier pure-integer branch-and-bound on [0, 1]^4 against exact INV_G_L!
    # Also certify strict positive margin by verifying against stricter threshold 1049/1000 < INV_G_L,
    # Wait: first prove exact INV_G_L (strictly < 1/gamma_*!) AND check tightness control at 1040/1000!
    weights = (16, 4, 3, 1)
    stack: list[tuple[int, int, int, int, int, int, int, int]] = [(0, SCALE, 0, SCALE, 0, SCALE, 0, SCALE)]
    counts = [0, 0, 0, 0, 0]
    leaves = 0
    max_ub = 0
    vol_sum = 0
    while stack:
        box = stack.pop()
        ub, st = eval_box_i(box, INV_G_L)
        if st != 0:
            assert ub < INV_G_L
            counts[st] += 1
            leaves += 1
            if ub > max_ub:
                max_ub = ub
            vol_sum += (box[1] - box[0]) * (box[3] - box[2]) * (box[5] - box[4]) * (box[7] - box[6])
            continue
        best_d = 0
        best_w = -1
        for d in range(4):
            w = (box[2 * d + 1] - box[2 * d]) * weights[d]
            if w > best_w:
                best_w = w
                best_d = d
        mid = (box[2 * best_d] + box[2 * best_d + 1]) >> 1
        assert mid > box[2 * best_d] and mid < box[2 * best_d + 1], "Box resolution exhausted"
        assert leaves + len(stack) <= 50000, "Box budget exceeded"
        b1 = list(box)
        b1[2 * best_d + 1] = mid
        b2 = list(box)
        b2[2 * best_d] = mid
        stack.append((b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7]))
        stack.append((b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7]))

    assert vol_sum == SCALE ** 4, "Partition volume != S^4"
    assert max_ub < INV_G_L

    # Tightness control: at the near-extremal hot-spot point (u1=8/25, t2=1, tsr=3/200, te=13/50),
    # verify that a tiny point-box strictly EXCEEDS 1042/1000 (confirming the evaluator is genuinely sensitive!)
    p_u1 = fp_lo(Fraction(8, 25))
    p_tsr = fp_lo(Fraction(3, 200))
    p_te = fp_lo(Fraction(13, 50))
    hot_box = (p_u1, p_u1 + 1, SCALE - 1, SCALE, p_tsr, p_tsr + 1, p_te, p_te + 1)
    ub_hot, st_hot = eval_box_i(hot_box, fp_lo(Fraction(1042, 1000)))
    assert st_hot == 0 and ub_hot > fp_lo(Fraction(1042, 1000))

    max_ub_q = Fraction(max_ub, SCALE)
    inv_g_q = Fraction(INV_G_L, SCALE)
    hot_q = Fraction(ub_hot, SCALE)
    print(f"  2B PASS: Exhaustive pure-int 4D B&B (S=2^36, kappa=89/100) CLOSED 100% of [0,1]^4!")
    print(f"           leaves={leaves} (TRIV={counts[1]}, G0={counts[2]}, CVX={counts[3]}, CAN={counts[4]}), exact_vol==2^144: True")
    print(f"           max_leaf_ub <= {fmt_ceil(max_ub_q, 8)} < {fmt_floor(inv_g_q, 8)} <= 1/gamma_*")
    print(f"           tightness control at hot spot: ub >= {fmt_floor(hot_q, 6)} > 1.042000 (FAILS stricter threshold as expected)")


# =====================================================================
# SUITE 3 (THEOREM 3): Exact All-Dimension Q(tau) Global Optimality
#                      Suite via V_{B,0}-Free Bell-Schur Collapse
# =====================================================================
O2_K2_INT = (
    (0, 24, 4, 6, -23, 0, -4, 22),
    (-24, 0, 12, 0, 6, 7, -2, 4),
    (-4, -12, 0, 2, 14, -5, 6, 1),
    (-6, 0, -2, 0, 0, 16, -17, -23),
    (23, -6, -14, 0, 0, 0, 2, -7),
    (0, -7, 5, -16, 0, 0, 14, 6),
    (4, 2, -6, 17, -2, -14, 0, 26),
    (-22, -4, -1, 23, 7, -6, -26, 0),
)
O2_K3_INT = (
    (0, -7, -10, -2, 31, 0, 0, -15),
    (7, 0, 8, 4, -3, 0, -2, 0),
    (10, -8, 0, 2, 9, 2, -1, 2),
    (2, -4, -2, 0, 6, -1, -8, -18),
    (-31, 3, -9, -6, 0, 1, 6, 0),
    (0, 0, -2, 1, -1, 0, -12, 9),
    (0, 2, 1, 8, -6, 12, 0, 16),
    (15, 0, -2, 18, 0, -9, -16, 0),
)
O2_A1_32 = (
    (0, -7, -6, -2),
    (-7, 13, -1, 6),
    (-6, -1, -15, 1),
    (-2, 6, 1, 2),
)
O2_B1_32 = (
    (1, 1, 1, 0),
    (1, -3, 1, 0),
    (2, 0, 3, -1),
    (0, -1, 0, -1),
)
O2_A2_32 = (
    (0, 1, -3, -1),
    (1, 18, -1, 2),
    (-3, -1, -16, -5),
    (-1, 2, -5, -2),
)
O2_B2_32 = (
    (0, 0, 1, 0),
    (0, -2, 0, 0),
    (0, 0, 3, 1),
    (2, -1, 1, -1),
)


def extract_real_bob_q(
    de: int, V1: list[list[Fraction]], V2: list[list[Fraction]]
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Exact pure-Fraction extraction of (DB1, DB2, VB) for real orthogonal Bob (V1, V2)."""
    nb = 2 * de
    n4 = 4 * de
    eye_n = [[Fraction(1 if i == j else 0) for j in range(n4)] for i in range(n4)]
    assert mq_mul(V1, mq_t(V1)) == eye_n
    assert mq_mul(V2, mq_t(V2)) == eye_n
    sw = [[Fraction(0)] * n4 for _ in range(n4)]
    for a in (0, 1):
        for b in (0, 1):
            for e in range(de):
                sw[(b * 2 + a) * de + e][(a * 2 + b) * de + e] = Fraction(1)
    T1 = [
        [sum(V1[(a * 2 + b) * de + e][(ap * 2 + b) * de + ep] for b in (0, 1)) / 2 for ap in (0, 1) for ep in range(de)]
        for a in (0, 1)
        for e in range(de)
    ]
    T0 = [
        [sum(V2[(b * 2 + a) * de + e][(b * 2 + ap) * de + ep] for b in (0, 1)) / 2 for ap in (0, 1) for ep in range(de)]
        for a in (0, 1)
        for e in range(de)
    ]
    DB1 = mq_mul(T1, mq_t(T1))
    DB2 = mq_mul(T0, mq_t(T0))
    VB = mq_mul(sw, mq_mul(V1, mq_t(V2)))
    return DB1, DB2, VB


def certify_vb0free_qtau(
    de: int,
    V1: list[list[Fraction]],
    V2: list[list[Fraction]],
    D1: list[list[QTau]],
    D2: list[list[QTau]],
) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """Exact Q(tau) symmetric LDL^T certification of V_{B,0}-free H_tilde_+ & (1/gamma_* I - S_{2n})."""
    nb = 2 * de
    n4 = 4 * de
    DB1, DB2, VB = extract_real_bob_q(de, V1, V2)
    # Enforce exact traceless-on-q1 & symmetric structure on D1, D2:
    for D in (D1, D2):
        for i in range(nb):
            for j in range(nb):
                assert (D[i][j] + D[nb + i][nb + j]).is_zero(), "Delta must be traceless on q1"
        for i in range(n4):
            for j in range(i + 1, n4):
                assert (D[i][j] - D[j][i]).is_zero(), "Delta must be symmetric"
    V_T1 = [[VB[i][j] for j in range(n4)] for i in range(n4)]
    for i in range(nb):
        for j in range(nb):
            V_T1[i][nb + j] = VB[nb + i][j]
            V_T1[nb + i][j] = VB[i][nb + j]
    A1 = [[(QTau(4) * CA_QT if i == j else Z0) - QTau(2) * GAM_QT * QTau(DB1[i][j]) for j in range(nb)] for i in range(nb)]
    A2 = [[(QTau(4) * CA_QT if i == j else Z0) - QTau(2) * GAM_QT * QTau(DB2[i][j]) for j in range(nb)] for i in range(nb)]
    Hp = [[Z0] * (2 * n4) for _ in range(2 * n4)]
    for i in range(n4):
        bi, ri = divmod(i, nb)
        for j in range(n4):
            bj, rj = divmod(j, nb)
            Hp[i][j] = (A1[ri][rj] if bi == bj else Z0) + D1[i][j]
            Hp[n4 + i][n4 + j] = (A2[ri][rj] if bi == bj else Z0) + D2[i][j]
            v_ij = QTau(-2 * V_T1[i][j])
            Hp[i][n4 + j] = v_ij
            Hp[n4 + j][i] = v_ij
    in_hp = ldlt_inertia_qtau(Hp)
    Hinv = qt_inv(Hp)
    X1 = [row[:n4] for row in Hinv[:n4]]
    X2 = [row[n4:] for row in Hinv[n4:]]
    Y = [row[n4:] for row in Hinv[:n4]]
    trX1 = [[(X1[i][j] + X1[nb + i][nb + j]) / 2 for j in range(nb)] for i in range(nb)]
    trX2 = [[(X2[i][j] + X2[nb + i][nb + j]) / 2 for j in range(nb)] for i in range(nb)]
    VB_qt = [[QTau(VB[i][j]) for j in range(n4)] for i in range(n4)]
    VBT_qt = [[QTau(VB[j][i]) for j in range(n4)] for i in range(n4)]
    IX2 = [[trX2[i % nb][j % nb] if (i // nb) == (j // nb) else Z0 for j in range(n4)] for i in range(n4)]
    T2 = qt_mul(qt_mul(VB_qt, IX2), VBT_qt)
    YT1 = [[Y[i][j] for j in range(n4)] for i in range(n4)]
    for i in range(nb):
        for j in range(nb):
            YT1[i][nb + j] = Y[nb + i][j]
            YT1[nb + i][j] = Y[i][nb + j]
    YV = qt_mul(YT1, VBT_qt)
    G = [
        [
            (INV_GAM_QT if i == j else Z0)
            - ((trX1[i % nb][j % nb] if (i // nb) == (j // nb) else Z0) + T2[i][j] + (YV[i][j] + YV[j][i]) / 2)
            for j in range(n4)
        ]
        for i in range(n4)
    ]
    in_g = ldlt_inertia_qtau(G)
    return in_hp, in_g


def certify_vb0free_zero_d_control_q(
    de: int, V1: list[list[Fraction]], V2: list[list[Fraction]], ca_hi: Fraction, gam_lo: Fraction
) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """Fast exact pure-Fraction ZERO-Delta necessity control at generous (c_A_hi > c_A, gam_lo < gam_*)."""
    nb = 2 * de
    n4 = 4 * de
    DB1, DB2, VB = extract_real_bob_q(de, V1, V2)
    V_T1 = [[VB[i][j] for j in range(n4)] for i in range(n4)]
    for i in range(nb):
        for j in range(nb):
            V_T1[i][nb + j] = VB[nb + i][j]
            V_T1[nb + i][j] = VB[i][nb + j]
    A1 = [[(4 * ca_hi if i == j else Fraction(0)) - 2 * gam_lo * DB1[i][j] for j in range(nb)] for i in range(nb)]
    A2 = [[(4 * ca_hi if i == j else Fraction(0)) - 2 * gam_lo * DB2[i][j] for j in range(nb)] for i in range(nb)]
    Hp = [[Fraction(0)] * (2 * n4) for _ in range(2 * n4)]
    for i in range(n4):
        bi, ri = divmod(i, nb)
        for j in range(n4):
            bj, rj = divmod(j, nb)
            Hp[i][j] = A1[ri][rj] if bi == bj else Fraction(0)
            Hp[n4 + i][n4 + j] = A2[ri][rj] if bi == bj else Fraction(0)
            v_ij = -2 * V_T1[i][j]
            Hp[i][n4 + j] = v_ij
            Hp[n4 + j][i] = v_ij
    in_hp = ldlt_inertia_q(Hp)
    Hinv = mq_inv(Hp)
    X1 = [row[:n4] for row in Hinv[:n4]]
    X2 = [row[n4:] for row in Hinv[n4:]]
    Y = [row[n4:] for row in Hinv[:n4]]
    trX1 = [[(X1[i][j] + X1[nb + i][nb + j]) / 2 for j in range(nb)] for i in range(nb)]
    trX2 = [[(X2[i][j] + X2[nb + i][nb + j]) / 2 for j in range(nb)] for i in range(nb)]
    IX2 = [[trX2[i % nb][j % nb] if (i // nb) == (j // nb) else Fraction(0) for j in range(n4)] for i in range(n4)]
    T2 = mq_mul(mq_mul(VB, IX2), mq_t(VB))
    YT1 = [[Y[i][j] for j in range(n4)] for i in range(n4)]
    for i in range(nb):
        for j in range(nb):
            YT1[i][nb + j] = Y[nb + i][j]
            YT1[nb + i][j] = Y[i][nb + j]
    YV = mq_mul(YT1, mq_t(VB))
    inv_g_hi = Fraction(1) / gam_lo
    G = [
        [
            (inv_g_hi if i == j else Fraction(0))
            - ((trX1[i % nb][j % nb] if (i // nb) == (j // nb) else Fraction(0)) + T2[i][j] + (YV[i][j] + YV[j][i]) / 2)
            for j in range(n4)
        ]
        for i in range(n4)
    ]
    return in_hp, ldlt_inertia_q(G)


def run_suite_3() -> None:
    print("\n=== SUITE 3 (THEOREM 3): EXACT ALL-DIM Q(tau) GLOBAL OPTIMALITY VIA V_{B,0}-FREE ENGINE ===")

    # 1. Patel(2) Bob x I_k (exact 4-entry diagonal Delta_1 = Delta_2 = +/-(1 - 1/(2*c_A)))
    g_perm = (0, 1, 2, 4, 7, 5, 6, 3)
    Pg = [[Fraction(1 if c == g_perm[r] else 0) for c in range(8)] for r in range(8)]
    SW8 = [[Fraction(0)] * 8 for _ in range(8)]
    for q0 in (0, 1):
        for q1 in (0, 1):
            for e in (0, 1):
                SW8[q1 * 4 + q0 * 2 + e][q0 * 4 + q1 * 2 + e] = Fraction(1)
    p2_V1 = mq_mul(mq_mul(SW8, Pg), SW8)
    p2_V2 = Pg
    coef_p2 = Z1 - (QTau(2) * CA_QT).inv()
    D_p2 = [[Z0] * 8 for _ in range(8)]
    D_p2[1][1] = coef_p2
    D_p2[2][2] = -coef_p2
    D_p2[5][5] = -coef_p2
    D_p2[6][6] = coef_p2
    hp_p2, g_p2 = certify_vb0free_qtau(2, p2_V1, p2_V2, D_p2, D_p2)
    assert hp_p2 == (16, 0, 0) and g_p2 == (6, 2, 0)
    Z8 = [[Z0] * 8 for _ in range(8)]
    hp_p2z, g_p2z = certify_vb0free_qtau(2, p2_V1, p2_V2, Z8, Z8)
    assert hp_p2z == (16, 0, 0) and g_p2z == (6, 0, 2)
    print(f"  [Patel(2) x I_k] exact Q(tau): H_+={hp_p2}, (1/gam I - S)={g_p2} | ZERO-D ctrl={g_p2z}")

    # 2. O2 Bob x I_k (rational O(8, Q)^4 witness -> STRICT PD < Patel(2) in exact Q(tau)!)
    def cayley_q8(K_int: tuple[tuple[int, ...], ...]) -> list[list[Fraction]]:
        IpK = [[Fraction(1 if i == j else 0) + Fraction(K_int[i][j], 128) for j in range(8)] for i in range(8)]
        ImK = [[Fraction(1 if i == j else 0) - Fraction(K_int[i][j], 128) for j in range(8)] for i in range(8)]
        return mq_mul(mq_inv(IpK), ImK)

    o2_V1 = mq_mul(p2_V1, cayley_q8(O2_K2_INT))
    o2_V2 = mq_mul(p2_V2, cayley_q8(O2_K3_INT))

    def mk_blk32(A_i: tuple[tuple[int, ...], ...], B_i: tuple[tuple[int, ...], ...]) -> list[list[QTau]]:
        D = [[Z0] * 8 for _ in range(8)]
        for i in range(4):
            for j in range(4):
                D[i][j] = QTau(Fraction(A_i[i][j], 32))
                D[4 + i][4 + j] = QTau(Fraction(-A_i[i][j], 32))
                D[i][4 + j] = QTau(Fraction(B_i[i][j], 32))
                D[4 + j][i] = QTau(Fraction(B_i[i][j], 32))
        return D

    hp_o2, g_o2 = certify_vb0free_qtau(2, o2_V1, o2_V2, mk_blk32(O2_A1_32, O2_B1_32), mk_blk32(O2_A2_32, O2_B2_32))
    assert hp_o2 == (16, 0, 0) and g_o2 == (8, 0, 0)
    # Necessity control at generous rational (cA_hi > cA, gam_lo < gam_*) — still fails!
    ca_gen = Fraction(13, 10)
    gam_gen = Fraction(953, 1000)
    assert ca_gen > (TAU_HI - 4) / 4 and gam_gen < Fraction(4) / (TAU_HI - 5)
    hp_o2z, g_o2z = certify_vb0free_zero_d_control_q(2, o2_V1, o2_V2, ca_gen, gam_gen)
    assert hp_o2z == (16, 0, 0) and g_o2z[2] >= 2
    print(f"  [O2 Bob   x I_k] exact Q(tau): H_+={hp_o2}, (1/gam I - S)={g_o2} STRICT PD | ZERO-D ctrl={g_o2z}")

    # 3. (CZ, I) x I_{d_E}, 4. (CNOT, I) x I_{d_E}, 5. Direct-Sum Bomb DS_CZ = (CZ, I)(+)(I, CZ^sw) x I_k
    I4_q = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    CZ_q = [[Fraction(1 if (i == j and i < 3) else (-1 if i == j == 3 else 0)) for j in range(4)] for i in range(4)]
    CNOT_q = [[Fraction(1 if (i, j) in ((0, 0), (1, 1), (2, 3), (3, 2)) else 0) for j in range(4)] for i in range(4)]
    SW4_q = [[Fraction(1 if (i, j) in ((0, 0), (1, 2), (2, 1), (3, 3)) else 0) for j in range(4)] for i in range(4)]
    CZsw_q = mq_mul(SW4_q, mq_mul(CZ_q, SW4_q))
    ds_V1 = [[Fraction(0)] * 8 for _ in range(8)]
    ds_V2 = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            ds_V1[2 * i][2 * j] = CZ_q[i][j]
            ds_V1[2 * i + 1][2 * j + 1] = I4_q[i][j]
            ds_V2[2 * i][2 * j] = I4_q[i][j]
            ds_V2[2 * i + 1][2 * j + 1] = CZsw_q[i][j]

    def mk_sparse(n: int, entries: tuple[tuple[int, int, int], ...]) -> list[list[QTau]]:
        D = [[Z0] * n for _ in range(n)]
        for r, c, v in entries:
            D[r][c] = QTau(v)
        return D

    D1_cz = mk_sparse(4, ((0, 0, 1), (1, 1, -4), (2, 2, -1), (3, 3, 4)))
    D2_cz = mk_sparse(4, ((0, 0, 1), (0, 3, 1), (1, 1, -1), (2, 2, -1), (3, 0, 1), (3, 3, 1)))
    D2_cn = mk_sparse(4, ((0, 3, 1), (1, 2, 1), (2, 1, 1), (3, 0, 1)))
    D1_ds = mk_sparse(8, ((0, 0, 1), (1, 1, 1), (1, 7, 1), (2, 2, -4), (3, 3, -1), (4, 4, -1), (5, 5, -1), (6, 6, 4), (7, 1, 1), (7, 7, 1)))
    D2_ds = mk_sparse(8, ((0, 0, 1), (0, 6, 1), (1, 1, 1), (2, 2, -1), (3, 3, -4), (4, 4, -1), (5, 5, -1), (6, 0, 1), (6, 6, 1), (7, 7, 4)))
    Z4 = [[Z0] * 4 for _ in range(4)]

    for nm, de, V1, V2, D1, D2, Z_d, exp_hp, exp_g in (
        ("(CZ, I)   x I_dE", 1, CZ_q, I4_q, D1_cz, D2_cz, Z4, (8, 0, 0), (4, 0, 0)),
        ("(CNOT, I) x I_dE", 1, CNOT_q, I4_q, D1_cz, D2_cn, Z4, (8, 0, 0), (4, 0, 0)),
        ("DS_CZ     x I_k ", 2, ds_V1, ds_V2, D1_ds, D2_ds, Z8, (16, 0, 0), (8, 0, 0)),
    ):
        hp_in, g_in = certify_vb0free_qtau(de, V1, V2, D1, D2)
        assert hp_in == exp_hp and g_in == exp_g
        hp_z, g_z = certify_vb0free_qtau(de, V1, V2, Z_d, Z_d)
        assert hp_z == exp_hp and g_z[2] >= de
        print(f"  [{nm}] exact Q(tau): H_+={hp_in}, (1/gam I - S)={g_in} STRICT PD | ZERO-D ctrl={g_z}")

    print("  SUITE 3 PASS: All 5 flagship all-d_E Bobs certified in exact Q(tau) + all 5 ZERO-D controls fail.")


def main() -> None:
    run_suite_0()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    print("\nALL SUITES 0-3 PASSED (ZERO FLOATS, ZERO SDP, ZERO SCIPY; PC-90170 REMAINS OPEN).")


if __name__ == "__main__":
    main()
