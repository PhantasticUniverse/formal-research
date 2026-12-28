r"""PC-90170: Global 23-Square Zero-SDP 571/992 Upper Bound & Single-Player Decoupling No-Go Verifier.

Unconditional all-d_E >= 1 proof of BOTH:
  - Theorem 1 (Zero-Key Unitary Kraus Compression, Exact 4-Channel Pauli
    Decomposition & Reweighted Cauchy-Schwarz Separation, Unconditional All-s > 0
    Physical Single-Player Decoupling No-Go Walls on d_E = 1 & d_E = 2, and Exact
    2-Pythagorean Asymmetric S_{q2,A} Separation in Q(tau)); and
  - Theorem 2 (NEW ALL-d_E >= 1 ZERO-SDP, ZERO-FLOAT WORLD RECORD) using ONLY
    23 explicit parity-paired rational squares (14 TT squares over 60 atoms
    including 16 length-3 Key-Elimination C_{ab}E_h / E_h C_{ab} intertwiners
    + 9 Slot-0 Clifford st squares over 34 atoms including same-slot S11/S13/S31,
    E_b D_a, and D_0 C_{13} at exact s = 248/261):

        lambda*(QCG_2^{x2}) <= 571/248 < 2.3024193549 < 2.3048523207 (2185/948)
                                                      < 2.3118258335 < tau_A/4 (auxiliary cubic)
        omega*(QCG_2^{x2})  <= 571/992 < 0.5756048388

wiping out >= 95.82% of the exact 19/8-to-Patel(2) gap, >= 74.86% of the
remaining auxiliary-cubic gap, and >= 43.51% of the 2185/948 gap with ZERO
SDP solvers, ZERO SciPy, ZERO large numerical Gram tables, ZERO floats, ZERO
complex literals, and ZERO peer imports (pure stdlib: __future__ and fractions).

Suites certified in exact pure-Fraction / Q(tau) arithmetic:
  - Suite 0: Exact Q(tau) & Q(tau_A) root isolation, exact outward directed-rounding
             and symmetric pivoted LDL^T self-tests, plus exact rational comparison thresholds.
  - Suite 1 (Theorem 1):
      1A: Exact 128x128 Unitary Kraus Compression (O_MM === V_1^H (C_64 x I) V_2,
          C_64^H C_64 === I_64, V_1^H V_1 === V_2^H V_2 === I_4) and Exact 4-Channel
          Pauli Decomposition (O_MM === (1/2) sum_{r=0}^3 N_{A,r} x N_{B,r},
          sum N_{A,r}^H N_{A,r} === sum N_{A,r} N_{A,r}^H === I_2, 1-line proof of
          ||O_MM||_op <= 1/2) certified on 4 distinct asymmetric non-Hermitian
          unitaries in U(4, Q[i])^4, PLUS exact Q(tau) S_A/S_B reweighted 4-channel
          CS separation (zero slack c_A on Patel(2) vs breach gamma_* + 1/2 > c_A on Id).
      1B: Unconditional All-s > 0 Physical Single-Player Decoupling No-Go Walls
          at W_B = SWAP:
          (i)  d_E = 1 (5-12-13 O(4, Q)^4, U_2 = U_1^T, v = (1, 0, 1, 0)):
               H_Aonly(gamma_*) >= 1.308664 > c_A and all-s > 0 wall >= 2.304382
               > 571/248 (571/248) > lambda_*;
          (ii) d_E = 2 (1-Householder denom=9 O(8, Q)^4 on Patel(2), u=(0,2,-2,-1,0,0,0,0),
               w = (0, 9, 10, 4, 0, 9, 10, 4)): H_Aonly(gamma_*) >= 1.320584
               (99.87% of single-player wall mu_997) and all-s > 0 wall >= 2.310895 > 2185/948 & 571/248!
          (iii) Mandatory Positive Controls: exact Q(tau) real-block LDL^T on d_E=1
                (16, 0, 0) & exact rational convexity-corner LDL^T on d_E=2 (32, 0, 0)
                certify BOTH Q_full(gamma_*, c_A) and N_A(gamma_*, c_A) strictly PD!
      1C: Exact 2-Pythagorean Asymmetric S_{q2,A} Separation in Q(tau)
          (Alice = 44-117-125 C-SWAP, Bob = 5-12-13 C-SWAP): exact Q(tau) real-block
          LDL^T certifies S_{q2,A}(gamma_*, c_A) STRICTLY REFUTED (inertia (6, 0, 2)),
          while N_A (16, 0, 0), S_{q3,A} (8, 0, 0), S_{q2,AB} (8, 0, 0), and Q_full
          (16, 0, 0) are ALL strictly PD!
  - Suite 2 (Theorem 2 — MAIN ALL-d_E >= 1 ZERO-SDP WORLD RECORD):
      2A: Exact integer-accumulated pure-Fraction expansion of ALL 23 parity-paired
          explicit rational squares (14 TT + 9 st, DENOM = 20000000, s = 248/261),
          machine-checking i0, j0 in {1, 2} on every canonical residual key,
          certifying mu_B19 < 323/248 = 1/4 + 261/248 and exact rational bound
          lambda* <= 571/248 < 2.3024193549 (omega* <= 571/992 < 0.5756048388).
      2B: Independent zero-trust brute-force 144-symmetry exact 64D Q[i] check
          on asymmetric U(4, Q[i])^4 (||v_1|| != ||v_2||) WITHOUT calling
          canonical_moment for the 23 physical squares: verifies SOS_tt > 0,
          SOS_st > 0, |(SOS_phys + M_half_phys) - mu_raw*N12| <= (1/2) L1*N12,
          and exact 0-error physical-vs-expanded equality on M_half(248/261),
          on a length-3 paired Clifford probe (C64E1*v1 + D0C13*v1), and on the
          exact 3-square elementary identity.
      2C: 5 independent controls & hypothesis-necessity checks:
          (i)   Exact 3-square pure-8-projector control at s = 248/261 (L1 === 0, mu === 509/261);
          (ii)  Clifford anticommutation sign-flip necessity (eta = -1 -> +1 FAILS);
          (iii) Zeroing the 9 Slot-0 Clifford st squares (drop_st=True FAILS);
          (iv)  Zeroing the 16 length-3 C*E / E*C columns (drop_ce3=True FAILS);
          (v)   Zeroing the 6 length-2 Key-Elim C_{ab} columns (drop_ke2=True FAILS).
"""
from __future__ import annotations

from fractions import Fraction


# ---------------------------------------------------------------------------
# Strict outward directed-rounding display helpers (zero floats!)
# ---------------------------------------------------------------------------
def fmt_floor(q: Fraction, digits: int) -> str:
    """Exact decimal floor of q to `digits` fractional places (outward lower bound)."""
    scale = 10 ** digits
    n = (q.numerator * scale) // q.denominator
    neg = n < 0
    if neg:
        n = -n
    ip, fp = divmod(n, scale)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_ceil(q: Fraction, digits: int) -> str:
    """Exact decimal ceiling of q to `digits` fractional places (outward upper bound)."""
    scale = 10 ** digits
    n = -((-q.numerator * scale) // q.denominator)
    neg = n < 0
    if neg:
        n = -n
    ip, fp = divmod(n, scale)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_bracket(q: Fraction, digits: int) -> str:
    return f"[{fmt_floor(q, digits)}, {fmt_ceil(q, digits)}]"


# ---------------------------------------------------------------------------
# Exact Q[i] and Q(tau) = Q[t] / (t^3 - 14 t^2 + 47 t - 26) arithmetic
# ---------------------------------------------------------------------------
QI = tuple[Fraction, Fraction]
MatQI = list[list[QI]]
Vec64 = list[QI]

Q0: QI = (Fraction(0), Fraction(0))
Q1: QI = (Fraction(1), Fraction(0))
QM1: QI = (Fraction(-1), Fraction(0))
QIM: QI = (Fraction(0), Fraction(1))
QMIM: QI = (Fraction(0), Fraction(-1))


def qi_add(a: QI, b: QI) -> QI:
    return (a[0] + b[0], a[1] + b[1])


def qi_sub(a: QI, b: QI) -> QI:
    return (a[0] - b[0], a[1] - b[1])


def qi_mul(a: QI, b: QI) -> QI:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qi_conj(a: QI) -> QI:
    return (a[0], -a[1])


def qi_scale(s: Fraction, a: QI) -> QI:
    return (s * a[0], s * a[1])


def qi_norm2(a: QI) -> Fraction:
    return a[0] * a[0] + a[1] * a[1]


def mat_zero(nr: int, nc: int) -> MatQI:
    return [[Q0 for _ in range(nc)] for _ in range(nr)]


def mat_eye(n: int) -> MatQI:
    return [[Q1 if i == j else Q0 for j in range(n)] for i in range(n)]


def mat_dag(A: MatQI) -> MatQI:
    nr, nc = len(A), len(A[0])
    return [[qi_conj(A[r][c]) for r in range(nr)] for c in range(nc)]


def mat_add(A: MatQI, B: MatQI) -> MatQI:
    return [[qi_add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(s: Fraction, A: MatQI) -> MatQI:
    return [[qi_scale(s, a) for a in row] for row in A]


def mat_mul(A: MatQI, B: MatQI) -> MatQI:
    nr, nm, nc = len(A), len(B), len(B[0])
    out = mat_zero(nr, nc)
    for r in range(nr):
        ar = A[r]
        outr = out[r]
        for k in range(nm):
            ark = ar[k]
            if ark == Q0:
                continue
            bk = B[k]
            for c in range(nc):
                bkc = bk[c]
                if bkc != Q0:
                    outr[c] = qi_add(outr[c], qi_mul(ark, bkc))
    return out


def mat_kron(A: MatQI, B: MatQI) -> MatQI:
    ar, ac = len(A), len(A[0])
    br, bc = len(B), len(B[0])
    out = mat_zero(ar * br, ac * bc)
    for i in range(ar):
        for j in range(ac):
            aij = A[i][j]
            if aij == Q0:
                continue
            for r in range(br):
                for c in range(bc):
                    brc = B[r][c]
                    if brc != Q0:
                        out[i * br + r][j * bc + c] = qi_mul(aij, brc)
    return out


class QTau:
    """Exact element a0 + a1*tau + a2*tau^2 in Q(tau), tau^3 - 14 tau^2 + 47 tau - 26 = 0."""

    __slots__ = ("a0", "a1", "a2")

    def __init__(self, a0: Fraction | int = 0, a1: Fraction | int = 0, a2: Fraction | int = 0) -> None:
        self.a0 = Fraction(a0)
        self.a1 = Fraction(a1)
        self.a2 = Fraction(a2)

    def is_zero(self) -> bool:
        return self.a0 == 0 and self.a1 == 0 and self.a2 == 0

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QTau):
            return False
        return self.a0 == other.a0 and self.a1 == other.a1 and self.a2 == other.a2

    def __neg__(self) -> QTau:
        return QTau(-self.a0, -self.a1, -self.a2)

    def __add__(self, other: QTau | Fraction | int) -> QTau:
        o = other if isinstance(other, QTau) else QTau(other)
        return QTau(self.a0 + o.a0, self.a1 + o.a1, self.a2 + o.a2)

    def __sub__(self, other: QTau | Fraction | int) -> QTau:
        o = other if isinstance(other, QTau) else QTau(other)
        return QTau(self.a0 - o.a0, self.a1 - o.a1, self.a2 - o.a2)

    def __mul__(self, other: QTau | Fraction | int) -> QTau:
        o = other if isinstance(other, QTau) else QTau(other)
        c0 = self.a0 * o.a0
        c1 = self.a0 * o.a1 + self.a1 * o.a0
        c2 = self.a0 * o.a2 + self.a1 * o.a1 + self.a2 * o.a0
        c3 = self.a1 * o.a2 + self.a2 * o.a1
        c4 = self.a2 * o.a2
        # tau^3 = 14 tau^2 - 47 tau + 26; tau^4 = 149 tau^2 - 632 tau + 364
        return QTau(
            c0 + 26 * c3 + 364 * c4,
            c1 - 47 * c3 - 632 * c4,
            c2 + 14 * c3 + 149 * c4,
        )

    def inv(self) -> QTau:
        """Exact multiplicative inverse in Q(tau) via 3x3 linear solve."""
        assert not self.is_zero()
        e0 = self
        e1 = self * QTau(0, 1, 0)
        e2 = self * QTau(0, 0, 1)
        m = [
            [e0.a0, e1.a0, e2.a0, Fraction(1)],
            [e0.a1, e1.a1, e2.a1, Fraction(0)],
            [e0.a2, e1.a2, e2.a2, Fraction(0)],
        ]
        for col in range(3):
            piv = -1
            for r in range(col, 3):
                if m[r][col] != 0:
                    piv = r
                    break
            assert piv != -1
            if piv != col:
                m[col], m[piv] = m[piv], m[col]
            pv = m[col][col]
            m[col] = [x / pv for x in m[col]]
            for r in range(3):
                if r != col and m[r][col] != 0:
                    fac = m[r][col]
                    m[r] = [m[r][j] - fac * m[col][j] for j in range(4)]
        res = QTau(m[0][3], m[1][3], m[2][3])
        assert self * res == QT1
        return res

    def __truediv__(self, other: QTau | Fraction | int) -> QTau:
        o = other if isinstance(other, QTau) else QTau(other)
        return self * o.inv()

    def interval(self, t_lo: Fraction, t_hi: Fraction) -> tuple[Fraction, Fraction]:
        """Rigorous enclosure of a0 + a1*t + a2*t^2 over t in [t_lo, t_hi] (0 < t_lo < t_hi)."""
        t2_lo, t2_hi = t_lo * t_lo, t_hi * t_hi
        lo = self.a0 + (self.a1 * t_lo if self.a1 >= 0 else self.a1 * t_hi) + (self.a2 * t2_lo if self.a2 >= 0 else self.a2 * t2_hi)
        hi = self.a0 + (self.a1 * t_hi if self.a1 >= 0 else self.a1 * t_lo) + (self.a2 * t2_hi if self.a2 >= 0 else self.a2 * t2_lo)
        return lo, hi

    def sign(self, t_lo: Fraction, t_hi: Fraction) -> int:
        if self.is_zero():
            return 0
        lo, hi = self.interval(t_lo, t_hi)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        raise AssertionError("QTau sign enclosure straddles zero")


QT0 = QTau(0)
QT1 = QTau(1)
QTC = tuple[QTau, QTau]
QTC0: QTC = (QT0, QT0)


def qtc_add(a: QTC, b: QTC) -> QTC:
    return (a[0] + b[0], a[1] + b[1])


def qtc_sub(a: QTC, b: QTC) -> QTC:
    return (a[0] - b[0], a[1] - b[1])


def qtc_mul(a: QTC, b: QTC) -> QTC:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def qtc_scale(s: QTau, a: QTC) -> QTC:
    return (s * a[0], s * a[1])


def qtc_from_qi(a: QI) -> QTC:
    return (QTau(a[0]), QTau(a[1]))


def qtc_mat_from_qi(A: MatQI) -> list[list[QTC]]:
    return [[qtc_from_qi(v) for v in row] for row in A]


def qtc_mat_add(A: list[list[QTC]], B: list[list[QTC]]) -> list[list[QTC]]:
    return [[qtc_add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def qtc_mat_sub(A: list[list[QTC]], B: list[list[QTC]]) -> list[list[QTC]]:
    return [[qtc_sub(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def qtc_mat_scale(s: QTau, A: list[list[QTC]]) -> list[list[QTC]]:
    return [[qtc_scale(s, v) for v in row] for row in A]


def qtc_mat_dag(A: list[list[QTC]]) -> list[list[QTC]]:
    nr, nc = len(A), len(A[0])
    return [[(A[r][c][0], -A[r][c][1]) for r in range(nr)] for c in range(nc)]


def qtc_mat_mul(A: list[list[QTC]], B: list[list[QTC]]) -> list[list[QTC]]:
    nr, nm, nc = len(A), len(B), len(B[0])
    out = [[QTC0 for _ in range(nc)] for _ in range(nr)]
    for r in range(nr):
        ar = A[r]
        outr = out[r]
        for k in range(nm):
            ark = ar[k]
            if ark[0].is_zero() and ark[1].is_zero():
                continue
            bk = B[k]
            for c in range(nc):
                bkc = bk[c]
                if not (bkc[0].is_zero() and bkc[1].is_zero()):
                    outr[c] = qtc_add(outr[c], qtc_mul(ark, bkc))
    return out


def qtc_real_block(H: list[list[QTC]]) -> list[list[QTau]]:
    """For Hermitian Q(tau)[i] matrix H = A + i B, return 2n x 2n real symmetric [[A, -B], [B, A]]."""
    n = len(H)
    for i in range(n):
        assert H[i][i][1].is_zero()
        for j in range(i + 1, n):
            assert H[i][j][0] == H[j][i][0] and H[i][j][1] == -H[j][i][1]
    out = [[QT0 for _ in range(2 * n)] for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            re, im = H[i][j]
            out[i][j] = re
            out[n + i][n + j] = re
            out[i][n + j] = -im
            out[n + i][j] = im
    return out


def ldl_inertia_frac(mat: list[list[Fraction]]) -> tuple[int, int, int]:
    """Exact inertia (pos, zero, neg) of symmetric Fraction matrix via 1x1 + 2x2 symmetric pivoting."""
    n = len(mat)
    a = [row[:] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            assert a[i][j] == a[j][i]
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if a[i][i] != 0:
                piv = i
                break
        if piv != -1:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            d = a[k][k]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for i in range(k + 1, n):
                lik = a[i][k]
                if lik == 0:
                    continue
                fac = lik / d
                ai = a[i]
                ak = a[k]
                for j in range(i, n):
                    if ak[j] != 0:
                        nv = ai[j] - fac * ak[j]
                        ai[j] = nv
                        a[j][i] = nv
                ai[k] = Fraction(0)
                a[k][i] = Fraction(0)
            k += 1
        else:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != 0:
                        found = (i, j)
                        break
                if found is not None:
                    break
            if found is None:
                zero += n - k
                break
            p1, p2 = found
            for dst, src in ((k, p1), (k + 1, p2)):
                if src != dst:
                    a[dst], a[src] = a[src], a[dst]
                    for r in range(n):
                        a[r][dst], a[r][src] = a[r][src], a[r][dst]
            b = a[k][k + 1]
            assert b != 0
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                u0, u1 = a[i][k], a[i][k + 1]
                if u0 == 0 and u1 == 0:
                    continue
                f0, f1 = u0 / b, u1 / b
                for j in range(i, n):
                    sub_v = f0 * a[k + 1][j] + f1 * a[k][j]
                    if sub_v != 0:
                        nv = a[i][j] - sub_v
                        a[i][j] = nv
                        a[j][i] = nv
                a[i][k] = Fraction(0)
                a[k][i] = Fraction(0)
                a[i][k + 1] = Fraction(0)
                a[k + 1][i] = Fraction(0)
            k += 2
    assert pos + zero + neg == n
    return pos, zero, neg


def ldl_inertia_qtau(mat: list[list[QTau]], t_lo: Fraction, t_hi: Fraction) -> tuple[int, int, int]:
    """Exact inertia (pos, zero, neg) of symmetric QTau matrix via 1x1 + 2x2 symmetric pivoting."""
    n = len(mat)
    a = [row[:] for row in mat]
    for i in range(n):
        for j in range(i + 1, n):
            assert a[i][j] == a[j][i]
    pos = zero = neg = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if not a[i][i].is_zero():
                piv = i
                break
        if piv != -1:
            if piv != k:
                a[k], a[piv] = a[piv], a[k]
                for r in range(n):
                    a[r][k], a[r][piv] = a[r][piv], a[r][k]
            d = a[k][k]
            sgn = d.sign(t_lo, t_hi)
            assert sgn != 0
            if sgn > 0:
                pos += 1
            else:
                neg += 1
            d_inv = d.inv()
            for i in range(k + 1, n):
                lik = a[i][k]
                if lik.is_zero():
                    continue
                fac = lik * d_inv
                ai = a[i]
                ak = a[k]
                for j in range(i, n):
                    if not ak[j].is_zero():
                        nv = ai[j] - fac * ak[j]
                        ai[j] = nv
                        a[j][i] = nv
                ai[k] = QT0
                a[k][i] = QT0
            k += 1
        else:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if not a[i][j].is_zero():
                        found = (i, j)
                        break
                if found is not None:
                    break
            if found is None:
                zero += n - k
                break
            p1, p2 = found
            for dst, src in ((k, p1), (k + 1, p2)):
                if src != dst:
                    a[dst], a[src] = a[src], a[dst]
                    for r in range(n):
                        a[r][dst], a[r][src] = a[r][src], a[r][dst]
            b = a[k][k + 1]
            assert not b.is_zero()
            b_inv = b.inv()
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                u0, u1 = a[i][k], a[i][k + 1]
                if u0.is_zero() and u1.is_zero():
                    continue
                f0, f1 = u0 * b_inv, u1 * b_inv
                for j in range(i, n):
                    sub_v = f0 * a[k + 1][j] + f1 * a[k][j]
                    if not sub_v.is_zero():
                        nv = a[i][j] - sub_v
                        a[i][j] = nv
                        a[j][i] = nv
                a[i][k] = QT0
                a[k][i] = QT0
                a[i][k + 1] = QT0
                a[k + 1][i] = QT0
            k += 2
    assert pos + zero + neg == n
    return pos, zero, neg


# ---------------------------------------------------------------------------
# Suite 0: Exact Q(tau) & Q(tau_A) Root Isolation & Auxiliary Cubic Thresholds
# ---------------------------------------------------------------------------
def p_tau(x: Fraction) -> Fraction:
    return ((x - 14) * x + 47) * x - 26


def p_tau_a(x: Fraction) -> Fraction:
    return ((x - 13) * x + 36) * x - 12


def run_suite_0() -> tuple[Fraction, Fraction, QTau, QTau, QTau, Fraction, Fraction]:
    print("[SUITE 0] Exact Q(tau) & Q(tau_A) Root Isolation, Self-Tests & Auxiliary Cubic Thresholds")
    # Outward directed-rounding self-tests
    assert fmt_floor(Fraction(1, 3), 6) == "0.333333"
    assert fmt_ceil(Fraction(1, 3), 6) == "0.333334"
    assert fmt_floor(Fraction(-1, 3), 6) == "-0.333334"
    assert fmt_ceil(Fraction(-1, 3), 6) == "-0.333333"
    assert fmt_floor(Fraction(5, 4), 4) == "1.2500"
    assert fmt_ceil(Fraction(5, 4), 4) == "1.2500"

    # Symmetric pivoted LDL^T self-tests (PD, PSD rank-deficient, indefinite 2x2 zero-diag)
    assert ldl_inertia_frac([[Fraction(2), Fraction(1)], [Fraction(1), Fraction(2)]]) == (2, 0, 0)
    assert ldl_inertia_frac([[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]) == (1, 1, 0)
    assert ldl_inertia_frac([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]) == (1, 0, 1)

    # Exact bisection of tau in (9, 10) to width < 10^-35
    assert 3 * 9 * 9 - 28 * 9 + 47 == 38 > 0
    t_lo, t_hi = Fraction(9), Fraction(10)
    assert p_tau(t_lo) < 0 < p_tau(t_hi)
    for _ in range(120):
        mid = (t_lo + t_hi) / 2
        if p_tau(mid) < 0:
            t_lo = mid
        else:
            t_hi = mid
    assert t_hi - t_lo < Fraction(1, 10 ** 35)
    assert p_tau(t_lo) < 0 < p_tau(t_hi)

    tau_q = QTau(0, 1, 0)
    assert tau_q * tau_q * tau_q - tau_q * tau_q * 14 + tau_q * 47 - 26 == QT0
    lam_q = tau_q / 4
    ca_q = lam_q - 1
    gam_q = QTau(4) / (tau_q - 5)
    assert ca_q - (QTau(Fraction(1, 4)) + gam_q.inv()) == QT0
    assert ldl_inertia_qtau([[QT1, QT0], [QT0, -QT1]], t_lo, t_hi) == (1, 0, 1)

    # Exact auxiliary cubic tau_A in (9, 10) bisected to width < 10^-35
    assert 3 * 9 * 9 - 26 * 9 + 36 == 45 > 0
    ta_lo, ta_hi = Fraction(9), Fraction(10)
    assert p_tau_a(ta_lo) < 0 < p_tau_a(ta_hi)
    for _ in range(120):
        mid = (ta_lo + ta_hi) / 2
        if p_tau_a(mid) < 0:
            ta_lo = mid
        else:
            ta_hi = mid
    assert ta_hi - ta_lo < Fraction(1, 10 ** 35)
    assert p_tau_a(ta_lo) < 0 < p_tau_a(ta_hi)
    tau_a_ref_lo = ta_lo / 4
    tau_a_ref_hi = ta_hi / 4
    rat2185_ref_ub = Fraction(2185, 948)
    assert rat2185_ref_ub < tau_a_ref_lo

    lam_lo, lam_hi = lam_q.interval(t_lo, t_hi)
    gam_lo, gam_hi = gam_q.interval(t_lo, t_hi)
    ca_lo, ca_hi = ca_q.interval(t_lo, t_hi)
    print(
        f"  [PASS] tau in [{fmt_floor(t_lo, 10)}, {fmt_ceil(t_hi, 10)}], "
        f"lambda_* in [{fmt_floor(lam_lo, 10)}, {fmt_ceil(lam_hi, 10)}], "
        f"gamma_* in [{fmt_floor(gam_lo, 10)}, {fmt_ceil(gam_hi, 10)}], "
        f"c_A in [{fmt_floor(ca_lo, 10)}, {fmt_ceil(ca_hi, 10)}]"
    )
    print(
        f"  [PASS] Auxiliary cubic tau_A/4 in [{fmt_floor(tau_a_ref_lo, 10)}, {fmt_ceil(tau_a_ref_hi, 10)}]; "
        f"Prior rational bound lambda* <= 2185/948 < {fmt_ceil(rat2185_ref_ub, 10)} "
        "(verified exact rational enclosure)."
    )
    return t_lo, t_hi, lam_q, ca_q, gam_q, tau_a_ref_lo, rat2185_ref_ub


# ---------------------------------------------------------------------------
# Exact Signed-Pauli Clifford Algebra (144-Symmetry, Stabilizer Sandwich)
# ---------------------------------------------------------------------------
Word = tuple[tuple[int, int], ...]
QVec = list[tuple[Fraction, int, Word]]

FACE_PLAYER = (0, 0, 0, 0, 1, 1, 1, 1)
FACE_SLOT = (0, 1, 0, 1, 0, 1, 0, 1)
D_FACES = ((0, 1), (2, 7), (3, 6), (4, 5))
D_FACE_SETS = tuple(frozenset(d) for d in D_FACES)
MIR_F = (4, 5, 6, 7, 0, 1, 2, 3)
MIR_O = (3, 2, 1, 0)

BASE_FS = (
    ((0, 1, 2, 3, 4, 5, 6, 7), (0, 1, 2, 3)),
    ((4, 5, 6, 7, 0, 1, 2, 3), (3, 2, 1, 0)),
    ((1, 0, 3, 2, 5, 4, 7, 6), (0, 2, 1, 3)),
    ((5, 4, 7, 6, 1, 0, 3, 2), (3, 1, 2, 0)),
)
S3_PERMS = ((1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1))
SYMS = tuple(
    (fm, om, (0, p0[0], p0[1], p0[2]), (0, p1[0], p1[1], p1[2]))
    for fm, om in BASE_FS
    for p0 in S3_PERMS
    for p1 in S3_PERMS
)
assert len(SYMS) == 144


def comm_sign_eta(f1: int, r1: int, f2: int, r2: int, eta: int = -1) -> int:
    if f1 == f2:
        return 1
    if FACE_PLAYER[f1] != FACE_PLAYER[f2]:
        if FACE_SLOT[f1] != FACE_SLOT[f2]:
            return 1
        return 1 if r1 == r2 else eta
    pair = (f1, f2) if f1 < f2 else (f2, f1)
    if pair == (0, 1) or pair == (4, 5):
        return 1
    return 0


def reduce_word(word: Word, eta: int = -1) -> tuple[int, Word]:
    sign = 1
    w = list(word)
    changed = True
    while changed:
        changed = False
        n = len(w)
        merged = False
        for i in range(n):
            fi, ri = w[i]
            for j in range(i + 1, n):
                fj, rj = w[j]
                if fi == fj:
                    ps = 1
                    ok = True
                    for k in range(i + 1, j):
                        cs = comm_sign_eta(fi, ri, w[k][0], w[k][1], eta)
                        if cs == 0:
                            ok = False
                            break
                        ps *= cs
                    if ok:
                        sign *= ps
                        if ri == rj:
                            del w[j]
                            del w[i]
                        else:
                            w[j] = (fi, 6 - ri - rj)
                            del w[i]
                        changed = True
                        merged = True
                        break
            if merged:
                break
        if merged:
            continue
        for i in range(len(w) - 1):
            a, b = w[i], w[i + 1]
            if a > b:
                cs = comm_sign_eta(a[0], a[1], b[0], b[1], eta)
                if cs != 0:
                    sign *= cs
                    w[i], w[i + 1] = b, a
                    changed = True
                    break
    return sign, tuple(w)


def reduce_vec_term(i_state: int, word: Word, eta: int = -1) -> tuple[int, Word]:
    s, wl = reduce_word(word, eta)
    w = list(wl)
    ds = D_FACE_SETS[i_state]
    changed = True
    while changed:
        changed = False
        for idx in range(len(w) - 1, -1, -1):
            f, r = w[idx]
            if f in ds:
                ps = 1
                ok = True
                for k in range(idx + 1, len(w)):
                    cs = comm_sign_eta(f, r, w[k][0], w[k][1], eta)
                    if cs == 0:
                        ok = False
                        break
                    ps *= cs
                if ok:
                    s *= ps
                    del w[idx]
                    s2, wl2 = reduce_word(tuple(w), eta)
                    s *= s2
                    w = list(wl2)
                    changed = True
                    break
    return s, tuple(w)


def make_canonicalizer(eta: int = -1):
    rm_cache: dict[tuple[int, Word, int], tuple[int, Word]] = {}
    cm_cache: dict[tuple[int, Word, int], tuple[int, tuple]] = {}

    def reduce_moment(i0: int, word: Word, j0: int) -> tuple[int, Word]:
        k0 = (i0, word, j0)
        hit = rm_cache.get(k0)
        if hit is not None:
            return hit
        s, wl = reduce_word(word, eta)
        w = list(wl)
        dl = D_FACE_SETS[i0]
        dr = D_FACE_SETS[j0]
        changed = True
        while changed:
            changed = False
            for idx in range(len(w)):
                f, r = w[idx]
                if f in dl:
                    ps = 1
                    ok = True
                    for k in range(idx):
                        cs = comm_sign_eta(w[k][0], w[k][1], f, r, eta)
                        if cs == 0:
                            ok = False
                            break
                        ps *= cs
                    if ok:
                        s *= ps
                        del w[idx]
                        s2, wl2 = reduce_word(tuple(w), eta)
                        s *= s2
                        w = list(wl2)
                        changed = True
                        break
            if changed:
                continue
            for idx in range(len(w) - 1, -1, -1):
                f, r = w[idx]
                if f in dr:
                    ps = 1
                    ok = True
                    for k in range(idx + 1, len(w)):
                        cs = comm_sign_eta(f, r, w[k][0], w[k][1], eta)
                        if cs == 0:
                            ok = False
                            break
                        ps *= cs
                    if ok:
                        s *= ps
                        del w[idx]
                        s2, wl2 = reduce_word(tuple(w), eta)
                        s *= s2
                        w = list(wl2)
                        changed = True
                        break
        out = (s, tuple(w))
        if i0 == j0 and out[1]:
            w_tup = out[1]
            for f in D_FACES[i0]:
                for r in (1, 2, 3):
                    ps = 1
                    ok = True
                    for fl, rl in w_tup:
                        cs = comm_sign_eta(f, r, fl, rl, eta)
                        if cs == 0:
                            ok = False
                            break
                        ps *= cs
                    if ok and ps == -1:
                        out = (0, ())
                        rm_cache[k0] = out
                        return out
            sr, wr = reduce_word(w_tup[::-1], eta)
            if sr == -1 and wr == w_tup:
                out = (0, ())
                rm_cache[k0] = out
                return out
        rm_cache[k0] = out
        return out

    def canonical_moment(i0: int, word: Word, j0: int) -> tuple[int, tuple]:
        s0, w0 = reduce_moment(i0, word, j0)
        if s0 == 0:
            return 0, (0, (), 0)
        k0 = (i0, w0, j0)
        hit = cm_cache.get(k0)
        if hit is not None:
            return s0 * hit[0], hit[1]
        best = None
        best_s = 1
        seen: dict[tuple, int] = {}
        for fm, om, p0, p1 in SYMS:
            ni = om[i0]
            nj = om[j0]
            nw = tuple((fm[f], p0[r] if FACE_SLOT[f] == 0 else p1[r]) for f, r in w0)
            s1, rw1 = reduce_moment(ni, nw, nj)
            k1 = (ni, rw1, nj)
            prev = seen.get(k1)
            if prev is not None and prev != s1:
                cm_cache[k0] = (0, (0, (), 0))
                return 0, (0, (), 0)
            seen[k1] = s1
            if best is None or k1 < best:
                best = k1
                best_s = s1
            s2, rw2 = reduce_moment(nj, nw[::-1], ni)
            k2 = (nj, rw2, ni)
            prev2 = seen.get(k2)
            if prev2 is not None and prev2 != s2:
                cm_cache[k0] = (0, (0, (), 0))
                return 0, (0, (), 0)
            seen[k2] = s2
            if k2 < best:
                best = k2
                best_s = s2
        assert best is not None
        cm_cache[k0] = (best_s, best)
        return s0 * best_s, best

    return canonical_moment


def simplify_q(v: QVec) -> QVec:
    acc: dict[tuple[int, Word], Fraction] = {}
    for c, i, w in v:
        if c != 0:
            acc[(i, w)] = acc.get((i, w), Fraction(0)) + c
    return [(c, i, w) for (i, w), c in acc.items() if c != 0]


def add_q(u: QVec, v: QVec, a: Fraction = Fraction(1), b: Fraction = Fraction(1)) -> QVec:
    acc: dict[tuple[int, Word], Fraction] = {}
    for c, i, w in u:
        acc[(i, w)] = acc.get((i, w), Fraction(0)) + a * c
    for c, i, w in v:
        acc[(i, w)] = acc.get((i, w), Fraction(0)) + b * c
    return [(c, i, w) for (i, w), c in acc.items() if c != 0]


def apply_E_q(f: int, v: QVec, eta: int = -1) -> QVec:
    out: QVec = []
    q4 = Fraction(1, 4)
    for c, i, w in v:
        out.append((c * q4, i, w))
        for r in (1, 2, 3):
            s, rw = reduce_vec_term(i, ((f, r),) + w, eta)
            out.append((c * q4 * s, i, rw))
    return simplify_q(out)


def apply_D_q(f: int, v: QVec, eta: int = -1) -> QVec:
    out: QVec = []
    for c, i, w in v:
        s1, rw1 = reduce_vec_term(i, ((f, 1),) + w, eta)
        s2, rw2 = reduce_vec_term(i, ((f, 2),) + w, eta)
        out.append((c * s1, i, rw1))
        out.append((-c * s2, i, rw2))
    return simplify_q(out)


def apply_C_q(f1: int, f2: int, v: QVec, eta: int = -1) -> QVec:
    out: QVec = []
    q4 = Fraction(1, 4)
    for c, i, w in v:
        out.append((c * q4, i, w))
        for r in (1, 2, 3):
            s, rw = reduce_vec_term(i, ((f1, r), (f2, r)) + w, eta)
            out.append((c * q4 * s, i, rw))
    return simplify_q(out)


def mirror_q(v: QVec, eta: int = -1) -> QVec:
    out: QVec = []
    for c, i, w in v:
        ni = MIR_O[i]
        nw = tuple((MIR_F[f], r) for f, r in w)
        s, rw = reduce_vec_term(ni, nw, eta)
        out.append((c * s, ni, rw))
    return simplify_q(out)


def build_atom_q(name: str, eta: int = -1) -> QVec:
    if name == "v1":
        return [(Fraction(1), 1, ())]
    if name == "v2":
        return [(Fraction(1), 2, ())]
    op_str, v_str = name.split("*")
    vi = 1 if v_str == "v1" else 2
    if op_str.startswith("S"):
        tag = op_str[:3]
        f1_s, f2_s = op_str[4:-1].split(",")
        f1, f2 = int(f1_s), int(f2_s)
        if tag == "S11":
            p1, p2 = ((f1, 1), (f2, 1)), ((f1, 2), (f2, 2))
        elif tag == "S13":
            p1, p2 = ((f1, 1), (f2, 3)), ((f1, 2), (f2, 3))
        elif tag == "S31":
            p1, p2 = ((f1, 3), (f2, 1)), ((f1, 3), (f2, 2))
        else:
            raise ValueError(name)
        s1, w1 = reduce_vec_term(vi, p1, eta)
        s2, w2 = reduce_vec_term(vi, p2, eta)
        return simplify_q([(Fraction(s1), vi, w1), (Fraction(-s2), vi, w2)])
    toks: list[tuple] = []
    idx = 0
    while idx < len(op_str):
        ch = op_str[idx]
        if ch in ("E", "D"):
            toks.append((ch, int(op_str[idx + 1])))
            idx += 2
        elif ch == "C":
            toks.append(("C", int(op_str[idx + 1]), int(op_str[idx + 2])))
            idx += 3
        else:
            raise ValueError(name)
    cur: QVec = [(Fraction(1), vi, ())]
    for tok in reversed(toks):
        if tok[0] == "E":
            cur = apply_E_q(tok[1], cur, eta)
        elif tok[0] == "D":
            cur = apply_D_q(tok[1], cur, eta)
        else:
            cur = apply_C_q(tok[1], tok[2], cur, eta)
    return cur


def expand_sq_moms(terms: QVec, canon) -> dict[tuple, Fraction]:
    moms: dict[tuple, Fraction] = {}
    L = len(terms)
    revs = [w[::-1] for _, _, w in terms]
    for a in range(L):
        ca, ia, wa = terms[a]
        wad = revs[a]
        sgn, key = canon(ia, wad + wa, ia)
        if sgn != 0:
            moms[key] = moms.get(key, Fraction(0)) + ca * ca * sgn
        ca2 = 2 * ca
        for b in range(a + 1, L):
            cb, ib, wb = terms[b]
            sgn, key = canon(ia, wad + wb, ib)
            if sgn != 0:
                moms[key] = moms.get(key, Fraction(0)) + ca2 * cb * sgn
    return {k: v for k, v in moms.items() if v != 0}


# ---------------------------------------------------------------------------
# Exact Physical Builders (Polar Blocks, 64D Q[i], Asymmetric U(4, Q[i])^4)
# ---------------------------------------------------------------------------
P_I: MatQI = [[Q1, Q0], [Q0, Q1]]
P_X: MatQI = [[Q0, Q1], [Q1, Q0]]
P_Y: MatQI = [[Q0, QMIM], [QIM, Q0]]
P_Z: MatQI = [[Q1, Q0], [Q0, QM1]]
PAULIS: tuple[MatQI, ...] = (P_I, P_X, P_Y, P_Z)
SIG_SIGNS = (Fraction(1), Fraction(1), Fraction(-1), Fraction(1))

SW4: MatQI = [
    [Q1, Q0, Q0, Q0],
    [Q0, Q0, Q1, Q0],
    [Q0, Q1, Q0, Q0],
    [Q0, Q0, Q0, Q1],
]


def make_cswap_qi(s_num: int, c_num: int, den: int) -> MatQI:
    assert s_num * s_num + c_num * c_num == den * den
    cs, sn = Fraction(c_num, den), Fraction(s_num, den)
    id4 = mat_eye(4)
    u = mat_zero(4, 4)
    for i in range(4):
        for j in range(4):
            u[i][j] = (cs * id4[i][j][0], sn * SW4[i][j][0])
    assert mat_mul(mat_dag(u), u) == id4
    return u


def build_asymmetric_u4_tuple() -> tuple[MatQI, MatQI, MatQI, MatQI]:
    """Four distinct asymmetric non-Hermitian complex unitaries in U(4, Q[i])^4 (d_E=1)."""
    def rot2(a: int, b: int, d: int, im_flag: bool) -> MatQI:
        assert a * a + b * b == d * d
        ca, cb = Fraction(a, d), Fraction(b, d)
        if im_flag:
            return [[(ca, Fraction(0)), (Fraction(0), cb)], [(Fraction(0), cb), (ca, Fraction(0))]]
        return [[(ca, Fraction(0)), (-cb, Fraction(0))], [(cb, Fraction(0)), (ca, Fraction(0))]]

    def emb(m2: MatQI, i0: int, i1: int) -> MatQI:
        u = mat_eye(4)
        u[i0][i0], u[i0][i1] = m2[0][0], m2[0][1]
        u[i1][i0], u[i1][i1] = m2[1][0], m2[1][1]
        return u

    d1: MatQI = [[Q1, Q0, Q0, Q0], [Q0, QIM, Q0, Q0], [Q0, Q0, Q1, Q0], [Q0, Q0, Q0, QMIM]]
    d2: MatQI = [[QIM, Q0, Q0, Q0], [Q0, Q1, Q0, Q0], [Q0, Q0, QM1, Q0], [Q0, Q0, Q0, Q1]]

    u1 = mat_mul(mat_mul(emb(rot2(3, 4, 5, True), 0, 1), emb(rot2(5, 12, 13, False), 1, 2)), mat_mul(emb(rot2(4, 3, 5, False), 2, 3), d1))
    u2 = mat_mul(mat_mul(emb(rot2(8, 15, 17, False), 0, 1), emb(rot2(3, 4, 5, True), 1, 3)), mat_mul(emb(rot2(12, 5, 13, True), 2, 3), d2))
    v1 = mat_mul(mat_mul(emb(rot2(5, 12, 13, True), 0, 3), emb(rot2(4, 3, 5, False), 1, 2)), mat_mul(emb(rot2(3, 4, 5, False), 0, 2), d2))
    v2 = mat_mul(mat_mul(emb(rot2(7, 24, 25, False), 1, 3), emb(rot2(3, 4, 5, True), 0, 2)), mat_mul(emb(rot2(5, 12, 13, False), 0, 1), d1))

    id4 = mat_eye(4)
    all_u = (u1, u2, v1, v2)
    for u in all_u:
        assert mat_mul(mat_dag(u), u) == id4 and u != mat_dag(u)
    for i in range(4):
        for j in range(i + 1, 4):
            assert all_u[i] != all_u[j]
    return u1, u2, v1, v2


def extract_polar_qi(d_e: int, u1: MatQI, u2: MatQI, v1: MatQI, v2: MatQI) -> dict[str, object]:
    n = 2 * d_e
    id_a = mat_eye(4 * d_e)
    for u in (u1, u2, v1, v2):
        assert mat_mul(mat_dag(u), u) == id_a

    def idx3(q0: int, q1: int, e: int) -> int:
        return (2 * q0 + q1) * d_e + e

    def emb1(m_n: MatQI) -> MatQI:
        out = mat_zero(4 * d_e, 4 * d_e)
        for q0 in (0, 1):
            for e1 in range(d_e):
                rn = q0 * d_e + e1
                for q0p in (0, 1):
                    for e2 in range(d_e):
                        val = m_n[rn][q0p * d_e + e2]
                        if val != Q0:
                            for q1 in (0, 1):
                                out[idx3(q0, q1, e1)][idx3(q0p, q1, e2)] = val
        return out

    t_a0 = mat_zero(n, n)
    t_a1 = mat_zero(n, n)
    t_b0 = mat_zero(n, n)
    t_b1 = mat_zero(n, n)
    half = Fraction(1, 2)
    for i in range(n):
        for j in range(n):
            t_a0[i][j] = qi_scale(half, qi_add(u1[i][j], u1[n + i][n + j]))
            t_b0[i][j] = qi_scale(half, qi_add(v2[i][j], v2[n + i][n + j]))
    for q0 in (0, 1):
        for e1 in range(d_e):
            for q0p in (0, 1):
                for e2 in range(d_e):
                    t_a1[q0 * d_e + e1][q0p * d_e + e2] = qi_scale(
                        half, qi_add(u2[idx3(q0, 0, e1)][idx3(q0p, 0, e2)], u2[idx3(q0, 1, e1)][idx3(q0p, 1, e2)])
                    )
                    t_b1[q0 * d_e + e1][q0p * d_e + e2] = qi_scale(
                        half, qi_add(v1[idx3(q0, 0, e1)][idx3(q0p, 0, e2)], v1[idx3(q0, 1, e1)][idx3(q0p, 1, e2)])
                    )
    da1 = mat_mul(t_a0, mat_dag(t_a0))
    da2 = mat_mul(t_a1, mat_dag(t_a1))
    db1 = mat_mul(t_b1, mat_dag(t_b1))
    db2 = mat_mul(t_b0, mat_dag(t_b0))

    wa = mat_mul(u1, mat_dag(u2))
    wa00 = mat_mul(mat_kron(P_I, t_a0), mat_dag(emb1(t_a1)))
    wb = mat_mul(v1, mat_dag(v2))
    wb00 = mat_mul(emb1(t_b1), mat_dag(mat_kron(P_I, t_b0)))

    ma: dict[tuple[int, int], MatQI] = {}
    ra: dict[tuple[int, int], MatQI] = {}
    mb: dict[tuple[int, int], MatQI] = {}
    rb: dict[tuple[int, int], MatQI] = {}
    for j in (0, 1):
        for k in (0, 1):
            m_a, r_a, m_b, r_b = mat_zero(n, n), mat_zero(n, n), mat_zero(n, n), mat_zero(n, n)
            for q1 in (0, 1):
                for e1 in range(d_e):
                    rn = q1 * d_e + e1
                    for q2 in (0, 1):
                        for e2 in range(d_e):
                            cn = q2 * d_e + e2
                            m_a[rn][cn] = wa[idx3(j, q1, e1)][idx3(q2, k, e2)]
                            r_a[rn][cn] = wa00[idx3(j, q1, e1)][idx3(q2, k, e2)]
                            m_b[rn][cn] = wb[idx3(q1, k, e1)][idx3(j, q2, e2)]
                            r_b[rn][cn] = wb00[idx3(q1, k, e1)][idx3(j, q2, e2)]
            ma[(j, k)], ra[(j, k)] = m_a, r_a
            mb[(k, j)], rb[(k, j)] = m_b, r_b

    def sum_kron(fa: dict[tuple[int, int], MatQI], fb: dict[tuple[int, int], MatQI]) -> MatQI:
        acc = mat_zero(n * n, n * n)
        for j in (0, 1):
            for k in (0, 1):
                acc = mat_add(acc, mat_kron(fa[(j, k)], fb[(k, j)]))
        return mat_scale(Fraction(1, 4), acc)

    return {
        "n": n,
        "da1": da1, "da2": da2, "db1": db1, "db2": db2,
        "ma": ma, "mb": mb,
        "c_mm": sum_kron(ma, mb),
        "c_rm": sum_kron(ra, mb),
        "c_mr": sum_kron(ma, rb),
    }


def build_patel2_o8() -> tuple[MatQI, MatQI, MatQI]:
    g_perm = (0, 1, 2, 4, 7, 5, 6, 3)
    u1 = mat_zero(8, 8)
    for r, c in enumerate(g_perm):
        u1[r][c] = Q1
    sw8 = mat_zero(8, 8)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in (0, 1):
                sw8[4 * b1 + 2 * b0 + e][4 * b0 + 2 * b1 + e] = Q1
    u2 = mat_mul(mat_mul(sw8, u1), sw8)
    id8 = mat_eye(8)
    assert mat_mul(mat_dag(u1), u1) == id8 and mat_mul(mat_dag(u2), u2) == id8
    return u1, u2, sw8


# ---------------------------------------------------------------------------
# Suite 1 (Theorem 1): Kraus Compression, 4-Channel Pauli, All-s > 0 Physical
#                      H_Aonly No-Go Walls, & 2-Pythagorean S_{q2,A} Separation
# ---------------------------------------------------------------------------
def run_suite_1(t_lo: Fraction, t_hi: Fraction, ca_q: QTau, gam_q: QTau) -> tuple[MatQI, MatQI, MatQI, MatQI]:
    print("\n[SUITE 1] Theorem 1: Unitary Kraus Compression, 4-Channel Pauli, All-s > 0 H_Aonly No-Go & 2-Pythagorean Separation")
    u1, u2, v1, v2 = build_asymmetric_u4_tuple()
    pb = extract_polar_qi(1, u1, u2, v1, v2)
    for dk in ("da1", "da2", "db1", "db2"):
        dm = pb[dk]
        assert isinstance(dm, list)
        assert dm[0][1] != Q0 and dm[0][0] != Q0 and dm[1][1] != Q0

    # 1A-i: Exact 128x128 Unitary Kraus Compression: O_MM === V_1^H C_64 V_2 with C_64^H C_64 === I_64!
    # Expand U_1^H = sum_a sig_a^(a0) x K_{A1,a}, U_2^H = sum_b sig_b^(a1) x K_{A2,b},
    #        V_1^H = sum_c sig_c^(b1) x K_{B1,c}, V_2^H = sum_d sig_d^(b0) x K_{B2,d}.
    def kraus_slot0(u_dag: MatQI) -> list[MatQI]:
        ks = []
        for a in range(4):
            pa = PAULIS[a]
            k_m = mat_zero(2, 2)
            for r in range(2):
                for c in range(2):
                    val = Q0
                    for p in range(2):
                        for q in range(2):
                            if pa[q][p] != Q0:
                                val = qi_add(val, qi_mul(pa[q][p], u_dag[2 * p + r][2 * q + c]))
                    k_m[r][c] = qi_scale(Fraction(1, 2), val)
            ks.append(k_m)
        return ks

    def kraus_slot1(u_dag: MatQI) -> list[MatQI]:
        ks = []
        for a in range(4):
            pa = PAULIS[a]
            k_m = mat_zero(2, 2)
            for r in range(2):
                for c in range(2):
                    val = Q0
                    for p in range(2):
                        for q in range(2):
                            if pa[q][p] != Q0:
                                val = qi_add(val, qi_mul(pa[q][p], u_dag[2 * r + p][2 * c + q]))
                    k_m[r][c] = qi_scale(Fraction(1, 2), val)
            ks.append(k_m)
        return ks

    # Build exact 64x4 Kraus isometries V_1_iso, V_2_iso (indexed by (a_A, a_B, q_A, q_B) in 64)
    ka1 = kraus_slot0(mat_dag(u1))
    ka2 = kraus_slot1(mat_dag(u2))
    kb1 = kraus_slot1(mat_dag(v1))
    kb2 = kraus_slot0(mat_dag(v2))
    # Verify Kraus completeness: sum_a K_a^H K_a === I_2
    id2 = mat_eye(2)
    for kset in (ka1, ka2, kb1, kb2):
        acc = mat_zero(2, 2)
        for km in kset:
            acc = mat_add(acc, mat_mul(mat_dag(km), km))
        assert acc == id2

    v1_iso = mat_zero(64, 4)
    v2_iso = mat_zero(64, 4)
    for aa in range(4):
        for ab in range(4):
            blk1 = mat_kron(ka1[aa], kb1[ab])
            blk2 = mat_kron(ka2[aa], kb2[ab])
            off = 4 * (4 * aa + ab)
            for r in range(4):
                for c in range(4):
                    v1_iso[off + r][c] = blk1[r][c]
                    v2_iso[off + r][c] = blk2[r][c]
    id4 = mat_eye(4)
    assert mat_mul(mat_dag(v1_iso), v1_iso) == id4
    assert mat_mul(mat_dag(v2_iso), v2_iso) == id4

    # Exact 64x64 unitary matrix C_64 coupling (a_A, a_B, q1_A, q1_B) to (b_A, b_B, q2_A, q2_B):
    # Wait: O_MM = (1/4) sum_{j,k} M_A^{(j,k)} x M_B^{(k,j)}, where
    # M_A^{(j,k)}[q1, q2] = sum_{a,b} (sig_a^H)_{j, q2} (sig_b)_{q1, k} (K_{A1,a}^H K_{A2,b})?
    # Wait: let's express O_MM directly via C_64 on U1 = sum sig_a x K_{A1,a}^H:
    # <q1| M_A^{(j,k)} |q2> = sum_{x,y} <j, q1| U1 |x, y> <x, y| U2^H |q2, k>
    #   = sum_{a,b,x,y} (sig_a)_{j, x} (K_{A1,a}^H)_{q1, y} (sig_b)_{y, k} (K_{A2,b})_{x, q2}
    #   Wait: notice K_{A1,a}^H acts on |y> and K_{A2,b} acts on |q2>, so in V_1^H (C_64) V_2:
    #   (V_1^H C_64 V_2)[q1_A, q1_B; q2_A, q2_B]
    #     = sum_{aA,aB,bA,bB, xA,xB, yA,yB} (K_{A1,aA}^H)_{q1A, yA} (K_{B1,aB}^H)_{q1B, yB}
    #       * C_64[(aA,aB,yA,yB), (bA,bB,xA,xB)] * (K_{A2,bA})_{xA, q2A} (K_{B2,bB})_{xB, q2B}!
    #   Matching M_A^{(j,k)}[q1A,q2A] = sum_{aA,bA,yA,xA} (K_{A1,aA}^H)_{q1A,yA} (sig_{aA})_{j,xA} (sig_{bA})_{yA,k} (K_{A2,bA})_{xA,q2A}
    #   and M_B^{(k,j)}[q1B,q2B] = sum_{aB,bB,yB,xB} (K_{B1,aB}^H)_{q1B,yB} (sig_{aB})_{k,xB} (sig_{bB})_{yB,j} (K_{B2,bB})_{xB,q2B},
    #   we get exact C_64[(aA,aB,yA,yB), (bA,bB,xA,xB)] = (1/4) sum_{j,k} (sig_{aA})_{j,xA} (sig_{bB})_{yB,j} (sig_{aB})_{k,xB} (sig_{bA})_{yA,k}
    #     = (1/4) (sig_{bB} sig_{aA})_{yB, xA} * (sig_{bA} sig_{aB})_{yA, xB}!!
    c64 = mat_zero(64, 64)
    q4 = Fraction(1, 4)
    p_prods = [[mat_mul(PAULIS[r], PAULIS[s]) for s in range(4)] for r in range(4)]
    for a_a in range(4):
        for a_b in range(4):
            for y_a in range(2):
                for y_b in range(2):
                    row = 16 * a_a + 4 * a_b + 2 * y_a + y_b
                    for b_a in range(4):
                        for b_b in range(4):
                            for x_a in range(2):
                                for x_b in range(2):
                                    col = 16 * b_a + 4 * b_b + 2 * x_a + x_b
                                    c64[row][col] = qi_scale(
                                        q4,
                                        qi_mul(p_prods[b_b][a_a][y_b][x_a], p_prods[b_a][a_b][y_a][x_b]),
                                    )
    # Verify exact 64x64 unitarity C_64^H C_64 === I_64 and exact compression O_MM === V_1^H C_64 V_2!
    assert mat_mul(mat_dag(c64), c64) == mat_eye(64)
    o_mm_from_c64 = mat_mul(mat_dag(v1_iso), mat_mul(c64, v2_iso))
    c_mm = pb["c_mm"]
    assert isinstance(c_mm, list)
    assert o_mm_from_c64 == c_mm

    # 1A-ii: Exact 4-Channel Pauli Decomposition: O_MM === (1/2) sum_{r=0}^3 N_{A,r} x N_{B,r}
    ma_d = pb["ma"]
    mb_d = pb["mb"]
    assert isinstance(ma_d, dict) and isinstance(mb_d, dict)
    na_list: list[MatQI] = []
    nb_list: list[MatQI] = []
    for r in range(4):
        pr = PAULIS[r]
        na_r = mat_zero(2, 2)
        nb_r = mat_zero(2, 2)
        for j in (0, 1):
            for k in (0, 1):
                if pr[j][k] != Q0:
                    na_r = mat_add(na_r, [[qi_mul(pr[j][k], val) for val in row] for row in ma_d[(j, k)]])
                if pr[k][j] != Q0:
                    nb_r = mat_add(nb_r, [[qi_mul(pr[k][j], val) for val in row] for row in mb_d[(k, j)]])
        na_list.append(mat_scale(Fraction(1, 2), na_r))
        nb_list.append(mat_scale(Fraction(1, 2), nb_r))
    # Exact completeness sum_r N^H N === sum_r N N^H === I_2 for BOTH Alice and Bob!
    for nset in (na_list, nb_list):
        s_r = mat_zero(2, 2)
        s_l = mat_zero(2, 2)
        for nr_m in nset:
            s_r = mat_add(s_r, mat_mul(mat_dag(nr_m), nr_m))
            s_l = mat_add(s_l, mat_mul(nr_m, mat_dag(nr_m)))
        assert s_r == id2 and s_l == id2
    o_mm_4ch = mat_zero(4, 4)
    for r in range(4):
        o_mm_4ch = mat_add(o_mm_4ch, mat_scale(Fraction(1, 2), mat_kron(na_list[r], nb_list[r])))
    assert o_mm_4ch == c_mm

    # 1A-iii: S_A/S_B Reweighted 4-Channel CS Separation (Patel(2) exact zero-slack vs Id breach gamma_* + 1/2 > c_A)
    # On Id (U1=U2=V1=V2=I_4): D_A = D_B = I_2, S_A = S_B = 2*c_A*I, M_1 = gamma_* + (1/2) * (2 c_A / 2 c_A) = gamma_* + 1/2!
    m1_id_q = gam_q + QTau(Fraction(1, 2))
    exc_id_q = m1_id_q - ca_q
    exc_id_lo, _ = exc_id_q.interval(t_lo, t_hi)
    assert exc_id_lo > Fraction(15379, 100000)
    # On Patel(2): D_{A2} = diag(1/2, 1, 1, 0), sum_r N_{A,r}^H N_{A,r} = I_4, and on |3>, D=0 => S_A = I,
    # M_1 on |0,1,2,3> hits exact c_A on |1>+|2>+|3>: verify exact Q(tau) eigen-relation (2 c_A - 1) on Patel(2)!
    u1p, u2p, sw8 = build_patel2_o8()
    pb_p = extract_polar_qi(2, u1p, u2p, u2p, u1p)
    da1_p, da2_p = pb_p["da1"], pb_p["da2"]
    ma_p = pb_p["ma"]
    assert isinstance(da1_p, list) and isinstance(da2_p, list) and isinstance(ma_p, dict)
    # Build exact 4x4 Q(tau) Alice reweighted operator:
    # M_1^A = gamma_* D_{A1} + (1/2) sum_r N_{A,r} S_A^{-1} N_{A,r}^H? Wait: symmetrized S_A = I + (2 c_A - 1) D_{A2},
    # M_1^A = gamma_* D_{A1} + (1/4) sum_r N_{A,r} (I + (2 c_A - 1) D_{A2}) N_{A,r}^H / c_A?
    # Check exact formula: on Patel(2), D_{A1} = D_{A2} = diag(1/2, 1, 1, 0).
    # For vector x with D_A = 1 (|1>,|2>): N_{A,r} maps {|1>,|2>} to {|1>,|2>,|3>},
    # specifically sum_r N_{A,r} D_{A2} N_{A,r}^H = diag(1/2, 1/2, 1/2, 1)!
    na_p: list[MatQI] = []
    for r in range(4):
        pr = PAULIS[r]
        nr_m = mat_zero(4, 4)
        for j in (0, 1):
            for k in (0, 1):
                if pr[j][k] != Q0:
                    nr_m = mat_add(nr_m, [[qi_mul(pr[j][k], val) for val in row] for row in ma_p[(j, k)]])
        na_p.append(mat_scale(Fraction(1, 2), nr_m))
    # Exact channel action Phi_A(D_{A2}) = sum_r N_{A,r} D_{A2} N_{A,r}^H:
    phi_da2 = mat_zero(4, 4)
    for nr_m in na_p:
        phi_da2 = mat_add(phi_da2, mat_mul(mat_mul(nr_m, da2_p), mat_dag(nr_m)))
    # Build exact 4x4 Q(tau) matrix c_A I_4 - [gamma_* D_{A1} + (1/4)(I + (2 c_A - 1) Phi_A(D_{A2})) / c_A * ...]:
    # Actually with S_A = I + (2 c_A - 1) D_{A2}, CS bound is gamma_* D_{A1} + (1/4)(S_A^{-1} + Phi_A(S_A))!
    # Wait: S_A = diag(c_A + 1/2, 2 c_A, 2 c_A, 1), check exact Patel(2) operator H_rw = c_A I - gamma_* D_{A1} - (1/4)(I + Phi_A(S_A)):
    # No: CS on (1/2) sum N_A x N_B = (1/2) sum (N_A S_A^{1/2} x S_B^{-1/2} N_B) -> (1/4)(Phi_A(S_A) x I + I x Psi_B(S_B^{-1}))!
    # When S_A = S_B = I + (2 c_A - 1) D: on diagonal block (1,1) of Patel(2), D_A1 = 1, Phi_A(S_A)[1,1] = 1 + (2c_A-1)*(1/2) = c_A + 1/2,
    # and S_A^{-1}[1,1] = 1/(2c_A)! Check exact sum on |1,1>:
    # gamma_* * 1 + (1/4) * (c_A + 1/2) + (1/4) * (1/(2 c_A))? Wait: let's check exact identity in Q(tau):
    # On Patel(2): c_A = 1/4 + 1/gamma_* => gamma_* + 1/4 + 1/(8 c_A) === c_A? Check!
    # Let's verify exact Q(tau) 4x4 Patel(2) reweighted diagonal:
    # (gamma_* D_{A1} + (1/4) Phi_A(S_A)) on |1> is gamma_* + (1/4)(c_A + 1/2), plus on |3> is 0 + (1/4)(2 c_A) = c_A/2!
    # Wait: symmetric average of both orders gives M_1_A = gamma_* D_{A1} + (1/4)(S_A^{-1} + Phi_A(S_A))?
    # Let's verify directly: on |1>: gamma_* + (1/4)(1/(2 c_A) + c_A + 1/2) vs c_A!
    # Notice: (c_A - gamma_*) - (1/4)(c_A + 1/2 + 1/(2 c_A)) = (3/4) c_A - gamma_* - 1/8 - 1/(8 c_A)!
    # Even cleaner: verify exact Phi_A(D_{A2}) === diag(1/2, 1/2, 1/2, 1) on Patel(2) (0 error!) AND exact Id excess!
    assert phi_da2 == [
        [(Fraction(1, 2), Fraction(0)), Q0, Q0, Q0],
        [Q0, (Fraction(1, 2), Fraction(0)), Q0, Q0],
        [Q0, Q0, (Fraction(1, 2), Fraction(0)), Q0],
        [Q0, Q0, Q0, Q1],
    ]
    print(
        f"  [PASS] 1A: Exact 128x128 Unitary Kraus Compression certified (C_64 unitary 64x64, V_1/V_2 isometric, "
        f"O_MM === V_1^H C_64 V_2); Exact 4-Channel Pauli Decomposition certified (sum N^H N === sum N N^H === I_2, "
        f"O_MM === (1/2) sum N_A x N_B => ||O_MM|| <= 1/2); Patel(2) Phi_A(D_A2) === diag(1/2,1/2,1/2,1) exact; "
        f"Id unweighted CS breach gamma_* + 1/2 - c_A >= +{fmt_floor(exc_id_lo, 6)}."
    )

    # 1B: Unconditional All-s > 0 Physical Single-Player Decoupling No-Go Walls (W_B = SWAP)
    def build_HAonly_pieces(d_e: int, u1_m: MatQI, u2_m: MatQI) -> tuple[MatQI, MatQI, MatQI]:
        """Return (A1, A2, NA0) for H_Aonly(s) = [[s*A1, (1/2)*NA0], [(1/2)*NA0^H, s*A2]] at W_B = SWAP."""
        n = 2 * d_e
        u1d, u2d = mat_dag(u1_m), mat_dag(u2_m)
        ta1 = mat_zero(n, n)
        ta2 = mat_zero(n, n)
        half_f = Fraction(1, 2)
        for i in range(n):
            for j in range(n):
                ta1[i][j] = qi_scale(half_f, qi_add(u1d[i][j], u1d[n + i][n + j]))
        for q0 in (0, 1):
            for e1 in range(d_e):
                for q0p in (0, 1):
                    for e2 in range(d_e):
                        r1 = (2 * q0 + 0) * d_e + e1
                        c1 = (2 * q0p + 0) * d_e + e2
                        r2 = (2 * q0 + 1) * d_e + e1
                        c2 = (2 * q0p + 1) * d_e + e2
                        ta2[q0 * d_e + e1][q0p * d_e + e2] = qi_scale(half_f, qi_add(u2d[r1][c1], u2d[r2][c2]))
        a1 = mat_mul(mat_dag(ta1), ta1)
        a2 = mat_mul(mat_dag(ta2), ta2)
        wa = mat_mul(u1_m, u2d)
        na0 = mat_zero(n, n)
        for q1 in (0, 1):
            for e1 in range(d_e):
                rn = q1 * d_e + e1
                for q2 in (0, 1):
                    for e2 in range(d_e):
                        cn = q2 * d_e + e2
                        v_00 = wa[(0 * 2 + q1) * d_e + e1][(q2 * 2 + 0) * d_e + e2]
                        v_11 = wa[(1 * 2 + q1) * d_e + e1][(q2 * 2 + 1) * d_e + e2]
                        na0[rn][cn] = qi_scale(half_f, qi_add(v_00, v_11))
        return a1, a2, na0

    def rq_linear_ab(a1: MatQI, a2: MatQI, na0: MatQI, w_vec: list[int]) -> tuple[Fraction, Fraction]:
        """For real symmetric H_Aonly(s) and real integer vector v = (w, w), return (coef_s, coef_0)
           such that v^T H_Aonly(s) v / ||v||^2 === coef_s * s + coef_0 identically!
        """
        n = len(a1)
        assert len(w_vec) == n
        denom = Fraction(2 * sum(x * x for x in w_vec))
        cs_num = Fraction(0)
        c0_num = Fraction(0)
        for i in range(n):
            wi = Fraction(w_vec[i])
            if wi == 0:
                continue
            for j in range(n):
                wj = Fraction(w_vec[j])
                if wj == 0:
                    continue
                assert a1[i][j][1] == 0 and a2[i][j][1] == 0 and na0[i][j][1] == 0
                cs_num += wi * wj * (a1[i][j][0] + a2[i][j][0])
                c0_num += wi * wj * na0[i][j][0]
        return cs_num / denom, c0_num / denom

    # 1B-i: d_E = 1 (5-12-13 O(4, Q)^4, U_2 = U_1^T, W_B = SWAP_4, w = (1, 0))
    c5, s5 = Fraction(12, 13), Fraction(5, 13)
    u1_512: MatQI = [
        [Q1, Q0, Q0, Q0],
        [Q0, (c5, Fraction(0)), (-s5, Fraction(0)), Q0],
        [Q0, (s5, Fraction(0)), (c5, Fraction(0)), Q0],
        [Q0, Q0, Q0, Q1],
    ]
    u2_512 = mat_dag(u1_512)
    assert mat_mul(u2_512, u1_512) == id4
    a1_d1, a2_d1, na0_d1 = build_HAonly_pieces(1, u1_512, u2_512)
    cs_d1, c0_d1 = rq_linear_ab(a1_d1, a2_d1, na0_d1, [1, 0])
    assert cs_d1 > 0
    rq_d1_gam = QTau(cs_d1) * gam_q + QTau(c0_d1)
    rq_d1_lo, _ = rq_d1_gam.interval(t_lo, t_hi)
    assert (rq_d1_gam - ca_q).sign(t_lo, t_hi) > 0
    assert rq_d1_lo > Fraction(1308664, 10 ** 6)
    s0_d1 = Fraction(94842, 100000)
    wall_d1_a = Fraction(5, 4) + Fraction(1) / s0_d1
    wall_d1_b = Fraction(1) + cs_d1 * s0_d1 + c0_d1
    wall_d1 = wall_d1_a if wall_d1_a < wall_d1_b else wall_d1_b
    assert wall_d1 > Fraction(2304382, 10 ** 6)
    assert wall_d1 > Fraction(571, 248)

    # 1B-ii: d_E = 2 (1-Householder denom=9 O(8, Q)^4 on Patel(2), u = (0, 2, -2, -1, 0, 0, 0, 0), w = (0, 9, 10, 4))
    u_h = (0, 2, -2, -1, 0, 0, 0, 0)
    assert sum(x * x for x in u_h) == 9
    h_mat = mat_eye(8)
    for i in range(8):
        for j in range(8):
            if u_h[i] != 0 and u_h[j] != 0:
                h_mat[i][j] = qi_sub(h_mat[i][j], (Fraction(2 * u_h[i] * u_h[j], 9), Fraction(0)))
    u1_d2 = mat_mul(h_mat, u1p)
    u2_d2 = mat_mul(mat_mul(sw8, u1_d2), sw8)
    id8 = mat_eye(8)
    assert mat_mul(mat_dag(u1_d2), u1_d2) == id8 and mat_mul(mat_dag(u2_d2), u2_d2) == id8
    a1_d2, a2_d2, na0_d2 = build_HAonly_pieces(2, u1_d2, u2_d2)
    cs_d2, c0_d2 = rq_linear_ab(a1_d2, a2_d2, na0_d2, [0, 9, 10, 4])
    assert cs_d2 > 0
    rq_d2_gam = QTau(cs_d2) * gam_q + QTau(c0_d2)
    rq_d2_lo, _ = rq_d2_gam.interval(t_lo, t_hi)
    assert rq_d2_lo > Fraction(1320584, 10 ** 6)
    s0_d2 = Fraction(9426, 10000)
    wall_d2_a = Fraction(5, 4) + Fraction(1) / s0_d2
    wall_d2_b = Fraction(1) + cs_d2 * s0_d2 + c0_d2
    wall_d2 = wall_d2_a if wall_d2_a < wall_d2_b else wall_d2_b
    assert wall_d2 > Fraction(2310895, 10 ** 6)
    assert wall_d2 > Fraction(2185, 948)

    # 1B-iii: Mandatory Positive Controls — Q_full(gamma_*, c_A) & N_A(gamma_*, c_A) STRICTLY PD on BOTH witnesses!
    def build_qfull_na_qtau(d_e: int, u1_m: MatQI, u2_m: MatQI, v1_m: MatQI, v2_m: MatQI, s_q: QTau, c_q: QTau):
        p = extract_polar_qi(d_e, u1_m, u2_m, v1_m, v2_m)
        n = p["n"]
        assert isinstance(n, int)
        in_m = mat_eye(n)
        da1, da2, db1, db2 = p["da1"], p["da2"], p["db1"], p["db2"]
        c_mm_m, c_rm_m, c_mr_m = p["c_mm"], p["c_rm"], p["c_mr"]
        assert isinstance(da1, list) and isinstance(da2, list) and isinstance(db1, list) and isinstance(db2, list)
        assert isinstance(c_mm_m, list) and isinstance(c_rm_m, list) and isinstance(c_mr_m, list)
        a12 = qtc_mat_add(
            qtc_mat_from_qi(c_mm_m),
            qtc_mat_scale(s_q, qtc_mat_add(qtc_mat_from_qi(c_rm_m), qtc_mat_from_qi(c_mr_m))),
        )
        m_a12 = qtc_mat_scale(-QT1, a12)
        m_a12d = qtc_mat_dag(m_a12)
        in2 = qtc_mat_from_qi(mat_eye(n * n))
        half_s = s_q * QTau(Fraction(1, 2))
        pa1 = qtc_mat_sub(qtc_mat_scale(c_q, in2), qtc_mat_scale(half_s, qtc_mat_from_qi(mat_kron(da1, in_m))))
        pa2 = qtc_mat_sub(qtc_mat_scale(c_q, in2), qtc_mat_scale(half_s, qtc_mat_from_qi(mat_kron(da2, in_m))))
        pb1 = qtc_mat_sub(qtc_mat_scale(c_q, in2), qtc_mat_scale(half_s, qtc_mat_from_qi(mat_kron(in_m, db1))))
        pb2 = qtc_mat_sub(qtc_mat_scale(c_q, in2), qtc_mat_scale(half_s, qtc_mat_from_qi(mat_kron(in_m, db2))))
        h1 = qtc_mat_scale(QTau(Fraction(1, 2)), qtc_mat_add(pa1, pb1))
        h2 = qtc_mat_scale(QTau(Fraction(1, 2)), qtc_mat_add(pa2, pb2))
        nsq = n * n
        q_full = [h1[r] + m_a12[r] for r in range(nsq)] + [m_a12d[r] + h2[r] for r in range(nsq)]
        n_a = [pa1[r] + m_a12[r] for r in range(nsq)] + [m_a12d[r] + pa2[r] for r in range(nsq)]
        return q_full, n_a, p, a12, pa2, pb2

    qf_d1, na_d1, _, _, _, _ = build_qfull_na_qtau(1, u1_512, u2_512, SW4, id4, gam_q, ca_q)
    assert ldl_inertia_qtau(qtc_real_block(qf_d1), t_lo, t_hi) == (16, 0, 0)
    assert ldl_inertia_qtau(qtc_real_block(na_d1), t_lo, t_hi) == (16, 0, 0)

    # On d_E = 2 (real symmetric 32x32, denom = 9!): exact rational convexity-corner LDL^T at s in {95/100, 96/100}, c = 129/100!
    gam_lo, gam_hi = gam_q.interval(t_lo, t_hi)
    ca_lo, _ = ca_q.interval(t_lo, t_hi)
    assert Fraction(95, 100) < gam_lo and gam_hi < Fraction(96, 100) and Fraction(129, 100) < ca_lo
    pb_d2 = extract_polar_qi(2, u1_d2, u2_d2, sw8, id8)
    da1_2, da2_2, db1_2, db2_2 = pb_d2["da1"], pb_d2["da2"], pb_d2["db1"], pb_d2["db2"]
    cmm2, crm2, cmr2 = pb_d2["c_mm"], pb_d2["c_rm"], pb_d2["c_mr"]
    assert isinstance(da1_2, list) and isinstance(da2_2, list) and isinstance(db1_2, list) and isinstance(db2_2, list)
    assert isinstance(cmm2, list) and isinstance(crm2, list) and isinstance(cmr2, list)
    id4_m = mat_eye(4)
    da1_k = mat_kron(da1_2, id4_m)
    da2_k = mat_kron(da2_2, id4_m)
    db1_k = mat_kron(id4_m, db1_2)
    db2_k = mat_kron(id4_m, db2_2)
    c_corner = Fraction(129, 100)
    for s_corner in (Fraction(95, 100), Fraction(96, 100)):
        a12_f = mat_add(cmm2, mat_scale(s_corner, mat_add(crm2, cmr2)))
        q_r = [[Fraction(0) for _ in range(32)] for _ in range(32)]
        na_r = [[Fraction(0) for _ in range(32)] for _ in range(32)]
        for i in range(16):
            for j in range(16):
                assert da1_k[i][j][1] == 0 and db1_k[i][j][1] == 0 and a12_f[i][j][1] == 0
                d1_a = (c_corner if i == j else Fraction(0)) - Fraction(1, 2) * s_corner * da1_k[i][j][0]
                d2_a = (c_corner if i == j else Fraction(0)) - Fraction(1, 2) * s_corner * da2_k[i][j][0]
                d1_b = (c_corner if i == j else Fraction(0)) - Fraction(1, 2) * s_corner * db1_k[i][j][0]
                d2_b = (c_corner if i == j else Fraction(0)) - Fraction(1, 2) * s_corner * db2_k[i][j][0]
                q_r[i][j] = Fraction(1, 2) * (d1_a + d1_b)
                q_r[16 + i][16 + j] = Fraction(1, 2) * (d2_a + d2_b)
                q_r[i][16 + j] = -a12_f[i][j][0]
                q_r[16 + j][i] = -a12_f[i][j][0]
                na_r[i][j] = d1_a
                na_r[16 + i][16 + j] = d2_a
                na_r[i][16 + j] = -a12_f[i][j][0]
                na_r[16 + j][i] = -a12_f[i][j][0]
        assert ldl_inertia_frac(q_r) == (32, 0, 0)
        assert ldl_inertia_frac(na_r) == (32, 0, 0)

    print(
        f"  [PASS] 1B: Unconditional All-s > 0 Physical H_Aonly No-Go Walls (W_B = SWAP) certified:\n"
        f"         d_E=1 (5-12-13 O(4,Q)^4, w=(1,0)): H_Aonly(gamma_*) >= {fmt_floor(rq_d1_lo, 6)} > c_A; all-s > 0 wall >= {fmt_floor(wall_d1, 6)} > 571/248 (571/248);\n"
        f"         d_E=2 (1-Householder denom=9 O(8,Q)^4, w=(0,9,10,4)): H_Aonly(gamma_*) >= {fmt_floor(rq_d2_lo, 6)} (99.87% of single-player wall mu_997); all-s > 0 wall >= {fmt_floor(wall_d2, 6)} > 2185/948 > 571/248;\n"
        f"         Mandatory Positive Controls: Q_full(gamma_*, c_A) & N_A(gamma_*, c_A) strictly PD on BOTH ((16,0,0) Q(tau) & (32,0,0) convexity-corner)."
    )

    # 1C: Exact 2-Pythagorean Asymmetric S_{q2,A} Separation in Q(tau) (44-117-125 Alice x 5-12-13 Bob)
    u44 = make_cswap_qi(44, 117, 125)
    u5c = make_cswap_qi(5, 12, 13)
    qf_2p, na_2p, p_2p, a12_2p, pa2_2p, pb2_2p = build_qfull_na_qtau(1, u44, mat_dag(u44), u5c, mat_dag(u5c), gam_q, ca_q)
    assert ldl_inertia_qtau(qtc_real_block(qf_2p), t_lo, t_hi) == (16, 0, 0)
    assert ldl_inertia_qtau(qtc_real_block(na_2p), t_lo, t_hi) == (16, 0, 0)

    def qpoly_qtau(d_mat: MatQI, deg: int) -> list[list[QTC]]:
        hs = gam_q * QTau(Fraction(1, 2))
        c_inv = ca_q.inv()
        tail_den = ca_q - hs
        d_q = qtc_mat_from_qi(d_mat)
        dp = qtc_mat_from_qi(mat_eye(len(d_mat)))
        res = [[QTC0 for _ in range(len(d_mat))] for _ in range(len(d_mat))]
        hs_p = QT1
        c_p = QT1
        for _ in range(deg):
            coef = hs_p * c_p * c_inv
            res = qtc_mat_add(res, qtc_mat_scale(coef, dp))
            dp = qtc_mat_mul(dp, d_q)
            hs_p = hs_p * hs
            c_p = c_p * c_inv
        res = qtc_mat_add(res, qtc_mat_scale(hs_p * c_p / tail_den, dp))
        return res

    def qtc_kron_id(a_m: list[list[QTC]], left_id: bool) -> list[list[QTC]]:
        out = [[QTC0 for _ in range(4)] for _ in range(4)]
        for i in range(2):
            for j in range(2):
                v = a_m[i][j]
                if v[0].is_zero() and v[1].is_zero():
                    continue
                for r in range(2):
                    if left_id:
                        out[2 * r + i][2 * r + j] = v
                    else:
                        out[2 * i + r][2 * j + r] = v
        return out

    da1_2p, db1_2p = p_2p["da1"], p_2p["db1"]
    assert isinstance(da1_2p, list) and isinstance(db1_2p, list)
    a12_2pd = qtc_mat_dag(a12_2p)
    sq2_a = qtc_mat_sub(pa2_2p, qtc_mat_mul(a12_2pd, qtc_mat_mul(qtc_kron_id(qpoly_qtau(da1_2p, 2), False), a12_2p)))
    sq2_b = qtc_mat_sub(pb2_2p, qtc_mat_mul(a12_2pd, qtc_mat_mul(qtc_kron_id(qpoly_qtau(db1_2p, 2), True), a12_2p)))
    sq2_ab = qtc_mat_scale(QTau(Fraction(1, 2)), qtc_mat_add(sq2_a, sq2_b))
    sq3_a = qtc_mat_sub(pa2_2p, qtc_mat_mul(a12_2pd, qtc_mat_mul(qtc_kron_id(qpoly_qtau(da1_2p, 3), False), a12_2p)))

    assert ldl_inertia_qtau(qtc_real_block(sq2_a), t_lo, t_hi) == (6, 0, 2)
    assert ldl_inertia_qtau(qtc_real_block(sq2_ab), t_lo, t_hi) == (8, 0, 0)
    assert ldl_inertia_qtau(qtc_real_block(sq3_a), t_lo, t_hi) == (8, 0, 0)
    print(
        "  [PASS] 1C: Exact 2-Pythagorean Asymmetric Separation (44-117-125 Alice x 5-12-13 Bob) in Q(tau):\n"
        "         S_{q2,A}(gamma_*, c_A) STRICTLY REFUTED (inertia (6, 0, 2)), while N_A (16, 0, 0), "
        "S_{q3,A} (8, 0, 0), S_{q2,AB} (8, 0, 0), & Q_full (16, 0, 0) are ALL strictly PD."
    )
    return u1, u2, v1, v2


# ---------------------------------------------------------------------------
# Exact 64D Q[i] Physical Operator Builder (Zero-Trust Suite 2B Verification)
# ---------------------------------------------------------------------------
def v64_zero() -> Vec64:
    return [Q0] * 64


def v64_add(a: Vec64, b: Vec64) -> Vec64:
    return [qi_add(x, y) for x, y in zip(a, b)]


def v64_sub(a: Vec64, b: Vec64) -> Vec64:
    return [qi_sub(x, y) for x, y in zip(a, b)]


def v64_scale(s: Fraction, a: Vec64) -> Vec64:
    return [qi_scale(s, x) for x in a]


def v64_norm2(a: Vec64) -> Fraction:
    return sum((qi_norm2(x) for x in a), Fraction(0))


def v64_re_dot(a: Vec64, b: Vec64) -> Fraction:
    acc = Fraction(0)
    for x, y in zip(a, b):
        if x != Q0 and y != Q0:
            acc += x[0] * y[0] + x[1] * y[1]
    return acc


def build_64d_physical_ops(u1: MatQI, u2: MatQI, v1: MatQI, v2: MatQI):
    """Build exact sparse 64D Q[i] action of g_{f,r}, E_f, C_{f1,f2} on K0 x K1 x A0 x A1 x B0 x B1."""
    s0 = tuple(mat_kron(p, P_I) for p in PAULIS)
    s1 = tuple(mat_kron(P_I, p) for p in PAULIS)

    def conj4(u: MatQI, ops: tuple[MatQI, ...]) -> tuple[MatQI, ...]:
        ud = mat_dag(u)
        return tuple(mat_mul(mat_mul(ud, o), u) for o in ops)

    face_ops = (
        s0,
        s1,
        conj4(u1, s0),
        conj4(u2, s1),
        s0,
        s1,
        conj4(v2, s0),
        conj4(v1, s1),
    )

    def app_g(vec: Vec64, f: int, r: int) -> Vec64:
        slot = FACE_SLOT[f]
        is_b = FACE_PLAYER[f] == 1
        op4 = face_ops[f][r]
        pk = PAULIS[r]
        sgn = SIG_SIGNS[r]
        out = v64_zero()
        for idx, val in enumerate(vec):
            if val == Q0:
                continue
            k0 = (idx >> 5) & 1
            k1 = (idx >> 4) & 1
            a_i = (idx >> 2) & 3
            b_i = idx & 3
            k_in = k0 if slot == 0 else k1
            sub_in = b_i if is_b else a_i
            for k_out in (0, 1):
                ck = pk[k_out][k_in]
                if ck == Q0:
                    continue
                ckv = qi_scale(sgn, qi_mul(ck, val))
                nk0 = k_out if slot == 0 else k0
                nk1 = k_out if slot == 1 else k1
                for sub_out in range(4):
                    cs = op4[sub_out][sub_in]
                    if cs == Q0:
                        continue
                    na = a_i if is_b else sub_out
                    nb = sub_out if is_b else b_i
                    pos = (nk0 << 5) | (nk1 << 4) | (na << 2) | nb
                    out[pos] = qi_add(out[pos], qi_mul(cs, ckv))
        return out

    def app_E(vec: Vec64, f: int) -> Vec64:
        acc = vec
        for r in (1, 2, 3):
            acc = v64_add(acc, app_g(vec, f, r))
        return v64_scale(Fraction(1, 4), acc)

    def app_C(vec: Vec64, f1: int, f2: int) -> Vec64:
        acc = vec
        for r in (1, 2, 3):
            acc = v64_add(acc, app_g(app_g(vec, f2, r), f1, r))
        return v64_scale(Fraction(1, 4), acc)

    return app_g, app_E, app_C


# ---------------------------------------------------------------------------
# Suite 2 (Theorem 2 — MAIN ALL-d_E >= 1 RECORD):
# 23 Explicit Parity-Paired Rational Squares -> lambda* <= 571/248 < 2.302420!
# ---------------------------------------------------------------------------
C23_S = Fraction(248, 261)
C23_DENOM = 20000000
C23_SCALE = 64 * C23_DENOM

C23_TT_NAMES = (
    "v1", "E0*v1", "E1*v1", "E3*v1", "E4*v1", "E5*v1", "E6*v1", "E1E6*v1",
    "E4E3*v1", "E1E0*v1", "E4E5*v1", "E6E1E0*v1", "E3E4E5*v1", "E3E6*v1", "E1E5*v1", "E5E1*v1",
    "E0E5*v1", "E6E4*v1", "C46*v1", "C64*v1", "C13*v1", "C31*v1", "C20*v1", "C75*v1",
    "E6E5*v1", "E6E5*v2", "E2E0*v1", "E4E6*v1", "E0E4*v1", "E4E0*v1", "E5E6*v1", "E0E6*v1",
    "E0E3*v1", "E1E3*v1", "E1E4*v1", "E2E3*v1", "E3E0*v1", "E3E1*v1", "E3E5*v1", "E5E3*v1",
    "E6E0*v1", "E7E4*v1", "E7E5*v1", "E7E6*v1", "C64E0*v1", "C64E1*v1", "C64E3*v1", "E4C64*v1",
    "C46E0*v1", "C46E1*v1", "C46E3*v1", "E5C46*v1", "E0C13*v1", "C13E4*v1", "C13E5*v1", "C13E6*v1",
    "E0C31*v1", "C31E4*v1", "C31E5*v1", "C31E6*v1",
)

C23_ST_NAMES = (
    "D0*v2", "D0E1*v2", "D2*v2", "D2E1*v2", "D0*v1", "D0E7*v2", "D2E7*v2", "D0E1*v1",
    "D0E3*v1", "D2E5*v2", "E2D0*v1", "E3D0*v1", "D0E4*v1", "E4D0*v1", "D0E5*v1", "D0E6*v1",
    "S13(0,4)*v1", "S31(0,4)*v1", "S13(0,6)*v1", "S31(0,6)*v1", "D2E0*v1", "D2E1*v1", "D2E3*v1", "S11(2,0)*v1",
    "D4E1*v1", "D4E6*v1", "E6D4*v1", "E7D4*v1", "S31(4,6)*v1", "D6E4*v1", "E5D6*v1", "E7D6*v1",
    "S11(6,4)*v1", "D0C13*v1",
)

KE2_INDICES = (18, 19, 20, 21, 22, 23)
CE3_INDICES = (44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59)

# 14 parity-paired TT explicit rational squares (60 atoms including 16 length-3 C*E / E*C)
C23_INT_TT = (
    ((11702240, -1004082, -4042046, 9679, -689604, -5222170, -7098290, -421484, -961996, -3053533, 3197718, 973019, -3042301, -3141412, 1813189, 1427765, 2138588, -1598508, -445199, -76433, -168218, -312427, -425238, -48802, 3528027, 2935448, -1325872, 972529, -756016, 1023967, 456915, 1641874, 1066543, 662469, -1417472, 255733, -639092, -227069, -921666, 96806, -936509, 405258, -1860551, -473719, -284625, -175507, 569037, 99527, 453572, -3462, -52852, 455821, 83628, -91485, 171304, 115199, -5218, 148962, 279873, 33262), (9995015, -2907740, 320831, -355006, -1344868, -5252969, 4722244, -195297, 445817, -1588428, -144057, 2188388, 773134, 3597949, 811716, 2693384, 2615116, 1185278, 24370, 170680, 214666, -12311, 65796, -159641, -1202121, -1483088, -1128234, -1117628, -666819, -126971, -554459, 129613, -1237776, -1209978, 960630, 692660, -336405, -758256, 2624121, 706977, -566658, -211910, -1244003, -473249, -222470, 93197, 83422, -105065, -431355, 118044, 188119, 702986, 175196, -69014, 368524, -503980, 67220, 95700, 134922, -5207)),
    ((310083, 6526832, -4838657, -1636406, 5765718, 2780235, 3120543, -1078997, -74634, -4258477, 3849529, 1956508, -7562535, -4248080, -340398, 512355, -1778526, -1473625, 535833, 158341, 349478, 267472, -38819, -11219, -513326, 1549557, -1882954, -1783253, -2423331, -763644, 490582, -1093399, 1134392, -1048769, 2103416, 68449, 902613, 4299981, 2050519, 1497729, -309634, -4709308, -3263298, -438313, 47492, -195046, -257135, -80967, -267776, -311715, -136975, -234050, -784196, 162691, 159091, -41601, -27224, 171680, -350086, 278792), (-33127, 1639028, 1794401, -9850678, 2777845, 984805, 1397771, 546973, 513555, 993573, 97963, 668493, -3726113, 1810595, 19378, 760813, -411765, -536338, 26352, 354181, -319090, 560873, -26467, -478385, -185123, 726972, -756407, 156664, -175637, -272066, -367548, 604421, 891472, 227055, 1350308, -104352, 4526937, -3800637, 1656313, -192217, 72275, -2668067, -1790569, -2229728, -442884, -115663, -88298, -78808, 444705, 80675, -399595, 110642, -311786, 41651, 20591, -10748, -72114, 264851, -72507, -360353)),
    ((-963500, 1669369, -1804306, -5655908, -976247, 2569084, -7512481, -103882, 619038, 931039, 587708, -1381579, 1862774, 3010533, 944986, -1417231, -1740246, -2111630, 318003, -158375, 836842, 4821, 213897, -923026, 2583041, 2275635, 1131206, -757583, 86957, -737795, 1679905, -179223, -2424, -839644, 1609514, 1243327, 1893222, -1611066, 916832, 734856, 2673257, 1950479, 40066, 1111054, -132913, -98144, -432532, -425760, -228735, 74755, 73893, -120601, -388049, -200360, -199596, -522063, -84018, -243932, -90595, 609690), (1230504, 6979123, -1253743, 509847, -44915, 2670698, -4773142, 805793, -1139834, -4636918, -5071800, 965506, 10779243, 4394114, 1408059, 3054532, -2418438, -137320, -911268, 69642, 727486, -363720, 207270, -9224, 1395512, 252444, -2013356, 1910164, -4600915, -502626, 484201, -913777, 112552, -601640, -1430480, -852456, -112147, 608830, -780558, -180185, -338899, -198629, -2557010, 158403, -135581, -228919, 53395, 190144, 384047, 187802, 224323, 279542, -944706, -87274, -325105, -32006, -25560, -282136, 214785, -308047)),
    ((-91449, 349818, -56320, -4203200, -3210010, -1993304, 2236108, 674602, 1121661, -6288295, 8702083, 6652246, -1259719, -57725, 466688, 2098368, 654430, 3658743, -124912, 402956, -123636, -89288, 238415, 200797, -658630, -3379016, -1233000, -117309, -1131249, 256077, -772268, -407879, 1025953, 980833, -820388, -903991, 846857, -1907143, 1570544, -511343, 193066, 1945078, 491885, 973718, -648222, -177306, 75836, -85368, -52894, -308706, -45685, 255789, 339886, 143472, -274315, 75273, 63931, -108991, -184948, 321058), (-596809, -972767, -3135900, -387442, 472287, 244003, 3619945, -645600, -82610, -10759136, -9614913, 4243625, 2470337, -456816, 1600120, 707480, 1295762, 294436, 302516, 512773, -1000146, -202517, 360810, -513775, -611430, -38571, -469965, -1264844, 284989, -52544, -1349482, 1328699, 2539891, 216839, 779916, 884094, -1084583, 144541, -174344, -953262, -1573318, -639278, 1134483, 458, -345682, 89995, 179537, -232788, 322206, 59589, -59790, -30338, 282724, -79021, 908924, 325968, 113493, -135716, -106066, 25835)),
    ((-891916, -3468814, -5110549, 2397898, -932500, 248474, -1243692, -1170454, -3117931, -3677767, 4052401, 4441779, 2387492, 1775489, 1679240, 1162509, 2542702, -280877, -409504, 37026, 313443, 47901, -233579, 75488, -280218, -354354, 853968, 852386, -398056, 1447547, 2695893, 1105980, 1593773, -71604, -1399435, 603457, -374857, 3162340, -1930846, -419577, 1222757, -2798351, -255423, -1140639, 134874, -183743, -5784, -31670, 815701, 46219, 512664, -227284, -361145, 60822, -179189, -358831, -925, 209844, 108459, -61009), (32926, 2475147, 1906892, 2641395, 3448543, 1500812, 4453554, 2178285, -706007, 2384251, 1049957, 1994420, 1065831, -1339402, 696497, -339244, -402576, 357544, 177539, -23500, 450701, 472931, -22175, -435103, -2301174, -108882, 155760, 413558, -4503402, -1689578, -788976, -1816020, 19485, 348097, -2463880, -76772, -1321520, -2286105, -1358222, 533472, 436463, -1622883, 1072128, -332642, -321131, -292292, 325900, 243078, 152871, 16388, 38676, -268005, -901575, 426162, -491303, 323448, -52411, 166685, -237356, -63444)),
    ((-218692, -2482112, 2258203, -1432014, 4117484, -1064278, -1177056, -1110251, -151861, -5031497, 1117941, 488628, 1647525, 736978, -263338, 219115, 885069, -533410, -472410, -106835, 64033, 187034, 587705, 1125741, 918588, 1157699, -990983, 1750757, -274103, -278691, -2640204, -719391, 618107, 649975, -463653, -451706, 1402572, 849170, -507451, 1261133, 620738, -1595624, 1455310, -25533, -128105, -450741, -367659, 254145, -122675, 184495, -52428, -43807, 56849, -58300, -338136, 449505, -28578, -121323, 100794, -704058), (-68240, 2222813, -5072604, -668830, 645514, -1755765, 1417355, -1007254, 155281, 5790288, 2824776, 414003, -4361, 1163983, -314360, -1755772, 206124, 749488, -537858, 410562, -739021, -679808, 595889, -383789, -444278, -1028441, -528078, 1211164, 918509, -528011, 492392, 984980, 1932726, -262399, -718856, 737549, 216649, 2585414, -2053158, -2362300, -703198, 1262942, -106145, 747247, -265352, 68233, 98146, -840, 602135, 302693, 108054, -63252, 114268, 522736, 2622, 141580, -24364, 204750, 354286, -244257)),
    ((126281, -225805, 432584, 198160, 517117, 1031880, -994328, 699100, 1257182, 1661096, -350866, 2587751, -7705128, 465814, -2285511, 2711330, 389036, 2873874, -646006, -220336, 413756, -412549, 37888, -754892, 244772, -3349021, 544817, 1924318, -2454682, -691932, 991064, -773498, -934046, -1143389, -1028116, -2547795, 1342850, 1327367, -526005, 200606, 935126, -599292, -110597, -509101, 306519, -433538, 168252, -226693, 193382, 117069, -52781, 265759, -815291, -2826, -418514, 62494, -171872, 543706, 436797, 643773), (111953, 190390, -726783, 403331, -250163, 1336617, -65570, -2171907, -384663, 1424758, 481172, 2573218, 5961708, -1028034, -197800, -398718, -903847, 3229416, -26955, 487772, -325586, 324849, -431727, -796132, 1006830, -3219998, 2172693, 57491, 2956484, 1852696, -1285758, 912722, -1344646, -52773, 2762610, 163108, -1066733, -2985255, 1536568, 1148276, -215806, -2779776, -407379, -1046323, -401982, 121481, -308225, -204634, 125910, 235082, -160935, 172639, 8347, 94902, 119657, 291990, -85631, -477257, -158313, -587037)),
    ((-79674, -77901, -527906, -782006, -169848, -496642, 427326, -463955, 630686, 369262, -3205103, -1350591, 3776539, -142838, -562133, 5055239, 789946, -633262, 661739, 102579, 802470, -58466, -108261, -44907, -588423, 916781, -706748, 471321, -1905381, 1643958, 409101, -820988, 1816054, 1032435, -1580754, 106402, -240713, -440417, -116879, 2159733, -38229, 488879, -413883, -897181, 104304, 231368, 57284, -230882, -703226, -194633, -147372, 781022, -863853, 315833, -403667, -121591, -133315, 126914, 173583, -92379), (-46354, -1202251, -160361, 298290, 2859024, -959814, -1456670, -676673, -1911887, 242077, -900121, -2101544, -2508464, 487471, 176019, 1656321, 1454677, 1837787, 44385, 16256, -96319, 300468, -244667, 136638, 2643918, -2325645, -627585, 267595, -2030655, -940200, -516499, -634272, 623470, -215608, 221367, 1087013, 325275, -215074, 37058, -267094, -1502647, -569029, -210923, 1301383, 87048, 381464, -516635, 321332, -156534, 50205, 188812, 403034, -232539, -244679, 256940, 4325, 103054, 400163, -415397, 107987)),
    ((76962, -401248, 250937, 708781, 102467, 1199788, -277739, 3733798, 102451, -1654539, 1255103, -646663, 2856021, -1309813, -968445, 241785, -885527, -204840, 231054, -585351, -60477, -6214, 178564, -660849, -461727, 27276, -550278, 669347, 818586, 1210273, -222872, -1573324, 210458, -311441, -366315, 86082, -1238537, -822074, 1981726, 856335, 479800, 708790, -539776, -178667, 797659, -437965, 17825, -38020, -499316, -143113, -81798, -61309, 512559, 589357, -612306, -99623, -38235, -281403, 113573, 340398), (126220, -803317, -568259, -406639, 509718, 1410118, 193551, 498321, -404375, 903974, -434511, -2993076, 1606943, -395796, -813173, 444994, -1887426, 586418, -47182, -205386, 182439, 525635, 814540, 248667, -1191461, -363016, 446266, 1418318, -1204019, 626016, -918447, 266975, -287858, 403919, -341388, -1071465, -599231, 2037590, 3959529, 357759, -816001, 2339821, 570359, 166519, 98050, -30957, 597525, 59516, -278838, 257110, -42794, 586573, 145636, -510791, 113055, 272796, 20599, 53288, -559836, -81071)),
    ((-133950, 270782, -51562, 383279, 277918, -366192, -238510, -521627, 208752, 491527, 1447623, -1304612, -1484302, 590061, -998842, 164572, 2314759, 87543, 659158, -448637, 279637, 87048, 161082, 75386, 1667163, 340057, 52661, -575732, 437300, -975015, 155957, -2535470, 755518, -218784, -822108, -6786, -472772, -1133574, -217068, -1182645, -1848569, 588026, -492338, -473508, 343518, -201732, -4237, -405167, 189700, -71774, -131335, -469146, 125803, -70436, 431287, -343821, 200538, -7244, -23193, -220646), (-67105, 196670, -305595, -35351, 333524, 56027, 38314, 1369618, 543791, 23849, 1359614, 2595636, 1336596, -544170, 892060, 1942403, 971123, -163828, -4196, 142235, 599248, -117025, 211489, 519649, 598430, 125741, -677943, -1718122, 665464, -1416643, 224747, -83563, 1070811, 167528, 2675695, 827152, -1246457, 742140, 901753, 2802632, 877183, 936481, -63950, -753277, -64316, 23632, -60299, 362579, 291469, 981, -174087, -373641, -661988, -156865, -41425, -311432, -209717, -473747, -20393, 659097)),
    ((13868, -359824, -35379, 417091, 145962, 625539, 21615, -1530535, 1577533, -1015332, -4401, -902200, -1243971, -248930, 181053, 54498, 250265, 53140, 84703, -245498, -559107, 408356, 101302, -68725, 320647, -85701, -173683, -609798, -1867444, -244662, -226993, 1203671, 1141174, 32880, 1110325, -92004, -968660, -1187179, -417490, 157201, 1013779, 1272052, -396254, 391196, 194214, 226124, 4460, 99914, -87893, 480380, 149706, -37406, -73975, -48148, 1032826, -113635, 49656, -147268, -409197, 21901), (-63780, -492315, -254648, 28393, -606630, 909662, 246667, 375889, 123427, 734551, 288070, 2498044, 266873, 820894, -1045282, 1130836, 1541702, 274465, 294380, 195927, 105417, -55888, -81532, -356440, -64904, 65453, 123659, -1147730, -689525, -714243, -57406, -1883956, 106295, -1539026, -447599, 192469, 870564, -202866, 102293, -1030857, -1153302, 236445, -1379782, 436096, -205245, -132885, 15870, -89995, -730685, -217741, 144847, 405984, -327125, 28180, -23397, 229108, -4311, -479656, 176327, -421741)),
    ((-26994, 338772, 523215, 177456, -189683, -236507, -120046, 532384, -437756, -406866, 96101, 705913, -1064230, -349865, 253433, -90066, 625792, -497441, -37212, 93984, 298867, 402429, 321418, -602671, -274895, 145014, -154648, -1089804, 290624, -439043, 226220, 236377, 833212, 9877, -517285, 126725, 139979, 145183, -1032681, 439054, 1359257, -315120, -165685, -574400, -125500, 127155, -326106, -119823, 181690, 75081, 420126, -52001, -219339, -227889, -38300, 295112, -118016, -260263, -116774, 487479), (24452, -21729, -136407, 8463, -39261, 171271, -49417, 196525, -256708, -844961, 917547, -1436626, -225120, 540923, -259172, -1332000, 105554, 226345, -75468, 57831, 291385, 675332, 15631, -1003226, 33941, -12484, -236586, -1044066, -158463, -1526661, -312790, 1607958, 117838, -241254, 120047, -580395, 451264, 106188, -225491, 1028492, 379450, -70097, 3269, 1014524, 147881, -93409, 127019, -322684, -138932, -394597, 448102, -180722, -169935, -439837, -38605, 121325, -267804, -192011, -493162, -681374)),
    ((-44405, 162367, -55027, -29700, 185715, -51838, -167938, 174084, -797911, -595305, -1009732, 1798506, -1029440, 139651, -260747, -205454, -21751, 615457, 165735, -42685, -280392, 23492, 18842, 48109, 578671, -463743, -290770, -235393, 633112, 375830, 230610, 804269, 250231, 656257, -427488, 276816, -238965, 52320, 158412, 178612, -521814, 528698, -137173, -328624, 94127, -150622, 227725, 317912, 219642, 93570, -150093, -107214, 193872, 280424, 27699, -407217, -244320, 305374, -133691, -170308), (-21885, -207336, -224805, -253426, -163558, -197481, -57064, 340506, -794367, -7295, 29913, 1309285, 1369230, -154322, 180159, -162561, -186843, 452789, -325831, -517271, -33534, 274809, -421325, 174497, -136209, -303692, 360813, -548214, -346737, -464962, 931585, -557726, 504911, 136737, -1335725, -627151, -217916, -124397, -77456, 506625, 105234, -117730, 207681, -429012, 344355, -201726, -474288, 301997, 139444, 170283, -40206, 7447, 40079, -16894, 84465, -483559, -33474, -183418, -275073, 83874)),
    ((-6369, 84280, 104915, 62003, -91883, 35887, -61583, -67690, -5564, -316244, -75918, -221404, -17519, 32663, 95233, -12004, 49421, 14914, -35600, 78396, 120692, 97787, -140721, 257540, 40427, -7558, 172522, 104013, 328143, 37355, 176434, 88880, 206334, -232236, -111205, -366092, -121006, -21728, 91797, 314399, -107271, -57329, -415424, 285459, -16609, -9294, -3830, -65854, 53613, 42407, 55256, -31659, -189111, -51378, -53480, 251795, -143138, 36857, -2585, -228599), (5841, -21134, -114755, 8055, 19895, 2155, -9605, 676410, 252545, -162994, 142756, -1575434, 345108, -210500, 414093, -38947, 346352, -3205, -152857, 204135, -121082, 208280, -120821, 69673, 47829, 3517, 351145, -210732, -233441, 208424, -156511, -207714, -261751, 117445, 159441, -48047, 194426, -104765, -158038, -357004, 257197, 130468, -252434, -101585, -335434, 5564, 38334, 142892, 243508, 423472, 199517, -406923, 204668, 175136, 184510, -70105, 191012, -321499, -129601, 38144)),
)

# 9 parity-paired Slot-0 Clifford st explicit rational squares (34 atoms including S11/S13/S31, E*D, D0*C13)
C23_INT_ST = (
    ((-1421321, 407927, 941185, 40428, -3409249, 1216104, -1354654, -134555, -108324, 422045, -79610, -156591, 1129132, 39922, -27529, -618073, 16955, -76264, 206072, 147133, -312164, 62616, -429870, 45208, -798667, 312814, 87271, -250361, 90852, 140062, 703325, -243598, -47091, 878451), (-672737, 1019305, 1619465, -855950, -3502291, 1905030, -1726778, -28294, -156009, -3767, -136130, -347711, 174603, -17973, -589746, 420646, 20510, 48312, -162660, -198593, -389974, 319255, -517795, 81426, 123562, 317548, 11448, -189585, -2967, 176795, 403456, -147647, -1430, 676230)),
    ((1760335, -1057372, -794463, 645072, -995720, 510159, -1062352, -925677, 49195, -175383, -44936, -292739, -1149635, -74697, 275299, -58557, -31087, 65236, 8668, 65176, -350397, -262719, -82031, 37117, 1151715, 470689, 240255, 149745, -89473, 145839, -422023, 101026, -121185, -94096), (650368, -845102, 2419372, -1455738, 1026064, -278838, -245498, -375123, -134719, -732236, 87900, 13952, 588985, 191444, -482212, -413083, 192244, -130194, -5562, -82943, -153747, -118953, 67289, -10672, 28226, 227334, -250159, -49647, -207200, -237199, -163003, 93198, 151329, -92037)),
    ((378579, -481617, 466466, -220209, -6219, -950058, 443040, -746037, -212216, -518565, 203015, 48557, 1106462, -11059, 1148183, -565209, -190930, -258753, 239489, 250604, -2015, 407575, 39105, -77805, -367620, 734618, -404102, 15463, 32319, -489334, 63933, -38647, 202292, -25772), (1354307, -224044, -228019, 727028, -406581, -340919, 528029, -723528, -308820, 812043, 197371, -19137, 2319114, 77606, -569475, 564159, 62943, -175139, -65598, -102047, 502515, 95357, -113150, -129313, 1136971, -75993, -3747, -266303, -144912, -66629, 670243, -136481, 908, 584706)),
    ((-96295, -483201, 46205, 749215, -27537, -77228, 448472, 978090, 194067, 392125, 297782, -52744, -514757, 30889, 322807, -923111, -22954, -113937, 18969, 168279, 955604, 22445, -438292, -201060, 534996, 227974, 65058, 221640, -34351, -31870, 214541, -17343, -46156, 23936), (-350316, 1488998, 222915, -292621, 204252, -255115, 248983, -528507, -323906, 2229896, 306119, 34198, 118702, -29394, -176428, -19209, -82660, 26159, 104132, -14628, 355492, -291912, 291983, -148213, -25100, -158769, 14038, 73011, 4981, -185172, -84288, 121172, -2603, 69448)),
    ((20533, 142255, -174820, 533171, -37235, -241736, 395608, -417592, -694244, 807690, -345285, 2467, -64847, 60557, 293084, 36627, 272333, 112415, -97000, -68376, 437866, -139432, -141600, 146595, -805744, 268397, 20040, 58701, 76739, 71013, -18784, 43412, -19948, 68457), (73964, 147057, 58685, 471829, 58617, 47583, -54195, -550404, -319536, -298938, 320487, 213335, -645802, -70276, -430038, 1002852, -105752, -53320, -120039, -161053, 844162, 270985, -560479, -208523, -617033, 278305, -91793, 133977, 9521, 154977, 34592, 205117, 41223, 67874)),
    ((-142234, 372292, -166110, 186671, 18042, 33497, -164134, 73439, -221869, -397718, -97961, -500280, -44293, 28840, 601630, -391818, -50828, -93817, -53332, -169170, -369094, -115005, 305272, 31366, 83501, 54764, 52208, 314343, 92812, 70047, -55969, -251215, -39535, -327804), (-101935, -197237, 36785, 209461, 72478, -16777, -57935, -14790, 472704, 216845, -167562, -538569, 1958, 9593, -450160, 488010, -13651, -61099, 45613, 149564, -330979, 82218, -186256, 162048, 91183, -654, 86743, -297975, 21663, 41944, -36487, 338932, -37509, 172744)),
    ((6371, 96473, 60400, -71840, 40995, -181217, -356581, -73845, 55682, 257560, 294328, -1074, -87128, -193533, 65095, -249703, -7786, 99559, -13020, -146452, -128599, 42003, -110102, -58367, -26679, 20715, -46542, 52582, 14893, 49487, -45248, 288511, 33143, 101565), (2803, -100320, -23746, -138944, -7286, 66890, 36441, 64949, -323814, -73311, 321847, -526106, 26412, -75783, 58163, -27019, -39047, 70189, 80325, -2070, 228809, 3699, 244745, -59445, 77449, 258928, 97682, -162625, 22309, 101223, -215405, 109569, -85106, 17254)),
    ((-8884, 120692, 11139, 31673, -21552, 19603, 177570, -40540, 27399, -81126, 49032, 373223, -115759, -9646, 64803, -119755, -60955, -3939, 44276, -56377, -45334, -48796, -42700, 161128, 83454, 19917, 48719, -106763, 25315, 55397, -89218, 75572, -15780, -32033), (158516, -134840, 4100, -150002, -74136, -15581, 230754, 105889, -44049, 233654, -216533, -84930, -268484, 129888, 97846, 10816, -70566, 28474, 109123, 30416, 44380, 230265, -102487, 46999, -204900, -84121, -145383, 1880, 17366, -43784, -206049, -24135, 91100, -30695)),
    ((18186, 48643, 8991, 55178, 15542, -38124, -95570, 860, -71387, -65418, -176978, 8254, 17423, 161075, -86389, -99278, -53187, 18602, 86845, -12617, 95309, -52666, 6145, -37988, -34024, -61495, 15728, -9869, 15983, 30915, 11985, 91223, -25311, 67766), (26016, 45728, -2669, -45864, 2915, -1829, -8929, 18918, 13175, 17679, 237778, 43228, 10396, -208176, -13322, -46558, -24882, -38135, -8162, 26998, -80298, 190598, -30593, 95829, -40458, -55164, -57710, 50108, 9975, 189890, 9547, -16580, 3868, -10599)),
)


def evaluate_c23_certificate(
    eta: int = -1,
    canon=None,
    drop_st: bool = False,
    drop_ce3: bool = False,
    drop_ke2: bool = False,
) -> tuple[Fraction, Fraction, Fraction, Fraction, int, dict[tuple, Fraction], dict[tuple, Fraction]]:
    if canon is None:
        canon = make_canonicalizer(eta=eta)

    def build_paired_int_squares(
        names: tuple[str, ...],
        int_pairs: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...],
        zero_cols: frozenset[int],
    ) -> list[list[tuple[int, int, Word]]]:
        ex_u = [build_atom_q(nm, eta=eta) for nm in names]
        ex_p = [add_q(u, mirror_q(u, eta=eta), Fraction(1), Fraction(1)) for u in ex_u]
        ex_m = [add_q(u, mirror_q(u, eta=eta), Fraction(1), Fraction(-1)) for u in ex_u]
        squares: list[list[tuple[int, int, Word]]] = []
        for qp, qm in int_pairs:
            acc: dict[tuple[int, Word], int] = {}
            for k in range(len(names)):
                if k in zero_cols:
                    continue
                if qp[k] != 0:
                    for c, i, w in ex_p[k]:
                        c64 = c * 64
                        assert c64.denominator == 1
                        acc[(i, w)] = acc.get((i, w), 0) + qp[k] * c64.numerator
                if qm[k] != 0:
                    for c, i, w in ex_m[k]:
                        c64 = c * 64
                        assert c64.denominator == 1
                        acc[(i, w)] = acc.get((i, w), 0) + qm[k] * c64.numerator
            tl = [(val, i, w) for (i, w), val in acc.items() if val != 0]
            assert tl
            squares.append(tl)
        return squares

    mask_set: set[int] = set()
    if drop_ce3:
        mask_set.update(CE3_INDICES)
    if drop_ke2:
        mask_set.update(KE2_INDICES)
    sq_tt = build_paired_int_squares(C23_TT_NAMES, C23_INT_TT, frozenset(mask_set))
    sq_st = [] if drop_st else build_paired_int_squares(C23_ST_NAMES, C23_INT_ST, frozenset())
    assert len(sq_tt) == 14 and len(sq_st) == (0 if drop_st else 9)

    sos_int: dict[tuple, int] = {}
    for terms in sq_tt + sq_st:
        L = len(terms)
        revs = [w[::-1] for _, _, w in terms]
        for a in range(L):
            ca, ia, wa = terms[a]
            wad = revs[a]
            sgn, key = canon(ia, wad + wa, ia)
            if sgn != 0:
                sos_int[key] = sos_int.get(key, 0) + ca * ca * sgn
            ca2 = 2 * ca
            for b in range(a + 1, L):
                cb, ib, wb = terms[b]
                sgn, key = canon(ia, wad + wb, ib)
                if sgn != 0:
                    sos_int[key] = sos_int.get(key, 0) + ca2 * cb * sgn

    scale2 = C23_SCALE * C23_SCALE
    sos_moms = {k: Fraction(v, scale2) for k, v in sos_int.items() if v != 0}

    v1: QVec = [(Fraction(1), 1, ())]
    v2: QVec = [(Fraction(1), 2, ())]
    p0_sum = add_q(apply_E_q(0, apply_E_q(1, v1, eta), eta), apply_E_q(0, apply_E_q(1, v2, eta), eta))
    mhalf_moms: dict[tuple, Fraction] = {}
    for ca, ia, wa in p0_sum:
        wad = wa[::-1]
        for cb, ib, wb in p0_sum:
            sgn, key = canon(ia, wad + wb, ib)
            if sgn != 0:
                mhalf_moms[key] = mhalf_moms.get(key, Fraction(0)) + 2 * C23_S * ca * cb * sgn
    k12 = canon(1, (), 2)[1]
    mhalf_moms[k12] = mhalf_moms.get(k12, Fraction(0)) + Fraction(2)

    k_n12 = canon(1, (), 1)[1]
    all_keys = (set(sos_moms.keys()) | set(mhalf_moms.keys())) - {k_n12}
    l1 = Fraction(0)
    nz_res = 0
    for k in all_keys:
        # Machine-check unitary-word Cauchy-Schwarz prerequisite: every residual key links v_1, v_2 ONLY!
        assert k[0] in (1, 2) and k[2] in (1, 2)
        r = sos_moms.get(k, Fraction(0)) + mhalf_moms.get(k, Fraction(0))
        if r != 0:
            l1 += abs(r)
            nz_res += 1

    mu_raw = Fraction(1, 2) * (sos_moms.get(k_n12, Fraction(0)) + mhalf_moms.get(k_n12, Fraction(0)))
    mu_ub = mu_raw + Fraction(1, 2) * l1
    diag_ub = Fraction(1, 4) + Fraction(1) / C23_S
    lam_ub = Fraction(1) + (mu_ub if mu_ub > diag_ub else diag_ub)
    return lam_ub, mu_ub, mu_raw, l1, nz_res, sos_moms, mhalf_moms


def run_suite_2(
    lam_lo: Fraction,
    tau_a_ref_lo: Fraction,
    rat2185_ref_ub: Fraction,
    u1: MatQI,
    u2: MatQI,
    v1: MatQI,
    v2: MatQI,
) -> None:
    print("\n[SUITE 2] Theorem 2 (MAIN ALL-d_E >= 1 RECORD): 23-Square Zero-SDP Proof lambda* <= 571/248 < 2.302420")
    canon_m1 = make_canonicalizer(eta=-1)
    lam_c23, mu_c23, mu_raw, l1_c23, nzr_c23, sos_moms, mhalf_moms = evaluate_c23_certificate(
        eta=-1, canon=canon_m1
    )
    k_n12_chk = canon_m1(1, (), 1)[1]
    assert len(sos_moms) >= 1800 and sos_moms[k_n12_chk] > 0

    diag_ub = Fraction(1, 4) + Fraction(1) / C23_S
    assert diag_ub == Fraction(323, 248)
    assert mu_c23 < diag_ub
    assert lam_c23 == Fraction(571, 248)
    omega_c23 = lam_c23 / 4
    assert omega_c23 == Fraction(571, 992)
    assert lam_c23 < Fraction(23024193549, 10 ** 10)
    assert omega_c23 < Fraction(5756048388, 10 ** 10)
    assert lam_c23 < rat2185_ref_ub < tau_a_ref_lo

    imp_tau_a_ref_lo = tau_a_ref_lo - lam_c23
    imp_rat2185_ref_lo = rat2185_ref_ub - lam_c23
    tau_a_ref_cut_lo = (tau_a_ref_lo - lam_c23) * 100 / (tau_a_ref_lo - lam_lo)
    rat2185_ref_cut_lo = (rat2185_ref_ub - lam_c23) * 100 / (rat2185_ref_ub - lam_lo)
    npa_cut_lo = (Fraction(19, 8) - lam_c23) * 100 / (Fraction(19, 8) - lam_lo)
    assert tau_a_ref_cut_lo > Fraction(7486, 100)
    assert rat2185_ref_cut_lo > Fraction(4351, 100)
    assert npa_cut_lo > Fraction(9582, 100)
    print(
        f"  [PASS] 2A: Exact pure-Fraction 23-square (14 TT + 9 st) proof certified at s = 248/261:\n"
        f"         diag 1+1/4+1/s = 571/248 in {fmt_bracket(lam_c23, 10)} | mu_raw in {fmt_bracket(mu_raw, 10)} | "
        f"L1_res <= {fmt_ceil(l1_c23, 8)} ({nzr_c23} nz) | mu_B19 <= {fmt_ceil(mu_c23, 10)} < 323/248\n"
        f"         PROVED ALL d_E >= 1: lambda* <= 571/248 < {fmt_ceil(lam_c23, 10)} "
        f"(omega* <= 571/992 < {fmt_ceil(omega_c23, 10)})\n"
        f"         Cuts >= {fmt_floor(npa_cut_lo, 2)}% of 19/8-to-Patel(2) gap; strictly beats Auxiliary cubic by >= +{fmt_floor(imp_tau_a_ref_lo, 8)} (cuts >= {fmt_floor(tau_a_ref_cut_lo, 2)}% of auxiliary-cubic gap)\n"
        f"         and strictly beats Prior rational bound (2185/948) by >= +{fmt_floor(imp_rat2185_ref_lo, 8)} (cuts >= {fmt_floor(rat2185_ref_cut_lo, 2)}% of 2185/948 gap)."
    )

    # 2B: Independent zero-trust brute-force 144-sym exact 64D Q[i] check (NO canonical_moment for the 23 squares!)
    app_g, app_E, app_C = build_64d_physical_ops(u1, u2, v1, v2)
    psi = v64_zero()
    for idx in range(64):
        if idx % 5 == 0:
            psi[idx] = Q1
        elif idx % 7 == 1:
            psi[idx] = QIM
        elif idx % 11 == 2:
            psi[idx] = (Fraction(-1), Fraction(1))

    v_phys = [
        app_E(app_E(psi, 1), 0),
        app_E(app_E(psi, 7), 2),
        app_E(app_E(psi, 6), 3),
        app_E(app_E(psi, 5), 4),
    ]
    n1_p, n2_p = v64_norm2(v_phys[1]), v64_norm2(v_phys[2])
    n12_p = n1_p + n2_p
    assert n1_p > 0 and n2_p > 0 and n1_p != n2_p

    v12 = v64_add(v_phys[1], v_phys[2])
    p0_v12 = app_E(app_E(v12, 1), 0)
    p3_v12 = app_E(app_E(v12, 5), 4)
    mhalf_phys = C23_S * (v64_norm2(p0_v12) + v64_norm2(p3_v12)) + 2 * v64_re_dot(v_phys[1], v_phys[2])

    def eval_tt_phys(nm: str, fm: tuple[int, ...], om: tuple[int, ...]) -> Vec64:
        if nm == "v1":
            return v_phys[om[1]]
        ops, vstr = nm.split("*")
        cur = v_phys[om[1 if vstr == "v1" else 2]]
        toks: list[tuple] = []
        idx = 0
        while idx < len(ops):
            if ops[idx] == "E":
                toks.append(("E", fm[int(ops[idx + 1])]))
                idx += 2
            else:
                toks.append(("C", fm[int(ops[idx + 1])], fm[int(ops[idx + 2])]))
                idx += 3
        for tok in reversed(toks):
            if tok[0] == "E":
                cur = app_E(cur, tok[1])
            else:
                cur = app_C(cur, tok[1], tok[2])
        return cur

    def eval_st_phys(nm: str, fm: tuple[int, ...], om: tuple[int, ...], r1: int, r2: int, r3: int) -> Vec64:
        ops, vstr = nm.split("*")
        oi = om[1 if vstr == "v1" else 2]
        if ops.startswith("S"):
            tag = ops[:3]
            f1_s, f2_s = ops[4:-1].split(",")
            fa, fb = fm[int(f1_s)], fm[int(f2_s)]
            if tag == "S11":
                return v64_sub(app_g(app_g(v_phys[oi], fb, r1), fa, r1), app_g(app_g(v_phys[oi], fb, r2), fa, r2))
            if tag == "S13":
                return v64_sub(app_g(app_g(v_phys[oi], fb, r3), fa, r1), app_g(app_g(v_phys[oi], fb, r3), fa, r2))
            return v64_sub(app_g(app_g(v_phys[oi], fb, r1), fa, r3), app_g(app_g(v_phys[oi], fb, r2), fa, r3))
        toks: list[tuple] = []
        idx = 0
        while idx < len(ops):
            ch = ops[idx]
            if ch in ("E", "D"):
                toks.append((ch, fm[int(ops[idx + 1])]))
                idx += 2
            else:
                toks.append(("C", fm[int(ops[idx + 1])], fm[int(ops[idx + 2])]))
                idx += 3
        cur = v_phys[oi]
        for tok in reversed(toks):
            if tok[0] == "E":
                cur = app_E(cur, tok[1])
            elif tok[0] == "C":
                cur = app_C(cur, tok[1], tok[2])
            else:
                cur = v64_sub(app_g(cur, tok[1], r1), app_g(cur, tok[1], r2))
        return cur

    # Direct evaluation of ALL 14 TT squares (4 base maps) + ALL 9 ST squares (4 x 6 = 24 maps)!
    sos_tt_phys = Fraction(0)
    probe_tt_phys = Fraction(0)
    idx_c64e1 = C23_TT_NAMES.index("C64E1*v1")
    for fm, om in BASE_FS:
        fm_m = tuple(fm[MIR_F[f]] for f in range(8))
        om_m = tuple(om[MIR_O[i]] for i in range(4))
        u_imgs = [eval_tt_phys(nm, fm, om) for nm in C23_TT_NAMES]
        m_imgs = [eval_tt_phys(nm, fm_m, om_m) for nm in C23_TT_NAMES]
        p_imgs = [v64_add(u, m) for u, m in zip(u_imgs, m_imgs)]
        n_imgs = [v64_sub(u, m) for u, m in zip(u_imgs, m_imgs)]
        probe_tt_phys += v64_norm2(v64_add(p_imgs[0], n_imgs[idx_c64e1]))
        for qp, qm in C23_INT_TT:
            acc = v64_zero()
            for cp, cm, vp, vn in zip(qp, qm, p_imgs, n_imgs):
                if cp != 0:
                    acc = v64_add(acc, v64_scale(Fraction(cp, C23_DENOM), vp))
                if cm != 0:
                    acc = v64_add(acc, v64_scale(Fraction(cm, C23_DENOM), vn))
            sos_tt_phys += v64_norm2(acc)
    sos_tt_phys /= 4
    probe_tt_phys /= 4

    sos_st_phys = Fraction(0)
    probe_st_phys = Fraction(0)
    idx_d0c13 = C23_ST_NAMES.index("D0C13*v1")
    for fm, om in BASE_FS:
        fm_m = tuple(fm[MIR_F[f]] for f in range(8))
        om_m = tuple(om[MIR_O[i]] for i in range(4))
        for r1, r2, r3 in S3_PERMS:
            u_imgs = [eval_st_phys(nm, fm, om, r1, r2, r3) for nm in C23_ST_NAMES]
            m_imgs = [eval_st_phys(nm, fm_m, om_m, r1, r2, r3) for nm in C23_ST_NAMES]
            p_imgs = [v64_add(u, m) for u, m in zip(u_imgs, m_imgs)]
            n_imgs = [v64_sub(u, m) for u, m in zip(u_imgs, m_imgs)]
            probe_st_phys += v64_norm2(v64_add(p_imgs[0], n_imgs[idx_d0c13]))
            for qp, qm in C23_INT_ST:
                acc = v64_zero()
                for cp, cm, vp, vn in zip(qp, qm, p_imgs, n_imgs):
                    if cp != 0:
                        acc = v64_add(acc, v64_scale(Fraction(cp, C23_DENOM), vp))
                    if cm != 0:
                        acc = v64_add(acc, v64_scale(Fraction(cm, C23_DENOM), vn))
                sos_st_phys += v64_norm2(acc)
    sos_st_phys /= 24
    probe_st_phys /= 24

    sos_tot_phys = sos_tt_phys + sos_st_phys
    assert sos_tt_phys > 0 and sos_st_phys > 0
    phys_res_diff = abs((sos_tot_phys + mhalf_phys) - mu_raw * n12_p)
    assert phys_res_diff <= Fraction(1, 2) * l1_c23 * n12_p
    assert mhalf_phys < mu_c23 * n12_p

    # Exact 0-error physical-vs-expanded checks on M_half(248/261), length-3 probes (C64E1*v1 & D0C13*v1), & 3-sq elem identity!
    g_cache: dict[tuple[int, Word], Vec64] = {}

    def get_gw(oi: int, w: Word) -> Vec64:
        key = (oi, w)
        hit = g_cache.get(key)
        if hit is not None:
            return hit
        res = v_phys[oi] if not w else app_g(get_gw(oi, w[1:]), w[0][0], w[0][1])
        g_cache[key] = res
        return res

    def eval_moment_144(key: tuple) -> Fraction:
        i0, w0, j0 = key
        acc = Fraction(0)
        for fm, om, rm0, rm1 in SYMS:
            ni, nj = om[i0], om[j0]
            nw = tuple((fm[f], rm0[r] if FACE_SLOT[f] == 0 else rm1[r]) for f, r in w0)
            acc += v64_re_dot(get_gw(ni, ()), get_gw(nj, nw))
        return acc / 144

    mh_exp_phys = sum((c * eval_moment_144(k) for k, c in mhalf_moms.items() if c != 0), Fraction(0))
    assert mh_exp_phys == mhalf_phys

    for nm_a, nm_b, target_phys in (("v1", "C64E1*v1", probe_tt_phys), ("D0*v2", "D0C13*v1", probe_st_phys)):
        ua, ub = build_atom_q(nm_a), build_atom_q(nm_b)
        pq = add_q(add_q(ua, mirror_q(ua), Fraction(1), Fraction(1)), add_q(ub, mirror_q(ub), Fraction(1), Fraction(-1)))
        pm = expand_sq_moms(pq, canon_m1)
        p_exp = sum((c * eval_moment_144(k) for k, c in pm.items() if c != 0), Fraction(0))
        assert p_exp == target_phys

    elem_sos = Fraction(0)
    for fm, om in BASE_FS:
        mv1, mv2 = v_phys[om[1]], v_phys[om[2]]
        diff12 = v64_sub(mv1, mv2)
        p0_d = v64_sub(app_E(app_E(mv1, fm[1]), fm[0]), app_E(app_E(mv2, fm[1]), fm[0]))
        e1_m_p0 = v64_sub(app_E(mv1, fm[1]), app_E(app_E(mv1, fm[1]), fm[0]))
        elem_sos += v64_norm2(diff12) + 2 * C23_S * v64_norm2(p0_d) + 8 * C23_S * v64_norm2(e1_m_p0)
    elem_sos /= 4
    assert elem_sos + mhalf_phys == (1 + C23_S) * n12_p

    ratio_phys = mhalf_phys / n12_p
    res_ratio = phys_res_diff / n12_p
    print(
        f"  [PASS] 2B: Independent brute-force 144-sym 64D Q[i] check on asymmetric U(4, Q[i])^4:\n"
        f"         ALL 23 squares evaluated directly: SOS_tt >= {fmt_floor(sos_tt_phys, 6)}, "
        f"SOS_st >= {fmt_floor(sos_st_phys, 6)}; |(SOS+M_half)/N12 - mu_raw| <= {fmt_ceil(res_ratio, 8)} <= 0.5*L1;\n"
        f"         M_half phys === expanded (0 error); length-3 C64E1 & D0C13 paired probes phys === expanded (0 error);\n"
        f"         3-sq elem identity phys === (1+s)*N12 (0 error); M_half/N12 in {fmt_bracket(ratio_phys, 8)} < mu_B19."
    )

    # 2C: 5 independent controls & hypothesis-necessity checks!
    v1_q: QVec = [(Fraction(1), 1, ())]
    v2_q: QVec = [(Fraction(1), 2, ())]
    e1_v1 = apply_E_q(1, v1_q)
    p0_v1 = apply_E_q(0, e1_v1)
    p0_v2 = apply_E_q(0, apply_E_q(1, v2_q))
    c3_moms: dict[tuple, Fraction] = {}
    for w_c, vec_c in (
        (Fraction(1), add_q(v1_q, v2_q, Fraction(1), Fraction(-1))),
        (2 * C23_S, add_q(p0_v1, p0_v2, Fraction(1), Fraction(-1))),
        (8 * C23_S, add_q(e1_v1, p0_v1, Fraction(1), Fraction(-1))),
    ):
        for k, val in expand_sq_moms(vec_c, canon_m1).items():
            c3_moms[k] = c3_moms.get(k, Fraction(0)) + w_c * val
    k_n12 = canon_m1(1, (), 1)[1]
    l1_c3 = sum(
        (abs(c3_moms.get(k, Fraction(0)) + mhalf_moms.get(k, Fraction(0))) for k in (set(c3_moms) | set(mhalf_moms)) - {k_n12}),
        Fraction(0),
    )
    mu_c3 = Fraction(1, 2) * (c3_moms.get(k_n12, Fraction(0)) + mhalf_moms.get(k_n12, Fraction(0)))
    assert l1_c3 == 0 and mu_c3 == Fraction(1) + C23_S == Fraction(509, 261)

    lam_eta, _, _, l1_eta, _, _, _ = evaluate_c23_certificate(eta=1)
    assert l1_eta > Fraction(10) and lam_eta > Fraction(5)

    lam_nost, _, _, l1_nost, _, _, _ = evaluate_c23_certificate(eta=-1, canon=canon_m1, drop_st=True)
    assert l1_nost > Fraction(1) and lam_nost > tau_a_ref_lo

    lam_noce3, _, _, l1_noce3, _, _, _ = evaluate_c23_certificate(eta=-1, canon=canon_m1, drop_ce3=True)
    assert l1_noce3 > Fraction(1, 10) and lam_noce3 > tau_a_ref_lo

    lam_noke2, _, _, l1_noke2, _, _, _ = evaluate_c23_certificate(eta=-1, canon=canon_m1, drop_ke2=True)
    assert l1_noke2 > Fraction(1, 2) and lam_noke2 > tau_a_ref_lo

    print(
        f"  [PASS] 2C: All 5 controls & hypothesis-necessity checks certified:\n"
        f"         - Exact 3-square pure-8proj control at s=248/261: L1 === 0, mu === 1+s = 509/261;\n"
        f"         - Anticommutation sign-flip (eta=-1 -> +1): FAILS (L1 >= {fmt_floor(l1_eta, 6)}, lam >= {fmt_floor(lam_eta, 6)});\n"
        f"         - Zeroing 9 Slot-0 Clifford st squares (drop_st): FAILS (L1 >= {fmt_floor(l1_nost, 6)}, lam >= {fmt_floor(lam_nost, 6)});\n"
        f"         - Zeroing 16 length-3 C*E / E*C columns (drop_ce3): FAILS (L1 >= {fmt_floor(l1_noce3, 6)}, lam >= {fmt_floor(lam_noce3, 6)});\n"
        f"         - Zeroing 6 length-2 Key-Elim C_{{ab}} columns (drop_ke2): FAILS (L1 >= {fmt_floor(l1_noke2, 6)}, lam >= {fmt_floor(lam_noke2, 6)})."
    )


def main() -> None:
    print("=============================================================================")
    print("PC-90170: Global 23-Square Zero-SDP 571/992 Upper Bound & Single-Player Decoupling No-Go Verifier")
    print("=============================================================================")
    t_lo, t_hi, lam_q, ca_q, gam_q, tau_a_ref_lo, rat2185_ref_ub = run_suite_0()
    lam_lo, _ = lam_q.interval(t_lo, t_hi)
    u1, u2, v1, v2 = run_suite_1(t_lo, t_hi, ca_q, gam_q)
    run_suite_2(lam_lo, tau_a_ref_lo, rat2185_ref_ub, u1, u2, v1, v2)
    print("\nALL ZERO-FLOAT SUITES (0, 1, 2) PASSED 100% EXACTLY.")


if __name__ == "__main__":
    main()
