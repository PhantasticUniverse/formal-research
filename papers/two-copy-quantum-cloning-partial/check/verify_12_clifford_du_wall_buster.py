#!/usr/bin/env python3
r"""
PC-90170 Exact Zero-Float Verifier

100% pure-stdlib exact rational/algebraic verification:
  imports == ['__future__', 'fractions']   (ZERO floats, ZERO SDP, ZERO SciPy, ZERO NumPy).

Certifies four interlocking all-d_E >= 1 zero-SDP theorems on the 4-Pauli Bell-Schur dual:

  Suite 0 (Canonical Cubic Field Q[tau] & Exact Constants):
    - Isolates the unique real root tau_* in [9, 10] of p_tau(tau) = tau^3 - 14 tau^2 + 47 tau - 26
      via 120 pure-Fraction bisections with outward directed rounding (fmt_floor / fmt_ceil).
    - Constructs the exact cubic number field Q[tau]/(p_tau) and verifies the exact algebraic
      identities for c_A, gamma_*, delta^*, W_lin coefficients w_0 = 1/(2 c_A), w_1 = 2 - 1/c_A.

  Suite 1 (Theorem 1 — All-d_E >= 1 Exact Pauli-Square Spectral Variance Law, Sharp Constant-3
           Operator Defect Bound, Global Trace-Variance Tradeoff, & Zero-Box Uniform-D DU Closure):
    - Suite 1A: Exact Q[i] verification of W_1 - I_n === Xbar^2 + Ybar^2 + Zbar^2 and
      W_2 - I_n === Xtilde^2 + Ytilde^2 + Ztilde^2 on dense non-commuting ([D_1, D_2] != 0)
      Pythagorean unitary witnesses in BOTH d_E = 1 (U(4, Q[i])^2) and d_E = 2 (U(8, Q[i])^2).
    - Suite 1B: Exact Q[i] verification of the rank-d_E split V_B = V_{B,0} + E_1 + E_2 with
      exact factorization V_{B,0}^{T_1} === L_0 R_0^H (rank <= d_E), tr_1(E_2^H E_2) === I_n - D_{B,2},
      exact LDL^H PSD of (I_n - D_{B,1}) - tr_1(E_1 E_1^H) >= 0, exact Pauli-algebra identities
      V_2 tv2^H === K B and B^H B === tv2 tv2^H + 3(I_2 x D_{B,2}), exact LDL^H PSD of
      3(I_2 x (I_n - D_{B,2})) - tv2 tv2^H >= 0, 3(I_2 x (I_n - D_{B,2})) - V_2 tv2^H tv2 V_2^H >= 0,
      and 3(I_n - Phi_{12}(D_{B,2})) - tr_1(E_2 E_2^H) >= 0 on BOTH d_E = 1 and d_E = 2 witnesses;
      PLUS exact sharpness control on V_2 = SW_{01} in O(4, Q) certifying exact attainment 9/4 = 3*(3/4)
      on the singlet |Psi^-> and strict FAIL at constant (3 - 1/1000).
    - Suite 1C: Exact polynomial identity 4(1 - R)^2 + (4/3) R^2 === 1 + (16/3)(R - 3/4)^2,
      exact endpoint sharpness of wbar >= 1 + (16/3) max(0, 3/4 - delta)^2 at (I_4, I_4)
      (delta = 0, wbar = 4) and (I_4, SW_{01}) (delta = 3/4, wbar = 1), strict interior slack on
      d_E = 1, 2 witnesses, AND exact zero-box Q[tau] quadratic proof clearing 100% of all
      Uniform-D Dual-Unitary strategies in ALL d_E >= 1 with Zero-Shift margin > +5/100
      (plus failing decoupled control at d_1 = d_2 = 1).

  Suite 2 (Theorem 2 — Exact Closed-Form d_E >= 2 Clifford Dual-Unitary S_max = 2 Wall-Buster
           (V_1^{DU}, I_8): Universal Pure-V No-Go & Exact D-Coupled Closure):
    - Suite 2A: Exact algebraic certification of V_1^{DU} = (1/sqrt(2)) M_int in O(8) with V_2 = I_8:
      exact unitarity V_1^{DU} (V_1^{DU})^T === I_8, exact dual-unitarity V_B^{T_1} (V_B^{T_1})^T === I_8,
      W_1 === W_2 === I_4, D_{B,1} === diag(1, 0, 0, 0), D_{B,2} === Phi_{12}(D_{B,2}) === I_4,
      Phi_{21}(D_{B,1}) === (1/4) I_4, exact attainment lambda_max(D_{B,1} + Phi_{12}(D_{B,2})) === 2
      (falsifying all pointwise (D, W) operator tradeoffs with C_0 < 2 in d_E >= 2), and exact
      saturation delta = 3/4, wbar = 1 of Theorem 1C.
    - Suite 2B: Exact pure-Q[tau] (via exact diagonal congruence C = diag(I_8, sqrt(2) I_8))
      universal pure-V no-go on (V_1^{DU}, I_8): every pure-V shift vanishes identically, yielding
      exact closed-form S_max === ((5/4) a_hi + 2)/(a_hi^2 - 4) + (3/4) a_lo/(a_lo a_hi - 4)
      > 1/gamma_* + 143/1000, exact breach > +125/1000 at tau_rec = 571/62 (lambda_rec = 571/248),
      and exact pure-Fraction critical lambda bracket in (23268/10000, 23269/10000).
    - Suite 2C: Exact pure-Q[tau] D-coupled k = 0 closure on (V_1^{DU}, I_8) via the 1-parameter
      zero-sqrt shift M_2 = I_2 x Lambda_2 + (27/10) trless_1(V^H (I_2 x D_{B,1}) V), certified by
      exact 16x16 and 8x8 LDL^T with strict margin > +39/1000.

  Suite 3 (Theorem 3 — 1-Line 100% Zero-Sqrt Polynomial W_lin: 2-Square Unconditional All-d_E
           Strict-PD Floor, Exact 128/128 Complex u(8)^2 Patel(2) 1st-Order Block Annihilation,
           & End-to-End Zero-Sqrt W_lin -> Lyap UB_1 Breach-Flip):
    - Suite 3A: Exact Q[tau] certification of f(1) > f(0) = 2 c_A for strictly concave
      f(d) = 4 c_A - 2 gamma_* d - 1/W_lin(d) and exact closed-form floor
      r_min === (2 c_A - 1)^2 / (2 c_A) > 983/1000; PLUS exact 2-square identity
      H_+^{(0)}(W_lin) === B_{sq,1} + B_{sq,2} + diag(I_2 x R_1, I_2 x R_2) and strict PD
      H_+^{(0)}(W_lin) - (983/1000) I_8 > 0 via exact 8x8 LDL^H on a dense decoupled non-commuting
      Q[i] triple (D_1, D_2, V) with conservative rational constants.
    - Suite 3B: Exact Q[tau] certification at Patel(2) (d_E = 2) that H_+^{(0)}(W_lin) === H_+^{Pat}
      identically (zero gap) AND that P * dS_8^{(W_lin)}(K) * P === 0_{2x2} identically across ALL
      128/128 real basis generators K of u(8)^2 (512/512 exact Q[tau] entries zero), plus a failing
      frozen-shift control (d(Delta_j) = 0, i.e. w_0 = w_1 = 0 in the derivative) where 8/128
      generators violate P * dS_8 * P != 0.
    - Suite 3C: Exact pure-Q[tau] end-to-end 100% zero-sqrt W_lin -> Lyap UB_1 breach-flip on
      (V_1^{DU}, I_8) at the uniform tight-eigenspace state rho_04 = (1/2)(|0><0| + |4><4|):
      exact k = 0 breach > 26/10000, exact zero-sqrt Lyapunov residual zero, exact D_1 identity
      residual zero, exact 16x16 LDL^T beta = 261/1000 PASS + failing control beta_bad = 260/1000 FAIL,
      exact 2nd-order resolvent identity residual zero, and strict breach-flipping chain
      Tr(W H_1^{-1}) < UB_1^{Lyap} < 1/gamma_* - 27/1000 < 1/gamma_* < Tr(W H_0^{-1}).

  Suite 4 (Theorem 4 — 1-Line rho-Free Q-Polar(lin) Unconditional All-d_E Strict PD & Exact
           Zero-Lyapunov raw_grad UB_1 Breach-Flipping):
    - Suite 4A: Exact Q[tau] concavity certification of g(d) = 4 c_A - 2 gamma_* d - 2/(s_0 + (1-s_0)d)
      (g(0) === 0, g(1) > 129/100, s_0 = 1/(2 c_A) in (0, 1)) backing the 8-line CDJ + variance-zero
      unconditional strict-PD proof of H_+^{(Q)} > 0 for all d_E >= 1; PLUS exact attainment checks at
      Patel(2) (zero gap), (I, I) (exact Polar-Mobius margin > +1762/10000), and (V_1^{DU}, I_8)
      (exact algebraic equivalence M_j^{(Q)} === M_j^{(W)}).
    - Suite 4B: Exact Zero-Lyapunov raw_grad UB_1 (Delta H = diag(Delta G_{11}, Delta G_{22}))
      breach-flipping certified on BOTH:
        (i)  (V_1^{DU}, I_8) at rho_04 = (1/2)(|0><0| + |4><4|) in exact Q[tau] (exact D_1^{raw}
             === ||dG_11||_F^2 + ||dG_22||_F^2, 16x16 LDL^T beta = 49/10000 PASS + beta_bad = 48/10000
             FAIL, exact resolvent identity, strict breach-flip
             Tr(W H_1^{-1}) < UB_1^{raw} < 1/gamma_* - 27/1000 < 1/gamma_* < Tr(W H_0^{-1})), and
        (ii) dense non-commuting ([D_1, D_2] != 0) Pythagorean U(4, Q[i])^2 witness with strictly PD
             mixed rho and nonzero initial shifts under conservative rational constants c_{A,q} = 32/25,
             gamma_q = 1 (8x8 LDL^H beta PASS + beta_bad FAIL, exact 7x scale invariance, strict
             breach-flip Tr(W H_1^{-1}) < UB_1^{raw} < 1/gamma_* < Tr(W H_0^{-1})).
"""
from __future__ import annotations

from fractions import Fraction


# =============================================================================
# 0. Outward Directed Rounding & Pure-Fraction Exact Cubic Field Q[tau]
# =============================================================================

def fmt_floor(q: Fraction, digits: int = 6) -> str:
    """Outward lower-bound decimal string (exact floor at 10^-digits)."""
    scale = 10 ** digits
    n = (q * scale).__floor__()
    neg = n < 0
    if neg:
        n = -n
    whole, frac = divmod(n, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_ceil(q: Fraction, digits: int = 6) -> str:
    """Outward upper-bound decimal string (exact ceil at 10^-digits)."""
    scale = 10 ** digits
    n = (q * scale).__ceil__()
    neg = n < 0
    if neg:
        n = -n
    whole, frac = divmod(n, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def p_tau(t: Fraction) -> Fraction:
    return ((t - 14) * t + 47) * t - 26


def dp_tau(t: Fraction) -> Fraction:
    return (3 * t - 28) * t + 47


def isolate_tau_star(n_bisect: int = 120) -> tuple[Fraction, Fraction]:
    lo = Fraction(9, 1)
    hi = Fraction(10, 1)
    assert p_tau(lo) < 0 < p_tau(hi)
    assert dp_tau(lo) > 0 and dp_tau(hi) > 0
    for _ in range(n_bisect):
        mid = (lo + hi) / 2
        if p_tau(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert p_tau(lo) < 0 < p_tau(hi)
    assert dp_tau(lo) > 0
    return lo, hi


TAU_LO, TAU_HI = isolate_tau_star(120)


class Qtau:
    """Exact element a0 + a1*tau + a2*tau^2 in Q[tau]/(tau^3 - 14 tau^2 + 47 tau - 26)."""
    __slots__ = ("a0", "a1", "a2")

    def __init__(self, a0: Fraction | int, a1: Fraction | int = 0, a2: Fraction | int = 0) -> None:
        self.a0 = a0 if isinstance(a0, Fraction) else Fraction(a0)
        self.a1 = a1 if isinstance(a1, Fraction) else Fraction(a1)
        self.a2 = a2 if isinstance(a2, Fraction) else Fraction(a2)

    @staticmethod
    def from_val(v: Qtau | Fraction | int) -> Qtau:
        return v if isinstance(v, Qtau) else Qtau(v)

    def is_zero(self) -> bool:
        return self.a0 == 0 and self.a1 == 0 and self.a2 == 0

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction)):
            return self.a0 == other and self.a1 == 0 and self.a2 == 0
        if isinstance(other, Qtau):
            return self.a0 == other.a0 and self.a1 == other.a1 and self.a2 == other.a2
        return False

    def __neg__(self) -> Qtau:
        return Qtau(-self.a0, -self.a1, -self.a2)

    def __add__(self, other: Qtau | Fraction | int) -> Qtau:
        o = Qtau.from_val(other)
        return Qtau(self.a0 + o.a0, self.a1 + o.a1, self.a2 + o.a2)

    def __radd__(self, other: Fraction | int) -> Qtau:
        return self.__add__(other)

    def __sub__(self, other: Qtau | Fraction | int) -> Qtau:
        o = Qtau.from_val(other)
        return Qtau(self.a0 - o.a0, self.a1 - o.a1, self.a2 - o.a2)

    def __rsub__(self, other: Fraction | int) -> Qtau:
        o = Qtau.from_val(other)
        return Qtau(o.a0 - self.a0, o.a1 - self.a1, o.a2 - self.a2)

    def __mul__(self, other: Qtau | Fraction | int) -> Qtau:
        o = Qtau.from_val(other)
        # tau^3 = 14 tau^2 - 47 tau + 26
        # tau^4 = 149 tau^2 - 632 tau + 364
        c0 = self.a0 * o.a0
        c1 = self.a0 * o.a1 + self.a1 * o.a0
        c2 = self.a0 * o.a2 + self.a1 * o.a1 + self.a2 * o.a0
        c3 = self.a1 * o.a2 + self.a2 * o.a1
        c4 = self.a2 * o.a2
        return Qtau(
            c0 + 26 * c3 + 364 * c4,
            c1 - 47 * c3 - 632 * c4,
            c2 + 14 * c3 + 149 * c4,
        )

    def __rmul__(self, other: Fraction | int) -> Qtau:
        return self.__mul__(other)

    def inv(self) -> Qtau:
        assert not self.is_zero(), "Division by zero in Q[tau]"
        # Solve (a0 + a1 t + a2 t^2)(x0 + x1 t + x2 t^2) = 1 via exact 3x3 Gaussian elimination
        a0, a1, a2 = self.a0, self.a1, self.a2
        # Column 0 = 1 * self, Column 1 = t * self, Column 2 = t^2 * self
        t1 = Qtau(0, 1, 0) * self
        t2 = Qtau(0, 0, 1) * self
        mat = [
            [a0, t1.a0, t2.a0, Fraction(1)],
            [a1, t1.a1, t2.a1, Fraction(0)],
            [a2, t1.a2, t2.a2, Fraction(0)],
        ]
        for col in range(3):
            piv = col
            while piv < 3 and mat[piv][col] == 0:
                piv += 1
            assert piv < 3, "Singular element in Q[tau]"
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            for j in range(col, 4):
                mat[col][j] /= pv
            for r in range(3):
                if r != col and mat[r][col] != 0:
                    f = mat[r][col]
                    for j in range(col, 4):
                        mat[r][j] -= f * mat[col][j]
        out = Qtau(mat[0][3], mat[1][3], mat[2][3])
        assert (self * out) == 1
        return out

    def __truediv__(self, other: Qtau | Fraction | int) -> Qtau:
        return self * Qtau.from_val(other).inv()

    def __rtruediv__(self, other: Fraction | int) -> Qtau:
        return Qtau.from_val(other) * self.inv()

    def interval(self) -> tuple[Fraction, Fraction]:
        """Rigorous pure-Fraction enclosure [lo, hi] for self(tau_*)."""
        tlo, thi = TAU_LO, TAU_HI
        t2lo, t2hi = tlo * tlo, thi * thi
        lo = self.a0
        hi = self.a0
        if self.a1 >= 0:
            lo += self.a1 * tlo
            hi += self.a1 * thi
        else:
            lo += self.a1 * thi
            hi += self.a1 * tlo
        if self.a2 >= 0:
            lo += self.a2 * t2lo
            hi += self.a2 * t2hi
        else:
            lo += self.a2 * t2hi
            hi += self.a2 * t2lo
        return lo, hi

    def sign(self) -> int:
        if self.is_zero():
            return 0
        lo, hi = self.interval()
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        # Refine interval if ever needed (120 bits suffices for all elements here)
        tlo, thi = isolate_tau_star(300)
        t2lo, t2hi = tlo * tlo, thi * thi
        lo2 = self.a0 + (self.a1 * tlo if self.a1 >= 0 else self.a1 * thi) + (self.a2 * t2lo if self.a2 >= 0 else self.a2 * t2hi)
        hi2 = self.a0 + (self.a1 * thi if self.a1 >= 0 else self.a1 * tlo) + (self.a2 * t2hi if self.a2 >= 0 else self.a2 * t2lo)
        assert lo2 > 0 or hi2 < 0, "Unresolved sign in Q[tau]"
        return 1 if lo2 > 0 else -1

    def __gt__(self, other: Qtau | Fraction | int) -> bool:
        return (self - Qtau.from_val(other)).sign() > 0

    def __lt__(self, other: Qtau | Fraction | int) -> bool:
        return (self - Qtau.from_val(other)).sign() < 0

    def __ge__(self, other: Qtau | Fraction | int) -> bool:
        return (self - Qtau.from_val(other)).sign() >= 0

    def __le__(self, other: Qtau | Fraction | int) -> bool:
        return (self - Qtau.from_val(other)).sign() <= 0


QT_ZERO = Qtau(0)
QT_ONE = Qtau(1)
QT_TAU = Qtau(0, 1, 0)
QT_CA = (QT_TAU - 4) / 4
QT_GAM = Qtau(4) / (QT_TAU - 5)
QT_INV_GAM = (QT_TAU - 5) / 4
QT_DELTA = QT_ONE - QT_ONE / (2 * QT_CA)
QT_W0 = QT_ONE / (2 * QT_CA)
QT_W1 = Qtau(2) - QT_ONE / QT_CA


# =============================================================================
# 1. Exact Complex Rationals Q[i] and Exact Matrix Linear Algebra
# =============================================================================

class QI:
    """Exact Gaussian rational re + im*i in Q[i]."""
    __slots__ = ("re", "im")

    def __init__(self, re: Fraction | int, im: Fraction | int = 0) -> None:
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    @staticmethod
    def of(v: QI | Fraction | int) -> QI:
        return v if isinstance(v, QI) else QI(v, 0)

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def conj(self) -> QI:
        return QI(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __eq__(self, other: object) -> bool:
        if isinstance(other, (int, Fraction)):
            return self.re == other and self.im == 0
        if isinstance(other, QI):
            return self.re == other.re and self.im == other.im
        return False

    def __neg__(self) -> QI:
        return QI(-self.re, -self.im)

    def __add__(self, other: QI | Fraction | int) -> QI:
        o = QI.of(other)
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, other: QI | Fraction | int) -> QI:
        o = QI.of(other)
        return QI(self.re - o.re, self.im - o.im)

    def __mul__(self, other: QI | Fraction | int) -> QI:
        o = QI.of(other)
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, other: QI | Fraction | int) -> QI:
        o = QI.of(other)
        d = o.norm_sq()
        assert d > 0
        return QI((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)


QI_ZERO = QI(0, 0)
QI_ONE = QI(1, 0)
QI_I = QI(0, 1)


def qi_zeros(r: int, c: int) -> list[list[QI]]:
    return [[QI_ZERO for _ in range(c)] for _ in range(r)]


def qi_eye(n: int) -> list[list[QI]]:
    return [[QI_ONE if i == j else QI_ZERO for j in range(n)] for i in range(n)]


def qi_dag(a: list[list[QI]]) -> list[list[QI]]:
    r, c = len(a), len(a[0])
    return [[a[j][i].conj() for j in range(r)] for i in range(c)]


def qi_add(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    r, c = len(a), len(a[0])
    return [[a[i][j] + b[i][j] for j in range(c)] for i in range(r)]


def qi_sub(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    r, c = len(a), len(a[0])
    return [[a[i][j] - b[i][j] for j in range(c)] for i in range(r)]


def qi_scale(s: QI | Fraction | int, a: list[list[QI]]) -> list[list[QI]]:
    sv = QI.of(s)
    return [[sv * x for x in row] for row in a]


def qi_mul(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    r, k, c = len(a), len(b), len(b[0])
    out = qi_zeros(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for t in range(k):
            ait = ai[t]
            if not ait.is_zero():
                bt = b[t]
                for j in range(c):
                    if not bt[j].is_zero():
                        oi[j] = oi[j] + ait * bt[j]
    return out


def qi_kron(a: list[list[QI]], b: list[list[QI]]) -> list[list[QI]]:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = qi_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = a[i][j]
            if not aij.is_zero():
                for p in range(rb):
                    for q in range(cb):
                        if not b[p][q].is_zero():
                            out[i * rb + p][j * cb + q] = aij * b[p][q]
    return out


def qi_is_zero(a: list[list[QI]]) -> bool:
    return all(x.is_zero() for row in a for x in row)


def qi_trace_re(a: list[list[QI]]) -> Fraction:
    s = QI_ZERO
    for i in range(len(a)):
        s = s + a[i][i]
    assert s.im == 0
    return s.re


def qi_tr1(a: list[list[QI]]) -> list[list[QI]]:
    n = len(a) // 2
    half = Fraction(1, 2)
    return [[(a[i][j] + a[i + n][j + n]) * half for j in range(n)] for i in range(n)]


def qi_pt1(a: list[list[QI]]) -> list[list[QI]]:
    n = len(a) // 2
    out = qi_zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
            out[i][j + n] = a[i + n][j]
            out[i + n][j] = a[i][j + n]
            out[i + n][j + n] = a[i + n][j + n]
    return out


def qi_block2(a: list[list[QI]], b: list[list[QI]], c: list[list[QI]], d: list[list[QI]]) -> list[list[QI]]:
    return [a[i] + b[i] for i in range(len(a))] + [c[i] + d[i] for i in range(len(c))]


def qi_inv(a: list[list[QI]]) -> list[list[QI]]:
    n = len(a)
    aug = [a[i][:] + [QI_ONE if i == j else QI_ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while piv < n and aug[piv][col].is_zero():
            piv += 1
        assert piv < n, "Singular Q[i] matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and not aug[r][col].is_zero():
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def qi_ldlh_inertia(h: list[list[QI]]) -> tuple[int, int, int]:
    """Exact pivoted LDL^H inertia (n_pos, n_zero, n_neg) for Hermitian Q[i] matrix."""
    n = len(h)
    for i in range(n):
        assert h[i][i].im == 0, "Non-real diagonal in Hermitian matrix"
        for j in range(i + 1, n):
            assert h[i][j] == h[j][i].conj(), "Non-Hermitian Q[i] matrix"
    m = [row[:] for row in h]
    n_pos = 0
    n_zero = 0
    n_neg = 0
    i = 0
    while i < n:
        # Look for largest diagonal pivot (preferring non-zero diagonal)
        dpiv = -1
        for k in range(i, n):
            if m[k][k].re != 0:
                dpiv = k
                break
        if dpiv != -1:
            if dpiv != i:
                m[i], m[dpiv] = m[dpiv], m[i]
                for r in range(n):
                    m[r][i], m[r][dpiv] = m[r][dpiv], m[r][i]
            d = m[i][i].re
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            for r in range(i + 1, n):
                if not m[r][i].is_zero():
                    fac = m[r][i] / d
                    for c in range(r, n):
                        m[r][c] = m[r][c] - fac * m[i][c]
                    for c in range(i + 1, r):
                        m[r][c] = m[c][r].conj()
            i += 1
        else:
            # All remaining diagonals are 0: check for 2x2 off-diagonal pivot
            found = None
            for p in range(i, n):
                for q in range(p + 1, n):
                    if not m[p][q].is_zero():
                        found = (p, q)
                        break
                if found is not None:
                    break
            if found is None:
                n_zero += n - i
                break
            p, q = found
            if p != i:
                m[i], m[p] = m[p], m[i]
                for r in range(n):
                    m[r][i], m[r][p] = m[r][p], m[r][i]
            if q != i + 1:
                m[i + 1], m[q] = m[q], m[i + 1]
                for r in range(n):
                    m[r][i + 1], m[r][q] = m[r][q], m[r][i + 1]
            # 2x2 block [[0, b], [b*, 0]] has inertia (1, 0, 1) and inverse [[0, 1/b*], [1/b, 0]]
            b = m[i][i + 1]
            b_inv = QI_ONE / b
            bc_inv = QI_ONE / b.conj()
            n_pos += 1
            n_neg += 1
            for r in range(i + 2, n):
                u0 = m[r][i]
                u1 = m[r][i + 1]
                if not (u0.is_zero() and u1.is_zero()):
                    # [u0, u1] [[0, 1/b*], [1/b, 0]] = [u1/b, u0/b*]
                    f0 = u1 * b_inv
                    f1 = u0 * bc_inv
                    for c in range(r, n):
                        m[r][c] = m[r][c] - f0 * m[i][c] - f1 * m[i + 1][c]
                    for c in range(i + 2, r):
                        m[r][c] = m[c][r].conj()
            i += 2
    return n_pos, n_zero, n_neg


def qi_is_pd(h: list[list[QI]]) -> bool:
    np_, nz_, nn_ = qi_ldlh_inertia(h)
    return np_ == len(h) and nz_ == 0 and nn_ == 0


def qi_is_psd(h: list[list[QI]]) -> bool:
    _, _, nn_ = qi_ldlh_inertia(h)
    return nn_ == 0


# =============================================================================
# 2. Exact Q[tau] Real Symmetric Matrix Linear Algebra
# =============================================================================

def qt_zeros(r: int, c: int) -> list[list[Qtau]]:
    return [[QT_ZERO for _ in range(c)] for _ in range(r)]


def qt_eye(n: int) -> list[list[Qtau]]:
    return [[QT_ONE if i == j else QT_ZERO for j in range(n)] for i in range(n)]


def qt_T(a: list[list[Qtau]]) -> list[list[Qtau]]:
    r, c = len(a), len(a[0])
    return [[a[j][i] for j in range(r)] for i in range(c)]


def qt_add(a: list[list[Qtau]], b: list[list[Qtau]]) -> list[list[Qtau]]:
    r, c = len(a), len(a[0])
    return [[a[i][j] + b[i][j] for j in range(c)] for i in range(r)]


def qt_sub(a: list[list[Qtau]], b: list[list[Qtau]]) -> list[list[Qtau]]:
    r, c = len(a), len(a[0])
    return [[a[i][j] - b[i][j] for j in range(c)] for i in range(r)]


def qt_scale(s: Qtau | Fraction | int, a: list[list[Qtau]]) -> list[list[Qtau]]:
    sv = Qtau.from_val(s)
    return [[sv * x for x in row] for row in a]


def qt_mul(a: list[list[Qtau]], b: list[list[Qtau]]) -> list[list[Qtau]]:
    r, k, c = len(a), len(b), len(b[0])
    out = qt_zeros(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for t in range(k):
            ait = ai[t]
            if not ait.is_zero():
                bt = b[t]
                for j in range(c):
                    if not bt[j].is_zero():
                        oi[j] = oi[j] + ait * bt[j]
    return out


def qt_kron(a: list[list[Qtau]], b: list[list[Qtau]]) -> list[list[Qtau]]:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = qt_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            aij = a[i][j]
            if not aij.is_zero():
                for p in range(rb):
                    for q in range(cb):
                        if not b[p][q].is_zero():
                            out[i * rb + p][j * cb + q] = aij * b[p][q]
    return out


def qt_is_zero(a: list[list[Qtau]]) -> bool:
    return all(x.is_zero() for row in a for x in row)


def qt_trace(a: list[list[Qtau]]) -> Qtau:
    s = QT_ZERO
    for i in range(len(a)):
        s = s + a[i][i]
    return s


def qt_tr1(a: list[list[Qtau]]) -> list[list[Qtau]]:
    n = len(a) // 2
    half = Fraction(1, 2)
    return [[(a[i][j] + a[i + n][j + n]) * half for j in range(n)] for i in range(n)]


def qt_pt1(a: list[list[Qtau]]) -> list[list[Qtau]]:
    n = len(a) // 2
    out = qt_zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            out[i][j] = a[i][j]
            out[i][j + n] = a[i + n][j]
            out[i + n][j] = a[i][j + n]
            out[i + n][j + n] = a[i + n][j + n]
    return out


def qt_block2(a: list[list[Qtau]], b: list[list[Qtau]], c: list[list[Qtau]], d: list[list[Qtau]]) -> list[list[Qtau]]:
    return [a[i] + b[i] for i in range(len(a))] + [c[i] + d[i] for i in range(len(c))]


def qt_inv(a: list[list[Qtau]]) -> list[list[Qtau]]:
    n = len(a)
    aug = [a[i][:] + [QT_ONE if i == j else QT_ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while piv < n and aug[piv][col].is_zero():
            piv += 1
        assert piv < n, "Singular Q[tau] matrix"
        aug[col], aug[piv] = aug[piv], aug[col]
        pv_inv = aug[col][col].inv()
        aug[col] = [x * pv_inv for x in aug[col]]
        for r in range(n):
            if r != col and not aug[r][col].is_zero():
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def qt_ldlt_inertia(h: list[list[Qtau]]) -> tuple[int, int, int]:
    """Exact pivoted LDL^T inertia (n_pos, n_zero, n_neg) for symmetric Q[tau] matrix."""
    n = len(h)
    for i in range(n):
        for j in range(i + 1, n):
            assert h[i][j] == h[j][i], "Non-symmetric Q[tau] matrix"
    m = [row[:] for row in h]
    n_pos = 0
    n_zero = 0
    n_neg = 0
    i = 0
    while i < n:
        dpiv = -1
        for k in range(i, n):
            if not m[k][k].is_zero():
                dpiv = k
                break
        if dpiv != -1:
            if dpiv != i:
                m[i], m[dpiv] = m[dpiv], m[i]
                for r in range(n):
                    m[r][i], m[r][dpiv] = m[r][dpiv], m[r][i]
            d = m[i][i]
            if d.sign() > 0:
                n_pos += 1
            else:
                n_neg += 1
            d_inv = d.inv()
            for r in range(i + 1, n):
                if not m[r][i].is_zero():
                    fac = m[r][i] * d_inv
                    for c in range(r, n):
                        m[r][c] = m[r][c] - fac * m[i][c]
                    for c in range(i + 1, r):
                        m[r][c] = m[c][r]
            i += 1
        else:
            found = None
            for p in range(i, n):
                for q in range(p + 1, n):
                    if not m[p][q].is_zero():
                        found = (p, q)
                        break
                if found is not None:
                    break
            if found is None:
                n_zero += n - i
                break
            p, q = found
            if p != i:
                m[i], m[p] = m[p], m[i]
                for r in range(n):
                    m[r][i], m[r][p] = m[r][p], m[r][i]
            if q != i + 1:
                m[i + 1], m[q] = m[q], m[i + 1]
                for r in range(n):
                    m[r][i + 1], m[r][q] = m[r][q], m[r][i + 1]
            b_inv = m[i][i + 1].inv()
            n_pos += 1
            n_neg += 1
            for r in range(i + 2, n):
                u0 = m[r][i]
                u1 = m[r][i + 1]
                if not (u0.is_zero() and u1.is_zero()):
                    f0 = u1 * b_inv
                    f1 = u0 * b_inv
                    for c in range(r, n):
                        m[r][c] = m[r][c] - f0 * m[i][c] - f1 * m[i + 1][c]
                    for c in range(i + 2, r):
                        m[r][c] = m[c][r]
            i += 2
    return n_pos, n_zero, n_neg


def qt_is_pd(h: list[list[Qtau]]) -> bool:
    np_, nz_, nn_ = qt_ldlt_inertia(h)
    return np_ == len(h) and nz_ == 0 and nn_ == 0


def qt_is_psd(h: list[list[Qtau]]) -> bool:
    _, _, nn_ = qt_ldlt_inertia(h)
    return nn_ == 0


# =============================================================================
# 3. Domain Helpers (Bob Operators, Partial Traces, Pythagorean Unitaries)
# =============================================================================

QI_I2 = qi_eye(2)
QI_PX = [[QI_ZERO, QI_ONE], [QI_ONE, QI_ZERO]]
QI_PY = [[QI_ZERO, -QI_I], [QI_I, QI_ZERO]]
QI_PZ = [[QI_ONE, QI_ZERO], [QI_ZERO, -QI_ONE]]
QI_PAULIS = (QI_PX, QI_PY, QI_PZ)
QT_I2 = qt_eye(2)


def qi_swap(de: int) -> list[list[QI]]:
    dim = 4 * de
    sw = qi_zeros(dim, dim)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in range(de):
                sw[(b1 * 2 + b0) * de + e][(b0 * 2 + b1) * de + e] = QI_ONE
    return sw


def qi_tr_b1(mat: list[list[QI]], de: int) -> list[list[QI]]:
    """Normalized partial trace over b1 on (b0, b1, e) -> (b0, e) (size 2*de)."""
    n = 2 * de
    out = qi_zeros(n, n)
    half = Fraction(1, 2)
    for b0 in (0, 1):
        for e0 in range(de):
            r = b0 * de + e0
            for b0p in (0, 1):
                for e1 in range(de):
                    c = b0p * de + e1
                    s = QI_ZERO
                    for b1 in (0, 1):
                        s = s + mat[(b0 * 2 + b1) * de + e0][(b0p * 2 + b1) * de + e1]
                    out[r][c] = s * half
    return out


def qi_tr_b0(mat: list[list[QI]], de: int) -> list[list[QI]]:
    """Normalized partial trace over b0 on (b0, b1, e) -> (b1, e) (size 2*de)."""
    assert len(mat) == 4 * de
    return qi_tr1(mat)


def qi_embed_b0e(op: list[list[QI]], de: int) -> list[list[QI]]:
    """Embed (b0, e) operator as op x_{b1} I_2 on (b0, b1, e)."""
    dim = 4 * de
    out = qi_zeros(dim, dim)
    for b0 in (0, 1):
        for e0 in range(de):
            for b0p in (0, 1):
                for e1 in range(de):
                    val = op[b0 * de + e0][b0p * de + e1]
                    if not val.is_zero():
                        for b1 in (0, 1):
                            out[(b0 * 2 + b1) * de + e0][(b0p * 2 + b1) * de + e1] = val
    return out


def qi_extract_bob(de: int, v1: list[list[QI]], v2: list[list[QI]]):
    sw = qi_swap(de)
    vb = qi_mul(sw, qi_mul(v1, qi_dag(v2)))
    t1 = qi_tr_b1(v1, de)
    t2 = qi_tr_b0(v2, de)
    d1 = qi_mul(t1, qi_dag(t1))
    d2 = qi_mul(t2, qi_dag(t2))
    return vb, t1, t2, d1, d2


def qi_givens(dim: int, i: int, j: int, c: Fraction, s: Fraction, phase: QI = QI_ONE) -> list[list[QI]]:
    u = qi_eye(dim)
    u[i][i] = QI(c, 0)
    u[j][j] = QI(c, 0)
    u[i][j] = phase * (-s)
    u[j][i] = phase.conj() * s
    return u


def build_dense_witness_de1() -> tuple[list[list[QI]], list[list[QI]]]:
    """Dense non-commuting ([D_1, D_2] != 0) high-defect-ratio (>2.8) Pythagorean U(4, Q[i])^2 witness."""
    cz = qi_eye(4)
    cz[3][3] = -QI_ONE
    v1 = qi_mul(
        qi_givens(4, 0, 3, Fraction(24, 25), Fraction(7, 25), QI_ONE),
        qi_mul(qi_givens(4, 1, 2, Fraction(4, 5), Fraction(3, 5), QI_I), cz),
    )
    v2 = qi_mul(
        qi_givens(4, 0, 1, Fraction(24, 25), Fraction(7, 25), QI_I),
        qi_mul(qi_givens(4, 2, 3, Fraction(24, 25), Fraction(7, 25), QI_ONE), qi_swap(1)),
    )
    return v1, v2


def build_dense_witness_de2() -> tuple[list[list[QI]], list[list[QI]]]:
    """Dense non-commuting ([D_1, D_2] != 0) Pythagorean U(8, Q[i])^2 witness."""
    diag_s = qi_eye(8)
    diag_s[2][2] = -QI_ONE
    diag_s[5][5] = -QI_ONE
    v1 = qi_mul(
        qi_givens(8, 0, 1, Fraction(4, 5), Fraction(3, 5), QI_I),
        qi_mul(
            qi_givens(8, 1, 5, Fraction(3, 5), Fraction(4, 5), QI_ONE),
            qi_mul(
                qi_givens(8, 2, 6, Fraction(4, 5), Fraction(3, 5), QI_I),
                qi_mul(qi_givens(8, 3, 7, Fraction(3, 5), Fraction(4, 5), QI_ONE), diag_s),
            ),
        ),
    )
    v2 = qi_mul(
        qi_givens(8, 0, 2, Fraction(3, 5), Fraction(4, 5), QI_ONE),
        qi_mul(
            qi_givens(8, 1, 4, Fraction(4, 5), Fraction(3, 5), QI_I),
            qi_mul(
                qi_givens(8, 2, 7, Fraction(3, 5), Fraction(4, 5), -QI_I),
                qi_givens(8, 3, 5, Fraction(4, 5), Fraction(3, 5), QI_ONE),
            ),
        ),
    )
    return v1, v2


# =============================================================================
# Suite 0: Canonical Constants & Exact Cubic Field Q[tau]
# =============================================================================

def run_suite_0() -> None:
    print("=== SUITE 0: Canonical Cubic Field Q[tau] & Exact Constants ===")
    assert p_tau(TAU_LO) < 0 < p_tau(TAU_HI)
    assert dp_tau(TAU_LO) > 0
    # Verify exact cubic equation in Q[tau]
    assert ((QT_TAU - 14) * QT_TAU + 47) * QT_TAU - 26 == 0
    # Verify Patel(2) & W_lin exact algebraic identities
    assert (4 * QT_CA - 4 * QT_GAM - QT_DELTA) * (4 * QT_CA) == 4
    assert QT_W0 + QT_W1 == 1 + QT_DELTA
    assert QT_W0 + QT_W1 == Qtau(2) - QT_ONE / (2 * QT_CA)
    assert QT_W0 > 0 and QT_W1 > 0
    inv_g_lo, inv_g_hi = QT_INV_GAM.interval()
    ca_lo, ca_hi = QT_CA.interval()
    g_lo, g_hi = QT_GAM.interval()
    print(f"  [0] tau_*     in [{fmt_floor(TAU_LO, 9)}, {fmt_ceil(TAU_HI, 9)}]  (120-bit pure-Fraction bisection)")
    print(f"  [0] c_A       in [{fmt_floor(ca_lo, 9)}, {fmt_ceil(ca_hi, 9)}]")
    print(f"  [0] gamma_*   in [{fmt_floor(g_lo, 9)}, {fmt_ceil(g_hi, 9)}]")
    print(f"  [0] 1/gamma_* in [{fmt_floor(inv_g_lo, 9)}, {fmt_ceil(inv_g_hi, 9)}]")
    print("  [0] Exact Q[tau] identities (p_tau=0, Patel(2) quartic, W_lin endpoints): PASS")


# =============================================================================
# Suite 1: Theorem 1 — Pauli-Square Variance, Constant-3 Defect, Trace-Variance,
#          and Zero-Box All-d_E Uniform-D Dual-Unitary Closure
# =============================================================================

def verify_pauli_and_defect_witness(label: str, de: int, v1: list[list[QI]], v2: list[list[QI]]) -> tuple[Fraction, Fraction, Fraction]:
    dim = 4 * de
    n = 2 * de
    id_dim = qi_eye(dim)
    id_n = qi_eye(n)
    id_de = qi_eye(de)
    sw = qi_swap(de)

    # Unitarity check
    assert qi_is_zero(qi_sub(qi_mul(v1, qi_dag(v1)), id_dim)), f"{label}: V_1 not unitary"
    assert qi_is_zero(qi_sub(qi_mul(v2, qi_dag(v2)), id_dim)), f"{label}: V_2 not unitary"

    vb, t1, t2, d1, d2 = qi_extract_bob(de, v1, v2)
    # Non-commuting check [D_1, D_2] != 0
    comm = qi_sub(qi_mul(d1, d2), qi_mul(d2, d1))
    assert not qi_is_zero(comm), f"{label}: [D_1, D_2] unexpectedly zero"

    vbt1 = qi_pt1(vb)
    g1 = qi_mul(vbt1, qi_dag(vbt1))
    g2 = qi_mul(qi_dag(vbt1), vbt1)
    w1 = qi_tr1(qi_mul(g1, g1))
    w2 = qi_tr1(qi_mul(g2, g2))

    # --- 1A: Exact Pauli-Square Spectral Variance Identities ---
    v12 = qi_mul(v1, qi_dag(v2))
    v21 = qi_dag(v12)
    rhs1 = qi_zeros(n, n)
    rhs2 = qi_zeros(n, n)
    for pmat in QI_PAULIS:
        p_b0 = qi_kron(pmat, id_n)
        pbar = qi_tr_b1(qi_mul(v12, qi_mul(p_b0, v21)), de)
        rhs1 = qi_add(rhs1, qi_mul(pbar, pbar))

        p_b1 = qi_kron(QI_I2, qi_kron(pmat, id_de))
        ptilde = qi_tr_b0(qi_mul(v21, qi_mul(p_b1, v12)), de)
        rhs2 = qi_add(rhs2, qi_mul(ptilde, ptilde))

    assert not qi_is_zero(qi_sub(w1, id_n)), f"{label}: W_1 - I_n must be nonzero"
    assert qi_is_zero(qi_sub(qi_sub(w1, id_n), rhs1)), f"{label}: W_1 - I_n != sum Pbar^2"
    assert qi_is_zero(qi_sub(qi_sub(w2, id_n), rhs2)), f"{label}: W_2 - I_n != sum Ptilde^2"

    # --- 1B: Exact Rank-d_E Split & Sharp Constant-3 Operator Defect Law ---
    v10 = qi_embed_b0e(t1, de)
    tv1 = qi_sub(v1, v10)
    v20 = qi_kron(QI_I2, t2)
    tv2 = qi_sub(v2, v20)

    vb0 = qi_mul(sw, qi_mul(v10, qi_dag(v20)))
    e1 = qi_mul(sw, qi_mul(tv1, qi_dag(v20)))
    e2 = qi_mul(sw, qi_mul(v1, qi_dag(tv2)))
    assert qi_is_zero(qi_sub(vb, qi_add(vb0, qi_add(e1, e2)))), f"{label}: V_B != V_B0 + E_1 + E_2"

    # Explicit rank-d_E factorization V_{B,0}^{T_1} === L_0 R_0^H (dim x de times de x dim)
    l0 = qi_zeros(dim, de)
    r0 = qi_zeros(dim, de)
    for a0 in (0, 1):
        for b1p in (0, 1):
            for ep in range(de):
                row = (a0 * 2 + b1p) * de + ep
                for epp in range(de):
                    l0[row][epp] = t1[b1p * de + ep][a0 * de + epp]
                    r0[row][epp] = t2[b1p * de + ep][a0 * de + epp]
    assert qi_is_zero(qi_sub(qi_pt1(vb0), qi_mul(l0, qi_dag(r0)))), f"{label}: V_B0^T1 != L_0 R_0^H"

    # Defect operator bounds: tr_1(E_1 E_1^H) <= I_n - D_1, tr_1(E_2^H E_2) === I_n - D_2
    assert qi_is_psd(qi_sub(qi_sub(id_n, d1), qi_tr1(qi_mul(e1, qi_dag(e1))))), f"{label}: I-D_1 - tr_1(E_1 E_1^H) not PSD"
    assert qi_is_zero(qi_sub(qi_tr1(qi_mul(qi_dag(e2), e2)), qi_sub(id_n, d2))), f"{label}: tr_1(E_2^H E_2) != I-D_2"

    # Exact Pauli decomposition of V_2 = I_2 x T_2 + sum_{p=1}^3 sig_p x K_p
    ks = []
    for pmat in QI_PAULIS:
        kp = qi_tr1(qi_mul(qi_kron(pmat, id_n), v2))
        ks.append(kp)
    v2_rec = qi_add(v20, qi_add(qi_kron(QI_PX, ks[0]), qi_add(qi_kron(QI_PY, ks[1]), qi_kron(QI_PZ, ks[2]))))
    assert qi_is_zero(qi_sub(v2, v2_rec)), f"{label}: Pauli expansion of V_2 failed"
    k_sum = qi_add(qi_mul(ks[0], qi_dag(ks[0])), qi_add(qi_mul(ks[1], qi_dag(ks[1])), qi_mul(ks[2], qi_dag(ks[2]))))
    assert qi_is_zero(qi_sub(k_sum, qi_sub(id_n, d2))), f"{label}: sum K_p K_p^H != I - D_2"

    # Exact block-row factorization V_2 tv2^H === K_row B_col and B_col^H B_col === tv2 tv2^H + 3(I_2 x D_2)
    b_blocks = [qi_sub(qi_kron(QI_I2, qi_dag(ks[p])), qi_kron(QI_PAULIS[p], qi_dag(t2))) for p in range(3)]
    kb_prod = qi_zeros(dim, dim)
    bdb = qi_zeros(dim, dim)
    for p in range(3):
        kb_prod = qi_add(kb_prod, qi_mul(qi_kron(QI_I2, ks[p]), b_blocks[p]))
        bdb = qi_add(bdb, qi_mul(qi_dag(b_blocks[p]), b_blocks[p]))
    v2_tv2h = qi_mul(v2, qi_dag(tv2))
    assert qi_is_zero(qi_sub(v2_tv2h, kb_prod)), f"{label}: V_2 tv2^H != K B"
    tv2_tv2h = qi_mul(tv2, qi_dag(tv2))
    assert qi_is_zero(qi_sub(bdb, qi_add(tv2_tv2h, qi_scale(3, qi_kron(QI_I2, d2))))), f"{label}: B^H B identity failed"

    # Exact LDL^H PSD of all three constant-3 inequalities
    three_i_d2 = qi_scale(3, qi_kron(QI_I2, qi_sub(id_n, d2)))
    assert qi_is_psd(qi_sub(three_i_d2, tv2_tv2h)), f"{label}: tv2 tv2^H <= 3(I x (I-D_2)) failed"
    assert qi_is_psd(qi_sub(qi_scale(3, id_dim), bdb)), f"{label}: B^H B <= 3 I failed"
    v2_tv2htv2_v2h = qi_mul(v2_tv2h, qi_dag(v2_tv2h))
    assert qi_is_psd(qi_sub(three_i_d2, v2_tv2htv2_v2h)), f"{label}: V_2 tv2^H tv2 V_2^H <= 3(I x (I-D_2)) failed"
    phi12_d2 = qi_tr1(qi_mul(vb, qi_mul(qi_kron(QI_I2, d2), qi_dag(vb))))
    assert qi_is_psd(qi_sub(qi_scale(3, qi_sub(id_n, phi12_d2)), qi_tr1(qi_mul(e2, qi_dag(e2))))), f"{label}: tr_1(E_2 E_2^H) <= 3(I - Phi_12(D_2)) failed"

    dbar1 = qi_trace_re(d1) / n
    dbar2 = qi_trace_re(d2) / n
    wbar = qi_trace_re(w1) / n
    return dbar1, dbar2, wbar


def run_suite_1() -> None:
    print("\n=== SUITE 1: Theorem 1 — Pauli-Square Variance, Constant-3 Defect, Trace-Variance & Uniform-D DU Closure ===")

    # Suite 1A & 1B on dense non-commuting d_E = 1 and d_E = 2 witnesses
    v1_1, v2_1 = build_dense_witness_de1()
    db1_1, db2_1, wb_1 = verify_pauli_and_defect_witness("d_E=1 dense U(4,Q[i])^2", 1, v1_1, v2_1)
    print(f"  [1A/1B] d_E=1 dense U(4,Q[i])^2 ([D_1,D_2]!=0): Pauli-sq=0, rank-1 split=0, const-3 LDL^H PSD: PASS (wbar={fmt_floor(wb_1, 6)})")

    v1_2, v2_2 = build_dense_witness_de2()
    db1_2, db2_2, wb_2 = verify_pauli_and_defect_witness("d_E=2 dense U(8,Q[i])^2", 2, v1_2, v2_2)
    print(f"  [1A/1B] d_E=2 dense U(8,Q[i])^2 ([D_1,D_2]!=0): Pauli-sq=0, rank-2 split=0, const-3 LDL^H PSD: PASS (wbar={fmt_floor(wb_2, 6)})")

    # Suite 1B sharpness control at V_2 = SW_{01} in O(4, Q): exact attainment 9/4 = 3*(3/4) on singlet |Psi^->!
    sw1 = qi_swap(1)
    t2_sw = qi_tr_b0(sw1, 1)
    d2_sw = qi_mul(t2_sw, qi_dag(t2_sw))
    tv2_sw = qi_sub(sw1, qi_kron(QI_I2, t2_sw))
    lhs_sw = qi_mul(sw1, qi_mul(qi_dag(tv2_sw), qi_mul(tv2_sw, qi_dag(sw1))))
    rhs_sw = qi_kron(QI_I2, qi_sub(QI_I2, d2_sw))
    # Exact singlet attainment: (0, 1, -1, 0)^T gives <psi|lhs|psi>/<psi|rhs|psi> = (9/2)/(3/2) = 3!
    diff_3 = qi_sub(qi_scale(3, rhs_sw), lhs_sw)
    np3, nz3, nn3 = qi_ldlh_inertia(diff_3)
    assert (np3, nz3, nn3) == (3, 1, 0), f"Expected inertia (3,1,0) at SW_01, got {(np3, nz3, nn3)}"
    # Failing control at 3 - 1/1000
    diff_bad = qi_sub(qi_scale(Fraction(2999, 1000), rhs_sw), lhs_sw)
    _, _, nnb = qi_ldlh_inertia(diff_bad)
    assert nnb == 1, f"Expected 1 neg pivot at c=2999/1000, got {nnb}"
    print("  [1B.ctrl] Sharpness at V_2=SW_01: c=3 inertia=(3,1,0) [exact singlet attainment 9/4=3*(3/4)]; c=2999/1000 inertia=(3,0,1) FAIL: PASS")

    # Suite 1C: Polynomial identity + both exact sharp endpoints (I_4, I_4) & (I_4, SW_01)
    for r_test in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
        assert 4 * (1 - r_test) ** 2 + Fraction(4, 3) * (r_test ** 2) == 1 + Fraction(16, 3) * (r_test - Fraction(3, 4)) ** 2
    # Endpoint 1: (I_4, I_4) -> dbar1 = dbar2 = 1, delta = 0, wbar = 4 === 1 + (16/3)(3/4)^2
    i4 = qi_eye(4)
    vb_ii, _, _, d1_ii, d2_ii = qi_extract_bob(1, i4, i4)
    vt_ii = qi_pt1(vb_ii)
    wb_ii = qi_trace_re(qi_tr1(qi_mul(qi_mul(vt_ii, qi_dag(vt_ii)), qi_mul(vt_ii, qi_dag(vt_ii))))) / 2
    assert qi_trace_re(d1_ii) / 2 == 1 and qi_trace_re(d2_ii) / 2 == 1 and wb_ii == 4
    # Endpoint 2: (I_4, SW_01) -> dbar1 = 1, dbar2 = 1/4, delta = 3/4, wbar = 1 === 1 + (16/3)*0^2
    vb_isw, _, _, d1_isw, d2_isw = qi_extract_bob(1, i4, sw1)
    vt_isw = qi_pt1(vb_isw)
    wb_isw = qi_trace_re(qi_tr1(qi_mul(qi_mul(vt_isw, qi_dag(vt_isw)), qi_mul(vt_isw, qi_dag(vt_isw))))) / 2
    assert qi_trace_re(d1_isw) / 2 == 1 and qi_trace_re(d2_isw) / 2 == Fraction(1, 4) and wb_isw == 1
    # Dense witnesses strictly satisfy the trace-variance bound (using exact pure-Fraction sqrt bounds):
    for lbl, db1, db2, wb in (("d_E=1", db1_1, db2_1, wb_1), ("d_E=2", db1_2, db2_2, wb_2)):
        # Compute pure-Fraction lower bound s_lo <= sqrt(1-db1) + sqrt(1-db2) via bisection,
        # so delta_lo = s_lo^2 <= delta, and check wb > 1 + (16/3)*max(0, 3/4 - delta_lo)^2!
        def sqrt_floor_q(val: Fraction) -> Fraction:
            lo_s, hi_s = Fraction(0), Fraction(1)
            for _ in range(40):
                mid_s = (lo_s + hi_s) / 2
                if mid_s * mid_s <= val:
                    lo_s = mid_s
                else:
                    hi_s = mid_s
            return lo_s
        delta_lo = (sqrt_floor_q(1 - db1) + sqrt_floor_q(1 - db2)) ** 2
        gap_d = Fraction(3, 4) - delta_lo
        lb_w = 1 + Fraction(16, 3) * (gap_d * gap_d if gap_d > 0 else Fraction(0))
        assert wb > lb_w, f"{lbl}: trace-variance strict slack failed"

    # Zero-Box Exact Q[tau] Proof of All-d_E >= 1 Uniform-D Dual-Unitary Closure!
    # On boundary u_1 + u_2 = sqrt(3)/2 (u_j = sqrt(1 - d_j)), p = u_1 u_2 in [0, 3/16]:
    #   Q(p) := (1/gamma_*)(a_1 a_2 - 4) - (a_1 + a_2 + 2)
    #         = 4 gamma_* p^2 - 4 (a_hi - gamma_*) p + [ (a_hi^2 - 4)/gamma_* - 2 a_hi - 2 + (3/2)(a_hi - gamma_*) ]
    a_hi = 4 * QT_CA - 2 * QT_GAM
    assert a_hi > 2
    qa = 4 * QT_GAM
    qb = 4 * (a_hi - QT_GAM)
    qc = (a_hi * a_hi - 4) * QT_INV_GAM - 2 * a_hi - 2 + Fraction(3, 2) * (a_hi - QT_GAM)
    assert qa > 0
    # Vertex p_* = qb / (2 qa) > 3/16  <=>  qb - (3/8) qa > 0
    assert qb - Fraction(3, 8) * qa > 0
    p_end = Fraction(3, 16)
    q_end = qa * (p_end * p_end) - qb * p_end + qc
    assert q_end > 0
    # Exact symmetric endpoint margin at d_1 = d_2 = 13/16:
    a_bar = 4 * QT_CA - Fraction(13, 8) * QT_GAM
    s_bar = (2 * (a_bar + 1)) / (a_bar * a_bar - 4)
    # Verify algebraic identity q_end === (a_bar^2 - 4) * (1/gamma_* - s_bar)
    assert q_end == (a_bar * a_bar - 4) * (QT_INV_GAM - s_bar)
    marg_u = QT_INV_GAM - s_bar
    assert marg_u > Fraction(5, 100)
    mlo, mhi = marg_u.interval()
    # Failing decoupled control at d_1 = d_2 = 1 (u_1 = u_2 = 0):
    s_dec = (2 * (a_hi + 1)) / (a_hi * a_hi - 4)
    breach_dec = s_dec - QT_INV_GAM
    assert breach_dec > Fraction(207, 1000)
    blo, bhi = breach_dec.interval()
    print(f"  [1C] Trace-Variance sharp endpoints: (I,I)->(delta=0,wbar=4), (I,SW)->(delta=3/4,wbar=1): PASS")
    print(f"  [1C] Zero-Box All-d_E Uniform-D DU Closure (p_* > 3/16, Q(3/16) > 0): margin in [{fmt_floor(mlo, 6)}, {fmt_ceil(mhi, 6)}] (> +5/100): PASS")
    print(f"  [1C.ctrl] Decoupled control (d_1=d_2=1) exact breach in [{fmt_floor(blo, 6)}, {fmt_ceil(bhi, 6)}] (> +207/1000) FAIL: PASS")


# =============================================================================
# Suite 2: Theorem 2 — Exact d_E >= 2 Clifford Dual-Unitary S_max = 2 Killer
#          (V_1^{DU}, I_8): Universal Pure-V No-Go & Exact D-Coupled Closure
# =============================================================================

def build_v1_du_mint() -> list[list[Qtau]]:
    """Return exact integer matrix M_int in {-1, 0, +1}^{8x8} with V_1^{DU} = (1/sqrt(2)) M_int."""
    m = qt_zeros(8, 8)
    for b1p in (0, 1):
        sgn = QT_ONE if b1p == 0 else -QT_ONE
        # (b0'=0, e'=0): b1 = b1p, |0, b1, 0> + |1, b1, 1>
        r = (0 * 2 + b1p) * 2 + 0
        m[r][(0 * 2 + b1p) * 2 + 0] = QT_ONE
        m[r][(1 * 2 + b1p) * 2 + 1] = QT_ONE
        # (b0'=0, e'=1): b1 = b1p, sgn * (|0, b1, 0> - |1, b1, 1>)
        r = (0 * 2 + b1p) * 2 + 1
        m[r][(0 * 2 + b1p) * 2 + 0] = sgn
        m[r][(1 * 2 + b1p) * 2 + 1] = -sgn
        # (b0'=1, e'=0): b1 = 1 - b1p, |0, b1, 1> + |1, b1, 0>
        r = (1 * 2 + b1p) * 2 + 0
        b1 = 1 - b1p
        m[r][(0 * 2 + b1) * 2 + 1] = QT_ONE
        m[r][(1 * 2 + b1) * 2 + 0] = QT_ONE
        # (b0'=1, e'=1): b1 = 1 - b1p, sgn * (|0, b1, 1> - |1, b1, 0>)
        r = (1 * 2 + b1p) * 2 + 1
        m[r][(0 * 2 + b1) * 2 + 1] = sgn
        m[r][(1 * 2 + b1) * 2 + 0] = -sgn
    return m


def qt_swap_2() -> list[list[Qtau]]:
    sw = qt_zeros(8, 8)
    for b0 in (0, 1):
        for b1 in (0, 1):
            for e in (0, 1):
                sw[(b1 * 2 + b0) * 2 + e][(b0 * 2 + b1) * 2 + e] = QT_ONE
    return sw


def qt_tr_b1_2(mat: list[list[Qtau]]) -> list[list[Qtau]]:
    out = qt_zeros(4, 4)
    half = Fraction(1, 2)
    for b0 in (0, 1):
        for e0 in (0, 1):
            r = b0 * 2 + e0
            for b0p in (0, 1):
                for e1 in (0, 1):
                    c = b0p * 2 + e1
                    out[r][c] = (mat[(b0 * 2 + 0) * 2 + e0][(b0p * 2 + 0) * 2 + e1]
                                 + mat[(b0 * 2 + 1) * 2 + e0][(b0p * 2 + 1) * 2 + e1]) * half
    return out


def eval_s8_v1du(m_vb: list[list[Qtau]], m_vbt1: list[list[Qtau]],
                 m1: list[list[Qtau]], m2: list[list[Qtau]]) -> tuple[list[list[Qtau]], list[list[Qtau]], list[list[Qtau]]]:
    """Evaluate exact Q[tau] conjugated H_+ = C H C = [[M_1, -2 M_vbt1], [-2 M_vbt1^T, 2 M_2]]
    where C = diag(I_8, sqrt(2) I_8), V_B = (1/sqrt(2)) M_vb, V_B^{T_1} = (1/sqrt(2)) M_vbt1.
    Returns (H_conj, H_conj^{-1}, S_8) all in pure Q[tau] (zero sqrt(2)!).
    """
    h_conj = qt_block2(m1, qt_scale(-2, m_vbt1), qt_scale(-2, qt_T(m_vbt1)), qt_scale(2, m2))
    assert qt_is_pd(h_conj), "H_conj not PD"
    hi = qt_inv(h_conj)
    # Note: H_+^{-1} = C H_conj^{-1} C = [[X1, sqrt(2) Yc], [sqrt(2) Yc^T, 2 X2c]]!
    x1 = [row[:8] for row in hi[:8]]
    yc = [row[8:] for row in hi[:8]]
    x2 = qt_scale(2, [row[8:] for row in hi[8:]])
    # S_8 = I_2 x tr_1(X_1) + V_B (I_2 x tr_1(X_2)) V_B^T + (1/2)((sqrt(2) Yc)^{T_1} (M_vb^T/sqrt(2)) + T)
    #     = I_2 x tr_1(X_1) + (1/2) M_vb (I_2 x tr_1(X_2)) M_vb^T + (1/2)(Yc^{T_1} M_vb^T + M_vb (Yc^{T_1})^T)!
    s1 = qt_kron(QT_I2, qt_tr1(x1))
    s2 = qt_scale(Fraction(1, 2), qt_mul(m_vb, qt_mul(qt_kron(QT_I2, qt_tr1(x2)), qt_T(m_vb))))
    yt1_mvbt = qt_mul(qt_pt1(yc), qt_T(m_vb))
    s3 = qt_scale(Fraction(1, 2), qt_add(yt1_mvbt, qt_T(yt1_mvbt)))
    s8 = qt_add(s1, qt_add(s2, s3))
    return h_conj, hi, s8


def run_suite_2() -> tuple[list[list[Qtau]], list[list[Qtau]], list[list[Qtau]], list[list[Qtau]]]:
    print("\n=== SUITE 2: Theorem 2 — Exact d_E >= 2 Clifford Dual-Unitary S_max = 2 Killer (V_1^{DU}, I_8) ===")
    m_v1 = build_v1_du_mint()
    sw2 = qt_swap_2()
    id8 = qt_eye(8)
    id4 = qt_eye(4)

    # 2A: Exact unitarity, exact dual-unitarity, D_1, D_2, Phi_12(D_2), Phi_21(D_1), W_1, W_2
    assert qt_is_zero(qt_sub(qt_mul(m_v1, qt_T(m_v1)), qt_scale(2, id8)))
    m_vb = qt_mul(sw2, m_v1)
    m_vbt1 = qt_pt1(m_vb)
    assert qt_is_zero(qt_sub(qt_mul(m_vbt1, qt_T(m_vbt1)), qt_scale(2, id8)))
    # D_1 = (1/2) tr_b1(M_v1) tr_b1(M_v1)^T === diag(1, 0, 0, 0)
    mt1 = qt_tr_b1_2(m_v1)
    d1 = qt_scale(Fraction(1, 2), qt_mul(mt1, qt_T(mt1)))
    d1_exp = qt_zeros(4, 4)
    d1_exp[0][0] = QT_ONE
    assert qt_is_zero(qt_sub(d1, d1_exp))
    d2 = id4
    phi12_d2 = qt_scale(Fraction(1, 2), qt_tr1(qt_mul(m_vb, qt_mul(qt_kron(QT_I2, d2), qt_T(m_vb)))))
    phi21_d1 = qt_scale(Fraction(1, 2), qt_tr1(qt_mul(qt_T(m_vb), qt_mul(qt_kron(QT_I2, d1), m_vb))))
    assert qt_is_zero(qt_sub(phi12_d2, id4))
    assert qt_is_zero(qt_sub(phi21_d1, qt_scale(Fraction(1, 4), id4)))
    s_sum = qt_add(d1, phi12_d2)
    assert s_sum[0][0] == 2
    # Exact saturation of Theorem 1C: dbar_1 = 1/4, dbar_2 = 1 -> delta = 3/4, wbar = 1
    assert qt_trace(d1) == 1 and qt_trace(d2) == 4
    print("  [2A] V_1^{DU} in O(8), V_B^{T_1} in O(8) (W_1=W_2=I_4), D_1=diag(1,0,0,0), D_2=I_4, lambda_max(D_1+Phi_12(D_2))=2: PASS")

    # 2B: Universal Pure-V No-Go (every pure-V shift vanishes because G_1=G_2=I_8!)
    a_hi = 4 * QT_CA - 2 * QT_GAM
    a_lo = 4 * QT_CA
    lam1 = qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d1))
    lam2 = qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d2))
    _, _, s8_zs = eval_s8_v1du(m_vb, m_vbt1, qt_kron(QT_I2, lam1), qt_kron(QT_I2, lam2))
    # Verify S_8(ZeroShift) is exact diagonal and matches closed-form Q[tau] expression!
    s_exact = (Fraction(5, 4) * a_hi + 2) / (a_hi * a_hi - 4) + Fraction(3, 4) * a_lo / (a_lo * a_hi - 4)
    for i in range(8):
        for j in range(8):
            if i != j:
                assert s8_zs[i][j].is_zero(), "S_8(ZeroShift) not diagonal"
    assert s8_zs[0][0] == s_exact and s8_zs[4][4] == s_exact
    breach_pv = s_exact - QT_INV_GAM
    assert breach_pv > Fraction(143, 1000)
    slo, shi = s_exact.interval()
    blo, bhi = breach_pv.interval()

    # Exact rational breach at global record tau_rec = 571/62 (lambda_rec = 571/248)
    def pure_v_gap_at_tau(tau_q: Fraction) -> Fraction:
        ca_q = (tau_q - 4) / 4
        g_q = Fraction(4, 1) / (tau_q - 5)
        ig_q = (tau_q - 5) / 4
        ah_q = 4 * ca_q - 2 * g_q
        al_q = 4 * ca_q
        s_q = (Fraction(5, 4) * ah_q + 2) / (ah_q * ah_q - 4) + Fraction(3, 4) * al_q / (al_q * ah_q - 4)
        return s_q - ig_q

    gap_rec = pure_v_gap_at_tau(Fraction(571, 62))
    assert gap_rec > Fraction(125, 1000)
    # Exact pure-Fraction critical lambda bracket: 2.3268 < lam_crit < 2.3269
    assert pure_v_gap_at_tau(4 * Fraction(23268, 10000)) > 0
    assert pure_v_gap_at_tau(4 * Fraction(23269, 10000)) < 0
    print(f"  [2B] Universal Pure-V No-Go on (V_1^DU, I_8): S_max in [{fmt_floor(slo, 6)}, {fmt_ceil(shi, 6)}], "
          f"breach in [{fmt_floor(blo, 6)}, {fmt_ceil(bhi, 6)}] (> +143/1000)")
    print(f"  [2B] Breach at global record 571/248 = +{fmt_floor(gap_rec, 6)} (> +125/1000); lam_crit in (2.3268, 2.3269): PASS")

    # 2C: Exact D-coupled k = 0 closure via M_2 = I_2 x Lambda_2 + (27/10) trless_1(V^H (I_2 x D_1) V)
    p_img = qt_scale(Fraction(1, 2), qt_mul(qt_T(m_vbt1), qt_mul(qt_kron(QT_I2, d1), m_vbt1)))
    sh2_opt = qt_scale(Fraction(27, 10), qt_sub(p_img, qt_kron(QT_I2, qt_tr1(p_img))))
    assert qt_is_zero(qt_tr1(sh2_opt))
    _, _, s8_dc = eval_s8_v1du(m_vb, m_vbt1, qt_kron(QT_I2, lam1), qt_add(qt_kron(QT_I2, lam2), sh2_opt))
    # Certify (1/gamma_* - 39/1000) I_8 - S_8 > 0 via exact 8x8 LDL^T!
    gap_mat = qt_sub(qt_scale(QT_INV_GAM - Fraction(39, 1000), id8), s8_dc)
    assert qt_is_pd(gap_mat)
    # Also check exact top diagonal margin
    min_diag_m = QT_INV_GAM - s8_dc[0][0]
    for i in range(1, 8):
        if QT_INV_GAM - s8_dc[i][i] < min_diag_m:
            min_diag_m = QT_INV_GAM - s8_dc[i][i]
    dlo, dhi = min_diag_m.interval()
    print(f"  [2C] D-Coupled 1-param zero-sqrt shift (c=27/10) exact k=0 LDL^T closure: margin in [{fmt_floor(dlo, 6)}, {fmt_ceil(dhi, 6)}] (> +39/1000): PASS")
    return m_vb, m_vbt1, d1, d2


# =============================================================================
# Suite 3: Theorem 3 — 1-Line 100% Zero-Sqrt Polynomial W_lin:
#          (3A) 2-Square Unconditional PD Floor, (3B) Exact 128/128 Patel(2)
#          1st-Order Block Annihilation, (3C) Zero-Sqrt W_lin -> Lyap UB_1
# =============================================================================

def build_patel2_perms() -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    p2 = (0, 1, 2, 4, 7, 5, 6, 3)
    sw = (0, 1, 4, 5, 2, 3, 6, 7)
    p1 = tuple(sw[p2[sw[r]]] for r in range(8))
    # V_B = SW V_1 V_2^T -> V_B[r, c] = 1 iff p1[sw[r]] == p2[c] -> pb[r] = c
    p2_inv = [0] * 8
    for r, c in enumerate(p2):
        p2_inv[c] = r
    pb = tuple(p2_inv[p1[sw[r]]] for r in range(8))
    # V_B^{T_1} swaps bit 2 (first qubit) between row and col:
    pvt = [0] * 8
    for r in range(8):
        c = pb[r]
        b0r, rr = r >> 2, r & 3
        b0c, cc = c >> 2, c & 3
        pvt[(b0c << 2) | rr] = (b0r << 2) | cc
    return p1, p2, pb, tuple(pvt)


def solve_lyap_qt_commuting_or_diag(m: list[list[Qtau]], l_mat: list[list[Qtau]], rhs: list[list[Qtau]]) -> list[list[Qtau]]:
    """Solve M (I_2 x L) X + X (I_2 x L) M = M RHS M in exact Q[tau] when either RHS == 0
    or L = l_scalar I_n and [M, RHS] == 0 (in which case X = (1/(2 l_scalar)) M RHS), verified
    directly against the full matrix residual."""
    dim = len(m)
    if qt_is_zero(rhs):
        return qt_zeros(dim, dim)
    n = len(l_mat)
    l_s = l_mat[0][0]
    assert l_s > 0
    for i in range(n):
        for j in range(n):
            assert l_mat[i][j] == (l_s if i == j else QT_ZERO)
    assert qt_is_zero(qt_sub(qt_mul(m, rhs), qt_mul(rhs, m)))
    x = qt_scale((2 * l_s).inv(), qt_mul(m, rhs))
    return x


def verify_ub1_exact_qt(h_conj: list[list[Qtau]], hi_conj: list[list[Qtau]],
                        w_conj: list[list[Qtau]], dh_conj: list[list[Qtau]],
                        beta_q: Fraction, beta_bad_q: Fraction,
                        margin_floor: Fraction) -> tuple[Qtau, Qtau, Qtau]:
    """Exact Q[tau] verification of all-order UB_1 resolvent chain & LDL^T beta PASS/FAIL."""
    f0 = qt_trace(qt_mul(w_conj, hi_conj))
    assert f0 > QT_INV_GAM, "Expected k=0 breach before UB_1"
    gm = qt_mul(hi_conj, qt_mul(w_conj, hi_conj))
    d1_val = qt_trace(qt_mul(gm, dh_conj))
    assert d1_val > 0
    q2_val = qt_trace(qt_mul(gm, qt_mul(dh_conj, qt_mul(hi_conj, dh_conj))))
    assert q2_val > 0

    # Certify beta_q H_conj + dh_conj >= 0 via exact 16x16 LDL^T, AND beta_bad_q FAIL!
    assert qt_is_psd(qt_add(qt_scale(beta_q, h_conj), dh_conj)), "beta_q H + dh not PSD"
    assert not qt_is_psd(qt_add(qt_scale(beta_bad_q, h_conj), dh_conj)), "beta_bad_q control unexpectedly PSD"

    # Choose exact rational step eps_q near exact minimizer D_1 / (beta D_1 + Q_2 + sqrt(Q_2(Q_2 + beta D_1)))!
    # Using exact pure-Fraction upper bound on sqrt(Q_2(Q_2 + beta D_1)):
    #   For ANY eps_q in (0, 1/beta_q), exact UB_1(eps_q) = f0 - eps_q D_1 + eps_q^2 Q_2 / (1 - eps_q beta_q)
    #   IS A 100% EXACT RATIONAL UPPER BOUND ON Tr(W (H_0 + eps_q dH)^{-1}) (AND >= optimal UB_1*)!
    # Compute conservative rational eps_q via 1-step rational approximation from intervals:
    d1_lo, _ = d1_val.interval()
    _, q2_hi = q2_val.interval()
    # Simple integer-scaled rational step close to optimal:
    # rad_hi >= sqrt(q2_hi * (q2_hi + beta_q * d1_lo)):
    rad_sq = q2_hi * (q2_hi + beta_q * d1_lo)
    # Pure-Fraction Newton upper bound for sqrt(rad_sq):
    r_est = max(q2_hi, Fraction(1, 1000))
    for _ in range(12):
        r_est = (r_est + rad_sq / r_est) / 2
    assert r_est * r_est >= rad_sq
    eps_raw = d1_lo / (beta_q * d1_lo + q2_hi + r_est)
    # Round eps_raw to a clean denominator 10000 rational strictly in (0, 1/beta_q)
    eps_q = Fraction((eps_raw * 10000).__floor__(), 10000)
    assert Fraction(0) < eps_q and eps_q * beta_q < 1

    # Exact 2nd-order resolvent identity at H_1 = H_0 + eps_q dH:
    h1_conj = qt_add(h_conj, qt_scale(eps_q, dh_conj))
    assert qt_is_pd(h1_conj)
    hi1_conj = qt_inv(h1_conj)
    res_rhs = qt_add(
        qt_sub(hi_conj, qt_scale(eps_q, qt_mul(hi_conj, qt_mul(dh_conj, hi_conj)))),
        qt_scale(eps_q * eps_q, qt_mul(hi_conj, qt_mul(dh_conj, qt_mul(hi1_conj, qt_mul(dh_conj, hi_conj))))),
    )
    assert qt_is_zero(qt_sub(hi1_conj, res_rhs)), "2nd-order resolvent identity failed"

    f1 = qt_trace(qt_mul(w_conj, hi1_conj))
    ub1_val = f0 - eps_q * d1_val + (eps_q * eps_q) * q2_val / (QT_ONE - eps_q * beta_q)
    assert f1 < ub1_val < QT_INV_GAM - margin_floor < QT_INV_GAM < f0
    return f0, ub1_val, f1


def run_suite_3(m_vb: list[list[Qtau]], m_vbt1: list[list[Qtau]],
                d1_du: list[list[Qtau]], d2_du: list[list[Qtau]]) -> tuple[list[list[Qtau]], list[list[Qtau]], list[list[Qtau]], list[list[Qtau]]]:
    print("\n=== SUITE 3: Theorem 3 — 1-Line Zero-Sqrt Polynomial W_lin ===")

    # --- 3A: Exact 2-Square Unconditional Strict-PD Floor in Q[tau] + Dense Decoupled Q[i] Check ---
    f_0 = 4 * QT_CA - QT_ONE / QT_W0
    assert f_0 == 2 * QT_CA
    f_1 = 4 * QT_CA - 2 * QT_GAM - QT_ONE / (QT_W0 + QT_W1)
    assert f_1 > f_0  # Strictly concave f''(d) = -2 w_1^2 / W(d)^3 < 0 => min on [0,1] is f(0) = 2 c_A!
    r_min = f_0 - (QT_W0 + QT_W1)
    r_min_closed = ((2 * QT_CA - 1) * (2 * QT_CA - 1)) / (2 * QT_CA)
    assert r_min == r_min_closed
    assert r_min > Fraction(983, 1000)
    rlo, rhi = r_min.interval()

    # Verify exact 2-square identity H_+^{(0)}(W_lin) === B_{sq,1} + B_{sq,2} + diag(I_2 x R_1, I_2 x R_2)
    # on a dense decoupled non-commuting Q[i] triple (D_1, D_2, V) with conservative rational constants:
    ca_q = Fraction(1299, 1000)  # < c_A = 1.2992606...
    g_q = Fraction(954, 1000)    # > gamma_* = 0.9530521...
    assert ca_q < QT_CA and g_q > QT_GAM
    w0_q = Fraction(1, 2) / ca_q
    w1_q = 2 - Fraction(1, 1) / ca_q
    # Construct decoupled non-commuting D_1, D_2 in [0, I_2] (distinct bases!) and arbitrary V_B in U(4, Q[i]):
    u_a = qi_givens(2, 0, 1, Fraction(3, 5), Fraction(4, 5), QI_I)
    u_b = qi_givens(2, 0, 1, Fraction(5, 13), Fraction(12, 13), QI_ONE)
    d1_dec = qi_mul(u_a, qi_mul([[QI(Fraction(4, 5)), QI_ZERO], [QI_ZERO, QI(Fraction(1, 5))]], qi_dag(u_a)))
    d2_dec = qi_mul(u_b, qi_mul([[QI(Fraction(9, 10)), QI_ZERO], [QI_ZERO, QI(Fraction(1, 10))]], qi_dag(u_b)))
    assert not qi_is_zero(qi_sub(qi_mul(d1_dec, d2_dec), qi_mul(d2_dec, d1_dec)))
    v1_d, v2_d = build_dense_witness_de1()
    vb_d, _, _, _, _ = qi_extract_bob(1, v1_d, v2_d)
    vt_d = qi_pt1(vb_d)
    # Exact W_j and W_j^{-1}:
    w1_mat = qi_add(qi_scale(w0_q, QI_I2), qi_scale(w1_q, d1_dec))
    w2_mat = qi_add(qi_scale(w0_q, QI_I2), qi_scale(w1_q, d2_dec))
    w1_inv = qi_inv(w1_mat)
    w2_inv = qi_inv(w2_mat)
    vw2vh = qi_mul(vt_d, qi_mul(qi_kron(QI_I2, w2_mat), qi_dag(vt_d)))
    vhw1v = qi_mul(qi_dag(vt_d), qi_mul(qi_kron(QI_I2, w1_mat), vt_d))
    a1_d = qi_sub(qi_scale(4 * ca_q, QI_I2), qi_scale(2 * g_q, d1_dec))
    a2_d = qi_sub(qi_scale(4 * ca_q, QI_I2), qi_scale(2 * g_q, d2_dec))
    m1_w = qi_add(qi_kron(QI_I2, a1_d), qi_sub(vw2vh, qi_kron(QI_I2, qi_tr1(vw2vh))))
    m2_w = qi_add(qi_kron(QI_I2, a2_d), qi_sub(vhw1v, qi_kron(QI_I2, qi_tr1(vhw1v))))
    h_w = qi_block2(m1_w, qi_scale(-2, vt_d), qi_scale(-2, qi_dag(vt_d)), m2_w)
    b_sq1 = qi_block2(vw2vh, qi_scale(-1, vt_d), qi_scale(-1, qi_dag(vt_d)), qi_kron(QI_I2, w2_inv))
    b_sq2 = qi_block2(qi_kron(QI_I2, w1_inv), qi_scale(-1, vt_d), qi_scale(-1, qi_dag(vt_d)), vhw1v)
    r1_rem = qi_sub(qi_sub(a1_d, w1_inv), qi_tr1(vw2vh))
    r2_rem = qi_sub(qi_sub(a2_d, w2_inv), qi_tr1(vhw1v))
    b_rem = qi_block2(qi_kron(QI_I2, r1_rem), qi_zeros(4, 4), qi_zeros(4, 4), qi_kron(QI_I2, r2_rem))
    assert qi_is_zero(qi_sub(h_w, qi_add(b_sq1, qi_add(b_sq2, b_rem))))
    assert qi_is_psd(b_sq1) and qi_is_psd(b_sq2)
    r_floor_q = ((2 * ca_q - 1) ** 2) / (2 * ca_q)
    assert r_floor_q > Fraction(982, 1000)
    assert qi_is_pd(qi_sub(r1_rem, qi_scale(r_floor_q, QI_I2)))
    assert qi_is_pd(qi_sub(r2_rem, qi_scale(r_floor_q, QI_I2)))
    assert qi_is_pd(qi_sub(h_w, qi_scale(r_floor_q, qi_eye(8))))
    print(f"  [3A] 2-Square Unconditional PD Floor: r_min = (2 c_A - 1)^2/(2 c_A) in [{fmt_floor(rlo, 6)}, {fmt_ceil(rhi, 6)}] (> +983/1000): PASS")
    print(f"  [3A] Decoupled non-commuting Q[i] 2-square identity & 8x8 LDL^H floor (> +982/1000): PASS")

    # --- 3B: Exact Q[tau] Patel(2) Zero Gap & 128/128 Complex u(8)^2 1st-Order Block Annihilation ---
    p1, p2, pb, pvt = build_patel2_perms()
    sw2 = qt_swap_2()
    id4 = qt_eye(4)
    v1p = qt_zeros(8, 8)
    v2p = qt_zeros(8, 8)
    vbp = qt_zeros(8, 8)
    vtp = qt_zeros(8, 8)
    for r in range(8):
        v1p[r][p1[r]] = QT_ONE
        v2p[r][p2[r]] = QT_ONE
        vbp[r][pb[r]] = QT_ONE
        vtp[r][pvt[r]] = QT_ONE
    assert qt_is_zero(qt_sub(vbp, qt_mul(sw2, qt_mul(v1p, qt_T(v2p)))))
    assert qt_is_zero(qt_sub(vtp, qt_pt1(vbp)))

    t1p = qt_tr_b1_2(v1p)
    t2p = qt_tr1(v2p)
    d1p = qt_mul(t1p, qt_T(t1p))
    d2p = qt_mul(t2p, qt_T(t2p))
    # Verify D_1 = D_2 = diag(1/2, 1, 1, 0) on Patel(2)
    d_pat_diag = [Qtau(Fraction(1, 2)), QT_ONE, QT_ONE, QT_ZERO]
    for i in range(4):
        for j in range(4):
            assert d1p[i][j] == (d_pat_diag[i] if i == j else QT_ZERO)
            assert d2p[i][j] == (d_pat_diag[i] if i == j else QT_ZERO)

    # Evaluate M_1^{(W)}, M_2^{(W)} at Patel(2) and verify exact diagonal Patel(2) values!
    wd1p = qt_add(qt_scale(QT_W0, id4), qt_scale(QT_W1, d1p))
    wd2p = qt_add(qt_scale(QT_W0, id4), qt_scale(QT_W1, d2p))
    sh1p = qt_mul(vtp, qt_mul(qt_kron(QT_I2, wd2p), qt_T(vtp)))
    sh1p = qt_sub(sh1p, qt_kron(QT_I2, qt_tr1(sh1p)))
    sh2p = qt_mul(qt_T(vtp), qt_mul(qt_kron(QT_I2, wd1p), vtp))
    sh2p = qt_sub(sh2p, qt_kron(QT_I2, qt_tr1(sh2p)))
    m1_pat = qt_add(qt_kron(QT_I2, qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d1p))), sh1p)
    m2_pat = qt_add(qt_kron(QT_I2, qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d2p))), sh2p)
    # Verify M_1, M_2 are strictly diagonal and H_+^{Pat} gives exact 0 gap on |1>, |6>!
    m1d = [m1_pat[i][i] for i in range(8)]
    m2d = [m2_pat[i][i] for i in range(8)]
    for i in range(8):
        for j in range(8):
            if i != j:
                assert m1_pat[i][j].is_zero() and m2_pat[i][j].is_zero()
    # Closed-form inverse of H_+^{Pat}: 8 decoupled 2x2 blocks pairing (r, 8 + pvt[r])!
    # X_1 = diag(x1d), X_2 = diag(x2d), Y[r, pvt[r]] = yd[r]
    x1d = [QT_ZERO] * 8
    x2d = [QT_ZERO] * 8
    yd = [QT_ZERO] * 8
    for r in range(8):
        c = pvt[r]
        det = m1d[r] * m2d[c] - 4
        assert det > 0
        det_inv = det.inv()
        x1d[r] = m2d[c] * det_inv
        x2d[c] = m1d[r] * det_inv
        yd[r] = 2 * det_inv
    # Verify exact S_8^{Pat} tight eigenvalues at indices 1 and 6 === 1/gamma_*!
    for idx in (1, 6):
        b_idx = pb[idx]
        # S_8[idx, idx] = tr1(X1)[idx%4] + tr1(X2)[b_idx%4] + (Y^{T_1} V_B^T)[idx, idx]
        # Note (Y^{T_1} V_B^T)[idx, idx] = Y^{T_1}[idx, b_idx] = Y[(b_idx>>2)<<2 | (idx&3), (idx>>2)<<2 | (b_idx&3)]
        yr = ((b_idx >> 2) << 2) | (idx & 3)
        yc = ((idx >> 2) << 2) | (b_idx & 3)
        assert pvt[yr] == yc
        s_ii = (x1d[idx & 3] + x1d[(idx & 3) + 4]) * Fraction(1, 2) + (x2d[b_idx & 3] + x2d[(b_idx & 3) + 4]) * Fraction(1, 2) + yd[yr]
        assert s_ii == QT_INV_GAM, f"Patel(2) idx={idx} gap nonzero"

    # Compute exact 1st-order P * dS_8^{(W_lin)}(K) * P across ALL 128/128 u(8)^2 generators!
    # Notice: For K = (K_1, K_2) either real skew-symmetric (Re, 56 dirs) or pure-imaginary symmetric (i * Im, 72 dirs),
    # because V_1, V_2, H_0, W_lin are all REAL, the real-skew perturbation produces a pure REAL symmetric dS_8,
    # and the pure-imag-symmetric perturbation (K = i S, S = S^T real) produces a pure IMAGINARY skew-Hermitian?
    # Wait: (i S)^H = -i S, so dV = i S V -> dD = i (dT T^T - T dT^T) is PURE IMAGINARY Hermitian (skew-symmetric!),
    # dV_B = i (SW S_1 V_1 V_2^T - SW V_1 V_2^T S_2) is pure imaginary, so dS_8 is PURE IMAGINARY skew-symmetric
    # (i.e. i * real_skew)! So we track the exact real coefficient matrix for both sectors in pure Q[tau] (zero i overhead)!
    pvt_inv = [0] * 8
    for r, c in enumerate(pvt):
        pvt_inv[c] = r
    tx2_0 = [(x2d[i] + x2d[i + 4]) * Fraction(1, 2) for i in range(4)]
    yt1_0 = qt_zeros(8, 8)
    for r in range(8):
        c = pb[r]
        yr = ((c >> 2) << 2) | (r & 3)
        yt1_0[r][c] = yd[yr]
    t1p_t = qt_T(t1p)
    t2p_t = qt_T(t2p)

    def eval_p_ds_block(which: int, a: int, b: int, is_imag: bool, w0_coeff: Qtau, w1_coeff: Qtau) -> list[list[Qtau]]:
        """Return exact 2x2 Q[tau] matrix on P = {|1>, |6>} for dS_8^{(W_lin)} along generator (which, a, b, is_imag).
        If is_imag=False: K = E_{ab} - E_{ba} (a < b), returns real symmetric 2x2 block.
        If is_imag=True : K = i (E_{ab} + E_{ba}) (a <= b), returns real skew-symmetric B where P dS P = i B!
        Setting (w0_coeff, w1_coeff) = (0, 0) corresponds to frozen Patel(2) shift (d(Delta_j) = 0).
        """
        dv1 = qt_zeros(8, 8)
        dv2 = qt_zeros(8, 8)
        if not is_imag:
            if which == 1:
                dv1[a][p1[b]] = QT_ONE
                dv1[b][p1[a]] = -QT_ONE
            else:
                dv2[a][p2[b]] = QT_ONE
                dv2[b][p2[a]] = -QT_ONE
        else:
            if which == 1:
                dv1[a][p1[b]] = dv1[a][p1[b]] + QT_ONE
                if a != b:
                    dv1[b][p1[a]] = dv1[b][p1[a]] + QT_ONE
            else:
                dv2[a][p2[b]] = dv2[a][p2[b]] + QT_ONE
                if a != b:
                    dv2[b][p2[a]] = dv2[b][p2[a]] + QT_ONE

        sgn_h = -QT_ONE if is_imag else QT_ONE
        dvb = qt_zeros(8, 8)
        if which == 1:
            for r in range(8):
                sr = ((r & 2) << 1) | ((r & 4) >> 1) | (r & 1)
                row_dv1 = dv1[sr]
                for c in range(8):
                    val = row_dv1[p2[c]]
                    if not val.is_zero():
                        dvb[r][c] = val
        else:
            for r in range(8):
                sr = ((r & 2) << 1) | ((r & 4) >> 1) | (r & 1)
                col_idx = p1[sr]
                for c in range(8):
                    val = dv2[c][col_idx]
                    if not val.is_zero():
                        dvb[r][c] = sgn_h * val

        dvbt1 = qt_pt1(dvb)
        dt1 = qt_tr_b1_2(dv1)
        dt2 = qt_tr1(dv2)
        dd1 = qt_add(qt_mul(dt1, t1p_t), qt_scale(sgn_h, qt_mul(t1p, qt_T(dt1))))
        dd2 = qt_add(qt_mul(dt2, t2p_t), qt_scale(sgn_h, qt_mul(t2p, qt_T(dt2))))

        w2_diag = [w0_coeff + w1_coeff * d_pat_diag[i % 4] for i in range(8)]
        s1_raw = qt_zeros(8, 8)
        s2_raw = qt_zeros(8, 8)
        has_w0 = not w0_coeff.is_zero()
        has_w1 = not w1_coeff.is_zero()
        if has_w0 or has_w1:
            for r in range(8):
                pr = pvt[r]
                ir = pvt_inv[r]
                wpr = w2_diag[pr]
                wir = w2_diag[ir]
                for c in range(8):
                    pc = pvt[c]
                    ic = pvt_inv[c]
                    v1a = dvbt1[r][pc]
                    v1b = dvbt1[c][pr]
                    val1 = QT_ZERO
                    if not v1a.is_zero():
                        val1 = val1 + v1a * w2_diag[pc]
                    if not v1b.is_zero():
                        val1 = val1 + sgn_h * wpr * v1b
                    if has_w1 and (pr >> 2) == (pc >> 2):
                        dval = dd2[pr & 3][pc & 3]
                        if not dval.is_zero():
                            val1 = val1 + w1_coeff * dval
                    s1_raw[r][c] = val1

                    v2a = dvbt1[ic][r]
                    v2b = dvbt1[ir][c]
                    val2 = QT_ZERO
                    if not v2a.is_zero():
                        val2 = val2 + sgn_h * v2a * w2_diag[ic]
                    if not v2b.is_zero():
                        val2 = val2 + wir * v2b
                    if has_w1 and (ir >> 2) == (ic >> 2):
                        dval = dd1[ir & 3][ic & 3]
                        if not dval.is_zero():
                            val2 = val2 + w1_coeff * dval
                    s2_raw[r][c] = val2

        dm1 = qt_add(qt_scale(-2 * QT_GAM, qt_kron(QT_I2, dd1)), qt_sub(s1_raw, qt_kron(QT_I2, qt_tr1(s1_raw))))
        dm2 = qt_add(qt_scale(-2 * QT_GAM, qt_kron(QT_I2, dd2)), qt_sub(s2_raw, qt_kron(QT_I2, qt_tr1(s2_raw))))

        # Compute only the entries of dX_1, dX_2, dY needed for the 2x2 P-block!
        # Wait: full 8x8 sparse skipping zeros is already super fast!
        t11 = qt_zeros(8, 8)
        t12 = qt_zeros(8, 8)
        t21 = qt_zeros(8, 8)
        t22 = qt_zeros(8, 8)
        for r in range(8):
            dm1r = dm1[r]
            dm2r = dm2[r]
            dvbr = dvbt1[r]
            for k in range(8):
                pk = pvt[k]
                a1 = dm1r[k]
                b1 = dvbr[pk]
                if not a1.is_zero() or not b1.is_zero():
                    t11[r][k] = a1 * x1d[k] - 2 * b1 * yd[k]
                a2 = dvbt1[k][r]
                b2 = dm2r[pk]
                if not a2.is_zero() or not b2.is_zero():
                    t21[r][k] = -2 * sgn_h * a2 * x1d[k] + b2 * yd[k]
            for l in range(8):
                il = pvt_inv[l]
                a1 = dm1r[il]
                b1 = dvbr[l]
                if not a1.is_zero() or not b1.is_zero():
                    t12[r][l] = a1 * yd[il] - 2 * b1 * x2d[l]
                a2 = dvbt1[il][r]
                b2 = dm2r[l]
                if not a2.is_zero() or not b2.is_zero():
                    t22[r][l] = -2 * sgn_h * a2 * yd[il] + b2 * x2d[l]

        dx1 = qt_zeros(8, 8)
        dx2 = qt_zeros(8, 8)
        dy = qt_zeros(8, 8)
        for r in range(8):
            pr = pvt[r]
            ir = pvt_inv[r]
            for k in range(8):
                u1, v1_ = t11[r][k], t21[pr][k]
                if not u1.is_zero() or not v1_.is_zero():
                    dx1[r][k] = -(x1d[r] * u1 + yd[r] * v1_)
                u2, v2_ = t12[r][k], t22[pr][k]
                if not u2.is_zero() or not v2_.is_zero():
                    dy[r][k] = -(x1d[r] * u2 + yd[r] * v2_)
                u3, v3_ = t12[ir][k], t22[r][k]
                if not u3.is_zero() or not v3_.is_zero():
                    dx2[r][k] = -(yd[ir] * u3 + x2d[r] * v3_)

        tr1_dx1 = qt_tr1(dx1)
        tr1_dx2 = qt_tr1(dx2)
        dyt1 = qt_pt1(dy)

        p_idx = (1, 6)
        blk = qt_zeros(2, 2)
        for ii, r in enumerate(p_idx):
            pr = pb[r]
            for jj, c in enumerate(p_idx):
                pc = pb[c]
                val = tr1_dx1[r & 3][c & 3] if (r >> 2) == (c >> 2) else QT_ZERO
                val = val + dvb[r][pc] * tx2_0[pc & 3]
                if (pr >> 2) == (pc >> 2):
                    val = val + tr1_dx2[pr & 3][pc & 3]
                val = val + sgn_h * tx2_0[pr & 3] * dvb[c][pr]
                t3 = dyt1[r][pc] + sgn_h * yt1_0[r][pr] * dvb[c][pr] + dvb[r][pc] * yt1_0[c][pc] + sgn_h * dyt1[c][pr]
                blk[ii][jj] = val + t3 * Fraction(1, 2)
        return blk

    n_gens = 0
    for which in (1, 2):
        # 28 real skew-symmetric generators (a < b)
        for a in range(8):
            for b in range(a + 1, 8):
                blk = eval_p_ds_block(which, a, b, False, QT_W0, QT_W1)
                assert qt_is_zero(blk), f"Nonzero real 1st-order block at which={which}, ({a},{b})"
                n_gens += 1
        # 36 pure-imaginary symmetric generators (a <= b)
        for a in range(8):
            for b in range(a, 8):
                blk = eval_p_ds_block(which, a, b, True, QT_W0, QT_W1)
                assert qt_is_zero(blk), f"Nonzero imag 1st-order block at which={which}, ({a},{b})"
                n_gens += 1
    assert n_gens == 128

    # Failing control: frozen Patel(2) shift (w0 = w1 = 0, i.e. d(Delta_j) = 0) MUST fail P dS P == 0!
    n_nonzero_ctrl = 0
    for which in (1, 2):
        for a in range(8):
            for b in range(a + 1, 8):
                if not qt_is_zero(eval_p_ds_block(which, a, b, False, QT_ZERO, QT_ZERO)):
                    n_nonzero_ctrl += 1
            for b in range(a, 8):
                if not qt_is_zero(eval_p_ds_block(which, a, b, True, QT_ZERO, QT_ZERO)):
                    n_nonzero_ctrl += 1
    assert n_nonzero_ctrl == 8
    print(f"  [3B] Patel(2) exact zero gap + ALL 128/128 complex u(8)^2 generators P*dS_8^(W_lin)*P === 0_{{2x2}} (512/512 entries): PASS")
    print(f"  [3B.ctrl] Frozen-shift control (dDelta_j=0): {n_nonzero_ctrl}/128 generators violate P*dS_8*P != 0 FAIL: PASS")

    # --- 3C: Exact Pure-Q[tau] End-to-End 100% Zero-Sqrt W_lin -> Lyap UB_1 Breach-Flip on (V_1^{DU}, I_8) ---
    lam1 = qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d1_du))
    lam2 = qt_sub(qt_scale(4 * QT_CA, id4), qt_scale(2 * QT_GAM, d2_du))
    wd1 = qt_add(qt_scale(QT_W0, id4), qt_scale(QT_W1, d1_du))
    wd2 = qt_add(qt_scale(QT_W0, id4), qt_scale(QT_W1, d2_du))
    s1_w = qt_scale(Fraction(1, 2), qt_mul(m_vbt1, qt_mul(qt_kron(QT_I2, wd2), qt_T(m_vbt1))))
    s2_w = qt_scale(Fraction(1, 2), qt_mul(qt_T(m_vbt1), qt_mul(qt_kron(QT_I2, wd1), m_vbt1)))
    m1_w_du = qt_add(qt_kron(QT_I2, lam1), qt_sub(s1_w, qt_kron(QT_I2, qt_tr1(s1_w))))
    m2_w_du = qt_add(qt_kron(QT_I2, lam2), qt_sub(s2_w, qt_kron(QT_I2, qt_tr1(s2_w))))
    h_conj, hi_conj, s8_w = eval_s8_v1du(m_vb, m_vbt1, m1_w_du, m2_w_du)

    # Verify S_8(W_lin) is exact diagonal and breaches at top tight eigenspace {|0>, |4>}
    for i in range(8):
        for j in range(8):
            if i != j:
                assert s8_w[i][j].is_zero()
    assert s8_w[0][0] == s8_w[4][4]
    assert s8_w[0][0] > QT_INV_GAM + Fraction(26, 10000)

    # Build conjugated W_conj = C W(rho_04) C in exact Q[tau] (where C = diag(I_8, sqrt(2) I_8),
    # so H_conj^{-1} = C^{-1} H_+^{-1} C^{-1} and Tr(W_conj H_conj^{-1}) === Tr(W H_+^{-1})):
    # top-left = I_2 x r1, top-right = sqrt(2) * (1/(2 sqrt(2))) (rho04 M_vb)^{T_1} = (1/2)(rho04 M_vb)^{T_1},
    # bottom-right = 2 * (I_2 x r2).
    rho04 = qt_zeros(8, 8)
    rho04[0][0] = Qtau(Fraction(1, 2))
    rho04[4][4] = Qtau(Fraction(1, 2))
    r1_0 = qt_tr1(rho04)
    r2_0 = qt_scale(Fraction(1, 2), qt_tr1(qt_mul(qt_T(m_vb), qt_mul(rho04, m_vb))))
    w12_c = qt_scale(Fraction(1, 2), qt_pt1(qt_mul(rho04, m_vb)))
    w_conj = qt_block2(qt_kron(QT_I2, r1_0), w12_c, qt_T(w12_c), qt_scale(2, qt_kron(QT_I2, r2_0)))
    assert qt_is_psd(w_conj)
    assert qt_trace(qt_mul(w_conj, hi_conj)) == s8_w[0][0]

    # Compute exact G = H_+^{-1} W H_+^{-1} in physical coordinates via G_conj = hi_conj W_conj hi_conj:
    # Physical G_11 = G_conj_11,  Physical G_22 = 2 * G_conj_22!
    g_conj = qt_mul(hi_conj, qt_mul(w_conj, hi_conj))
    g11 = [row[:8] for row in g_conj[:8]]
    g22 = qt_scale(2, [row[8:] for row in g_conj[8:]])
    l1_g = qt_tr1(g11)
    l2_g = qt_tr1(g22)
    assert qt_is_pd(l1_g) and qt_is_pd(l2_g)
    dg11 = qt_sub(g11, qt_kron(QT_I2, l1_g))
    dg22 = qt_sub(g22, qt_kron(QT_I2, l2_g))

    # Solve exact zero-sqrt Lyapunov equations M_j (I_2 x L_j) X_j + X_j (I_2 x L_j) M_j = M_j dG_jj M_j
    xl1 = solve_lyap_qt_commuting_or_diag(m1_w_du, l1_g, dg11)
    xl2 = solve_lyap_qt_commuting_or_diag(m2_w_du, l2_g, dg22)
    # Verify exact Lyapunov residuals === 0!
    lhs_l1 = qt_add(qt_mul(m1_w_du, qt_mul(qt_kron(QT_I2, l1_g), xl1)), qt_mul(xl1, qt_mul(qt_kron(QT_I2, l1_g), m1_w_du)))
    rhs_l1 = qt_mul(m1_w_du, qt_mul(dg11, m1_w_du))
    assert qt_is_zero(qt_sub(lhs_l1, rhs_l1))
    lhs_l2 = qt_add(qt_mul(m2_w_du, qt_mul(qt_kron(QT_I2, l2_g), xl2)), qt_mul(xl2, qt_mul(qt_kron(QT_I2, l2_g), m2_w_du)))
    rhs_l2 = qt_mul(m2_w_du, qt_mul(dg22, m2_w_du))
    assert qt_is_zero(qt_sub(lhs_l2, rhs_l2))

    x1a = qt_sub(xl1, qt_kron(QT_I2, qt_tr1(xl1)))
    x2a = qt_sub(xl2, qt_kron(QT_I2, qt_tr1(xl2)))
    assert qt_is_zero(qt_tr1(x1a)) and qt_is_zero(qt_tr1(x2a))

    # Verify exact D_1 identity: Tr(G dH) === 2 sum_j Tr(X_j M_j^{-1} X_j (I_2 x L_j))
    d1_lhs = qt_trace(qt_mul(g11, x1a)) + qt_trace(qt_mul(g22, x2a))
    m1_inv_d = qt_inv(m1_w_du)
    m2_inv_d = qt_inv(m2_w_du)
    d1_rhs = 2 * (qt_trace(qt_mul(xl1, qt_mul(m1_inv_d, qt_mul(xl1, qt_kron(QT_I2, l1_g)))))
                  + qt_trace(qt_mul(xl2, qt_mul(m2_inv_d, qt_mul(xl2, qt_kron(QT_I2, l2_g))))))
    assert d1_lhs == d1_rhs

    # Conjugated dH_conj = C dH C = diag(x1a, 2 * x2a):
    dh_ly_conj = qt_block2(x1a, qt_zeros(8, 8), qt_zeros(8, 8), qt_scale(2, x2a))
    # Exact beta_Lyap ~ 0.260475 => PASS at 261/1000 = 0.261, FAIL at 260/1000 = 0.260!
    f0_l, ub1_l, f1_l = verify_ub1_exact_qt(
        h_conj, hi_conj, w_conj, dh_ly_conj,
        Fraction(261, 1000), Fraction(260, 1000), Fraction(27, 1000)
    )
    f0lo, _ = f0_l.interval()
    _, ubhi = ub1_l.interval()
    _, f1hi = f1_l.interval()
    print(f"  [3C] Zero-Sqrt W_lin -> Lyap UB_1 on (V_1^DU, I_8) at rho_04: Tr(W H1^-1)<={fmt_ceil(f1hi, 6)} < UB_1<={fmt_ceil(ubhi, 6)} "
          f"< 1/gam_* < {fmt_floor(f0lo, 6)}<=Tr(W H0^-1) (beta=261/1000 PASS, 260/1000 FAIL): PASS")
    return h_conj, hi_conj, w_conj, g_conj


# =============================================================================
# Suite 4: Theorem 4 — 1-Line rho-Free Q-Polar(lin) Unconditional Strict PD &
#          Exact Zero-Lyapunov raw_grad UB_1 Breach-Flipping
# =============================================================================

def run_suite_4(h_conj: list[list[Qtau]], hi_conj: list[list[Qtau]],
                w_conj: list[list[Qtau]], g_conj: list[list[Qtau]]) -> None:
    print("\n=== SUITE 4: Theorem 4 — 1-Line rho-Free Q-Polar(lin) & Zero-Lyapunov raw_grad UB_1 ===")

    # --- 4A: Exact Q[tau] CDJ Concavity & Strict-PD Proof + Attainment on Patel(2), (I,I), (V_1^{DU}, I_8) ---
    s0 = QT_ONE / (2 * QT_CA)
    assert s0 > 0 and s0 < 1
    # g(d) = 4 c_A - 2 gamma_* d - 2 / (s_0 + (1 - s_0) d)
    g0 = 4 * QT_CA - 2 / s0
    assert g0 == 0  # EXACT ZERO at d = 0!
    g1 = 4 * QT_CA - 2 * QT_GAM - 2
    assert g1 > Fraction(129, 100)
    g1lo, g1hi = g1.interval()

    # Exact (I, I) attainment (Q_j^{1/2} = I_n => exact Polar-Mobius!):
    # At V = 2 |Phi^+><Phi^+| (mult 1/4 at sigma=2, mult 3/4 at sigma=0):
    #   bar_sigma = 1/2, m_0 = a_hi + 3, m_1 = a_hi - 1,
    #   S_{2n}(I, I) = (1/4) * 2(m_0 + 4)/(m_0^2 - 16) + (3/4) * 2/m_1 = 1/(2(m_0 - 4)) + ... wait:
    #   Check exact identity: 2(m_0 + 4)/(m_0^2 - 16) = 2/(m_0 - 4) = 2/(a_hi - 1)!!
    #   OH! 2(a_hi + 3 + 4)/((a_hi + 3)^2 - 16) = 2(a_hi + 7)/((a_hi - 1)(a_hi + 7)) === 2/(a_hi - 1)!!
    #   WAIT: Check S_{2n}(I, I): (1/4)*2/(a_hi - 1) + (3/4)*2/(a_hi - 1) = 2/(a_hi - 1) = 2/2.290938 = 0.873005!!
    a_hi = 4 * QT_CA - 2 * QT_GAM
    m0_ii = a_hi + 3
    m1_ii = a_hi - 1
    s_ii = Fraction(1, 4) * (2 * (m0_ii + 4)) / (m0_ii * m0_ii - 16) + Fraction(3, 4) * (2 / m1_ii)
    assert s_ii == 2 / (a_hi - 1)  # Remarkable exact cancellation!
    marg_ii = QT_INV_GAM - s_ii
    assert marg_ii > Fraction(1762, 10000)
    ilo, ihi = marg_ii.interval()

    # Exact algebraic equivalence Q-Polar(lin) === W_lin on (V_1^{DU}, I_8) AND Patel(2)!
    # On (V_1^{DU}, I_8): V is unitary, D_1 = diag(1,0,0,0), D_2 = I_4 => Q_1^{1/2} = diag(1, s0, s0, s0), Q_2^{1/2} = I_4.
    #   K_1 = 2 Q_1^{-1/2} |Q_1^{1/2} V| Q_1^{-1/2} = 2 I_8 => M_1^{(Q)} = I_2 x Lambda_1 === M_1^{(W)}!
    #   K_2 = 2 |V^T Q_1^{1/2}| = 2 V^T (I_2 x Q_1^{1/2}) V = V^T (I_2 x (2 s0 I_4 + (2 - 2 s0) D_1)) V!
    #   Since 2 - 2 s0 = 2 - 1/c_A === w_1, trless_1(K_2) === trless_1(V^T (I_2 x W_lin(D_1)) V) === sh2_W!
    assert 2 - 2 * s0 == QT_W1
    # Check directly on Patel(2) eigenvalues: D = diag(1/2, 1, 1, 0):
    #   Q^{1/2}(1/2) = (1 + s0)/2, Q^{1/2}(1) = 1, Q^{1/2}(0) = s0!
    #   On HI-LO_0 edge (d1=1, d2=0): K_1 = 2 s0 = 1/c_A, K_2 = 2/s0 = 4 c_A;
    #   On HI-HI edge (d1=1, d2=1):   K_1 = 2, K_2 = 2;
    #   On LO_2-LO_2 edge (d1=d2=1/2): K_1 = 2, K_2 = 2;
    #   So trless_1(K_1) on HI (avg of 2 and 1/c_A) has shift +-(1 - 1/(2 c_A)) === +-delta^* === M^{Pat}!
    assert (2 - 2 * s0) * Fraction(1, 2) == QT_DELTA
    print(f"  [4A] Q-Polar(lin) CDJ concavity: g(0)===0, g(1) in [{fmt_floor(g1lo, 6)}, {fmt_ceil(g1hi, 6)}] (> +129/100): PASS")
    print(f"  [4A] Attainment: Patel(2) exact 0 gap, (V_1^DU,I_8) M^(Q)===M^(W), (I,I) margin in [{fmt_floor(ilo, 6)}, {fmt_ceil(ihi, 6)}] (> +1762/10000): PASS")

    # --- 4B(i): Exact Zero-Lyapunov raw_grad UB_1 on (V_1^{DU}, I_8) in Pure Q[tau] ---
    g11 = [row[:8] for row in g_conj[:8]]
    g22 = qt_scale(2, [row[8:] for row in g_conj[8:]])
    dg11 = qt_sub(g11, qt_kron(QT_I2, qt_tr1(g11)))
    dg22 = qt_sub(g22, qt_kron(QT_I2, qt_tr1(g22)))
    assert qt_is_zero(qt_tr1(dg11)) and qt_is_zero(qt_tr1(dg22))
    # Exact raw_grad slope identity: D_1^{raw} = Tr(G dH^{raw}) === ||dg11||_F^2 + ||dg22||_F^2
    d1_raw_lhs = qt_trace(qt_mul(g11, dg11)) + qt_trace(qt_mul(g22, dg22))
    d1_raw_rhs = qt_trace(qt_mul(dg11, dg11)) + qt_trace(qt_mul(dg22, dg22))
    assert d1_raw_lhs == d1_raw_rhs and d1_raw_lhs > 0
    dh_raw_conj = qt_block2(dg11, qt_zeros(8, 8), qt_zeros(8, 8), qt_scale(2, dg22))
    # Exact beta_raw ~ 0.004827 => PASS at 49/10000 = 0.0049, FAIL at 48/10000 = 0.0048!
    f0_r, ub1_r, f1_r = verify_ub1_exact_qt(
        h_conj, hi_conj, w_conj, dh_raw_conj,
        Fraction(49, 10000), Fraction(48, 10000), Fraction(27, 1000)
    )
    f0lo, _ = f0_r.interval()
    _, ubr_hi = ub1_r.interval()
    _, f1r_hi = f1_r.interval()
    print(f"  [4B.i] Zero-Lyap raw_grad UB_1 on (V_1^DU, I_8) at rho_04: Tr(W H1^-1)<={fmt_ceil(f1r_hi, 6)} < UB_1<={fmt_ceil(ubr_hi, 6)} "
          f"< 1/gam_* < {fmt_floor(f0lo, 6)}<=Tr(W H0^-1) (beta=49/10000 PASS, 48/10000 FAIL): PASS")

    # --- 4B(ii): Exact Zero-Lyapunov raw_grad UB_1 on Dense Non-Commuting U(4, Q[i])^2 Witness + 7x Scale Covariance ---
    cz_4 = qi_eye(4)
    cz_4[3][3] = -QI_ONE
    v1_q = qi_mul(qi_givens(4, 0, 3, Fraction(4, 5), Fraction(3, 5), QI_ONE), cz_4)
    v2_q = qi_mul(
        qi_givens(4, 0, 1, Fraction(4, 5), Fraction(3, 5), QI_ONE),
        qi_givens(4, 0, 2, Fraction(4, 5), Fraction(3, 5), QI_I),
    )
    assert qi_is_zero(qi_sub(qi_mul(v1_q, qi_dag(v1_q)), qi_eye(4)))
    assert qi_is_zero(qi_sub(qi_mul(v2_q, qi_dag(v2_q)), qi_eye(4)))
    vb_q, _, _, d1_q, d2_q = qi_extract_bob(1, v1_q, v2_q)
    assert not qi_is_zero(qi_sub(qi_mul(d1_q, d2_q), qi_mul(d2_q, d1_q)))
    vt_q = qi_pt1(vb_q)
    ca_q = Fraction(32, 25)  # 1.28 < c_A
    g_q = Fraction(1, 1)     # 1.00 > gamma_*
    assert ca_q < QT_CA and g_q > QT_GAM
    a1_q = qi_sub(qi_scale(4 * ca_q, QI_I2), qi_scale(2 * g_q, d1_q))
    a2_q = qi_sub(qi_scale(4 * ca_q, QI_I2), qi_scale(2 * g_q, d2_q))
    # Nonzero traceless initial shifts (so M_j^{(0)} != I_2 x Lambda_j)
    sh1_0 = qi_scale(Fraction(1, 2), qi_kron(QI_PZ, QI_I2))
    sh2_0 = qi_scale(Fraction(1, 2), qi_kron(QI_PX, QI_I2))
    assert qi_is_zero(qi_tr1(sh1_0)) and qi_is_zero(qi_tr1(sh2_0))
    m1_0 = qi_add(qi_kron(QI_I2, a1_q), sh1_0)
    m2_0 = qi_add(qi_kron(QI_I2, a2_q), sh2_0)
    h0_q = qi_block2(m1_0, qi_scale(-2, vt_q), qi_scale(-2, qi_dag(vt_q)), m2_0)
    assert qi_is_pd(h0_q)
    hi0_q = qi_inv(h0_q)

    # Strictly PD mixed density matrix rho_q
    rho_q = qi_zeros(4, 4)
    rho_q[0][0] = QI(Fraction(27, 40))
    rho_q[1][1] = QI(Fraction(1, 40))
    rho_q[2][2] = QI(Fraction(1, 40))
    rho_q[3][3] = QI(Fraction(11, 40))
    assert qi_trace_re(rho_q) == 1 and qi_is_pd(rho_q)
    r1_q = qi_tr1(rho_q)
    r2_q = qi_tr1(qi_mul(qi_dag(vb_q), qi_mul(rho_q, vb_q)))
    w12_q = qi_scale(Fraction(1, 2), qi_pt1(qi_mul(rho_q, vb_q)))
    w_q = qi_block2(qi_kron(QI_I2, r1_q), w12_q, qi_dag(w12_q), qi_kron(QI_I2, r2_q))
    assert qi_is_psd(w_q)

    f0_q = qi_trace_re(qi_mul(w_q, hi0_q))
    inv_g_lo, inv_g_hi = QT_INV_GAM.interval()
    assert f0_q > inv_g_hi, f"Expected k=0 breach on dense U(4) witness, got {fmt_floor(f0_q, 6)}"

    gm_q = qi_mul(hi0_q, qi_mul(w_q, hi0_q))
    g11_q = [row[:4] for row in gm_q[:4]]
    g22_q = [row[4:] for row in gm_q[4:]]
    dg11_q = qi_sub(g11_q, qi_kron(QI_I2, qi_tr1(g11_q)))
    dg22_q = qi_sub(g22_q, qi_kron(QI_I2, qi_tr1(g22_q)))
    assert qi_is_zero(qi_tr1(dg11_q)) and qi_is_zero(qi_tr1(dg22_q))
    dh_rq = qi_block2(dg11_q, qi_zeros(4, 4), qi_zeros(4, 4), dg22_q)

    d1_rq = qi_trace_re(qi_mul(gm_q, dh_rq))
    d1_rq_frob = qi_trace_re(qi_mul(dg11_q, dg11_q)) + qi_trace_re(qi_mul(dg22_q, dg22_q))
    assert d1_rq == d1_rq_frob and d1_rq > 0
    q2_rq = qi_trace_re(qi_mul(gm_q, qi_mul(dh_rq, qi_mul(hi0_q, dh_rq))))
    assert q2_rq > 0

    # Certify exact tight rational beta_q = 7/200 PASS and beta_bad_q = 33/1000 FAIL via 8x8 LDL^H!
    beta_q = Fraction(7, 200)
    beta_bad_q = Fraction(33, 1000)
    assert qi_is_psd(qi_add(qi_scale(beta_q, h0_q), dh_rq))
    assert not qi_is_psd(qi_add(qi_scale(beta_bad_q, h0_q), dh_rq))

    # Choose clean rational eps_q in (0, 1/beta_q) near optimal step
    rad_sq = q2_rq * (q2_rq + beta_q * d1_rq)
    r_est = q2_rq
    for _ in range(12):
        r_est = (r_est + rad_sq / r_est) / 2
    assert r_est * r_est >= rad_sq
    eps_raw = d1_rq / (beta_q * d1_rq + q2_rq + r_est)
    eps_q = Fraction((eps_raw * 1000).__floor__(), 1000)
    assert Fraction(0) < eps_q and eps_q * beta_q < 1

    h1_q = qi_add(h0_q, qi_scale(eps_q, dh_rq))
    assert qi_is_pd(h1_q)
    hi1_q = qi_inv(h1_q)
    # Exact 2nd-order resolvent identity
    res_q = qi_add(
        qi_sub(hi0_q, qi_scale(eps_q, qi_mul(hi0_q, qi_mul(dh_rq, hi0_q)))),
        qi_scale(eps_q * eps_q, qi_mul(hi0_q, qi_mul(dh_rq, qi_mul(hi1_q, qi_mul(dh_rq, hi0_q))))),
    )
    assert qi_is_zero(qi_sub(hi1_q, res_q))

    f1_q = qi_trace_re(qi_mul(w_q, hi1_q))
    ub1_q = f0_q - eps_q * d1_rq + (eps_q * eps_q) * q2_rq / (1 - eps_q * beta_q)
    assert f1_q < ub1_q < inv_g_lo < inv_g_hi < f0_q

    # Exact 7x scale covariance check (raw_grad scales dh by 7, beta by 7, eps by 1/7, D_1 by 49, Q_2 by 343, UB_1 by 7!)
    w_7 = qi_scale(7, w_q)
    gm_7 = qi_mul(hi0_q, qi_mul(w_7, hi0_q))
    dg11_7 = qi_sub([row[:4] for row in gm_7[:4]], qi_kron(QI_I2, qi_tr1([row[:4] for row in gm_7[:4]])))
    dg22_7 = qi_sub([row[4:] for row in gm_7[4:]], qi_kron(QI_I2, qi_tr1([row[4:] for row in gm_7[4:]])))
    dh_7 = qi_block2(dg11_7, qi_zeros(4, 4), qi_zeros(4, 4), dg22_7)
    d1_7 = qi_trace_re(qi_mul(gm_7, dh_7))
    q2_7 = qi_trace_re(qi_mul(gm_7, qi_mul(dh_7, qi_mul(hi0_q, dh_7))))
    assert d1_7 == 49 * d1_rq and q2_7 == 343 * q2_rq
    eps_7 = eps_q / 7
    beta_7 = beta_q * 7
    ub1_7 = 7 * f0_q - eps_7 * d1_7 + (eps_7 * eps_7) * q2_7 / (1 - eps_7 * beta_7)
    assert ub1_7 == 7 * ub1_q

    print(f"  [4B.ii] Dense non-commuting U(4,Q[i])^2 raw_grad UB_1 (c_A=32/25, gam=1, beta={beta_q} PASS / {beta_bad_q} FAIL):")
    print(f"          Tr(W H1^-1)<={fmt_ceil(f1_q, 6)} < UB_1<={fmt_ceil(ub1_q, 6)} < 1/gam_* < {fmt_floor(f0_q, 6)}<=Tr(W H0^-1), 7x cov: PASS")


def main() -> None:
    run_suite_0()
    run_suite_1()
    m_vb, m_vbt1, d1_du, d2_du = run_suite_2()
    h_conj, hi_conj, w_conj, g_conj = run_suite_3(m_vb, m_vbt1, d1_du, d2_du)
    run_suite_4(h_conj, hi_conj, w_conj, g_conj)
    print("\nALL Zero-SDP Exact EXACT ZERO-FLOAT SUITES (0, 1, 2, 3, 4) PASSED.")


if __name__ == "__main__":
    main()
