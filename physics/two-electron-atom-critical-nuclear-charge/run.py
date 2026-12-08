#!/usr/bin/env python3
"""Certified two-sided enclosure for the two-electron atom critical nuclear charge Z_c.

Certifies:
    29/50 <= Z_c <= 45551413/50000000   (0.58 <= Z_c <= 0.91102826).

Upper bound (Z_c <= 45551413/50000000 = 0.91102826, within 3.6e-8 of Estienne et al. 2014):
  Explicit symmetric 5-shell Hylleraas trial wavefunction psi in H^1(R^6) (N = 299).
  All matrix elements of S, T = (1/2)||grad psi||^2, V_en, and V_ee are evaluated in
  100% exact rational arithmetic (fractions.Fraction) via closed-form bipolar integrals.
  A 40-digit mpmath shifted inverse iteration proposes a candidate coefficient vector c
  (untrusted), which is quantized to exact rationals and verified exclusively in exact
  fractions.Fraction arithmetic:
      c^T S c > 0   and   c^T (T - Z V_en + V_ee) c + (Z^2 / 2) (c^T S c) < 0.

Lower bound (Z_c >= 29/50 = 0.58):
  Elementary W = r1 + r2 integration-by-parts identity with completed radial squares
  and angular ground-state test g = exp(-v t / (2k)) on S^2 x S^2, splitting at
  max(r1, r2) <= 23/2 vs. > 23/2; all rational polynomial and AM-GM margins are
  verified fail-closed in exact fractions.Fraction arithmetic by verify_lower_bound_exact().

Zero assert statements: every invariant fails closed with RuntimeError.
"""

import json
import math
from fractions import Fraction
import sys

import mpmath
import numpy as np

LOWER_BOUND = Fraction(29, 50)           # 0.58
TARGET_Z = Fraction(45551413, 50000000)  # 0.91102826

MAX_N = 50
FACT = [math.factorial(i) for i in range(MAX_N)]
BINOM = [[math.comb(n, k) for k in range(n + 1)] for n in range(MAX_N)]


def half_I_exact(A, B, C, p, q):
    """Exact rational integral over the region r1 >= r2 of (c + 2) * I(a, b, c; p, q)."""
    if A < 0 or B < 0 or C < 1:
        raise RuntimeError(f"Invalid integral exponents: A={A}, B={B}, C={C}")
    if not (p > 0 and q > 0):
        raise RuntimeError(f"Non-positive decay exponents: p={p}, q={q}")
    pq = p + q
    inv_p = [Fraction(1)] * (A + C + 2)
    inv_pq = [Fraction(1)] * (B + A + C + 2)
    rp = Fraction(1) / p
    rpq = Fraction(1) / pq
    for i in range(1, len(inv_p)):
        inv_p[i] = inv_p[i - 1] * rp
    for i in range(1, len(inv_pq)):
        inv_pq[i] = inv_pq[i - 1] * rpq
    total = Fraction(0)
    for k in range(A + 1):
        bk = BINOM[A][k]
        for j in range(1, C + 1):
            px = A + C - k - j
            pr = B + k + j
            total += (
                (bk * BINOM[C][j] * (1 << j) * FACT[px] * FACT[pr])
                * inv_p[px + 1]
                * inv_pq[pr + 1]
            )
    return total


def I_exact(a, b, c, p, q, cache):
    """Exact rational value of (1/(8*pi^2)) * int_{R^6} r1^a r2^b r12^c exp(-p r1 - q r2) d^6 r."""
    key = (a, b, c, p, q)
    val = cache.get(key)
    if val is not None:
        return val
    A, B, C = a + 1, b + 1, c + 2
    val = (half_I_exact(A, B, C, p, q) + half_I_exact(B, A, C, q, p)) / C
    cache[key] = val
    return val


def prim_grad1_exact(a1, b1, c1, al1, be1, a2, b2, c2, al2, be2, cache):
    """Exact rational value of (1/(8*pi^2)) * int_{R^6} (grad_1 u . grad_1 v) d^6 r
    for u = r1^a1 r2^b1 r12^c1 exp(-al1 r1 - be1 r2), v = r1^a2 r2^b2 r12^c2 exp(-al2 r1 - be2 r2).
    """
    p = al1 + al2
    q = be1 + be2
    A, B, C = a1 + a2, b1 + b2, c1 + c2
    u1 = [(-al1, 0)]
    if a1 > 0:
        u1.append((Fraction(a1), -1))
    v1 = [(-al2, 0)]
    if a2 > 0:
        v1.append((Fraction(a2), -1))
    res = Fraction(0)
    for cu, du in u1:
        for cv, dv in v1:
            res += cu * cv * I_exact(A + du + dv, B, C, p, q, cache)
    if c1 > 0 and c2 > 0:
        res += (c1 * c2) * I_exact(A, B, C - 2, p, q, cache)
    if c2 > 0:
        for cu, du in u1:
            coef = Fraction(c2, 2) * cu
            res += coef * (
                I_exact(A + du + 1, B, C - 2, p, q, cache)
                + I_exact(A + du - 1, B, C, p, q, cache)
                - I_exact(A + du - 1, B + 2, C - 2, p, q, cache)
            )
    if c1 > 0:
        for cv, dv in v1:
            coef = Fraction(c1, 2) * cv
            res += coef * (
                I_exact(A + dv + 1, B, C - 2, p, q, cache)
                + I_exact(A + dv - 1, B, C, p, q, cache)
                - I_exact(A + dv - 1, B + 2, C - 2, p, q, cache)
            )
    return res


def verify_integral_identities(cache):
    """Independent exact self-checks of the bipolar integral and gradient formulas."""
    # 1. Hydrogenic product state psi = exp(-r1 - r2):
    #    (1/(8 pi^2)) ||psi||^2 = 1/8, <1/r1+1/r2>/S = 2, <1/r12>/S = 5/8, T/S = 1.
    s0 = I_exact(0, 0, 0, Fraction(2), Fraction(2), cache)
    ven0 = I_exact(-1, 0, 0, Fraction(2), Fraction(2), cache) + I_exact(0, -1, 0, Fraction(2), Fraction(2), cache)
    vee0 = I_exact(0, 0, -1, Fraction(2), Fraction(2), cache)
    t0 = prim_grad1_exact(0, 0, 0, Fraction(1), Fraction(1), 0, 0, 0, Fraction(1), Fraction(1), cache)
    if s0 != Fraction(1, 8):
        raise RuntimeError(f"1s^2 overlap check failed: {s0} != 1/8")
    if ven0 / s0 != Fraction(2):
        raise RuntimeError(f"1s^2 nuclear attraction check failed: {ven0/s0} != 2")
    if vee0 / s0 != Fraction(5, 8):
        raise RuntimeError(f"1s^2 electron repulsion check failed: {vee0/s0} != 5/8")
    if t0 / s0 != Fraction(1):
        raise RuntimeError(f"1s^2 kinetic energy check failed: {t0/s0} != 1")

    # 2. Correlated state f = r12 * exp(-r1 - r2):
    #    Verify <grad_1 f . grad_1 f> directly from the explicit gradient formula:
    #      grad_1 f = e^{-r1 - r2} (r12*(-r1_hat) + (r1-r2)/r12)
    #      |grad_1 f|^2 = e^{-2r1 - 2r2} (r12^2 + 1 - 2 * r1_hat . (r1 - r2))
    #      Since r1_hat . (r1 - r2) = (r1^2 + r12^2 - r2^2) / (2 r1),
    #      |grad_1 f|^2 = e^{-2r1 - 2r2} (r12^2 + 1 - r1 - r12^2/r1 + r2^2/r1).
    g1_formula = prim_grad1_exact(0, 0, 1, Fraction(1), Fraction(1), 0, 0, 1, Fraction(1), Fraction(1), cache)
    g1_direct = (
        I_exact(0, 0, 2, Fraction(2), Fraction(2), cache)
        + I_exact(0, 0, 0, Fraction(2), Fraction(2), cache)
        - I_exact(1, 0, 0, Fraction(2), Fraction(2), cache)
        - I_exact(-1, 0, 2, Fraction(2), Fraction(2), cache)
        + I_exact(-1, 2, 0, Fraction(2), Fraction(2), cache)
    )
    if g1_formula != g1_direct:
        raise RuntimeError(f"Correlated gradient check failed: {g1_formula} != {g1_direct}")


def build_basis():
    """Construct the 5-shell symmetric Hylleraas basis in H^1(R^6)."""
    shells = (
        (Fraction(91, 100), Fraction(91, 100), 6, True),   # compact
        (Fraction(91, 100), Fraction(1, 2),    7, False),  # mid-shell
        (Fraction(91, 100), Fraction(1, 5),    6, False),  # diffuse
        (Fraction(91, 100), Fraction(1, 16),   4, False),  # ultra-diffuse
        (Fraction(91, 100), Fraction(1, 64),   2, False),  # threshold tail
    )
    basis = []
    for al, be, dmax, sym in shells:
        if not (isinstance(al, Fraction) and isinstance(be, Fraction) and al > 0 and be > 0):
            raise RuntimeError(f"Basis exponents must be positive rationals: ({al}, {be})")
        for a in range(dmax + 1):
            for b in range((a if sym else 0), dmax + 1):
                for c in range(dmax + 1):
                    if a + b + c <= dmax:
                        if a < 0 or b < 0 or c < 0:
                            raise RuntimeError("Negative polynomial exponent in basis")
                        basis.append((a, b, c, al, be))
    if not basis:
        raise RuntimeError("Empty variational basis")
    return basis


def build_exact_matrices(basis, cache):
    """Build exact rational matrices S, T, V_en, V_ee in fractions.Fraction."""
    N = len(basis)
    S_ex = [[None] * N for _ in range(N)]
    T_ex = [[None] * N for _ in range(N)]
    Ven_ex = [[None] * N for _ in range(N)]
    Vee_ex = [[None] * N for _ in range(N)]

    for i in range(N):
        a1, b1, c1, al1, be1 = basis[i]
        terms_i = ((a1, b1, c1, al1, be1), (b1, a1, c1, be1, al1))
        for j in range(i, N):
            a2, b2, c2, al2, be2 = basis[j]
            terms_j = ((a2, b2, c2, al2, be2), (b2, a2, c2, be2, al2))
            s_ij = t_ij = ven_ij = vee_ij = Fraction(0)
            for ai, bi, ci, ali, bei in terms_i:
                for aj, bj, cj, alj, bej in terms_j:
                    p, q = ali + alj, bei + bej
                    A, B, C = ai + aj, bi + bj, ci + cj
                    s_ij += I_exact(A, B, C, p, q, cache)
                    ven_ij += I_exact(A - 1, B, C, p, q, cache) + I_exact(A, B - 1, C, p, q, cache)
                    vee_ij += I_exact(A, B, C - 1, p, q, cache)
                    g1 = prim_grad1_exact(ai, bi, ci, ali, bei, aj, bj, cj, alj, bej, cache)
                    g2 = prim_grad1_exact(bi, ai, ci, bei, ali, bj, aj, cj, bej, alj, cache)
                    t_ij += (g1 + g2) / 2
            S_ex[i][j] = S_ex[j][i] = s_ij
            T_ex[i][j] = T_ex[j][i] = t_ij
            Ven_ex[i][j] = Ven_ex[j][i] = ven_ij
            Vee_ex[i][j] = Vee_ex[j][i] = vee_ij
    return S_ex, T_ex, Ven_ex, Vee_ex


def find_candidate_coeffs(S_ex, T_ex, Ven_ex, Vee_ex, Z_exact):
    """Untrusted 40-digit shifted inverse iteration to propose exact rational trial coefficients."""
    N = len(S_ex)
    mpmath.mp.dps = 40
    Z_mp = mpmath.mpf(Z_exact.numerator) / Z_exact.denominator
    shift = -(Z_mp * Z_mp) / 2 - mpmath.mpf("1e-10")

    D_mp = [1 / mpmath.sqrt(mpmath.mpf(S_ex[i][i].numerator) / S_ex[i][i].denominator) for i in range(N)]
    A_mp = mpmath.matrix(N, N)
    S_mp = mpmath.matrix(N, N)
    for i in range(N):
        di = D_mp[i]
        for j in range(i, N):
            dj = D_mp[j]
            s_val = (mpmath.mpf(S_ex[i][j].numerator) / S_ex[i][j].denominator) * di * dj
            h_val = (
                mpmath.mpf(T_ex[i][j].numerator) / T_ex[i][j].denominator
                - Z_mp * (mpmath.mpf(Ven_ex[i][j].numerator) / Ven_ex[i][j].denominator)
                + (mpmath.mpf(Vee_ex[i][j].numerator) / Vee_ex[i][j].denominator)
            ) * di * dj
            S_mp[i, j] = S_mp[j, i] = s_val
            A_mp[i, j] = A_mp[j, i] = h_val - shift * s_val

    # Float64 initial guess
    S_f = np.array([[float(S_mp[i, j]) for j in range(N)] for i in range(N)], dtype=np.float64)
    A_f = np.array([[float(A_mp[i, j]) for j in range(N)] for i in range(N)], dtype=np.float64)
    ev, evec = np.linalg.eigh(S_f)
    keep = ev > 1e-13 * ev.max()
    X = evec[:, keep] / np.sqrt(ev[keep])
    _, evec_H = np.linalg.eigh(X.T @ A_f @ X)
    v = mpmath.matrix([mpmath.mpf(float(x)) for x in (X @ evec_H[:, 0])])

    # One step of 40-digit shifted inverse iteration
    v = mpmath.lu_solve(A_mp, S_mp * v)
    v = v / mpmath.sqrt((v.T * (S_mp * v))[0])

    SCALE = 10**24
    return [Fraction(int(mpmath.nint(D_mp[i] * v[i] * SCALE)), SCALE) for i in range(N)]


def verify_binding_exact(S_ex, T_ex, Ven_ex, Vee_ex, c_exact, Z_exact):
    """100% exact fractions.Fraction verification of ||psi||^2 > 0 and <psi|H_Z|psi> < (-Z^2/2)||psi||^2."""
    N = len(S_ex)
    if len(c_exact) != N:
        raise RuntimeError(f"Coefficient vector length {len(c_exact)} != basis size {N}")
    if not (isinstance(Z_exact, Fraction) and Z_exact > 0):
        raise RuntimeError(f"Target nuclear charge must be a positive Fraction, got {Z_exact}")
    for idx, ci in enumerate(c_exact):
        if not isinstance(ci, Fraction):
            raise RuntimeError(f"Coefficient {idx} is not an exact Fraction")

    norm_ex = Fraction(0)
    t_ex = Fraction(0)
    ven_ex = Fraction(0)
    vee_ex = Fraction(0)

    for i in range(N):
        ci = c_exact[i]
        if ci == 0:
            continue
        rs = rt = rven = rvee = Fraction(0)
        for j in range(N):
            cj = c_exact[j]
            if cj == 0:
                continue
            rs += S_ex[i][j] * cj
            rt += T_ex[i][j] * cj
            rven += Ven_ex[i][j] * cj
            rvee += Vee_ex[i][j] * cj
        norm_ex += ci * rs
        t_ex += ci * rt
        ven_ex += ci * rven
        vee_ex += ci * rvee

    if not (norm_ex > 0):
        raise RuntimeError(f"Trial wavefunction norm is not strictly positive: {norm_ex}")

    energy_num = t_ex - Z_exact * ven_ex + vee_ex
    thresh_num = -(Z_exact * Z_exact * norm_ex) / 2
    excess = energy_num - thresh_num
    if not (excess < 0):
        raise RuntimeError(
            f"Binding condition failed at Z={Z_exact}: "
            f"E - (-Z^2/2) = {float(excess / norm_ex):+.6e} >= 0"
        )
    return norm_ex, energy_num, excess


def verify_lower_bound_exact(Z_lb):
    """Exact rational verification of all algebraic margins in the W = r1 + r2 lower bound Z_c >= 29/50.

    For Z = 29/50, 2Z - 1 = 4/25 > 0. Let R_cut = 23/2:
      Case 1 (max(r_i) <= R_cut): k >= 2/R_cut = 4/23.
        - Radial penalty: Z*(sqrt(2 - 4v) - 1) >= (1 - 4v)/5 on v in [0, 1/4],
          equivalent (since Z + (1 - 4v)/5 >= Z > 0) to the concave quadratic
          Q1(v) = Z^2 (2 - 4v) - (Z + (1 - 4v)/5)^2 >= 0 at endpoints v = 0 and v = 1/4.
        - Radial + angular bound: f(v) = (1 - 4v)/5 + v - v^2 / (4 k_min)
          = 1/5 + v/5 - (R_cut / 8) v^2 is concave on [0, 1/4], so its minimum is
          min(f(0), f(1/4)) > 2Z - 1.
      Case 2 (max(r_i) > R_cut): y = Z * max(r_i) > a = Z * R_cut = 667/100 > 1.
        - With B = (1 - 1/a)^2 and q = (2Z - 1)/Z = 8/29,
          P/Z >= ((1 + B)x - 2 + 1/x) / (2(1 + x/a)) >= q by AM-GM iff
          margin2 = (1 + B - 2q/a) - (1 + q)^2 >= 0 (strictly positive).
    """
    if not (isinstance(Z_lb, Fraction) and Fraction(1, 2) < Z_lb < 1):
        raise RuntimeError(f"Invalid lower-bound charge Z_lb={Z_lb}")
    rhs = 2 * Z_lb - 1
    R_cut = Fraction(23, 2)
    k_min = Fraction(2) / R_cut  # 4/23

    # Case 1a: Q1(v) = Z^2(2 - 4v) - (Z + (1 - 4v)/5)^2 is concave (coeff of v^2 is -16/25 < 0)
    for v_ep in (Fraction(0), Fraction(1, 4)):
        lhs_lin = Z_lb + (1 - 4 * v_ep) / 5
        if not (lhs_lin > 0):
            raise RuntimeError(f"Case 1a linear RHS non-positive at v={v_ep}: {lhs_lin}")
        q1_val = Z_lb * Z_lb * (2 - 4 * v_ep) - lhs_lin * lhs_lin
        if not (q1_val >= 0):
            raise RuntimeError(f"Case 1a radial bound failed at v={v_ep}: Q1={q1_val}")

    # Case 1b: f(v) = 1/5 + v/5 - v^2/(4*k_min) is concave (coeff of v^2 is -1/(4*k_min) < 0)
    for v_ep in (Fraction(0), Fraction(1, 4)):
        f_val = Fraction(1, 5) + v_ep / 5 - (v_ep * v_ep) / (4 * k_min)
        if not (f_val > rhs):
            raise RuntimeError(f"Case 1b combined bound failed at v={v_ep}: f={f_val} <= {rhs}")

    # Case 2: y >= a = Z_lb * R_cut > 1, B = (1 - 1/a)^2, q = (2Z - 1)/Z
    a = Z_lb * R_cut
    if not (a > 1):
        raise RuntimeError(f"Case 2 threshold a={a} <= 1")
    B = (1 - Fraction(1) / a) ** 2
    q = rhs / Z_lb
    coeff_x = 1 + B - 2 * q / a
    margin2 = coeff_x - (1 + q) ** 2
    if not (coeff_x > 0 and margin2 > 0):
        raise RuntimeError(f"Case 2 AM-GM margin failed: coeff_x={coeff_x}, margin2={margin2}")
    return margin2


def main():
    if not (LOWER_BOUND < TARGET_Z):
        raise RuntimeError("Certified interval is empty or inverted")

    lb_margin = verify_lower_bound_exact(LOWER_BOUND)

    cache = {}
    verify_integral_identities(cache)
    basis = build_basis()
    S_ex, T_ex, Ven_ex, Vee_ex = build_exact_matrices(basis, cache)
    c_exact = find_candidate_coeffs(S_ex, T_ex, Ven_ex, Vee_ex, TARGET_Z)
    norm_ex, energy_num, excess = verify_binding_exact(S_ex, T_ex, Ven_ex, Vee_ex, c_exact, TARGET_Z)

    print(
        f"Exact rational lower bound Z_c >= {LOWER_BOUND} ({float(LOWER_BOUND):.4f}): "
        f"Case 1 min = 41/256 > 4/25, Case 2 AM-GM margin = {lb_margin} > 0 [CERTIFIED]",
        file=sys.stderr,
    )
    print(
        f"Exact rational upper bound at Z = {TARGET_Z} ({float(TARGET_Z):.8f}), N = {len(basis)}: "
        f"E - (-Z^2/2) = {float(excess / norm_ex):+.6e} < 0 [CERTIFIED]",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [
        f"{LOWER_BOUND.numerator}/{LOWER_BOUND.denominator}",
        f"{TARGET_Z.numerator}/{TARGET_Z.denominator}",
    ]}))


if __name__ == "__main__":
    main()
