#!/usr/bin/env python3
"""
Rigorous computer-assisted proof of permanent escape and global non-collision
for Burrau's Pythagorean three-body problem (m1=3, m2=4, m3=5).

Method:
  1. Exact reduction to 8D Jacobi coordinates (r = q3 - q2, R = q1 - (4q2+5q3)/9).
  2. Validated high-order scaled Taylor ODE integration on [0, T_exact]
     (order N = 28, 256-bit center precision, tol = 1e-43, T_exact = sum(h_k)
     accumulated as an exact dyadic Fraction, reaching T_exact ~ 61.4626):
     - High-precision (256-bit) mpmath.libmp interval arithmetic for the center
       trajectory P_N(h; x_hat).
     - Pure IEEE-754 outward-rounded (math.nextafter) float64 interval arithmetic
       in scaled time s = (t - t_k)/h in [0, 1] (eliminating overflow/underflow
       at close approaches such as r23 ~ 4.14e-4 near t = 15.83) for the Taylor
       a priori enclosure Y_k on [t_k, t_{k+1}] (proving existence, uniqueness,
       and zero collisions on [t_k, t_{k+1}]) and exact Lagrange remainder.
     - Vectorized midpoint-radius interval arithmetic with Higham's rigorous
       dot-product error bound (gamma_n = n*u/(1-n*u)) for the exact tangent
       derivative D_x P_N(h; X_k) of the truncated Taylor map.
     - Parallelotope / conditional column-pivoted QR enclosure (Lohner's method)
       with rigorous Neumann-series matrix inversion to prevent wrapping.
  3. Independent 256-bit exact-Fraction checks of both conserved integrals
     (-769/60 in E(X(T_exact)) and 0 in L_tot(X(T_exact))), followed by a
     self-contained elementary bootstrap theorem at T_exact (r_* = 8/5 = 1.6,
     verified in 256-bit interval arithmetic) proving permanent escape
     (|R(t)| -> inf), bounded binary (|r(t)| < r_*), and strictly positive
     binary angular momentum (|L23(t)| >= L_min > 0 => |r(t)| >= r_min > 0)
     for all t >= T_exact.

Output on final stdout line:
    {"interval": ["1", "1"]}
"""

from fractions import Fraction
import json
import math
import sys
import time
import numpy as np
from mpmath.libmp import (
    from_int, from_float, to_float, finf, fninf, fnan,
    mpf_add, mpf_sub, mpf_mul, mpf_div, mpf_neg, mpf_gt, mpf_lt,
    round_floor, round_ceiling,
    mpi_add, mpi_sub, mpi_mul, mpi_div, mpi_sqrt, mpi_neg, mpi_mid, mpi_delta,
)

# ---------------------------------------------------------------------------
# 1. Fast scalar IEEE-754 float64 interval arithmetic via math.nextafter
# ---------------------------------------------------------------------------

_na = math.nextafter
_inf = math.inf
_ninf = -math.inf
_sqrt = math.sqrt
_isfinite = math.isfinite

def _check_scalar_iv(a):
    lo, hi = a
    if not (_isfinite(lo) and _isfinite(hi) and lo <= hi):
        raise ValueError(f"Invalid or non-finite scalar interval: {a}")
    return a

def mpf_to_fraction(x):
    if x in (finf, fninf, fnan):
        raise ValueError(f"Non-finite mpf encountered: {x}")
    sign, man, exp, _bc = x
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(2) ** exp) if exp >= 0 else Fraction(man, 1 << (-exp))
    return -val if sign else val

def _check_mpf_iv(iv):
    lo, hi = iv
    if lo in (finf, fninf, fnan) or hi in (finf, fninf, fnan) or mpf_gt(lo, hi):
        raise ValueError(f"Invalid or non-finite libmp interval: {iv}")
    return iv

def format_directed_dec(q, decimals=18, mode="floor"):
    scale = 10 ** decimals
    num = q.numerator * scale
    den = q.denominator
    if mode == "floor":
        scaled = num // den
    elif mode == "ceil":
        scaled = -((-num) // den)
    else:
        raise ValueError(f"Unknown rounding mode: {mode}")
    sign = "-" if scaled < 0 else ""
    a = abs(scaled)
    ip, fp = divmod(a, scale)
    s = f"{sign}{ip}.{fp:0{decimals}d}"
    parsed = Fraction(s)
    if mode == "floor":
        assert parsed <= q, f"Directed floor format failed: {parsed} > {q}"
    else:
        assert parsed >= q, f"Directed ceil format failed: {parsed} < {q}"
    return s

def s_rat(num, den):
    q = float(num) / float(den)
    p, d = q.as_integer_ratio()
    if p * den == num * d:
        return (q, q)
    lo = _na(q, _ninf)
    hi = _na(q, _inf)
    assert Fraction(lo) <= Fraction(num, den) <= Fraction(hi), (
        f"s_rat enclosure failed for {num}/{den}: [{lo}, {hi}]"
    )
    return (lo, hi)

def s_add(a, b):
    return (_na(a[0] + b[0], _ninf), _na(a[1] + b[1], _inf))

def s_sub(a, b):
    return (_na(a[0] - b[1], _ninf), _na(a[1] - b[0], _inf))

def s_neg(a):
    return (-a[1], -a[0])

def s_scale(a, c):
    if c >= 0.0:
        return (_na(a[0] * c, _ninf), _na(a[1] * c, _inf))
    return (_na(a[1] * c, _ninf), _na(a[0] * c, _inf))

def s_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = p1 if p1 < p2 else p2
    if p3 < lo: lo = p3
    if p4 < lo: lo = p4
    hi = p1 if p1 > p2 else p2
    if p3 > hi: hi = p3
    if p4 > hi: hi = p4
    return (_na(lo, _ninf), _na(hi, _inf))

def s_sq(a):
    a0, a1 = a
    if a0 > 0.0:
        return (_na(a0 * a0, _ninf), _na(a1 * a1, _inf))
    if a1 < 0.0:
        return (_na(a1 * a1, _ninf), _na(a0 * a0, _inf))
    m = -a0 if -a0 > a1 else a1
    return (0.0, _na(m * m, _inf))

def s_div(a, b):
    b0, b1 = b
    if not (b0 > 0.0 or b1 < 0.0):
        raise ZeroDivisionError("Interval division by interval containing zero")
    a0, a1 = a
    q1 = a0 / b0
    q2 = a0 / b1
    q3 = a1 / b0
    q4 = a1 / b1
    lo = q1 if q1 < q2 else q2
    if q3 < lo: lo = q3
    if q4 < lo: lo = q4
    hi = q1 if q1 > q2 else q2
    if q3 > hi: hi = q3
    if q4 > hi: hi = q4
    return (_na(lo, _ninf), _na(hi, _inf))

def s_sqrt(a):
    a0, a1 = a
    if a0 < 0.0:
        raise ValueError("Interval sqrt of negative number")
    lo = 0.0 if a0 == 0.0 else _na(_sqrt(a0), _ninf)
    return (lo, _na(_sqrt(a1), _inf))

def s_to_midrad(a):
    lo, hi = a
    m = 0.5 * (lo + hi)
    r1 = _na(m - lo, _inf)
    r2 = _na(hi - m, _inf)
    return (m, r1 if r1 > r2 else r2)

F_5_9 = s_rat(5, 9)
F_4_9 = s_rat(4, 9)
F_16_3 = s_rat(16, 3)
F_20_3 = s_rat(20, 3)
MR_5_9 = s_to_midrad(F_5_9)
MR_4_9 = s_to_midrad(F_4_9)
MR_16_3 = s_to_midrad(F_16_3)
MR_20_3 = s_to_midrad(F_20_3)

# ---------------------------------------------------------------------------
# 2. Vectorized NumPy interval matrix helpers + Midpoint-Radius AD
# ---------------------------------------------------------------------------

GAMMA = 2.0 ** -44
R_UP = 1.0 + 2.0 ** -44
TINY = 2.0 ** -960
U_SAFE = 2.0 ** -50

def _check_finite_arr(arr):
    if not np.all(np.isfinite(arr)):
        raise ValueError("Non-finite float64 array encountered")

def _check_iv_pair(lo, hi):
    _check_finite_arr(lo)
    _check_finite_arr(hi)
    if np.any(lo > hi):
        raise ValueError("Inverted float64 interval array encountered")

def _verify_rational_constants(prec):
    """Startup self-test asserting exact rational containment for all constants."""
    for (num, den, f_iv, mr_iv) in [
        (5, 9, F_5_9, MR_5_9),
        (4, 9, F_4_9, MR_4_9),
        (16, 3, F_16_3, MR_16_3),
        (20, 3, F_20_3, MR_20_3),
    ]:
        exact = Fraction(num, den)
        assert _isfinite(f_iv[0]) and _isfinite(f_iv[1]) and f_iv[0] < f_iv[1]
        assert Fraction(f_iv[0]) <= exact <= Fraction(f_iv[1])
        m, r = mr_iv
        assert _isfinite(m) and _isfinite(r) and r > 0.0
        assert Fraction(m) - Fraction(r) <= exact <= Fraction(m) + Fraction(r)
    for (num, den) in [(5, 9), (4, 9), (16, 3), (20, 3), (4, 3), (-769, 60)]:
        exact = Fraction(num, den)
        iv = mpi_div((from_int(num), from_int(num)), (from_int(den), from_int(den)), prec)
        _check_mpf_iv(iv)
        assert mpf_to_fraction(iv[0]) <= exact <= mpf_to_fraction(iv[1])

def mr_add(am, ar, bm, br):
    m = am + bm
    r = (ar + br + U_SAFE * np.abs(m) + TINY) * R_UP
    return m, r

def mr_sub(am, ar, bm, br):
    m = am - bm
    r = (ar + br + U_SAFE * np.abs(m) + TINY) * R_UP
    return m, r

def mr_scale_s(sm, sr, vm, vr):
    m = sm * vm
    r = (abs(sm) * vr + sr * (np.abs(vm) + vr) + U_SAFE * np.abs(m) + TINY) * R_UP
    return m, r

def mr_scale_exact(c, vm, vr):
    m = c * vm
    r = (abs(c) * vr + U_SAFE * np.abs(m) + TINY) * R_UP
    return m, r

def mr_conv_mat(a_m, a_r, B_m, B_r):
    if a_m.shape[0] > 64:
        raise ValueError(f"Convolution length {a_m.shape[0]} exceeds GAMMA bound limit 64")
    m = a_m @ B_m
    abs_am = np.abs(a_m)
    abs_Bm = np.abs(B_m)
    err_dot = GAMMA * (abs_am @ abs_Bm)
    rad_prop = abs_am @ B_r + a_r @ (abs_Bm + B_r)
    r = (rad_prop + err_dot + TINY) * R_UP
    return m, r

def i_matmul_f64(A, B):
    A0, A1 = A
    B0, B1 = B
    lo = np.zeros((8, 8), dtype=np.float64)
    hi = np.zeros((8, 8), dtype=np.float64)
    for k in range(8):
        a0 = A0[:, k:k+1]; a1 = A1[:, k:k+1]
        b0 = B0[k:k+1, :]; b1 = B1[k:k+1, :]
        p1 = a0 * b0; p2 = a0 * b1; p3 = a1 * b0; p4 = a1 * b1
        plo = np.nextafter(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), -np.inf)
        phi = np.nextafter(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)), np.inf)
        lo = np.nextafter(lo + plo, -np.inf)
        hi = np.nextafter(hi + phi, np.inf)
    _check_iv_pair(lo, hi)
    return (lo, hi)

def i_matvec_abs_hi(A, r):
    absA = np.maximum(np.abs(A[0]), np.abs(A[1]))
    out = np.zeros(8, dtype=np.float64)
    for j in range(8):
        prod = np.nextafter(absA[:, j] * r[j], np.inf)
        out = np.nextafter(out + prod, np.inf)
    _check_finite_arr(out)
    return out

def invert_matrix_rigorous(A):
    R = np.linalg.inv(A)
    RA = i_matmul_f64((R, R), (A, A))
    I8 = np.eye(8, dtype=np.float64)
    E_lo = np.nextafter(I8 - RA[1], -np.inf)
    E_hi = np.nextafter(I8 - RA[0], np.inf)
    absE = np.maximum(np.abs(E_lo), np.abs(E_hi))
    normE = 0.0
    for i in range(8):
        s = 0.0
        for j in range(8):
            s = _na(s + float(absE[i, j]), _inf)
        if s > normE:
            normE = s
    if not (normE < 0.5):
        raise ValueError(f"Matrix inversion failed: ||I - RA||_inf = {normE}")
    absR = np.abs(R)
    normR = 0.0
    for i in range(8):
        s = 0.0
        for j in range(8):
            s = _na(s + float(absR[i, j]), _inf)
        if s > normR:
            normR = s
    denom_lo = _na(1.0 - normE, _ninf)
    rho = _na(_na(normE / denom_lo, _inf) * normR, _inf)
    lo = np.nextafter(R - rho, -np.inf)
    hi = np.nextafter(R + rho, np.inf)
    _check_iv_pair(lo, hi)
    return (lo, hi)

# ---------------------------------------------------------------------------
# 3. Scaled Taylor coefficients (c_tilde[k] = c[k] * h^k) + Scaled Jacobian
# ---------------------------------------------------------------------------

def jacobi_taylor_scaled_f64(X, order, h):
    """
    Compute rigorous scaled float64 interval Taylor coefficients
        ct[i][k] = c[i][k] * h^k   for i=0..3, k=0..order
    so that q_i(t_0 + h*s) = sum_{k=0}^order ct[i][k] * s^k for s in [0, 1].
    Eliminates overflow/underflow at arbitrarily close approaches.
    Verifies s_p[0] > 0 for all pairs p=0,1,2.
    """
    h_iv = (h, h)
    h2_iv = s_sq(h_iv)
    ct = [[(0.0, 0.0)] * (order + 1) for _ in range(4)]
    for i in range(4):
        ct[i][0] = (float(X[0][i]), float(X[1][i]))
        ct[i][1] = s_scale((float(X[0][i + 4]), float(X[1][i + 4])), h)

    dx = [[None] * order for _ in range(3)]
    dy = [[None] * order for _ in range(3)]
    s = [[None] * order for _ in range(3)]
    u = [[None] * order for _ in range(3)]

    for k in range(order - 1):
        rxk, ryk, Rxk, Ryk = ct[0][k], ct[1][k], ct[2][k], ct[3][k]
        dx[0][k], dy[0][k] = rxk, ryk
        dx[1][k] = s_neg(s_add(Rxk, s_mul(F_5_9, rxk)))
        dy[1][k] = s_neg(s_add(Ryk, s_mul(F_5_9, ryk)))
        dx[2][k] = s_sub(s_mul(F_4_9, rxk), Rxk)
        dy[2][k] = s_sub(s_mul(F_4_9, ryk), Ryk)

        for p in range(3):
            dxp, dyp = dx[p], dy[p]
            if k == 0:
                sk = s_add(s_sq(dxp[0]), s_sq(dyp[0]))
                if not (sk[0] > 0.0 and _isfinite(sk[1])):
                    raise ValueError(f"Collision or non-finite distance in pair {p}: s={sk}")
                s[p][0] = sk
                r0 = s_sqrt(sk)
                u[p][0] = s_div((1.0, 1.0), s_mul(sk, r0))
            else:
                sk = (0.0, 0.0)
                half = k // 2
                for m in range(half):
                    t = s_add(s_mul(dxp[m], dxp[k - m]), s_mul(dyp[m], dyp[k - m]))
                    sk = s_add(sk, s_scale(t, 2.0))
                if k % 2 == 0:
                    sk = s_add(sk, s_add(s_sq(dxp[half]), s_sq(dyp[half])))
                else:
                    t = s_add(s_mul(dxp[half], dxp[k - half]), s_mul(dyp[half], dyp[k - half]))
                    sk = s_add(sk, s_scale(t, 2.0))
                s[p][k] = sk

                acc = (0.0, 0.0)
                sp, up = s[p], u[p]
                for m in range(1, k + 1):
                    acc = s_add(acc, s_scale(s_mul(sp[m], up[k - m]), float(2 * k + m)))
                u[p][k] = s_neg(s_div(acc, s_scale(sp[0], float(2 * k))))

        fx = [None, None, None]
        fy = [None, None, None]
        for p in range(3):
            dxp, dyp, up = dx[p], dy[p], u[p]
            ax = (0.0, 0.0)
            ay = (0.0, 0.0)
            for m in range(k + 1):
                um = up[k - m]
                ax = s_add(ax, s_mul(dxp[m], um))
                ay = s_add(ay, s_mul(dyp[m], um))
            fx[p], fy[p] = ax, ay

        arx = s_add(s_scale(fx[0], -9.0), s_scale(s_sub(fx[1], fx[2]), 3.0))
        ary = s_add(s_scale(fy[0], -9.0), s_scale(s_sub(fy[1], fy[2]), 3.0))
        aRx = s_add(s_mul(F_16_3, fx[1]), s_mul(F_20_3, fx[2]))
        aRy = s_add(s_mul(F_16_3, fy[1]), s_mul(F_20_3, fy[2]))

        fac = s_div(h2_iv, (float((k + 1) * (k + 2)), float((k + 1) * (k + 2))))
        ct[0][k + 2] = s_mul(arx, fac)
        ct[1][k + 2] = s_mul(ary, fac)
        ct[2][k + 2] = s_mul(aRx, fac)
        ct[3][k + 2] = s_mul(aRy, fac)
        for i in range(4):
            _check_scalar_iv(ct[i][k + 2])

    return ct

def jacobi_jacobian_scaled_f64(ct_box, order, h):
    """
    Compute rigorous (8,8) interval enclosure of D_x P_N(h; X_k) in scaled time
    s in [0, 1] using precomputed scaled Taylor coefficients ct_box[4][order+1].
    """
    h2_iv = s_sq((h, h))
    dc_m = np.zeros((4, order + 1, 8), dtype=np.float64)
    dc_r = np.zeros((4, order + 1, 8), dtype=np.float64)
    for i in range(4):
        dc_m[i, 0, i] = 1.0
        dc_m[i, 1, i + 4] = h

    dx_m = np.zeros((3, order), dtype=np.float64)
    dx_r = np.zeros((3, order), dtype=np.float64)
    dy_m = np.zeros((3, order), dtype=np.float64)
    dy_r = np.zeros((3, order), dtype=np.float64)
    ddx_m = np.zeros((3, order, 8), dtype=np.float64)
    ddx_r = np.zeros((3, order, 8), dtype=np.float64)
    ddy_m = np.zeros((3, order, 8), dtype=np.float64)
    ddy_r = np.zeros((3, order, 8), dtype=np.float64)

    s_m = np.zeros((3, order), dtype=np.float64)
    s_r = np.zeros((3, order), dtype=np.float64)
    ds_m = np.zeros((3, order, 8), dtype=np.float64)
    ds_r = np.zeros((3, order, 8), dtype=np.float64)

    u_m = np.zeros((3, order), dtype=np.float64)
    u_r = np.zeros((3, order), dtype=np.float64)
    du_m = np.zeros((3, order, 8), dtype=np.float64)
    du_r = np.zeros((3, order, 8), dtype=np.float64)

    dx_iv = [[None] * order for _ in range(3)]
    dy_iv = [[None] * order for _ in range(3)]
    s_iv = [[None] * order for _ in range(3)]
    u_iv = [[None] * order for _ in range(3)]

    for k in range(order - 1):
        rxk, ryk, Rxk, Ryk = ct_box[0][k], ct_box[1][k], ct_box[2][k], ct_box[3][k]
        dx_iv[0][k], dy_iv[0][k] = rxk, ryk
        dx_iv[1][k] = s_neg(s_add(Rxk, s_mul(F_5_9, rxk)))
        dy_iv[1][k] = s_neg(s_add(Ryk, s_mul(F_5_9, ryk)))
        dx_iv[2][k] = s_sub(s_mul(F_4_9, rxk), Rxk)
        dy_iv[2][k] = s_sub(s_mul(F_4_9, ryk), Ryk)

        for p in range(3):
            dx_m[p, k], dx_r[p, k] = s_to_midrad(dx_iv[p][k])
            dy_m[p, k], dy_r[p, k] = s_to_midrad(dy_iv[p][k])

        ddx_m[0, k], ddx_r[0, k] = dc_m[0, k], dc_r[0, k]
        ddy_m[0, k], ddy_r[0, k] = dc_m[1, k], dc_r[1, k]

        txm, txr = mr_scale_s(MR_5_9[0], MR_5_9[1], dc_m[0, k], dc_r[0, k])
        m1, r1 = mr_add(dc_m[2, k], dc_r[2, k], txm, txr)
        ddx_m[1, k], ddx_r[1, k] = -m1, r1

        tym, tyr = mr_scale_s(MR_5_9[0], MR_5_9[1], dc_m[1, k], dc_r[1, k])
        m1, r1 = mr_add(dc_m[3, k], dc_r[3, k], tym, tyr)
        ddy_m[1, k], ddy_r[1, k] = -m1, r1

        txm, txr = mr_scale_s(MR_4_9[0], MR_4_9[1], dc_m[0, k], dc_r[0, k])
        ddx_m[2, k], ddx_r[2, k] = mr_sub(txm, txr, dc_m[2, k], dc_r[2, k])

        tym, tyr = mr_scale_s(MR_4_9[0], MR_4_9[1], dc_m[1, k], dc_r[1, k])
        ddy_m[2, k], ddy_r[2, k] = mr_sub(tym, tyr, dc_m[3, k], dc_r[3, k])

        for p in range(3):
            if k == 0:
                sk = s_add(s_sq(dx_iv[p][0]), s_sq(dy_iv[p][0]))
                s_iv[p][0] = sk
                s_m[p, 0], s_r[p, 0] = s_to_midrad(sk)
                r0 = s_sqrt(sk)
                u0 = s_div((1.0, 1.0), s_mul(sk, r0))
                u_iv[p][0] = u0
                u_m[p, 0], u_r[p, 0] = s_to_midrad(u0)

                t1m, t1r = mr_scale_s(dx_m[p, 0], dx_r[p, 0], ddx_m[p, 0], ddx_r[p, 0])
                t2m, t2r = mr_scale_s(dy_m[p, 0], dy_r[p, 0], ddy_m[p, 0], ddy_r[p, 0])
                sm_, sr_ = mr_add(t1m, t1r, t2m, t2r)
                ds_m[p, 0], ds_r[p, 0] = mr_scale_exact(2.0, sm_, sr_)

                cu = s_scale(s_div(u0, sk), -1.5)
                cum, cur = s_to_midrad(cu)
                du_m[p, 0], du_r[p, 0] = mr_scale_s(cum, cur, ds_m[p, 0], ds_r[p, 0])
            else:
                sk = (0.0, 0.0)
                half = k // 2
                dxp, dyp = dx_iv[p], dy_iv[p]
                for m in range(half):
                    t = s_add(s_mul(dxp[m], dxp[k - m]), s_mul(dyp[m], dyp[k - m]))
                    sk = s_add(sk, s_scale(t, 2.0))
                if k % 2 == 0:
                    sk = s_add(sk, s_add(s_sq(dxp[half]), s_sq(dyp[half])))
                else:
                    t = s_add(s_mul(dxp[half], dxp[k - half]), s_mul(dyp[half], dyp[k - half]))
                    sk = s_add(sk, s_scale(t, 2.0))
                s_iv[p][k] = sk
                s_m[p, k], s_r[p, k] = s_to_midrad(sk)

                t1m, t1r = mr_conv_mat(dx_m[p, :k+1], dx_r[p, :k+1], ddx_m[p, k::-1], ddx_r[p, k::-1])
                t2m, t2r = mr_conv_mat(dy_m[p, :k+1], dy_r[p, :k+1], ddy_m[p, k::-1], ddy_r[p, k::-1])
                sm_, sr_ = mr_add(t1m, t1r, t2m, t2r)
                ds_m[p, k], ds_r[p, k] = mr_scale_exact(2.0, sm_, sr_)

                acc = (0.0, 0.0)
                sp, up = s_iv[p], u_iv[p]
                for m in range(1, k + 1):
                    acc = s_add(acc, s_scale(s_mul(sp[m], up[k - m]), float(2 * k + m)))
                denom_iv = s_scale(sp[0], float(2 * k))
                uk = s_neg(s_div(acc, denom_iv))
                u_iv[p][k] = uk
                u_m[p, k], u_r[p, k] = s_to_midrad(uk)

                w = np.arange(2 * k + 1, 3 * k + 1, dtype=np.float64)
                wu_m = w * u_m[p, k-1::-1]
                wu_r = (w * u_r[p, k-1::-1] + U_SAFE * np.abs(wu_m) + TINY) * R_UP
                tAm, tAr = mr_conv_mat(wu_m, wu_r, ds_m[p, 1:k+1], ds_r[p, 1:k+1])

                ws_m = w * s_m[p, 1:k+1]
                ws_r = (w * s_r[p, 1:k+1] + U_SAFE * np.abs(ws_m) + TINY) * R_UP
                tBm, tBr = mr_conv_mat(ws_m, ws_r, du_m[p, k-1::-1], du_r[p, k-1::-1])
                dacc_m, dacc_r = mr_add(tAm, tAr, tBm, tBr)

                c2k_uk = s_scale(uk, float(2 * k))
                c2km, c2kr = s_to_midrad(c2k_uk)
                tCm, tCr = mr_scale_s(c2km, c2kr, ds_m[p, 0], ds_r[p, 0])
                dacc_m, dacc_r = mr_add(dacc_m, dacc_r, tCm, tCr)

                inv_denom = s_div((-1.0, -1.0), denom_iv)
                idm, idr = s_to_midrad(inv_denom)
                du_m[p, k], du_r[p, k] = mr_scale_s(idm, idr, dacc_m, dacc_r)

        dfx_m = [None, None, None]; dfx_r = [None, None, None]
        dfy_m = [None, None, None]; dfy_r = [None, None, None]
        for p in range(3):
            a1m, a1r = mr_conv_mat(u_m[p, k::-1], u_r[p, k::-1], ddx_m[p, :k+1], ddx_r[p, :k+1])
            a2m, a2r = mr_conv_mat(dx_m[p, :k+1], dx_r[p, :k+1], du_m[p, k::-1], du_r[p, k::-1])
            dfx_m[p], dfx_r[p] = mr_add(a1m, a1r, a2m, a2r)

            b1m, b1r = mr_conv_mat(u_m[p, k::-1], u_r[p, k::-1], ddy_m[p, :k+1], ddy_r[p, :k+1])
            b2m, b2r = mr_conv_mat(dy_m[p, :k+1], dy_r[p, :k+1], du_m[p, k::-1], du_r[p, k::-1])
            dfy_m[p], dfy_r[p] = mr_add(b1m, b1r, b2m, b2r)

        fac_iv = s_div(h2_iv, (float((k + 1) * (k + 2)), float((k + 1) * (k + 2))))
        fm, fr = s_to_midrad(fac_iv)

        t1m, t1r = mr_scale_exact(-9.0, dfx_m[0], dfx_r[0])
        dm, dr = mr_sub(dfx_m[1], dfx_r[1], dfx_m[2], dfx_r[2])
        t2m, t2r = mr_scale_exact(3.0, dm, dr)
        am, ar = mr_add(t1m, t1r, t2m, t2r)
        dc_m[0, k + 2], dc_r[0, k + 2] = mr_scale_s(fm, fr, am, ar)

        t1m, t1r = mr_scale_exact(-9.0, dfy_m[0], dfy_r[0])
        dm, dr = mr_sub(dfy_m[1], dfy_r[1], dfy_m[2], dfy_r[2])
        t2m, t2r = mr_scale_exact(3.0, dm, dr)
        am, ar = mr_add(t1m, t1r, t2m, t2r)
        dc_m[1, k + 2], dc_r[1, k + 2] = mr_scale_s(fm, fr, am, ar)

        t1m, t1r = mr_scale_s(MR_16_3[0], MR_16_3[1], dfx_m[1], dfx_r[1])
        t2m, t2r = mr_scale_s(MR_20_3[0], MR_20_3[1], dfx_m[2], dfx_r[2])
        am, ar = mr_add(t1m, t1r, t2m, t2r)
        dc_m[2, k + 2], dc_r[2, k + 2] = mr_scale_s(fm, fr, am, ar)

        t1m, t1r = mr_scale_s(MR_16_3[0], MR_16_3[1], dfy_m[1], dfy_r[1])
        t2m, t2r = mr_scale_s(MR_20_3[0], MR_20_3[1], dfy_m[2], dfy_r[2])
        am, ar = mr_add(t1m, t1r, t2m, t2r)
        dc_m[3, k + 2], dc_r[3, k + 2] = mr_scale_s(fm, fr, am, ar)

    _check_finite_arr(dc_m)
    _check_finite_arr(dc_r)
    if np.any(dc_r < 0.0) or np.any(np.abs(dc_m) >= 1e290):
        raise ValueError("Midpoint-radius tangent array out of safe domain")

    # Evaluate at s = 1:
    # Position rows 0..3: sum_{k=0}^order dc[i, k]
    # Velocity rows 4..7: (1/h) * sum_{k=1}^order k * dc[i, k]
    inv_h_iv = s_div((1.0, 1.0), (h, h))
    ihm, ihr = s_to_midrad(inv_h_iv)
    DP_lo = np.empty((8, 8), dtype=np.float64)
    DP_hi = np.empty((8, 8), dtype=np.float64)
    for i in range(4):
        vm, vr = dc_m[i, order].copy(), dc_r[i, order].copy()
        for k in range(order - 1, -1, -1):
            vm, vr = mr_add(vm, vr, dc_m[i, k], dc_r[i, k])
        DP_lo[i] = np.nextafter(vm - vr, -np.inf)
        DP_hi[i] = np.nextafter(vm + vr, np.inf)

        dvm, dvr = mr_scale_exact(float(order), dc_m[i, order], dc_r[i, order])
        for k in range(order - 1, 0, -1):
            km, kr = mr_scale_exact(float(k), dc_m[i, k], dc_r[i, k])
            dvm, dvr = mr_add(dvm, dvr, km, kr)
        dvm, dvr = mr_scale_s(ihm, ihr, dvm, dvr)
        DP_lo[i + 4] = np.nextafter(dvm - dvr, -np.inf)
        DP_hi[i + 4] = np.nextafter(dvm + dvr, np.inf)

    _check_iv_pair(DP_lo, DP_hi)
    return (DP_lo, DP_hi)

def eval_poly_hull_scaled_f64(ct, order, h, n_sub=4):
    """
    Rigorous enclosure of P([0, h]; X) from scaled coefficients ct[4][order+1]
    over s in [0, 1] split into n_sub subintervals.
    """
    inv_h = s_div((1.0, 1.0), (h, h))
    hull_lo = np.full(8, np.inf, dtype=np.float64)
    hull_hi = np.full(8, -np.inf, dtype=np.float64)
    for s_idx in range(n_sub):
        s_lo = 0.0 if s_idx == 0 else _na(float(s_idx) / n_sub, _ninf)
        s_hi = 1.0 if s_idx == n_sub - 1 else _na(float(s_idx + 1) / n_sub, _inf)
        s_iv = (s_lo, s_hi)
        for i in range(4):
            ci = ct[i]
            val = ci[order]
            for k in range(order - 1, -1, -1):
                val = s_add(s_mul(val, s_iv), ci[k])
            if val[0] < hull_lo[i]: hull_lo[i] = val[0]
            if val[1] > hull_hi[i]: hull_hi[i] = val[1]

            dval = s_scale(ci[order], float(order))
            for k in range(order - 1, 0, -1):
                dval = s_add(s_mul(dval, s_iv), s_scale(ci[k], float(k)))
            dval = s_mul(dval, inv_h)
            if dval[0] < hull_lo[i + 4]: hull_lo[i + 4] = dval[0]
            if dval[1] > hull_hi[i + 4]: hull_hi[i + 4] = dval[1]
    _check_iv_pair(hull_lo, hull_hi)
    return (hull_lo, hull_hi)

# ---------------------------------------------------------------------------
# 4. High-precision libmp interval Taylor evaluation for center x_hat
# ---------------------------------------------------------------------------

def make_libmp_consts(prec, max_int=120):
    z = (from_int(0), from_int(0))
    one = (from_int(1), from_int(1))
    two = (from_int(2), from_int(2))
    c5_9 = mpi_div((from_int(5), from_int(5)), (from_int(9), from_int(9)), prec)
    c4_9 = mpi_div((from_int(4), from_int(4)), (from_int(9), from_int(9)), prec)
    m1 = (from_int(3), from_int(3))
    neg_M23 = (from_int(-9), from_int(-9))
    c16_3 = mpi_div((from_int(16), from_int(16)), (from_int(3), from_int(3)), prec)
    c20_3 = mpi_div((from_int(20), from_int(20)), (from_int(3), from_int(3)), prec)
    int_iv = [(from_int(n), from_int(n)) for n in range(max_int + 1)]
    dk_iv = [(from_int((k + 1) * (k + 2)), from_int((k + 1) * (k + 2))) for k in range(max_int)]
    return z, one, two, c5_9, c4_9, m1, neg_M23, c16_3, c20_3, int_iv, dk_iv

def jacobi_taylor_center_mpi(x_hat, order, prec, consts):
    z, one, two, c5_9, c4_9, m1, neg_M23, c16_3, c20_3, int_iv, dk_iv = consts
    c = [[z] * (order + 1) for _ in range(4)]
    for i in range(4):
        c[i][0] = (x_hat[i], x_hat[i])
        c[i][1] = (x_hat[i + 4], x_hat[i + 4])

    dx = [[None] * order for _ in range(3)]
    dy = [[None] * order for _ in range(3)]
    s = [[None] * order for _ in range(3)]
    u = [[None] * order for _ in range(3)]

    for k in range(order - 1):
        rxk, ryk, Rxk, Ryk = c[0][k], c[1][k], c[2][k], c[3][k]
        dx[0][k], dy[0][k] = rxk, ryk
        dx[1][k] = mpi_neg(mpi_add(Rxk, mpi_mul(c5_9, rxk, prec), prec))
        dy[1][k] = mpi_neg(mpi_add(Ryk, mpi_mul(c5_9, ryk, prec), prec))
        dx[2][k] = mpi_sub(mpi_mul(c4_9, rxk, prec), Rxk, prec)
        dy[2][k] = mpi_sub(mpi_mul(c4_9, ryk, prec), Ryk, prec)

        for p in range(3):
            dxp, dyp = dx[p], dy[p]
            if k == 0:
                sk = mpi_add(mpi_mul(dxp[0], dxp[0], prec), mpi_mul(dyp[0], dyp[0], prec), prec)
                s[p][0] = sk
                r0 = mpi_sqrt(sk, prec)
                u[p][0] = mpi_div(one, mpi_mul(sk, r0, prec), prec)
            else:
                sk = z
                half = k // 2
                for m in range(half):
                    t = mpi_add(mpi_mul(dxp[m], dxp[k - m], prec), mpi_mul(dyp[m], dyp[k - m], prec), prec)
                    sk = mpi_add(sk, mpi_mul(two, t, prec), prec)
                if k % 2 == 0:
                    t = mpi_add(mpi_mul(dxp[half], dxp[half], prec), mpi_mul(dyp[half], dyp[half], prec), prec)
                    sk = mpi_add(sk, t, prec)
                else:
                    t = mpi_add(mpi_mul(dxp[half], dxp[k - half], prec), mpi_mul(dyp[half], dyp[k - half], prec), prec)
                    sk = mpi_add(sk, mpi_mul(two, t, prec), prec)
                s[p][k] = sk

                acc = z
                sp, up = s[p], u[p]
                k2 = 2 * k
                for m in range(1, k + 1):
                    acc = mpi_add(acc, mpi_mul(int_iv[k2 + m], mpi_mul(sp[m], up[k - m], prec), prec), prec)
                denom = mpi_mul(int_iv[k2], sp[0], prec)
                u[p][k] = mpi_neg(mpi_div(acc, denom, prec))

        fx = [None, None, None]
        fy = [None, None, None]
        for p in range(3):
            dxp, dyp, up = dx[p], dy[p], u[p]
            ax = z
            ay = z
            for m in range(k + 1):
                um = up[k - m]
                ax = mpi_add(ax, mpi_mul(dxp[m], um, prec), prec)
                ay = mpi_add(ay, mpi_mul(dyp[m], um, prec), prec)
            fx[p], fy[p] = ax, ay

        arx = mpi_add(mpi_mul(neg_M23, fx[0], prec), mpi_mul(m1, mpi_sub(fx[1], fx[2], prec), prec), prec)
        ary = mpi_add(mpi_mul(neg_M23, fy[0], prec), mpi_mul(m1, mpi_sub(fy[1], fy[2], prec), prec), prec)
        aRx = mpi_add(mpi_mul(c16_3, fx[1], prec), mpi_mul(c20_3, fx[2], prec), prec)
        aRy = mpi_add(mpi_mul(c16_3, fy[1], prec), mpi_mul(c20_3, fy[2], prec), prec)

        dk = dk_iv[k]
        c[0][k + 2] = mpi_div(arx, dk, prec)
        c[1][k + 2] = mpi_div(ary, dk, prec)
        c[2][k + 2] = mpi_div(aRx, dk, prec)
        c[3][k + 2] = mpi_div(aRy, dk, prec)

    return c

def eval_center_mpi(c, order, h_float, prec):
    hf = from_float(h_float)
    h_iv = (hf, hf)
    out_iv = [None] * 8
    for i in range(4):
        ci = c[i]
        val = ci[order]
        for k in range(order - 1, -1, -1):
            val = mpi_add(mpi_mul(val, h_iv, prec), ci[k], prec)
        out_iv[i] = val

        dval = mpi_mul((from_int(order), from_int(order)), ci[order], prec)
        for k in range(order - 1, 0, -1):
            dval = mpi_add(mpi_mul(dval, h_iv, prec),
                           mpi_mul((from_int(k), from_int(k)), ci[k], prec), prec)
        out_iv[i + 4] = dval
    return out_iv

# ---------------------------------------------------------------------------
# 5. Validated Lohner Integrator + Escape/Non-Collision Verifier
# ---------------------------------------------------------------------------

def box_from_lohner(x_hat, B, r):
    w = i_matvec_abs_hi((B, B), r)
    lo = np.empty(8, dtype=np.float64)
    hi = np.empty(8, dtype=np.float64)
    for i in range(8):
        xlo = to_float(x_hat[i], rnd=round_floor)
        xhi = to_float(x_hat[i], rnd=round_ceiling)
        lo[i] = _na(xlo - float(w[i]), _ninf)
        hi[i] = _na(xhi + float(w[i]), _inf)
    _check_iv_pair(lo, hi)
    return (lo, hi)

def check_escape_conditions(x_hat, B, r, prec, r_star_num=8, r_star_den=5):
    w = i_matvec_abs_hi((B, B), r)
    X = []
    for i in range(8):
        wi = from_float(float(w[i]))
        iv = (mpf_sub(x_hat[i], wi, prec, round_floor),
              mpf_add(x_hat[i], wi, prec, round_ceiling))
        _check_mpf_iv(iv)
        X.append(iv)
    rx, ry, Rx, Ry, vrx, vry, vRx, vRy = X

    r2 = mpi_add(mpi_mul(rx, rx, prec), mpi_mul(ry, ry, prec), prec)
    r23 = mpi_sqrt(r2, prec)
    R2 = mpi_add(mpi_mul(Rx, Rx, prec), mpi_mul(Ry, Ry, prec), prec)
    R = mpi_sqrt(R2, prec)
    Rdot = mpi_div(mpi_add(mpi_mul(Rx, vRx, prec), mpi_mul(Ry, vRy, prec), prec), R, prec)

    # Independent consistency checks in exact Fraction arithmetic:
    # (a) Exact initial energy E = -769/60 must lie inside [E_tot_lo, E_tot_hi]
    # (b) Exact initial total angular momentum L_tot = 0 must lie inside [L_tot_lo, L_tot_hi]
    c5_9 = mpi_div((from_int(5), from_int(5)), (from_int(9), from_int(9)), prec)
    c4_9 = mpi_div((from_int(4), from_int(4)), (from_int(9), from_int(9)), prec)
    d1x = mpi_neg(mpi_add(Rx, mpi_mul(c5_9, rx, prec), prec))
    d1y = mpi_neg(mpi_add(Ry, mpi_mul(c5_9, ry, prec), prec))
    r12 = mpi_sqrt(mpi_add(mpi_mul(d1x, d1x, prec), mpi_mul(d1y, d1y, prec), prec), prec)
    d2x = mpi_sub(mpi_mul(c4_9, rx, prec), Rx, prec)
    d2y = mpi_sub(mpi_mul(c4_9, ry, prec), Ry, prec)
    r13 = mpi_sqrt(mpi_add(mpi_mul(d2x, d2x, prec), mpi_mul(d2y, d2y, prec), prec), prec)

    mu23 = mpi_div((from_int(20), from_int(20)), (from_int(9), from_int(9)), prec)
    mu1 = mpi_div((from_int(9), from_int(9)), (from_int(4), from_int(4)), prec)
    c10_9 = mpi_div((from_int(10), from_int(10)), (from_int(9), from_int(9)), prec)
    c9_8 = mpi_div((from_int(9), from_int(9)), (from_int(8), from_int(8)), prec)
    vr2 = mpi_add(mpi_mul(vrx, vrx, prec), mpi_mul(vry, vry, prec), prec)
    vR2 = mpi_add(mpi_mul(vRx, vRx, prec), mpi_mul(vRy, vRy, prec), prec)
    T_kin = mpi_add(mpi_mul(c10_9, vr2, prec), mpi_mul(c9_8, vR2, prec), prec)
    U_pot = mpi_add(
        mpi_div((from_int(20), from_int(20)), r23, prec),
        mpi_add(
            mpi_div((from_int(12), from_int(12)), r12, prec),
            mpi_div((from_int(15), from_int(15)), r13, prec),
            prec,
        ),
        prec,
    )
    E_tot = _check_mpf_iv(mpi_sub(T_kin, U_pot, prec))
    if not (mpf_to_fraction(E_tot[0]) <= Fraction(-769, 60) <= mpf_to_fraction(E_tot[1])):
        raise RuntimeError("Energy conservation invariant violated at T")

    L23 = _check_mpf_iv(mpi_mul(mu23, mpi_sub(mpi_mul(rx, vry, prec), mpi_mul(ry, vrx, prec), prec), prec))
    L1 = _check_mpf_iv(mpi_mul(mu1, mpi_sub(mpi_mul(Rx, vRy, prec), mpi_mul(Ry, vRx, prec), prec), prec))
    L_tot = _check_mpf_iv(mpi_add(L23, L1, prec))
    if not (mpf_to_fraction(L_tot[0]) <= Fraction(0) <= mpf_to_fraction(L_tot[1])):
        raise RuntimeError("Total angular momentum conservation invariant violated at T")

    E_exact = mpi_div((from_int(-769), from_int(-769)), (from_int(60), from_int(60)), prec)
    r_star = mpi_div((from_int(r_star_num), from_int(r_star_num)),
                     (from_int(r_star_den), from_int(r_star_den)), prec)
    c_off = mpi_mul(c5_9, r_star, prec)
    R0 = (R[0], R[0])
    v0 = (Rdot[0], Rdot[0])

    w0 = mpi_sub(R0, c_off, prec)
    cond1 = (
        mpf_lt(r23[1], r_star[0]) and
        mpf_gt(w0[0], from_int(0)) and
        mpf_gt(v0[0], from_int(0))
    )

    v_inf2 = mpi_sub(mpi_mul(v0, v0, prec), mpi_div((from_int(24), from_int(24)), w0, prec), prec)
    cond2 = mpf_gt(v_inf2[0], from_int(0))
    if not (cond1 and cond2):
        return False, {"cond1": cond1, "cond2": cond2}
    v_inf = mpi_sqrt((v_inf2[0], v_inf2[0]), prec)

    E23_max = mpi_add(
        mpi_sub(E_exact, mpi_mul(c9_8, (v_inf2[0], v_inf2[0]), prec), prec),
        mpi_div((from_int(27), from_int(27)), w0, prec),
        prec
    )
    neg_E23_min = mpf_neg(E23_max[1])
    if not mpf_gt(neg_E23_min, from_int(0)):
        return False, {"cond3": False}
    r_bound = mpi_div((from_int(20), from_int(20)), (neg_E23_min, neg_E23_min), prec)
    cond3 = mpf_lt(r_bound[1], r_star[0])

    num_coeff = mpi_mul((from_int(20), from_int(20)), mpi_mul(r_star, r_star, prec), prec)
    w0_2 = mpi_mul(w0, w0, prec)
    w0_3 = mpi_mul(w0_2, w0, prec)
    int_term = mpi_add(
        mpi_div((from_int(1), from_int(1)), mpi_mul((from_int(2), from_int(2)), w0_2, prec), prec),
        mpi_div(c_off, mpi_mul((from_int(3), from_int(3)), w0_3, prec), prec),
        prec
    )
    delta_L = mpi_mul(mpi_div(num_coeff, v_inf, prec), int_term, prec)

    if mpf_gt(L23[0], from_int(0)):
        L_abs_min = L23[0]
    elif mpf_lt(L23[1], from_int(0)):
        L_abs_min = mpf_neg(L23[1])
    else:
        L_abs_min = from_int(0)

    L_min = mpf_sub(L_abs_min, delta_L[1], prec, round_floor)
    cond4 = mpf_gt(L_min, from_int(0))

    r_min = mpi_div(
        mpi_mul((from_int(9), from_int(9)), mpi_mul((L_min, L_min), (L_min, L_min), prec), prec),
        (from_int(800), from_int(800)),
        prec
    ) if cond4 else (from_int(0), from_int(0))

    ok = bool(cond1 and cond2 and cond3 and cond4)
    diag = {
        "r23_T_hi": format_directed_dec(mpf_to_fraction(r23[1]), 18, "ceil"),
        "R0_lo": format_directed_dec(mpf_to_fraction(R[0]), 18, "floor"),
        "v0_lo": format_directed_dec(mpf_to_fraction(Rdot[0]), 18, "floor"),
        "w0_lo": format_directed_dec(mpf_to_fraction(w0[0]), 18, "floor"),
        "v_inf_lo": format_directed_dec(mpf_to_fraction(v_inf[0]), 18, "floor"),
        "E23_max_hi": format_directed_dec(mpf_to_fraction(E23_max[1]), 18, "ceil"),
        "r_bound_hi": format_directed_dec(mpf_to_fraction(r_bound[1]), 18, "ceil"),
        "r_star": f"{r_star_num}/{r_star_den}",
        "L_abs_min": format_directed_dec(mpf_to_fraction(L_abs_min), 18, "floor"),
        "delta_L_hi": format_directed_dec(mpf_to_fraction(delta_L[1]), 18, "ceil"),
        "L_min_lo": format_directed_dec(mpf_to_fraction(L_min), 18, "floor"),
        "r_min_lo": format_directed_dec(mpf_to_fraction(r_min[0]), 18, "floor"),
        "max_box_radius": format_directed_dec(Fraction.from_float(float(np.max(w))), 18, "ceil"),
    }
    return ok, diag


def matches_lean_certificate(diag, T_exact):
    """Fail-closed exact rational check against the fixed hypotheses of
    `PythagoreanEscape.certified_theorem3_full`."""
    return (
        Fraction("61.46260947") <= T_exact <= Fraction("61.46260948")
        and Fraction(diag["r23_T_hi"]) <= Fraction(29016, 100000)
        and Fraction(diag["R0_lo"]) >= Fraction(731240, 100000)
        and Fraction(diag["v0_lo"]) >= Fraction(282329, 100000)
        and Fraction(diag["L_abs_min"]) >= Fraction(74822, 100000)
    )


def run_proof(T_end=63.0, order=28, prec=256, tol=1e-43, verbose=True):
    t0 = time.time()
    _verify_rational_constants(prec)
    consts = make_libmp_consts(prec)

    Rx0_iv = mpi_div((from_int(4), from_int(4)), (from_int(3), from_int(3)), prec)
    Rx0_mid = mpi_mid(Rx0_iv, prec)
    Rx0_rad = to_float(mpi_delta(Rx0_iv, prec), rnd=round_ceiling)

    x_hat = [
        from_int(3), from_int(0),
        Rx0_mid, from_int(4),
        from_int(0), from_int(0), from_int(0), from_int(0),
    ]
    B = np.eye(8, dtype=np.float64)
    r = np.zeros(8, dtype=np.float64)
    r[2] = _na(Rx0_rad, _inf)

    t = 0.0
    T_exact = Fraction(0)
    steps = 0
    retries = 0
    qr_count = 0
    min_dist2 = [math.inf, math.inf, math.inf]

    while t < T_end:
        c_center = jacobi_taylor_center_mpi(x_hat, order, prec, consts)

        n1 = max(abs(to_float(mpi_mid(c_center[i][order - 1], prec))) for i in range(4))
        n2 = max(abs(to_float(mpi_mid(c_center[i][order], prec))) for i in range(4))
        h1 = (tol / (order * n1)) ** (1.0 / (order - 1)) if n1 > 0.0 else 1.0
        h2 = (tol / ((order + 1) * n2)) ** (1.0 / order) if n2 > 0.0 else 1.0
        h = 0.85 * min(h1, h2)
        if t + h > T_end:
            h = T_end - t

        X_k = box_from_lohner(x_hat, B, r)

        accepted = False
        for _attempt in range(15):
            try:
                ct_box = jacobi_taylor_scaled_f64(X_k, order, h)
                P_hull = eval_poly_hull_scaled_f64(ct_box, order, h, n_sub=2 if _attempt == 0 else 4)
            except (ValueError, ZeroDivisionError):
                h *= 0.65
                retries += 1
                continue

            inv_h = s_div((1.0, 1.0), (h, h))
            guess_rad = np.empty(8, dtype=np.float64)
            for i in range(4):
                mag = max(abs(ct_box[i][order][0]), abs(ct_box[i][order][1]))
                ulp_q = 1e-11 * max(1.0, abs(P_hull[0][i]), abs(P_hull[1][i]))
                ulp_v = 1e-11 * max(1.0, abs(P_hull[0][i + 4]), abs(P_hull[1][i + 4]))
                guess_rad[i] = max(ulp_q, 100.0 * mag)
                guess_rad[i + 4] = max(ulp_v, 100.0 * (order + 1) * mag / h)

            Y_lo = np.nextafter(P_hull[0] - guess_rad, -np.inf)
            Y_hi = np.nextafter(P_hull[1] + guess_rad, np.inf)
            Y_k = (Y_lo, Y_hi)

            try:
                ct_Y = jacobi_taylor_scaled_f64(Y_k, order + 1, h)
            except (ValueError, ZeroDivisionError):
                h *= 0.65
                retries += 1
                continue

            # Scaled Lagrange remainder on s in [0, 1]:
            # Position i: [0, 1] * ct_Y[i][order+1]
            # Velocity i+4: [0, 1] * ((order+1) / h) * ct_Y[i][order+1]
            rem_lo = np.empty(8, dtype=np.float64)
            rem_hi = np.empty(8, dtype=np.float64)
            rem_rad = np.empty(8, dtype=np.float64)
            v_fac = s_scale(inv_h, float(order + 1))
            for i in range(4):
                cnp1 = ct_Y[i][order + 1]
                rq = s_mul((0.0, 1.0), cnp1)
                rv = s_mul((0.0, 1.0), s_mul(v_fac, cnp1))
                rem_lo[i], rem_hi[i] = rq[0], rq[1]
                rem_lo[i + 4], rem_hi[i + 4] = rv[0], rv[1]
                rem_rad[i] = max(abs(rq[0]), abs(rq[1]))
                rem_rad[i + 4] = max(abs(rv[0]), abs(rv[1]))

            check_lo = np.nextafter(P_hull[0] + rem_lo, -np.inf)
            check_hi = np.nextafter(P_hull[1] + rem_hi, np.inf)
            if np.all(check_lo > Y_lo) and np.all(check_hi < Y_hi):
                accepted = True
                break
            h *= 0.65
            retries += 1

        if not accepted:
            raise RuntimeError(f"Failed a priori enclosure at step {steps}, t={t}")

        # Certified minimum squared distances on Y_k
        rxY = (float(Y_lo[0]), float(Y_hi[0]))
        ryY = (float(Y_lo[1]), float(Y_hi[1]))
        RxY = (float(Y_lo[2]), float(Y_hi[2]))
        RyY = (float(Y_lo[3]), float(Y_hi[3]))
        d0_2 = s_add(s_sq(rxY), s_sq(ryY))[0]
        d1x = s_neg(s_add(RxY, s_mul(F_5_9, rxY)))
        d1y = s_neg(s_add(RyY, s_mul(F_5_9, ryY)))
        d1_2 = s_add(s_sq(d1x), s_sq(d1y))[0]
        d2x = s_sub(s_mul(F_4_9, rxY), RxY)
        d2y = s_sub(s_mul(F_4_9, ryY), RyY)
        d2_2 = s_add(s_sq(d2x), s_sq(d2y))[0]
        if d0_2 < min_dist2[0]: min_dist2[0] = d0_2
        if d1_2 < min_dist2[1]: min_dist2[1] = d1_2
        if d2_2 < min_dist2[2]: min_dist2[2] = d2_2

        # Center evaluation in high-precision interval arithmetic
        center_iv = eval_center_mpi(c_center, order, h, prec)
        for iv_c in center_iv:
            _check_mpf_iv(iv_c)
        x_hat_next = [mpi_mid(center_iv[i], prec) for i in range(8)]

        delta_tot = np.empty(8, dtype=np.float64)
        for i in range(8):
            lo_diff = mpf_sub(x_hat_next[i], center_iv[i][0], prec, round_ceiling)
            hi_diff = mpf_sub(center_iv[i][1], x_hat_next[i], prec, round_ceiling)
            c_rad = max(to_float(lo_diff, rnd=round_ceiling), to_float(hi_diff, rnd=round_ceiling))
            delta_tot[i] = _na(c_rad + float(rem_rad[i]), _inf)
        _check_finite_arr(delta_tot)

        # Scaled Jacobian propagation via parallelotope + conditional column-pivoted QR
        DP = jacobi_jacobian_scaled_f64(ct_box, order, h)
        M_iv = i_matmul_f64(DP, (B, B))
        M_mid = 0.5 * (M_iv[0] + M_iv[1])

        col_norms = np.linalg.norm(M_mid, axis=0)
        if np.all(col_norms > 0.0):
            B_cand = M_mid / col_norms[None, :]
            cond = float(np.linalg.cond(B_cand))
        else:
            cond = math.inf

        if cond > 5e3:
            A_sc = M_mid * np.maximum(r, 1e-300)[None, :]
            perm = np.argsort(-np.linalg.norm(A_sc, axis=0))
            B_next, _ = np.linalg.qr(A_sc[:, perm])
            qr_count += 1
        else:
            B_next = B_cand

        Binv_iv = invert_matrix_rigorous(B_next)
        BinvM = i_matmul_f64(Binv_iv, M_iv)
        r_prop = i_matvec_abs_hi(BinvM, r)
        r_rem = i_matvec_abs_hi(Binv_iv, delta_tot)
        r_next = np.nextafter(r_prop + r_rem, np.inf)
        if not np.all(np.isfinite(r_next)):
            raise RuntimeError(f"Radius overflow at step {steps}, t={t}")

        x_hat = x_hat_next
        B = B_next
        r = r_next
        T_exact += Fraction.from_float(h)
        t = float(T_exact)
        steps += 1

        if verbose and (steps % 1000 == 0 or t >= T_end):
            w_max = float(np.max(i_matvec_abs_hi((B, B), r)))
            print(
                f"step={steps:5d} t={t:7.3f} w_max={w_max:.3e} "
                f"qr={qr_count} retries={retries} elapsed={time.time()-t0:.1f}s",
                file=sys.stderr,
            )

        if t >= 61.2 and (steps % 100 == 0 or t >= T_end):
            ok, diag = check_escape_conditions(x_hat, B, r, prec, r_star_num=8, r_star_den=5)
            if ok:
                lean_ok = matches_lean_certificate(diag, T_exact)
                if verbose:
                    r23_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[0], min_dist2[0]))[0]), 18, "floor")
                    r12_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[1], min_dist2[1]))[0]), 18, "floor")
                    r13_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[2], min_dist2[2]))[0]), 18, "floor")
                    T_lo = format_directed_dec(T_exact, 18, "floor")
                    T_hi = format_directed_dec(T_exact, 18, "ceil")
                    print(f"Escape certified at T_exact in [{T_lo}, {T_hi}] (bit_len={T_exact.denominator.bit_length()-1})!", file=sys.stderr)
                    print(f"Certified downward-rounded min distances on [0, T_exact]: "
                          f"r23 >= {r23_lo}, r12 >= {r12_lo}, r13 >= {r13_lo}", file=sys.stderr)
                    print(f"Escape check ok={ok}, lean_cert_ok={lean_ok}: {diag}", file=sys.stderr)
                    print(f"Total elapsed: {time.time()-t0:.2f}s ({steps} steps, {qr_count} QR, {retries} retries)", file=sys.stderr)
                if not lean_ok:
                    raise RuntimeError(
                        "Generic bootstrap passed, but fixed Lean certificate thresholds "
                        "(certified_theorem3_full) were not satisfied"
                    )
                return ["1", "1"]

    ok, diag = check_escape_conditions(x_hat, B, r, prec, r_star_num=8, r_star_den=5)
    lean_ok = matches_lean_certificate(diag, T_exact) if ok else False
    if verbose:
        r23_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[0], min_dist2[0]))[0]), 18, "floor")
        r12_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[1], min_dist2[1]))[0]), 18, "floor")
        r13_lo = format_directed_dec(Fraction.from_float(s_sqrt((min_dist2[2], min_dist2[2]))[0]), 18, "floor")
        print(f"Certified downward-rounded min distances on [0, T_exact]: "
              f"r23 >= {r23_lo}, r12 >= {r12_lo}, r13 >= {r13_lo}", file=sys.stderr)
        print(f"Escape check ok={ok}, lean_cert_ok={lean_ok}: {diag}", file=sys.stderr)
        print(f"Total elapsed: {time.time()-t0:.2f}s ({steps} steps, {qr_count} QR, {retries} retries)", file=sys.stderr)

    if ok and lean_ok:
        return ["1", "1"]
    if ok and not lean_ok:
        raise RuntimeError(
            "Generic bootstrap passed, but fixed Lean certificate thresholds "
            "(certified_theorem3_full) were not satisfied"
        )
    return ["0", "1"]

if __name__ == "__main__":
    interval = run_proof(T_end=63.0, order=28, prec=256, tol=1e-43, verbose=True)
    print(json.dumps({"interval": interval}))
