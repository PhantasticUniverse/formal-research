#!/usr/bin/env python3
"""
Rigorous converse-KAM upper bound K* <= 0.974 (combined with Figueras-Haro-Luque 2017
lower bound K* >= 0.9716) for the Chirikov-Taylor standard map:
    T_K(theta, p) = (theta + p', p'),   p' = p + K * sin(theta).

Certifies {"interval": ["0.9716", "0.974"]} with outward-rounded IEEE-754 arithmetic
and 50-digit mpmath.iv constant verification.
"""
from fractions import Fraction
import json
import mpmath as mp
import numpy as np


def verify_constants():
    """Verify exact dyadic constants and pi/2pi enclosures in 50-digit mpmath.iv."""
    mp.iv.dps = 50
    pi_iv = mp.iv.pi
    two_pi_iv = 2 * pi_iv
    pi_mid = float(np.pi)
    two_pi_mid = float(2.0 * np.pi)
    pi_err = float(max(abs(pi_iv.a - pi_mid), abs(pi_iv.b - pi_mid)))
    two_pi_err = float(max(abs(two_pi_iv.a - two_pi_mid), abs(two_pi_iv.b - two_pi_mid)))
    # Conservative upward rounding of the enclosure radii
    pi_err = float(np.nextafter(pi_err * (1.0 + 1e-12) + 1e-15, np.inf))
    two_pi_err = float(np.nextafter(two_pi_err * (1.0 + 1e-12) + 2e-15, np.inf))
    assert pi_iv.a >= mp.iv.mpf(pi_mid) - mp.iv.mpf(pi_err) and pi_iv.b <= mp.iv.mpf(pi_mid) + mp.iv.mpf(pi_err)
    assert two_pi_iv.a >= mp.iv.mpf(two_pi_mid) - mp.iv.mpf(two_pi_err) and two_pi_iv.b <= mp.iv.mpf(two_pi_mid) + mp.iv.mpf(two_pi_err)
    return pi_mid, pi_err, two_pi_mid, two_pi_err


def sin_cos_poly(t, pi_mid, pi_err):
    """
    Self-contained pure-IEEE-754 vectorized sin/cos via quadrant reduction modulo pi/2
    and degree-17/16 Taylor polynomials (zero libm / np.sin / np.cos dependency).
    On |r| <= 0.80, truncation error <= 0.80^17/17! < 6.4e-17 and |k| <= 6 is asserted,
    so absolute error is strictly bounded by TRIG_ERR = 64*U + 3*pi_err.
    """
    half_pi = 0.5 * pi_mid
    inv_half_pi = 2.0 / pi_mid
    k = np.rint(t * inv_half_pi)
    assert float(np.max(np.abs(k))) <= 6.0
    r = t - k * half_pi
    assert float(np.max(np.abs(r))) <= 0.80
    r2 = r * r
    sr = r * (
        1.0 + r2 * (
            -1.0 / 6.0 + r2 * (
                1.0 / 120.0 + r2 * (
                    -1.0 / 5040.0 + r2 * (
                        1.0 / 362880.0 + r2 * (
                            -1.0 / 39916800.0 + r2 * (
                                1.0 / 6227020800.0 + r2 * (
                                    -1.0 / 1307674368000.0 + r2 * (1.0 / 355687428096000.0)
                                )
                            )
                        )
                    )
                )
            )
        )
    )
    cr = 1.0 + r2 * (
        -0.5 + r2 * (
            1.0 / 24.0 + r2 * (
                -1.0 / 720.0 + r2 * (
                    1.0 / 40320.0 + r2 * (
                        -1.0 / 3628800.0 + r2 * (
                            1.0 / 479001600.0 + r2 * (
                                -1.0 / 87178291200.0 + r2 * (1.0 / 20922789888000.0)
                            )
                        )
                    )
                )
            )
        )
    )
    q = k.astype(np.int64) & 3
    st = np.where(q == 0, sr, np.where(q == 1, cr, np.where(q == 2, -sr, -cr)))
    ct = np.where(q == 0, cr, np.where(q == 1, -sr, np.where(q == 2, -cr, sr)))
    return st, ct


def exclude_slice(K_lo_num, K_hi_num, denom_pow, pi_mid, pi_err, two_pi_mid, two_pi_err,
                  alpha_num=15, alpha_den=128, max_steps=450, init_Np=1024, max_depth=36):
    """
    Exclude all rotational invariant circles for K in [K_lo, K_hi] by showing that
    every point (pi, p_0) with p_0 in [0, pi] has a non-positive-semidefinite bilateral
    action Hessian via the palindromic even/odd one-sided monotone Sturm criterion
    and rigorous outward-rounded 2x2 QR-Lohner enclosure in sheared coordinates
    p_0 = q + alpha * (K - K_mid).
    """
    # Exact dyadic endpoints in IEEE-754 binary64
    K_lo = K_lo_num / (1 << denom_pow)
    K_hi = K_hi_num / (1 << denom_pow)
    assert Fraction(K_lo) == Fraction(K_lo_num, 1 << denom_pow)
    assert Fraction(K_hi) == Fraction(K_hi_num, 1 << denom_pow)
    K_mid = 0.5 * (K_lo + K_hi)
    rk0 = 0.5 * (K_hi - K_lo)
    assert Fraction(K_mid) == Fraction(K_lo_num + K_hi_num, 1 << (denom_pow + 1))
    assert Fraction(rk0) == Fraction(K_hi_num - K_lo_num, 1 << (denom_pow + 1))

    alpha = alpha_num / alpha_den
    assert Fraction(alpha) == Fraction(alpha_num, alpha_den)

    # Exact dyadic q-domain [-1/128, 101/32] covering p_0 in [0, pi] for all K in [K_lo, K_hi]
    q_lo = -1.0 / 128.0
    q_hi = 101.0 / 32.0
    assert Fraction(q_lo) == Fraction(-1, 128)
    assert Fraction(q_hi) == Fraction(101, 32)
    # Verify exact coverage: for any p_0 in [0, pi] and K in [K_lo, K_hi],
    # q = p_0 - alpha*(K - K_mid) lies in [q_lo, q_hi].
    max_shift = abs(Fraction(alpha_num, alpha_den)) * Fraction(K_hi_num - K_lo_num, 1 << (denom_pow + 1))
    assert Fraction(q_lo) <= -max_shift
    assert Fraction(q_hi) >= Fraction.from_float(pi_mid + pi_err) + max_shift

    # Exact dyadic initial partition of [q_lo, q_hi] into init_Np = 2^10 boxes
    assert (init_Np & (init_Np - 1)) == 0
    dq = (q_hi - q_lo) / init_Np
    rq0 = 0.5 * dq
    assert Fraction(rq0) == (Fraction(101, 32) - Fraction(-1, 128)) / (2 * init_Np)
    qm = q_lo + (np.arange(init_Np, dtype=np.float64) + 0.5) * dq
    rq = np.full(init_Np, rq0, dtype=np.float64)
    km = np.full(init_Np, K_mid, dtype=np.float64)
    rk = np.full(init_Np, rk0, dtype=np.float64)

    U = 2.0 ** -53          # IEEE-754 binary64 unit roundoff
    TINY = 1e-300           # underflow guard
    TRIG_ERR = 64.0 * U + 3.0 * pi_err  # certified pure-IEEE-754 degree-17/16 Taylor + range-reduction bound
    ONE_P_16U = 1.0 + 16.0 * U
    ONE_P_32U = 1.0 + 32.0 * U
    ONE_P_64U = 1.0 + 64.0 * U

    total_boxes = 0
    for depth in range(max_depth):
        n = len(qm)
        if n == 0:
            return total_boxes
        total_boxes += n

        # Assert exact dyadic representability of all box centers/radii
        assert float(np.min(rq)) >= 2.0 ** -48
        assert float(np.min(rk)) >= 2.0 ** -48

        # Step 1 initialization:
        # True p_1 = q + alpha*(K - K_mid), th_1 = pi + p_1.
        pm = qm + alpha * (km - K_mid)
        th = pi_mid + pm
        pp = pm.copy()
        th_q = np.ones(n, dtype=np.float64)
        pp_q = np.ones(n, dtype=np.float64)
        th_k = np.full(n, alpha, dtype=np.float64)
        pp_k = np.full(n, alpha, dtype=np.float64)

        # Orthogonal QR-Lohner frame Q_1 = I_2 with rigorous step-1 remainder radii
        q11 = np.ones(n, dtype=np.float64)
        q21 = np.zeros(n, dtype=np.float64)
        init_r = pi_err + 128.0 * U
        r1 = np.full(n, init_r, dtype=np.float64)
        r2 = np.full(n, init_r, dtype=np.float64)

        # Rigorous upper bound on sE_0 = 1 - K/2 <= 1 - (km - rk)/2
        uE = (1.0 - 0.5 * (km - rk)) * ONE_P_16U + 16.0 * U
        uD = np.full(n, 1e9, dtype=np.float64)

        alive = np.ones(n, dtype=bool)
        sens_q = rq.copy()
        sens_k = 0.05 * rk.copy()
        idx = np.arange(n, dtype=np.int32)

        for step in range(1, max_steps + 1):
            if len(idx) == 0:
                break
            t = th[idx]
            tq = th_q[idx]
            tk = th_k[idx]
            c1 = q11[idx]
            s1 = q21[idx]
            R1 = r1[idx]
            R2 = r2[idx]
            r_q = rq[idx]
            r_k = rk[idx]
            k_m = km[idx]

            sq_cur = np.abs(tq) * r_q
            sk_cur = np.abs(tk) * r_k
            rem_t = (np.abs(c1) * R1 + np.abs(s1) * R2) * ONE_P_16U + TINY
            Rt = (sq_cur + sk_cur + rem_t) * ONE_P_16U + 16.0 * U

            too_wide = (Rt > 0.20) | (~np.isfinite(Rt))
            if np.any(too_wide):
                wi = idx[too_wide]
                fin = np.isfinite(sq_cur[too_wide]) & np.isfinite(sk_cur[too_wide])
                sens_q[wi] = np.where(fin, sq_cur[too_wide], r_q[too_wide])
                sens_k[wi] = np.where(fin, sk_cur[too_wide], 0.05 * r_k[too_wide])
            if np.all(too_wide):
                break

            # Rigorous upper bound on cos(theta_n) for all (q, K) in box
            st, ct = sin_cos_poly(t, pi_mid, pi_err)
            c_hi = np.minimum(
                1.0,
                ct + (np.abs(st) + TRIG_ERR) * Rt + 0.5 * Rt * Rt + 64.0 * U
            )
            # Rigorous upper bound on a_n = 2 + K * cos(theta_n) (K >= km - rk > 0)
            kc_hi = np.where(c_hi >= 0.0, (k_m + r_k) * c_hi, (k_m - r_k) * c_hi)
            a_hi = 2.0 + kc_hi + 64.0 * U

            # Rigorous one-sided monotone Sturm upper-bound update:
            # Since uE > 0 for every active box, fl(a_hi - 1/uE) + 8*U*(|a_hi| + 1/uE) + TINY >= a_hi - 1/uE
            inv_uE = 1.0 / uE[idx]
            ue = (a_hi - inv_uE) + 8.0 * U * (np.abs(a_hi) + inv_uE) + TINY
            if step == 1:
                ud = a_hi
            else:
                inv_uD = 1.0 / uD[idx]
                ud = (a_hi - inv_uD) + 8.0 * U * (np.abs(a_hi) + inv_uD) + TINY

            killed = (ue < 0.0) | (ud < 0.0)
            alive[idx[killed]] = False
            uE[idx] = ue
            uD[idx] = ud

            # Only continue boxes that are not killed, not too wide, and have positive uE, uD
            # (Note: if ue == 0 or ud == 0, it would divide by 0 next step; keep it alive for subdivision.)
            keep = (~killed) & (~too_wide) & (ue > 0.0) & (ud > 0.0)
            idx = idx[keep]
            if len(idx) == 0:
                break

            # Advance midpoint, linear derivatives, and 2x2 QR-Lohner remainder frame
            t = th[idx]
            p = pp[idx]
            tq = th_q[idx]
            pq = pp_q[idx]
            tk = th_k[idx]
            pk = pp_k[idx]
            c1 = q11[idx]
            s1 = q21[idx]
            R1 = r1[idx]
            R2 = r2[idx]
            r_q = rq[idx]
            r_k = rk[idx]
            k_m = km[idx]

            rem_t = (np.abs(c1) * R1 + np.abs(s1) * R2) * ONE_P_16U + TINY
            Rt = (np.abs(tq) * r_q + np.abs(tk) * r_k + rem_t) * ONE_P_16U + 16.0 * U
            st, ct = sin_cos_poly(t, pi_mid, pi_err)
            kc = k_m * ct

            # Update approximate linear derivatives & midpoint
            npq = pq + kc * tq
            ntq = tq + npq
            npk = pk + kc * tk + st
            ntk = tk + npk

            np_ = p + k_m * st
            raw_t = t + np_
            wrap_m = np.floor(raw_t / two_pi_mid)
            nt = raw_t - wrap_m * two_pi_mid

            # Rigorous perturbation bounds (nonlinear Taylor + all float64 rounding errors):
            # 1) Nonlinear remainder in K*sin(t+dt): <= 0.5*k_m*Rt^2 + r_k*Rt
            # 2) Trig error in sin(t), cos(t): <= (k_m + r_k)*TRIG_ERR + k_m*TRIG_ERR*Rt
            # 3) Midpoint rounding in np_: <= 32*U*(|p| + 2.0)
            # 4) Linear-derivative rounding in npq, ntq, npk, ntk:
            eps_lin = 64.0 * U * (
                (np.abs(pq) + np.abs(tq) + np.abs(npq)) * r_q
                + (np.abs(pk) + np.abs(tk) + np.abs(npk) + 1.0) * r_k
            )
            eps_trig = (k_m + r_k) * TRIG_ERR + k_m * TRIG_ERR * Rt
            eps_mid_p = 32.0 * U * (np.abs(p) + 2.0)
            eta_p = (0.5 * k_m * Rt * Rt + r_k * Rt + eps_trig + eps_mid_p + eps_lin) * ONE_P_32U + TINY
            # Additional midpoint rounding + 2*pi wrap error in nt = t + np_ - wrap_m * 2*pi
            abs_m = np.abs(wrap_m)
            eps_mid_t = 32.0 * U * (np.abs(t) + np.abs(np_) + abs_m * 6.3 + 2.0) + abs_m * two_pi_err
            eta_t = (eta_p + eps_mid_t) * ONE_P_16U + TINY

            # Exact A = M_n * Q where M_n = [[1 + kc, 1], [kc, 1]] and Q = [[c1, -s1], [s1, c1]]
            a21 = kc * c1 + s1
            a11 = c1 + a21
            a22 = -kc * s1 + c1
            a12 = -s1 + a22

            # Choose new orthogonal-like frame Q_new aligned with longer scaled column of A * diag(R1, R2)
            n1 = (a11 * R1) ** 2 + (a21 * R1) ** 2
            n2 = (a12 * R2) ** 2 + (a22 * R2) ** 2
            use1 = n1 >= n2
            vx = np.where(use1, a11, a12)
            vy = np.where(use1, a21, a22)
            vn = np.hypot(vx, vy)
            ok = vn > 1e-30
            nc1 = np.where(ok, vx / np.where(ok, vn, 1.0), 1.0)
            ns1 = np.where(ok, vy / np.where(ok, vn, 1.0), 0.0)

            # Exact inverse Q_new^{-1} = (1 / (nc1^2 + ns1^2)) * [[nc1, ns1], [-ns1, nc1]]
            det = nc1 * nc1 + ns1 * ns1
            assert float(np.min(det)) >= 0.5 and float(np.max(det)) <= 2.0
            inv_det = 1.0 / det
            R11 = (nc1 * a11 + ns1 * a21) * inv_det
            R12 = (nc1 * a12 + ns1 * a22) * inv_det
            R21 = (-ns1 * a11 + nc1 * a21) * inv_det
            R22 = (-ns1 * a12 + nc1 * a22) * inv_det

            # Rigorous entrywise upper bounds on |Q_new^{-1} A| and |Q_new^{-1}|
            # Since |nc1|, |ns1| <= 1, |det - 1| <= 4U, and |a_ij| <= 3, entrywise error in R_ij <= 64U.
            bR11 = np.abs(R11) * ONE_P_64U + 64.0 * U
            bR12 = np.abs(R12) * ONE_P_64U + 64.0 * U
            bR21 = np.abs(R21) * ONE_P_64U + 64.0 * U
            bR22 = np.abs(R22) * ONE_P_64U + 64.0 * U
            qinv11 = np.abs(nc1 * inv_det) * ONE_P_32U + 16.0 * U
            qinv12 = np.abs(ns1 * inv_det) * ONE_P_32U + 16.0 * U

            nr1 = (bR11 * R1 + bR12 * R2 + qinv11 * eta_t + qinv12 * eta_p) * ONE_P_32U + TINY
            nr2 = (bR21 * R1 + bR22 * R2 + qinv12 * eta_t + qinv11 * eta_p) * ONE_P_32U + TINY

            th[idx] = nt
            pp[idx] = np_
            th_q[idx] = ntq
            pp_q[idx] = npq
            th_k[idx] = ntk
            pp_k[idx] = npk
            q11[idx] = nc1
            q21[idx] = ns1
            r1[idx] = nr1
            r2[idx] = nr2

        if len(idx) > 0:
            sq_cur = np.abs(th_q[idx]) * rq[idx]
            sk_cur = np.abs(th_k[idx]) * rk[idx]
            fin = np.isfinite(sq_cur) & np.isfinite(sk_cur)
            sens_q[idx] = np.where(fin, sq_cur, rq[idx])
            sens_k[idx] = np.where(fin, sk_cur, 0.05 * rk[idx])

        qm = qm[alive]
        rq = rq[alive]
        km = km[alive]
        rk = rk[alive]
        sens_q = sens_q[alive]
        sens_k = sens_k[alive]
        if len(qm) == 0:
            return total_boxes

        split_k = ((sens_k > sens_q) & (rq <= 2.0 * rk)) | (rk > 20.0 * rq)
        hrq = 0.5 * rq
        hrk = 0.5 * rk
        qm = np.concatenate([np.where(split_k, qm, qm - hrq), np.where(split_k, qm, qm + hrq)])
        rq = np.concatenate([np.where(split_k, rq, hrq),      np.where(split_k, rq, hrq)])
        km = np.concatenate([np.where(split_k, km - hrk, km), np.where(split_k, km + hrk, km)])
        rk = np.concatenate([np.where(split_k, hrk, rk),      np.where(split_k, hrk, rk)])

    raise RuntimeError(f"Failed to exclude slice [{K_lo}, {K_hi}]: {len(qm)} boxes remained")


def main():
    pi_mid, pi_err, two_pi_mid, two_pi_err = verify_constants()

    # Exact dyadic slices (multiples of 2^-16) covering [0.974, 63/64] identically:
    #   63832 / 65536 = 0.9739990234375 < 0.974
    #   64512 / 65536 = 63 / 64 = 0.984375
    denom_pow = 16
    edges = [63832, 63864, 63897, 63963, 64225, 64512]
    assert Fraction(edges[0], 1 << denom_pow) <= Fraction(974, 1000)
    assert Fraction(edges[-1], 1 << denom_pow) >= Fraction(63, 64)

    for i in range(len(edges) - 1, 0, -1):
        exclude_slice(
            edges[i - 1], edges[i], denom_pow,
            pi_mid, pi_err, two_pi_mid, two_pi_err,
        )

    # Lower bound 0.9716: Figueras, Haro & Luque (2017), Found. Comput. Math. 17:1123-1193
    # Upper bound 0.974: certified above for [0.974, 63/64] + MacKay & Percival (1985) for K >= 63/64
    print(json.dumps({"interval": ["0.9716", "0.974"]}))


if __name__ == "__main__":
    main()
