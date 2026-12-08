"""
Self-contained certified verifier for `classical-henon-map-attracting-periodic-orbit`.

Proves rigorously that the classical Henon map
    H(x, y) = (1 + y - a x^2, b x),   a = 7/5 = 1.4,  b = 3/10 = 0.3
has NO attracting periodic orbit (sink) of period p <= 37 inside Henon's
trapping quadrilateral Q (whose x-coordinates satisfy x in [-1.33, 1.32]).

Output: {"interval": ["0", "1/38"]}
"""
import json
import math
from fractions import Fraction
import numpy as np

N_MAX = 37
X_MIN = -1.33
X_MAX = 1.32

# Exact rational-verified outward float64 brackets for a = 7/5, b = 3/10, 2a = 14/5.
A_LO = math.nextafter(1.4, -math.inf)
A_HI = math.nextafter(1.4, math.inf)
B_LO = math.nextafter(0.3, -math.inf)
B_HI = math.nextafter(0.3, math.inf)
TWOA_LO = math.nextafter(2.8, -math.inf)
TWOA_HI = math.nextafter(2.8, math.inf)

assert Fraction(A_LO) <= Fraction(7, 5) <= Fraction(A_HI)
assert Fraction(B_LO) <= Fraction(3, 10) <= Fraction(B_HI)
assert Fraction(TWOA_LO) <= Fraction(14, 5) <= Fraction(TWOA_HI)

# Verify trapping quadrilateral Q vertices lie strictly inside x in [X_MIN, X_MAX].
Q_VERTICES = (
    (Fraction(-133, 100), Fraction(42, 100)),
    (Fraction(132, 100), Fraction(133, 1000)),
    (Fraction(1245, 1000), Fraction(-14, 100)),
    (Fraction(-106, 100), Fraction(-5, 10)),
)
assert all(Fraction(X_MIN) <= vx <= Fraction(X_MAX) for vx, _ in Q_VERTICES)

# Rigorous IEEE-754 outward-rounding helpers.
# For every finite float64 result r = fl(x op y), the exact real result z satisfies
# |z - r| <= 0.5 * ulp(r) <= 2^-53 * |r| + 2^-1074 < 1e-15 * |r| + 1e-300.
R_EPS = 1e-15
A_EPS = 1e-300


def down(x):
    return x - (R_EPS * np.abs(x) + A_EPS)


def up(x):
    return x + (R_EPS * np.abs(x) + A_EPS)


def iadd(alo, ahi, blo, bhi):
    return down(alo + blo), up(ahi + bhi)


def isub(alo, ahi, blo, bhi):
    return down(alo - bhi), up(ahi - blo)


def imul(alo, ahi, blo, bhi):
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return down(lo), up(hi)


def imul_pos_const(alo, ahi, clo, chi):
    return down(np.minimum(alo * clo, alo * chi)), up(np.maximum(ahi * clo, ahi * chi))


def idiv_pos_const(alo, ahi, clo, chi):
    return down(np.minimum(alo / chi, alo / clo)), up(np.maximum(ahi / clo, ahi / chi))


def contract_words_vec(signs, iters=14):
    """Outward-rounded interval contraction on finite words of length L."""
    N, L = signs.shape
    lo = np.where(signs < 0, X_MIN, 0.0)
    hi = np.where(signs > 0, X_MAX, 0.0)
    alive = np.ones(N, dtype=bool)
    for _ in range(iters):
        lo_k = lo[:, 1:-1]
        hi_k = hi[:, 1:-1]
        # Fixed sign on each coordinate => x^2 is monotone on [lo_k, hi_k].
        x2_lo = np.maximum(down(np.minimum(lo_k * lo_k, hi_k * hi_k)), 0.0)
        x2_hi = up(np.maximum(lo_k * lo_k, hi_k * hi_k))

        # Forward: x_{k+1} = 1 + b x_{k-1} - a x_k^2
        bx_lo, bx_hi = imul_pos_const(lo[:, :-2], hi[:, :-2], B_LO, B_HI)
        ax2_lo, ax2_hi = imul_pos_const(x2_lo, x2_hi, A_LO, A_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        f_lo, f_hi = isub(t_lo, t_hi, ax2_lo, ax2_hi)
        lo[:, 2:] = np.maximum(lo[:, 2:], f_lo)
        hi[:, 2:] = np.minimum(hi[:, 2:], f_hi)

        # Backward 1: x_{k-1} = (x_{k+1} - 1 + a x_k^2) / b
        t1_lo, t1_hi = isub(lo[:, 2:], hi[:, 2:], 1.0, 1.0)
        t2_lo, t2_hi = iadd(t1_lo, t1_hi, ax2_lo, ax2_hi)
        b1_lo, b1_hi = idiv_pos_const(t2_lo, t2_hi, B_LO, B_HI)
        lo[:, :-2] = np.maximum(lo[:, :-2], b1_lo)
        hi[:, :-2] = np.minimum(hi[:, :-2], b1_hi)

        # Backward 2: x_k^2 = (1 + b x_{k-1} - x_{k+1}) / a
        bx_lo, bx_hi = imul_pos_const(lo[:, :-2], hi[:, :-2], B_LO, B_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        num_lo, num_hi = isub(t_lo, t_hi, lo[:, 2:], hi[:, 2:])
        r_lo, r_hi = idiv_pos_const(num_lo, num_hi, A_LO, A_HI)
        alive &= np.all(r_hi >= 0.0, axis=1)
        s_lo = np.maximum(down(np.sqrt(np.maximum(r_lo, 0.0))), 0.0)
        s_hi = up(np.sqrt(np.maximum(r_hi, 0.0)))
        sk = signs[:, 1:-1]
        lo[:, 1:-1] = np.maximum(lo[:, 1:-1], np.where(sk > 0, s_lo, -s_hi))
        hi[:, 1:-1] = np.minimum(hi[:, 1:-1], np.where(sk > 0, s_hi, -s_lo))

        alive &= np.all(lo <= hi, axis=1)
        if not np.all(alive):
            lo[~alive] = 0.0
            hi[~alive] = 0.0
    return alive, lo, hi


def contract_periodic(lo, hi, signs, iters=6):
    """Outward-rounded periodic interval contraction on x_{k+1} = 1 + b x_{k-1} - a x_k^2."""
    N, p = signs.shape
    if N == 0:
        return lo, hi, signs
    alive = np.ones(N, dtype=bool)
    for _ in range(iters):
        lo_m = np.roll(lo, 1, axis=1)
        hi_m = np.roll(hi, 1, axis=1)
        lo_p = np.roll(lo, -1, axis=1)
        hi_p = np.roll(hi, -1, axis=1)
        x2_lo = np.maximum(down(np.minimum(lo * lo, hi * hi)), 0.0)
        x2_hi = up(np.maximum(lo * lo, hi * hi))

        bx_lo, bx_hi = imul_pos_const(lo_m, hi_m, B_LO, B_HI)
        ax2_lo, ax2_hi = imul_pos_const(x2_lo, x2_hi, A_LO, A_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        f_lo, f_hi = isub(t_lo, t_hi, ax2_lo, ax2_hi)
        lo = np.maximum(lo, np.roll(f_lo, 1, axis=1))
        hi = np.minimum(hi, np.roll(f_hi, 1, axis=1))

        t1_lo, t1_hi = isub(lo_p, hi_p, 1.0, 1.0)
        t2_lo, t2_hi = iadd(t1_lo, t1_hi, ax2_lo, ax2_hi)
        b1_lo, b1_hi = idiv_pos_const(t2_lo, t2_hi, B_LO, B_HI)
        lo = np.maximum(lo, np.roll(b1_lo, -1, axis=1))
        hi = np.minimum(hi, np.roll(b1_hi, -1, axis=1))

        lo_m = np.roll(lo, 1, axis=1)
        hi_m = np.roll(hi, 1, axis=1)
        lo_p = np.roll(lo, -1, axis=1)
        hi_p = np.roll(hi, -1, axis=1)
        bx_lo, bx_hi = imul_pos_const(lo_m, hi_m, B_LO, B_HI)
        t_lo, t_hi = iadd(1.0, 1.0, bx_lo, bx_hi)
        num_lo, num_hi = isub(t_lo, t_hi, lo_p, hi_p)
        r_lo, r_hi = idiv_pos_const(num_lo, num_hi, A_LO, A_HI)
        alive &= np.all(r_hi >= 0.0, axis=1)
        s_lo = np.maximum(down(np.sqrt(np.maximum(r_lo, 0.0))), 0.0)
        s_hi = up(np.sqrt(np.maximum(r_hi, 0.0)))
        lo = np.maximum(lo, np.where(signs > 0, s_lo, -s_hi))
        hi = np.minimum(hi, np.where(signs > 0, s_hi, -s_lo))

        alive &= np.all(lo <= hi, axis=1)
        if not np.all(alive):
            lo = lo[alive]
            hi = hi[alive]
            signs = signs[alive]
            alive = np.ones(len(lo), dtype=bool)
            if len(lo) == 0:
                return lo, hi, signs
    return lo, hi, signs


def cq_krawczyk(lo, hi, signs, chunk=4000):
    """
    Exact Centered-Quadratic Krawczyk operator for
        F_k(x) = x_{k+1} + a x_k^2 - b x_{k-1} - 1 = 0   (k mod p).
    Writing x = m + d with |d_k| <= r_k, the exact identity
        a x_k^2 = a m_k^2 + 2 a m_k d_k + 0.5 a r_k^2 + delta_k,   |delta_k| <= 0.5 a r_k^2
    reduces the quadratic remainder by 4x relative to standard mean-value Krawczyk.
    """
    N, p = lo.shape
    if N == 0:
        return lo, hi, signs
    idx_p = np.arange(p)
    idx_m = (idx_p - 1) % p
    idx_n = (idx_p + 1) % p
    eye_p = np.eye(p, dtype=np.float64)
    out_lo = []
    out_hi = []
    out_s = []
    for s0 in range(0, N, chunk):
        s1 = min(N, s0 + chunk)
        clo = lo[s0:s1]
        chi = hi[s0:s1]
        cs = signs[s0:s1]
        M = s1 - s0
        m = 0.5 * (clo + chi)
        r = np.maximum(up(m - clo), up(chi - m))

        # Approximate float64 Jacobian J(m) (using += so p=1 and p=2 are exact).
        J = np.zeros((M, p, p), dtype=np.float64)
        J[:, idx_p, idx_p] += 2.8 * m
        J[:, idx_p, idx_n] += 1.0
        J[:, idx_p, idx_m] += -0.3
        try:
            C = np.linalg.inv(J)
        except np.linalg.LinAlgError:
            out_lo.append(clo)
            out_hi.append(chi)
            out_s.append(cs)
            continue
        if not np.all(np.isfinite(C)):
            finite_mask = np.all(np.isfinite(C), axis=(1, 2))
            if not np.any(finite_mask):
                out_lo.append(clo)
                out_hi.append(chi)
                out_s.append(cs)
                continue
            out_lo.append(clo[~finite_mask])
            out_hi.append(chi[~finite_mask])
            out_s.append(cs[~finite_mask])
            clo = clo[finite_mask]
            chi = chi[finite_mask]
            cs = cs[finite_mask]
            m = m[finite_mask]
            r = r[finite_mask]
            C = C[finite_mask]

        # Rigorous enclosure of F_tilde(m) = F(m) + 0.5 * a * r^2.
        m2_lo = down(m * m)
        m2_hi = up(m * m)
        am2_lo, am2_hi = imul_pos_const(m2_lo, m2_hi, A_LO, A_HI)
        r2_lo = down(r * r)
        r2_hi = up(r * r)
        hr2_lo, hr2_hi = imul_pos_const(0.5 * r2_lo, 0.5 * r2_hi, A_LO, A_HI)
        bm_lo, bm_hi = imul_pos_const(m[:, idx_m], m[:, idx_m], B_LO, B_HI)
        t1_lo, t1_hi = iadd(m[:, idx_n], m[:, idx_n], am2_lo, am2_hi)
        t2_lo, t2_hi = iadd(t1_lo, t1_hi, hr2_lo, hr2_hi)
        t3_lo, t3_hi = isub(t2_lo, t2_hi, bm_lo, bm_hi)
        Fm_lo, Fm_hi = isub(t3_lo, t3_hi, 1.0, 1.0)
        Fm_mid = 0.5 * (Fm_lo + Fm_hi)
        Fm_rad = np.maximum(up(Fm_mid - Fm_lo), up(Fm_hi - Fm_mid))
        quad_rad = hr2_hi

        # Conservative Higham gamma_{p+4} <= (p + 4) * 2.5e-16 multiplier for p-term sums
        g_p = 1.0 + (p + 4) * 2.5e-16
        absC = np.abs(C)
        CF_mid = np.einsum("nij,nj->ni", C, Fm_mid)
        CF_err = up(
            g_p * np.einsum("nij,nj->ni", absC, Fm_rad + quad_rad + (p * 2e-15) * np.abs(Fm_mid))
            + 1e-290
        )

        # O(p^2) exact (C @ J(m))_{i,k} = 2.8 m_k C_{i,k} + C_{i,k-1} - 0.3 C_{i,k+1}.
        CJ = C * (2.8 * m[:, None, :]) + C[:, :, idx_m] - 0.3 * C[:, :, idx_n]
        E = eye_p[None, :, :] - CJ
        absJ_r = 2.8 * np.abs(m) * r + r[:, idx_n] + 0.3 * r[:, idx_m]
        param_err = 1e-15 * (np.abs(m) * r + r[:, idx_m])
        term1 = g_p * np.einsum("nij,nj->ni", np.abs(E), r)
        term2 = g_p * np.einsum("nij,nj->ni", absC, param_err + 1e-14 * absJ_r)
        K_rad = up(g_p * (CF_err + term1 + term2) + (p * 3e-15) * (np.abs(m) + np.abs(CF_mid)))
        K_mid = m - CF_mid
        # Fail-closed: any non-finite intermediate preserves the original box [clo, chi]
        bad = ~np.all(np.isfinite(K_mid) & np.isfinite(K_rad), axis=1)
        nlo = np.where(bad[:, None], clo, np.maximum(clo, down(K_mid - K_rad)))
        nhi = np.where(bad[:, None], chi, np.minimum(chi, up(K_mid + K_rad)))
        alive = bad | np.all(nlo <= nhi, axis=1)
        if np.any(alive):
            out_lo.append(nlo[alive])
            out_hi.append(nhi[alive])
            out_s.append(cs[alive])
    if not out_lo:
        return np.empty((0, p)), np.empty((0, p)), np.empty((0, p), dtype=np.int8)
    return np.vstack(out_lo), np.vstack(out_hi), np.vstack(out_s)


def trace_filter(lo, hi):
    """
    Returns boolean mask of boxes NOT yet excluded by the exact sink trace bound:
    any sink of period p has det(DH^p) = (-b)^p and spectral radius < 1, hence
    |tr(DH^p)| < 1 + (-b)^p.
    """
    M, p = lo.shape
    if M == 0:
        return np.zeros(0, dtype=bool)
    a_lo = np.ones(M)
    a_hi = np.ones(M)
    b_lo = np.zeros(M)
    b_hi = np.zeros(M)
    c_lo = np.zeros(M)
    c_hi = np.zeros(M)
    d_lo = np.ones(M)
    d_hi = np.ones(M)
    for k in range(p):
        t_lo, t_hi = imul_pos_const(lo[:, k], hi[:, k], TWOA_LO, TWOA_HI)
        k_lo, k_hi = -t_hi, -t_lo
        ta_lo, ta_hi = imul(k_lo, k_hi, a_lo, a_hi)
        tb_lo, tb_hi = imul(k_lo, k_hi, b_lo, b_hi)
        na_lo, na_hi = iadd(ta_lo, ta_hi, c_lo, c_hi)
        nb_lo, nb_hi = iadd(tb_lo, tb_hi, d_lo, d_hi)
        nc_lo, nc_hi = imul_pos_const(a_lo, a_hi, B_LO, B_HI)
        nd_lo, nd_hi = imul_pos_const(b_lo, b_hi, B_LO, B_HI)
        a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo, d_hi = (
            na_lo, na_hi, nb_lo, nb_hi, nc_lo, nc_hi, nd_lo, nd_hi
        )
    tr_lo, tr_hi = iadd(a_lo, a_hi, d_lo, d_hi)
    det_hi = (B_HI ** p) if (p % 2 == 0) else -(B_LO ** p)
    bound = up(1.0 + det_hi)
    return ~((tr_lo > bound) | (tr_hi < -bound))


def exclude_boxes(lo, hi, signs):
    """Exhaustively prove no sink lies in any box (lo, hi); raises AssertionError on failure."""
    lo, hi, signs = contract_periodic(lo, hi, signs, iters=6)
    for step in range(40):
        if len(lo) == 0:
            return
        lo, hi, signs = cq_krawczyk(lo, hi, signs, chunk=4000)
        if len(lo) == 0:
            return
        keep = trace_filter(lo, hi)
        lo = lo[keep]
        hi = hi[keep]
        signs = signs[keep]
        if len(lo) == 0:
            return
        if step == 0:
            continue
        new_w = np.max(hi - lo, axis=1)
        need_b = (new_w > 0.01) if step == 1 else (new_w > 1e-4)
        if np.any(need_b):
            b_lo = lo[need_b]
            b_hi = hi[need_b]
            b_s = signs[need_b]
            k_lo = lo[~need_b]
            k_hi = hi[~need_b]
            k_s = signs[~need_b]
            w = b_hi - b_lo
            j = np.argmax(w, axis=1)
            idx = np.arange(len(b_lo))
            mid = 0.5 * (b_lo[idx, j] + b_hi[idx, j])
            lo1 = b_lo.copy()
            hi1 = b_hi.copy()
            hi1[idx, j] = mid
            lo2 = b_lo.copy()
            hi2 = b_hi.copy()
            lo2[idx, j] = mid
            lo = np.vstack([k_lo, lo1, lo2])
            hi = np.vstack([k_hi, hi1, hi2])
            signs = np.vstack([k_s, b_s, b_s])
            lo, hi, signs = contract_periodic(lo, hi, signs, iters=4)
    assert len(lo) == 0, f"Unresolved sink candidates remaining: {len(lo)}"


def build_sft(L):
    """Build exact admissible SFT of length L with precomputed middle-coordinate enclosures."""
    words = np.array([[-1], [1]], dtype=np.int8)
    sft_lo = None
    sft_hi = None
    for cur_L in range(2, L + 1):
        n = len(words)
        cand = np.vstack([
            np.hstack([words, np.full((n, 1), -1, dtype=np.int8)]),
            np.hstack([words, np.full((n, 1), 1, dtype=np.int8)]),
        ])
        alive, w_lo, w_hi = contract_words_vec(cand, iters=10 if cur_L < L else 24)
        words = cand[alive]
        if cur_L == L:
            sft_lo = w_lo[alive, L // 2]
            sft_hi = w_hi[alive, L // 2]
    bits = (words > 0).astype(np.int64)
    codes = bits @ (1 << np.arange(L - 1, -1, -1, dtype=np.int64))
    order = np.argsort(codes)
    codes = codes[order]
    sft_lo = sft_lo[order]
    sft_hi = sft_hi[order]
    c2i = {int(c): i for i, c in enumerate(codes)}
    n_sft = len(codes)
    mask_L = (1 << L) - 1
    nxt0 = np.full(n_sft, -1, dtype=np.int32)
    nxt1 = np.full(n_sft, -1, dtype=np.int32)
    for i, c in enumerate(codes):
        c0 = (int(c) << 1) & mask_L
        if c0 in c2i:
            nxt0[i] = c2i[c0]
        if (c0 | 1) in c2i:
            nxt1[i] = c2i[c0 | 1]
    code_lut = np.full(1 << L, -1, dtype=np.int32)
    code_lut[codes] = np.arange(n_sft, dtype=np.int32)
    return codes, sft_lo, sft_hi, nxt0, nxt1, code_lut, mask_L


def verify_small_period(p):
    """Exhaustive check of all 2^p sign words for 1 <= p <= 14."""
    all_codes = np.arange(1 << p, dtype=np.uint64)
    shifts = np.arange(p - 1, -1, -1, dtype=np.uint64)
    signs = np.where(((all_codes[:, None] >> shifts[None, :]) & np.uint64(1)) != 0, 1, -1).astype(np.int8)
    lo = np.where(signs < 0, X_MIN, 0.0)
    hi = np.where(signs > 0, X_MAX, 0.0)
    exclude_boxes(lo, hi, signs)


def verify_period_sft(p, L, sft_data, start_chunk=5000, batch_size=50000):
    """Exhaustive minimal-rotation SFT check for period p >= L."""
    codes, sft_lo, sft_hi, nxt0, nxt1, code_lut, mask_L = sft_data
    n_sft = len(codes)
    shifts = np.arange(p - 1, -1, -1, dtype=np.uint64)
    half = L // 2
    mask_u = np.uint64(mask_L)

    for st0 in range(0, n_sft, start_chunk):
        st1 = min(n_sft, st0 + start_chunk)
        start_st = np.arange(st0, st1, dtype=np.int32)
        cur_st = start_st.copy()
        seq_bits = codes[st0:st1].astype(np.uint64)
        for _ in range(p - L):
            if len(cur_st) == 0:
                break
            n0 = nxt0[cur_st]
            n1 = nxt1[cur_st]
            m0 = n0 >= start_st
            m1 = n1 >= start_st
            start_st = np.concatenate([start_st[m0], start_st[m1]])
            cur_st = np.concatenate([n0[m0], n1[m1]])
            seq_bits = np.concatenate([
                seq_bits[m0] << np.uint64(1),
                (seq_bits[m1] << np.uint64(1)) | np.uint64(1),
            ])
        if len(cur_st) == 0:
            continue
        start_codes = codes[start_st].astype(np.uint64)
        valid = np.ones(len(cur_st), dtype=bool)
        tmp_st = cur_st.copy()
        for j in range(L - 1):
            bit = (start_codes >> np.uint64(L - 1 - j)) & np.uint64(1)
            nx = np.where(bit == 0, nxt0[tmp_st], nxt1[tmp_st])
            valid &= nx >= start_st
            tmp_st = np.where(valid, nx, 0)
        seq_bits = seq_bits[valid]
        n_cand = len(seq_bits)
        for c0 in range(0, n_cand, batch_size):
            sb = seq_bits[c0 : c0 + batch_size]
            M = len(sb)
            signs = np.where(((sb[:, None] >> shifts[None, :]) & np.uint64(1)) != 0, 1, -1).astype(np.int8)
            lo = np.empty((M, p), dtype=np.float64)
            hi = np.empty((M, p), dtype=np.float64)
            for k in range(p):
                end_pos = (k - half + L - 1) % p
                sh = p - 1 - end_pos
                if sh + L <= p:
                    win = (sb >> np.uint64(sh)) & mask_u
                else:
                    lo_bits = p - sh
                    hi_bits = L - lo_bits
                    win = (
                        ((sb & ((np.uint64(1) << np.uint64(hi_bits)) - np.uint64(1))) << np.uint64(lo_bits))
                        | (sb >> np.uint64(sh))
                    ) & mask_u
                st_k = code_lut[win.astype(np.int64)]
                assert np.all(st_k >= 0), "Invalid SFT window encountered"
                lo[:, k] = sft_lo[st_k]
                hi[:, k] = sft_hi[st_k]
            exclude_boxes(lo, hi, signs)


def main():
    # Periods 1..14: exhaustive over all 2^p sign words.
    for p in range(1, 15):
        verify_small_period(p)

    # Periods 15..19: exhaustive via L=14 SFT.
    sft14 = build_sft(14)
    for p in range(15, 20):
        verify_period_sft(p, 14, sft14, start_chunk=5000, batch_size=50000)

    # Periods 20..37: exhaustive via L=20 SFT.
    sft20 = build_sft(20)
    for p in range(20, N_MAX + 1):
        verify_period_sft(p, 20, sft20, start_chunk=4000, batch_size=50000)

    print(json.dumps({"interval": ["0", f"1/{N_MAX + 1}"]}))


if __name__ == "__main__":
    main()
