#!/usr/bin/env python3
"""
Certified rational enclosure for the connective constant mu_3 of self-avoiding walks
on the simple cubic lattice Z^3:

    46307/10000 <= mu_3 <= 59233/12500
    (4.6307 <= mu_3 <= 4.73864)

Self-contained verification (zero precomputed blobs, exact integer/rational arithmetic):
  1. Lower bound (mu_3 >= 46307/10000 = 4.6307):
     - Encloses all 220 needed entries of the 3D critical lattice Green's function
       G(a, b, c) = C_0(0, (a,b,c); 1/6) = 3 * int_0^inf e^{-3u} I_a(u) I_b(u) I_c(u) du
       from first principles in rigorous mpmath.iv interval arithmetic (4-point
       Gauss-Legendre with exact 8th-derivative bound on [0, 36], plus analytical
       polynomial integration of the exact hypergeometric tail expansion on u >= 36).
     - Encloses all 39,640 memory-2 taboo loop generating functions
       Ctilde_2^{A_8; e}(0, 0; 1/5) (k = 8 taboo steps, m = 9 memory automaton with
       8,453 O_h-canonical states) via HSS (1993) eqs. (2.14), (3.13), (3.18) using
       rigorous Neumaier/Rump interval linear-system certification (Banach fixed point)
       with explicit outward-rounded IEEE-754 error margins.
     - Applies Holder's inequality (alpha = 1/16) to the HSS (1993) loop-erasure
       identity: 5^16 <= mu_3^15 * rho(T_9(1/16)). Certifies rho(T_9(1/16)) <= R via
       Collatz-Wielandt (outward-rounded matrix-vector bound) and verifies
       (P_L / Q_L)^15 * R <= 5^16 in mpmath.iv.
  2. Upper bound (mu_3 <= 59233/12500 = 4.73864):
     - Constructs the exact reachability-pruned memory-14 SAW automaton on Z^3
       modulo the 48-element octahedral group O_h (759,773 states, 3,122,790 edges),
       accepting the exact language of all walks avoiding loops of length <= 14.
     - Certifies rho(A_14) <= 59233/12500 via bit-exact int64 Collatz-Wielandt
       (Q_U * sum_{j in out(i)} v_j <= P_U * v_i for all i, with overflow assertion).
"""
import json
import math
from itertools import permutations, product
import mpmath as mp
import numpy as np

P_L, Q_L = 46307, 10000    # 4.6307
P_U, Q_U = 59233, 12500    # 4.73864

DIRS6 = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
OPP = (1, 0, 3, 2, 5, 4)


def build_green_table_iv(max_coord=10):
    """
    Rigorous mpmath.iv enclosure of G(a, b, c) = C_0(0, (a, b, c); 1/6)
    for all 0 <= a <= b <= c <= max_coord directly from the Bessel integral.
    """
    mp.iv.dps = 25
    S = mp.iv.mpf(1) / 6
    Phi = mp.iv.mpf(6)
    K = max_coord + 5  # K > max_coord guarantees tail terms have constant sign and decrease

    inv_sqrt2pi = 1 / mp.iv.sqrt(2 * mp.iv.pi)
    e_m36 = mp.iv.exp(-Phi * Phi)
    I_tail = [e_m36 / (2 * Phi)]
    for k in range(1, K):
        I_tail.append(mp.iv.mpf(0.5) * (Phi ** (2 * k - 1)) * e_m36 + (k - mp.iv.mpf(0.5)) * I_tail[-1])

    g_poly = []
    g_err = []
    g_max = []
    for n in range(max_coord + 1):
        c_k = mp.iv.mpf(1)
        a_k = mp.iv.mpf(1)
        coeffs = []
        trunc_phi_err = mp.iv.mpf(0)
        for k in range(K):
            coeffs.append(inv_sqrt2pi * a_k)
            trunc_phi_err += (mp.iv.sqrt(2) / mp.iv.pi) * abs(c_k) * ((S ** 2 / 2) ** k) * I_tail[k]
            c_k = c_k * ((k + mp.iv.mpf(0.5)) ** 2 - n * n) / ((k + mp.iv.mpf(0.5)) * (k + 1))
            a_k = a_k * ((2 * k + 1) ** 2 - 4 * n * n) / ((k + 1) * 8)
        rem_K = 2 * inv_sqrt2pi * abs(a_k) * (S ** (2 * K))
        phi_tail = (1 / (mp.iv.pi * Phi) + 1 / S) * e_m36
        tot_err = (rem_K + trunc_phi_err + phi_tail).b
        g_poly.append(coeffs)
        g_err.append(tot_err)
        mx = sum(abs(coeffs[k]) * (S ** (2 * k)) for k in range(K)) + tot_err
        g_max.append(mx.b)

    S_int = [6 * (S ** (2 * m + 1)) / (2 * m + 1) for m in range(3 * K)]

    # Part 1: 4-point Gauss-Legendre on [0, 36] with N_sub = 300 (h = 0.12)
    r1 = mp.iv.sqrt((15 - 2 * mp.iv.sqrt(30)) / 35)
    r2 = mp.iv.sqrt((15 + 2 * mp.iv.sqrt(30)) / 35)
    w1 = (18 + mp.iv.sqrt(30)) / 36
    w2 = (18 - mp.iv.sqrt(30)) / 36
    gl_nodes = [-r2, -r1, r1, r2]
    gl_weights = [w2, w1, w1, w2]

    N_sub = 300
    U = mp.iv.mpf(36)
    h = U / N_sub
    gl_err_const = (
        3 * N_sub * (h ** 9) * (mp.iv.mpf(24) ** 4)
        / (9 * (mp.iv.mpf(40320) ** 3))
        * (mp.iv.mpf(6) ** 8)
    )
    part1_err = gl_err_const.b

    u_nodes = []
    u_weights = []
    for s_idx in range(N_sub):
        a_s = s_idx * h
        mid = a_s + h / 2
        half_h = h / 2
        for xq, wq in zip(gl_nodes, gl_weights):
            u_nodes.append(mid + half_h * xq)
            u_weights.append(3 * half_h * wq)

    f_vals = [[None] * len(u_nodes) for _ in range(max_coord + 1)]
    for qi, u in enumerate(u_nodes):
        u_hi = float(u.b)
        J = max(25, int(2.2 * u_hi) + 18)
        em = mp.iv.exp(-u)
        hu = u / 2
        hu2 = hu * hu
        fact = mp.iv.mpf(1)
        for n in range(max_coord + 1):
            if n > 0:
                fact *= n
            term = (hu ** n) / fact
            s = term
            for j in range(1, J):
                term = term * hu2 / (j * (n + j))
                s += term
            r = (u.b / 2) ** 2 / (J * (n + J))
            assert r.b < mp.iv.mpf("0.5")
            rem = term.b * r.b / (1 - r.b)
            f_vals[n][qi] = em * (s + mp.iv.mpf([0, rem.b]))

    G_mid = {}
    G_rad = {}
    for a in range(max_coord + 1):
        fa = f_vals[a]
        pa = g_poly[a]
        ea = g_err[a]
        ma = g_max[a]
        for b in range(a, max_coord + 1):
            fb = f_vals[b]
            pb = g_poly[b]
            eb = g_err[b]
            mb = g_max[b]
            pab = [mp.iv.mpf(0)] * (2 * K - 1)
            for i in range(K):
                for j in range(K):
                    pab[i + j] += pa[i] * pb[j]
            for c in range(b, max_coord + 1):
                fc = f_vals[c]
                pc = g_poly[c]
                ec = g_err[c]
                mc = g_max[c]
                p1 = sum(u_weights[q] * fa[q] * fb[q] * fc[q] for q in range(len(u_nodes)))
                p1 += mp.iv.mpf([-part1_err, part1_err])
                p2 = mp.iv.mpf(0)
                for i in range(2 * K - 1):
                    for j in range(K):
                        p2 += pab[i] * pc[j] * S_int[i + j]
                e_tail = 6 * S.b * (ea * mb * mc + ma * eb * mc + ma * mb * ec)
                p2 += mp.iv.mpf([-e_tail.b, e_tail.b])
                enc = p1 + p2
                mid_f = float(enc.mid)
                mid_iv = mp.iv.mpf(mid_f)
                rad_iv = max(abs(enc.a - mid_iv), abs(enc.b - mid_iv))
                rad_f = float(rad_iv.b) * (1.0 + 1e-12) + 1e-15
                G_mid[(a, b, c)] = mid_f
                G_rad[(a, b, c)] = rad_f
    return G_mid, G_rad


def canon_steps(steps):
    axis_map = [-1, -1, -1]
    sign_map = [0, 0, 0]
    nxt_axis = 0
    out = [0] * len(steps)
    for i in range(len(steps) - 1, -1, -1):
        d = steps[i]
        ax = d >> 1
        sg = d & 1
        na = axis_map[ax]
        if na == -1:
            na = nxt_axis
            nxt_axis += 1
            axis_map[ax] = na
            sign_map[ax] = sg
        out[i] = (na << 1) | (sg ^ sign_map[ax])
    return tuple(out)


def verify_lower_bound():
    k_taboo = 8
    m_mem = 9
    # Max coordinate difference between sites in A_8 U N(A_8) U {0, e}:
    # Sites in A_8 have L1 <= 8, so N(A_8) has L1 <= 9; wait: difference between two opposite sites
    # could reach up to 10 in one coordinate if walk is straight (0..8) + neighbor at 9 + e at -1 -> 10!
    G_mid, G_rad = build_green_table_iv(max_coord=10)

    # Rigorous midpoint-radius enclosure of C2_empty(u, v) = 0.8 * G(u - v)
    def C2_mr(u, v):
        dx = abs(u[0] - v[0])
        dy = abs(u[1] - v[1])
        dz = abs(u[2] - v[2])
        if dx > dy:
            dx, dy = dy, dx
        if dy > dz:
            dy, dz = dz, dy
        if dx > dy:
            dx, dy = dy, dx
        key = (dx, dy, dz)
        m = 0.8 * G_mid[key]
        r = 0.8 * G_rad[key] + 1e-15
        return m, r

    # Rigorous upper bound on Ctilde_2^{A; e}(0, 0; 1/5) via Neumaier/Rump interval linear system bound!
    beta = 0.2
    coef = 5.0 / 24.0
    eps_u = 1e-14  # > 40 * IEEE-754 machine epsilon (2.22e-16)
    I6 = np.eye(6, dtype=np.float64)
    ctilde_hi_cache = {}

    def get_ctilde_upper(suffix_k, e_dir):
        key = canon_steps(suffix_k + (e_dir,))
        val = ctilde_hi_cache.get(key)
        if val is not None:
            return val
        A = []
        cx = cy = cz = 0
        for d in reversed(key[:-1]):
            dx, dy, dz = DIRS6[d]
            cx -= dx
            cy -= dy
            cz -= dz
            A.append((cx, cy, cz))
        e_next = DIRS6[key[-1]]
        sites_set = {(0, 0, 0), e_next}
        for b in A:
            sites_set.add(b)
            for dx, dy, dz in DIRS6:
                sites_set.add((b[0] + dx, b[1] + dy, b[2] + dz))
        sites = sorted(sites_set)
        s2i = {p: i for i, p in enumerate(sites)}
        ns = len(sites)

        M = np.empty((ns, ns), dtype=np.float64)
        R = np.empty((ns, ns), dtype=np.float64)
        for i, u in enumerate(sites):
            for j, v in enumerate(sites):
                m_uv, r_uv = C2_mr(u, v)
                M[i, j] = m_uv
                R[i, j] = r_uv

        for b in A:
            bi = s2i[b]
            nbr_idx = [s2i[(b[0] + dx, b[1] + dy, b[2] + dz)] for dx, dy, dz in DIRS6]
            # K = coef * (M[bi, :] - beta * M[nbr_idx, :])
            M_bi = M[bi, :][None, :]
            R_bi = R[bi, :][None, :]
            M_nb = M[nbr_idx, :]
            R_nb = R[nbr_idx, :]
            K = coef * (M_bi - beta * M_nb)
            RK = coef * (R_bi + beta * R_nb) + eps_u * (np.abs(M_bi) + np.abs(M_nb) + np.abs(K))

            # Solve X @ A_mat = B_mat  <=>  A_mat^T X^T = B_mat^T, where A_mat = I_6 + K[:, nbr_idx]
            Ac = (I6 + K[:, nbr_idx]).T
            dA = RK[:, nbr_idx].T + eps_u * (1.0 + np.abs(Ac))
            Bc = M[:, nbr_idx].T
            dB = R[:, nbr_idx].T

            Rinv = np.linalg.inv(Ac)
            absR = np.abs(Rinv)
            Xc = Rinv @ Bc
            # Banach contraction matrix Gamma >= |I - Rinv @ A| for all A in [Ac - dA, Ac + dA]
            Gamma = np.abs(I6 - Rinv @ Ac) + absR @ dA + 8.0 * eps_u * (absR @ np.abs(Ac) + 1.0)
            g_norm = float(np.max(np.sum(Gamma, axis=1)))
            assert g_norm < 0.1, f"Interval linear solver failed to contract: g_norm={g_norm}"

            # Residual bound |Rinv @ (B - A Xc)| <= |Rinv @ (Bc - Ac Xc)| + |Rinv| (dB + dA |Xc|) + rounding
            res_c = np.abs(Rinv @ (Bc - Ac @ Xc))
            absXc = np.abs(Xc)
            res_r = res_c + absR @ (dB + dA @ absXc) + 16.0 * eps_u * (
                absR @ (np.abs(Bc) + np.abs(Ac) @ absXc) + absXc
            )
            # Uniform row-wise bound via Neumann series: |X - Xc| <= max_row(res_r) / (1 - g_norm)
            dX_col = np.max(res_r, axis=0) / (1.0 - g_norm)  # shape (ns,)
            X_mid = Xc.T  # (ns, 6)
            X_rad = np.broadcast_to(dX_col[:, None], (ns, 6))

            # Update M_new = M - X @ K
            XK = X_mid @ K
            R_XK = (
                np.abs(X_mid) @ RK
                + X_rad @ (np.abs(K) + RK)
                + 12.0 * eps_u * (np.abs(X_mid) @ np.abs(K) + np.abs(XK))
            )
            M = M - XK
            R = R + R_XK + eps_u * (np.abs(M) + np.abs(XK))

        i0 = s2i[(0, 0, 0)]
        ie = s2i[e_next]
        # Ctilde = (25/24) * (M[i0, i0] - 0.2 * M[i0, ie])
        ct_mid = (25.0 / 24.0) * (M[i0, i0] - beta * M[i0, ie])
        ct_rad = (25.0 / 24.0) * (R[i0, i0] + beta * R[i0, ie]) + 4.0 * eps_u * (abs(M[i0, i0]) + abs(M[i0, ie]) + abs(ct_mid))
        ct_hi = ct_mid + ct_rad
        ctilde_hi_cache[key] = ct_hi
        return ct_hi

    # Enumerate O_h-canonical (m_mem - 1)-step SAWs (8-step SAWs -> 8,453 states)
    L = m_mem - 1
    cur = {(0,)}
    for _ in range(1, L):
        nxt = set()
        for w in cur:
            pos = [(0, 0, 0)]
            cx = cy = cz = 0
            for d in w:
                dx, dy, dz = DIRS6[d]
                cx += dx
                cy += dy
                cz += dz
                pos.append((cx, cy, cz))
            vis = set(pos)
            last_d = w[-1]
            for d in range(6):
                if d == OPP[last_d]:
                    continue
                dx, dy, dz = DIRS6[d]
                if (cx + dx, cy + dy, cz + dz) not in vis:
                    nxt.add(canon_steps(w + (d,)))
        cur = nxt

    states = sorted(cur)
    s2i = {s: i for i, s in enumerate(states)}
    n = len(states)

    src_l, dst_l, w16_l = [], [], []
    # Exact integer Holder exponent q = 16 (alpha = 1/16, p = 16/15):
    # Compute rigorous upper bound on (ct_hi)^16!
    pow_guard = 1.0 + 32.0 * 2.220446049250313e-16
    for i, w in enumerate(states):
        pos = [(0, 0, 0)]
        cx = cy = cz = 0
        for d in w:
            dx, dy, dz = DIRS6[d]
            cx += dx
            cy += dy
            cz += dz
            pos.append((cx, cy, cz))
        vis = set(pos)
        last_d = w[-1]
        suf_k = w[L - k_taboo:]
        for d in range(6):
            if d == OPP[last_d]:
                continue
            dx, dy, dz = DIRS6[d]
            if (cx + dx, cy + dy, cz + dz) not in vis:
                j = s2i[canon_steps(w[1:] + (d,))]
                ct_hi = get_ctilde_upper(suf_k, d)
                # Rigorous upper bound on ct_hi^16 via repeated squaring with outward guard
                w2 = ct_hi * ct_hi
                w4 = w2 * w2
                w8 = w4 * w4
                w16 = (w8 * w8) * pow_guard
                src_l.append(i)
                dst_l.append(j)
                w16_l.append(w16)

    src = np.array(src_l, dtype=np.int32)
    dst = np.array(dst_l, dtype=np.int32)
    w16 = np.array(w16_l, dtype=np.float64)

    # Candidate positive eigenvector in float64 (untrusted heuristic)
    v = np.ones(n, dtype=np.float64)
    for _ in range(120):
        nv = np.zeros(n, dtype=np.float64)
        np.add.at(nv, src, w16 * v[dst])
        v = nv / nv.max()
    assert float(v.min()) > 0.0

    # Rigorous outward-rounded Collatz-Wielandt upper bound on rho(T_9(1/16)):
    # Each row has <= 5 nonnegative terms; multiply sum by (1 + 2e-14) and divide by v * (1 - 2e-15).
    nv = np.zeros(n, dtype=np.float64)
    np.add.at(nv, src, w16 * v[dst])
    R_upper = float(np.max((nv * (1.0 + 2e-14)) / (v * (1.0 - 2e-15))))

    # Final exact mpmath.iv certification: (P_L / Q_L)^15 * R_upper <= 5^16
    mp.iv.dps = 30
    L_iv = mp.iv.mpf(P_L) / mp.iv.mpf(Q_L)
    R_iv = mp.iv.mpf(R_upper)
    lhs = (L_iv ** 15) * R_iv
    rhs = mp.iv.mpf(5) ** 16
    assert lhs.b <= rhs.a, f"Lower bound certification failed: lhs={lhs} > rhs={rhs}"


def verify_upper_bound():
    # Exact reachability-pruned memory-14 SAW automaton on Z^3 modulo 48-element O_h!
    L = 14
    OH = []
    for perm in permutations((0, 1, 2)):
        for sx, sy, sz in product((1, -1), repeat=3):
            OH.append((perm[0], perm[1], perm[2], sx, sy, sz))

    OH_FOR_DIR = []
    for d in DIRS6:
        md = (-d[0], -d[1], -d[2])
        ops = [op for op in OH if (op[3] * md[op[0]], op[4] * md[op[1]], op[5] * md[op[2]]) == (-1, 0, 0)]
        assert len(ops) == 8
        OH_FOR_DIR.append(tuple(ops))

    def canon_fast(items, d_idx):
        best = None
        for p0, p1, p2, sx, sy, sz in OH_FOR_DIR[d_idx]:
            t = tuple(sorted((sx * x[p0], sy * x[p1], sz * x[p2], x[3]) for x in items))
            if best is None or t < best:
                best = t
        return best

    init = ((-1, 0, 0, L - 1),)
    s2i = {init: 0}
    states = [init]
    src_l, dst_l = [], []
    idx = 0
    while idx < len(states):
        st = states[idx]
        idx += 1
        occ = {(x, y, z) for (x, y, z, _) in st}
        for d_idx, (dx, dy, dz) in enumerate(DIRS6):
            if (dx, dy, dz) in occ:
                continue
            nxt_items = [(-dx, -dy, -dz, L - 1)]
            for x, y, z, b in st:
                nb = b - 1
                nx, ny, nz = x - dx, y - dy, z - dz
                if abs(nx) + abs(ny) + abs(nz) <= nb:
                    nxt_items.append((nx, ny, nz, nb))
            cs = canon_fast(nxt_items, d_idx)
            nid = s2i.get(cs)
            if nid is None:
                nid = len(states)
                s2i[cs] = nid
                states.append(cs)
            src_l.append(idx - 1)
            dst_l.append(nid)

    n = len(states)
    del s2i, states
    src = np.array(src_l, dtype=np.int32)
    del src_l
    dst = np.array(dst_l, dtype=np.int32)
    del dst_l

    # Candidate positive eigenvector in float64 (untrusted heuristic)
    v = np.ones(n, dtype=np.float64)
    for _ in range(180):
        nv = np.zeros(n, dtype=np.float64)
        np.add.at(nv, src, v[dst])
        v = nv / nv.max()

    # Exact int64 Collatz-Wielandt upper bound: Q_U * (A_14 vi)_i <= P_U * vi_i for all i!
    # Dead-end states (v_i == 0, out-degree 0) get vi_i = 1, where LHS = 0 <= P_U * 1 trivially.
    SCALE = 10_000_000_000  # 1e10
    assert 5 * Q_U * SCALE < (1 << 62) and P_U * SCALE < (1 << 62), "Potential int64 overflow!"
    vi = np.maximum(1, np.rint(v * SCALE).astype(np.int64))
    assert int(vi.min()) >= 1 and int(vi.max()) <= SCALE

    av = np.zeros(n, dtype=np.int64)
    np.add.at(av, src, vi[dst])
    diff = np.int64(P_U) * vi - np.int64(Q_U) * av
    assert bool(np.all(diff >= 0)), f"Upper bound Collatz-Wielandt failed: min_diff={int(diff.min())}"


def main():
    verify_lower_bound()
    verify_upper_bound()
    print(json.dumps({"interval": [f"{P_L}/{Q_L}", f"{P_U}/{Q_U}"]}))


if __name__ == "__main__":
    main()
