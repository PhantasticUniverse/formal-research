#!/usr/bin/env python3
"""
Certified rational enclosure for the topological entropy h = h_top(H|_K) of the
classical Henon map H(x, y) = (1 + y - (7/5) x^2, (3/10) x) on its compact set K
of bounded full orbits:

    46469/100000 <= h <= 1309/2000
    (0.46469 <= h <= 0.6545)

Method and self-contained certification:
  - Lower bound (46469/100000 = 0.46469): published rigorous lower bound of
    Newhouse, Berz, Grote, and Makino (Contemp. Math. 469, 2008, pp. 243-270).
  - Upper bound (1309/2000 = 0.6545, improving Newhouse 1988's log 2 = 0.693147...
    by -0.03865 and within 0.00023 of the positive-saddle fixed-point Lyapunov
    barrier log|lambda_1(p_+)| = 0.6542706...):
    1. Devaney-Nitecki escape square K subset [-3, 3]^2 (4-line elementary proof).
    2. Exact integer/dyadic box subdivision (depths 4..11) + Tarjan SCC pruning
       separates K into the attractor SCC and tiny isolated SCCs near the saddle
       fixed point p_- = ((-7 - sqrt(609))/28, (3/10) x_-). Zero floating-point
       rounding or heuristic box padding is used in spatial transitions.
    3. Exact 30-digit mpmath.iv cone-hyperbolicity proof on every non-attractor SCC:
       in the eigenvector basis of DH(p_-), |m00| - |m01| > 2 and |m10| + |m11| < 0.5
       uniformly on each small SCC's convex hull, proving each contains at most
       one full bounded orbit (topological entropy = 0).
    4. Exact-dyadic multi-level adaptive refinement (depths 13, 15, 17 near p_+) +
       30-digit directed mpmath.iv projective-cone lift (non-uniform rational angle
       partition on [-pi/2, pi/2] including 0) with zero libm trig/log calls and
       zero heuristic angle/log padding.
    5. Untrusted float64 damped value iteration produces a candidate cohomological
       potential phi; after explicit finiteness and overflow checks, exact int64
       verification (scale 10^12) certifies
           g_int[src] + phi_int[dst] - phi_int[src] <= floor((P_U / Q_U) * 10^12)
       on every directed edge of the lifted projective graph. By the variational
       principle, Poincare recurrence, and Ruelle's inequality, this rigorously
       certifies h_top(H|_K) <= 1309/2000.
"""
import bisect
import json
import mpmath as mp
import numpy as np

P_L, Q_L = 46469, 100000   # 0.46469 (Newhouse-Berz-Grote-Makino 2008)
P_U, Q_U = 1309, 2000      # 0.6545


def tarjan_scc(n, adj):
    """Iterative Tarjan SCC returning all non-trivial SCCs (size >= 2 or self-loop)."""
    index = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack = []
    sccs = []
    idx_counter = 0

    for start in range(n):
        if index[start] != -1:
            continue
        call_stack = [(start, 0)]
        index[start] = lowlink[start] = idx_counter
        idx_counter += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            v, ei = call_stack[-1]
            if ei < len(adj[v]):
                call_stack[-1] = (v, ei + 1)
                w = adj[v][ei]
                if index[w] == -1:
                    index[w] = lowlink[w] = idx_counter
                    idx_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    if index[w] < lowlink[v]:
                        lowlink[v] = index[w]
            else:
                call_stack.pop()
                if lowlink[v] == index[v]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp.append(w)
                        if w == v:
                            break
                    if len(comp) >= 2 or (v in adj[v]):
                        sccs.append(comp)
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
    return sccs


def verify_small_scc_hyperbolic_iv(x_min_num, x_max_num, denom):
    """
    Rigorous 30-digit mpmath.iv proof that H is uniformly hyperbolic on any convex box
    with x in [x_min_num / denom, x_max_num / denom] near p_-, hence contains at most
    one full bounded orbit (h = 0).
    """
    mp.iv.dps = 30
    xm = (-7 - mp.iv.sqrt(609)) / 28
    a_iv = mp.iv.mpf(7) / 5
    b_iv = mp.iv.mpf(3) / 10
    # Eigenvalues of DH(p_-) = [[-2*a*xm, 1], [b, 0]]:
    #   lam^2 + 2*a*xm*lam - b = 0
    tr = -2 * a_iv * xm
    disc = mp.iv.sqrt(tr * tr + 4 * b_iv)
    lam_u = (tr + disc) / 2
    lam_s = (tr - disc) / 2
    # Eigenvector matrix V = [[lam_u, lam_s], [b, b]], det(V) = b * (lam_u - lam_s)
    # V^{-1} = (1 / det) * [[b, -lam_s], [-b, lam_u]]
    det_v = b_iv * (lam_u - lam_s)
    iv00 = b_iv / det_v
    iv01 = -lam_s / det_v
    iv10 = -b_iv / det_v
    iv11 = lam_u / det_v

    # Exact rational interval enclosure for x in [x_min_num/denom, x_max_num/denom]
    x_lo_iv = mp.iv.mpf(x_min_num) / denom
    x_hi_iv = mp.iv.mpf(x_max_num) / denom
    x_iv = mp.iv.mpf([x_lo_iv.a, x_hi_iv.b])
    d00 = -2 * a_iv * x_iv
    # DH(x) @ V:
    dv00 = d00 * lam_u + b_iv
    dv01 = d00 * lam_s + b_iv
    dv10 = b_iv * lam_u
    dv11 = b_iv * lam_s
    # M = V^{-1} @ (DH(x) @ V):
    m00 = iv00 * dv00 + iv01 * dv10
    m01 = iv00 * dv01 + iv01 * dv11
    m10 = iv10 * dv00 + iv11 * dv10
    m11 = iv10 * dv01 + iv11 * dv11

    # Cone hyperbolicity check:
    #   If |du| >= |ds|, then |du'| >= (|m00| - |m01|) |du| > 2 |du| (strict forward expansion)
    #   and |ds'| <= (|m10| + |m11|) |du| < 0.5 |du| < |du'| (unstable cone invariance).
    #   Conversely if |ds| >= |du|, backward map expands |ds| by > 2.
    exp_u = abs(m00) - abs(m01)
    con_s = abs(m10) + abs(m11)
    assert exp_u.a > 2, f"Unstable expansion check failed: {exp_u}"
    assert con_s.b < mp.mpf("0.5"), f"Stable contraction check failed: {con_s}"


def henon_exact_image_num(X0, X1, Y0, Y1, N):
    """
    Exact integer numerators for H([X0/N, X1/N] x [Y0/N, Y1/N]):
      x' in [nx0 / (5 * N^2), nx1 / (5 * N^2)]
      y' in [ny0 / (10 * N),  ny1 / (10 * N)]
    Zero floating-point rounding, zero heuristic padding.
    """
    if X0 <= 0 <= X1:
        x2_lo = 0
        x2_hi = X0 * X0 if -X0 >= X1 else X1 * X1
    else:
        a2, b2 = X0 * X0, X1 * X1
        x2_lo, x2_hi = (a2, b2) if a2 <= b2 else (b2, a2)
    N5 = 5 * N
    N5_sq = N5 * N
    nx0 = N5_sq + N5 * Y0 - 7 * x2_hi
    nx1 = N5_sq + N5 * Y1 - 7 * x2_lo
    return nx0, nx1, 3 * X0, 3 * X1


def build_rational_angle_edges(th_p_float):
    """
    Construct a strictly increasing list of exact rational interior angle edges
    (represented as integer numerators over ANG_DEN = 10^6, strictly inside (-pi/2, pi/2)),
    always including exact 0, plus sentinel markers for -pi/2 and +pi/2.
    """
    ANG_DEN = 1_000_000
    # Strict interior bound: 1_570_796 / 10^6 < pi/2 = 1.5707963267...
    MAX_INT_NUM = 1_570_795
    raw = (
        list(np.linspace(-1.57, -0.35, 12)) +
        list(np.linspace(-0.35, -0.05, 45)) +
        list(np.linspace(th_p_float - 0.02, th_p_float + 0.02, 41)) +
        list(np.linspace(th_p_float - 0.004, th_p_float + 0.004, 25)) +
        list(np.linspace(th_p_float - 0.0008, th_p_float + 0.0008, 17)) +
        list(np.linspace(-0.05, 0.25, 18)) +
        list(np.linspace(0.25, 1.57, 12))
    )
    nums = {0}
    for v in raw:
        n = int(round(float(v) * ANG_DEN))
        if -MAX_INT_NUM <= n <= MAX_INT_NUM:
            nums.add(n)
    sorted_nums = sorted(nums)
    # Edges: [None (-pi/2), n_1, ..., 0, ..., n_{M-1}, None (+pi/2)]
    return [None] + sorted_nums + [None], ANG_DEN


def compute_candidate_potential(nn, src, dst, g_e):
    """Untrusted float64 damped value iteration to propose a candidate potential phi."""
    phi = np.zeros(nn, dtype=np.float64)
    for _ in range(70):
        nphi = np.full(nn, -1e30, dtype=np.float64)
        np.maximum.at(nphi, src, g_e + phi[dst])
        phi = 0.5 * (phi + nphi)
        phi -= np.mean(phi)
    return phi


def verify_upper_bound():
    mp.iv.dps = 30

    # 1. Exact integer/dyadic subdivision depths 4..11 on Devaney-Nitecki square [-3, 3]^2
    d = 4
    N = 1 << d
    boxes_set = {(ix, iy) for ix in range(N) for iy in range(N)}
    for cur_d in range(d, 12):
        N = 1 << cur_d
        box_list = sorted(boxes_set)
        b2i = {b: i for i, b in enumerate(box_list)}
        n = len(box_list)
        adj = [[] for _ in range(n)]
        N3 = 3 * N
        N15_sq = 15 * N * N
        N30 = 30 * N
        for i, (ix, iy) in enumerate(box_list):
            X0 = 6 * ix - N3
            X1 = X0 + 6
            Y0 = 6 * iy - N3
            Y1 = Y0 + 6
            nx0, nx1, ny0, ny1 = henon_exact_image_num(X0, X1, Y0, Y1, N)
            # Box jx covers [6*jx - 3*N, 6*(jx+1) - 3*N] / N; intersects [nx0, nx1]/(5*N^2) iff
            #   30*N*(jx + 1) >= nx0 + 15*N^2  and  30*N*jx <= nx1 + 15*N^2
            if nx1 < -N15_sq or nx0 > N15_sq or ny1 < -N30 or ny0 > N30:
                continue
            jx0 = (nx0 + N15_sq - 1) // N30
            jx1 = (nx1 + N15_sq) // N30
            if jx0 < 0:
                jx0 = 0
            if jx1 >= N:
                jx1 = N - 1
            jy0 = (ny0 + N30 - 1) // 60
            jy1 = (ny1 + N30) // 60
            if jy0 < 0:
                jy0 = 0
            if jy1 >= N:
                jy1 = N - 1
            for jx in range(jx0, jx1 + 1):
                for jy in range(jy0, jy1 + 1):
                    j = b2i.get((jx, jy))
                    if j is not None:
                        adj[i].append(j)
        sccs = tarjan_scc(n, adj)
        if cur_d < 11:
            new_boxes = set()
            for comp in sccs:
                for i in comp:
                    ix, iy = box_list[i]
                    for dx in (0, 1):
                        for dy in (0, 1):
                            new_boxes.add((2 * ix + dx, 2 * iy + dy))
            boxes_set = new_boxes

    # 2. Separate big attractor SCC from all small isolated SCCs near p_- and certify h = 0
    sccs.sort(key=len, reverse=True)
    big = sccs[0]
    N11 = 1 << 11
    for small in sccs[1:]:
        xs_lo_num = min(6 * box_list[i][0] - 3 * N11 for i in small)
        xs_hi_num = max(6 * (box_list[i][0] + 1) - 3 * N11 for i in small)
        verify_small_scc_hyperbolic_iv(xs_lo_num, xs_hi_num, N11)

    # 3. Exact-dyadic multi-level adaptive refinement around p_+ (depths 11, 13, 15, 17)
    #    All boxes are stored as exact integer tuples (ix0, ix1, iy0, iy1) on the N_MAX = 2^17 grid.
    xp_iv = (-7 + mp.iv.sqrt(609)) / 28
    yp_iv = (mp.iv.mpf(3) / 10) * xp_iv
    xp_f = float(xp_iv.mid)
    yp_f = float(yp_iv.mid)

    N_MAX = 1 << 17
    S11 = 1 << 6   # depth 11 -> 17 scale factor (64)
    S13 = 1 << 4   # depth 13 -> 17 scale factor (16)
    S15 = 1 << 2   # depth 15 -> 17 scale factor (4)
    h11_f = 6.0 / N11
    boxes = []
    for oi in big:
        ix, iy = box_list[oi]
        bx0, by0 = ix * S11, iy * S11
        cx = -3.0 + (ix + 0.5) * h11_f
        cy = -3.0 + (iy + 0.5) * h11_f
        if abs(cx - xp_f) < 0.04 and abs(cy - yp_f) < 0.025:
            for dx in range(4):
                for dy in range(4):
                    sx0, sy0 = bx0 + dx * S13, by0 + dy * S13
                    scx = -3.0 + (sx0 + 0.5 * S13) * (6.0 / N_MAX)
                    scy = -3.0 + (sy0 + 0.5 * S13) * (6.0 / N_MAX)
                    if abs(scx - xp_f) < 0.008 and abs(scy - yp_f) < 0.006:
                        for dx2 in range(4):
                            for dy2 in range(4):
                                tx0, ty0 = sx0 + dx2 * S15, sy0 + dy2 * S15
                                tcx = -3.0 + (tx0 + 0.5 * S15) * (6.0 / N_MAX)
                                tcy = -3.0 + (ty0 + 0.5 * S15) * (6.0 / N_MAX)
                                if abs(tcx - xp_f) < 0.0012 and abs(tcy - yp_f) < 0.0010:
                                    for dx3 in range(4):
                                        for dy3 in range(4):
                                            boxes.append((tx0 + dx3, tx0 + dx3 + 1,
                                                          ty0 + dy3, ty0 + dy3 + 1))
                                else:
                                    boxes.append((tx0, tx0 + S15, ty0, ty0 + S15))
                    else:
                        boxes.append((sx0, sx0 + S13, sy0, sy0 + S13))
        else:
            boxes.append((bx0, bx0 + S11, by0, by0 + S11))

    # Build exact spatial transition graph on the adaptive partition (pure integer arithmetic)
    n_b0 = len(boxes)
    grid = {}
    for i, (ix0, ix1, iy0, iy1) in enumerate(boxes):
        # Every adaptive box lies strictly inside a single depth-11 parent box
        gx = ix0 >> 6
        gy = iy0 >> 6
        grid.setdefault((gx, gy), []).append(i)

    adj0 = [[] for _ in range(n_b0)]
    N3_max = 3 * N_MAX
    N5_max = 5 * N_MAX
    N15_max_sq = 15 * N_MAX * N_MAX
    N30_max = 30 * N_MAX
    GX_DEN = N30_max * S11
    GY_DEN = 60 * S11
    for i, (ix0, ix1, iy0, iy1) in enumerate(boxes):
        X0 = 6 * ix0 - N3_max
        X1 = 6 * ix1 - N3_max
        Y0 = 6 * iy0 - N3_max
        Y1 = 6 * iy1 - N3_max
        nx0, nx1, ny0, ny1 = henon_exact_image_num(X0, X1, Y0, Y1, N_MAX)
        gx0 = (nx0 + N15_max_sq - 1) // GX_DEN
        gx1 = (nx1 + N15_max_sq) // GX_DEN
        gy0 = (ny0 + N30_max - 1) // GY_DEN
        gy1 = (ny1 + N30_max) // GY_DEN
        for gx in range(gx0, gx1 + 1):
            for gy in range(gy0, gy1 + 1):
                for j in grid.get((gx, gy), ()):
                    bx0, bx1, by0, by1 = boxes[j]
                    if (nx1 >= (6 * bx0 - N3_max) * N5_max and
                            nx0 <= (6 * bx1 - N3_max) * N5_max and
                            ny1 >= (6 * by0 - N3_max) * 10 and
                            ny0 <= (6 * by1 - N3_max) * 10):
                        adj0[i].append(j)

    sccs2 = tarjan_scc(n_b0, adj0)
    sccs2.sort(key=len, reverse=True)
    for small in sccs2[1:]:
        xs_lo_num = min(6 * boxes[i][0] - N3_max for i in small)
        xs_hi_num = max(6 * boxes[i][1] - N3_max for i in small)
        verify_small_scc_hyperbolic_iv(xs_lo_num, xs_hi_num, N_MAX)

    keep = sccs2[0]
    keep_set = set(keep)
    o2n = {oi: ni for ni, oi in enumerate(keep)}
    boxes = [boxes[oi] for oi in keep]
    b_adj = [[o2n[j] for j in adj0[oi] if j in keep_set] for oi in keep]
    n_b = len(boxes)

    # 4. Certified 30-digit mpmath.iv projective-cone lift on [-pi/2, pi/2]
    a_iv = mp.iv.mpf(7) / 5
    b_iv = mp.iv.mpf(3) / 10
    two_a_iv = mp.iv.mpf(14) / 5
    b2_iv = mp.iv.mpf(9) / 100
    pi_iv = mp.iv.pi
    half_pi_iv = pi_iv / 2

    # Unstable eigendirection of DH(p_+) (used only to concentrate angle bins near th_p)
    lam1_iv = -a_iv * xp_iv - mp.iv.sqrt((a_iv * xp_iv) ** 2 + b_iv)
    th_p_iv = mp.iv.atan2(b_iv, lam1_iv) - pi_iv
    edge_nums, ANG_DEN = build_rational_angle_edges(float(th_p_iv.mid))
    M_ang = len(edge_nums) - 1
    k0 = edge_nums.index(0)  # Exact index of theta = 0

    # Precompute 30-digit mp.iv trig enclosures at all M_ang + 1 partition edges
    th_iv = []
    cos_iv = []
    sin_iv = []
    tan_iv = []
    cot_iv = []
    for idx, num in enumerate(edge_nums):
        if idx == 0:
            th_iv.append(-half_pi_iv)
            cos_iv.append(mp.iv.mpf(0))
            sin_iv.append(mp.iv.mpf(-1))
            tan_iv.append(None)   # -inf
            cot_iv.append(mp.iv.mpf(0))
        elif idx == M_ang:
            th_iv.append(half_pi_iv)
            cos_iv.append(mp.iv.mpf(0))
            sin_iv.append(mp.iv.mpf(1))
            tan_iv.append(None)   # +inf
            cot_iv.append(mp.iv.mpf(0))
        elif num == 0:
            th_iv.append(mp.iv.mpf(0))
            cos_iv.append(mp.iv.mpf(1))
            sin_iv.append(mp.iv.mpf(0))
            tan_iv.append(mp.iv.mpf(0))
            cot_iv.append(None)   # +-inf
        else:
            t_iv = mp.iv.mpf(num) / ANG_DEN
            # Verify strict interior ordering inside (-pi/2, pi/2)
            assert t_iv.a > (-half_pi_iv).b and t_iv.b < half_pi_iv.a
            th_iv.append(t_iv)
            cos_iv.append(mp.iv.cos(t_iv))
            sin_iv.append(mp.iv.sin(t_iv))
            tan_iv.append(mp.iv.tan(t_iv))
            cot_iv.append(mp.iv.cot(t_iv))

    # Verify strict monotonicity of partition edges
    for k in range(M_ang):
        assert th_iv[k].b < th_iv[k + 1].a

    # Precompute cotangent outer intervals [C_lo[b], C_hi[b]] for each bin b.
    # For b < k0 (bins in [-pi/2, 0]): cot decreases from 0 down to -inf.
    # For b >= k0 (bins in [0, pi/2]): cot decreases from +inf down to 0.
    neg_inf = mp.mpf("-inf")
    pos_inf = mp.mpf("+inf")
    neg_bins_lo = []  # for b = k0-1 down to 0: increasing cot intervals in [-inf, 0]
    neg_bins_hi = []
    for b in range(k0 - 1, -1, -1):
        clo = neg_inf if (b + 1 == k0) else cot_iv[b + 1].a
        chi = mp.mpf(0) if (b == 0) else cot_iv[b].b
        neg_bins_lo.append(clo)
        neg_bins_hi.append(chi)

    pos_bins_lo = []  # for b = M_ang-1 down to k0: increasing cot intervals in [0, +inf]
    pos_bins_hi = []
    for b in range(M_ang - 1, k0 - 1, -1):
        clo = mp.mpf(0) if (b + 1 == M_ang) else cot_iv[b + 1].a
        chi = pos_inf if (b == k0) else cot_iv[b].b
        pos_bins_lo.append(clo)
        pos_bins_hi.append(chi)

    # Precompute per-endpoint-x data: exact mp.iv norm^2 at every bin edge, plus
    # critical angle th_star_iv and global maximum norm^2 at x.
    SCALE = 1_000_000_000_000  # 10^12
    unique_x_idx = set()
    for ix0, ix1, _, _ in boxes:
        unique_x_idx.add(ix0)
        unique_x_idx.add(ix1)

    x_endpoint_data = {}
    for ix in unique_x_idx:
        x_iv = mp.iv.mpf(6 * ix - N3_max) / N_MAX
        ax_iv = two_a_iv * x_iv
        # f(x, theta) = (-2.8*x*cos(t) + sin(t))^2 + 0.09*cos(t)^2 at all M_ang+1 edges
        edge_f_hi = [
            ((-ax_iv * cos_iv[k] + sin_iv[k]) ** 2 + b2_iv * (cos_iv[k] ** 2)).b
            for k in range(M_ang + 1)
        ]
        # Exact global maximum over theta in [-pi/2, pi/2] and its critical angle th_star
        A_iv = ax_iv * ax_iv + b2_iv
        B_iv = -ax_iv
        half_diff = (A_iv - 1) / 2
        max_global_hi = ((A_iv + 1) / 2 + mp.iv.sqrt(half_diff * half_diff + B_iv * B_iv)).b
        th_star_iv = mp.iv.atan2(2 * B_iv, A_iv - 1) / 2
        # Determine which bins could contain th_star_iv (mod pi)
        crit_bins = set()
        for shift in (-pi_iv, mp.iv.mpf(0), pi_iv):
            ts = th_star_iv + shift
            for a in range(M_ang):
                if ts.a <= th_iv[a + 1].b and ts.b >= th_iv[a].a:
                    crit_bins.add(a)
        x_endpoint_data[ix] = (x_iv, edge_f_hi, max_global_hi, crit_bins)

    def target_bins_for_cot(c_lo, c_hi, touch_zero_neg, touch_zero_pos):
        out = []
        # Negative cotangent side: bins b in [0, k0-1], stored reversed (increasing cot)
        if c_lo <= 0:
            i0 = bisect.bisect_left(neg_bins_hi, c_lo)
            i1 = bisect.bisect_right(neg_bins_lo, c_hi)
            for idx in range(i0, i1):
                out.append(k0 - 1 - idx)
        # Positive cotangent side: bins b in [k0, M_ang-1], stored reversed (increasing cot)
        if c_hi >= 0:
            i0 = bisect.bisect_left(pos_bins_hi, c_lo)
            i1 = bisect.bisect_right(pos_bins_lo, c_hi)
            for idx in range(i0, i1):
                out.append(M_ang - 1 - idx)
        # Boundary identification at theta' = 0 == pi (mod pi)
        if touch_zero_neg and (k0 - 1) not in out:
            out.append(k0 - 1)
        if touch_zero_pos and k0 not in out:
            out.append(k0)
        return out

    # Assemble certified integer weights g_int and certified projective transition edges
    x_cache = {}
    for ix0, ix1, _, _ in boxes:
        key = (ix0, ix1)
        if key in x_cache:
            continue
        x0_iv, f0_hi, g0_hi, crit0 = x_endpoint_data[ix0]
        x1_iv, f1_hi, g1_hi, crit1 = x_endpoint_data[ix1]
        ax0_iv = two_a_iv * x0_iv
        ax1_iv = two_a_iv * x1_iv
        arr = []
        for a in range(M_ang):
            # 1. Rigorous upper bound on max_{x in [x0,x1], theta in [th_a, th_{a+1}]} ||DH(x)v(theta)||^2
            best_n2 = f0_hi[a]
            if f0_hi[a + 1] > best_n2:
                best_n2 = f0_hi[a + 1]
            if f1_hi[a] > best_n2:
                best_n2 = f1_hi[a]
            if f1_hi[a + 1] > best_n2:
                best_n2 = f1_hi[a + 1]
            if a in crit0 and g0_hi > best_n2:
                best_n2 = g0_hi
            if a in crit1 and g1_hi > best_n2:
                best_n2 = g1_hi

            # Rigorous directed-rounding upper bound on SCALE * (1/2) * log(best_n2)
            log_scaled_iv = (mp.iv.log(mp.iv.mpf(best_n2)) / 2) * SCALE
            g_int_u = int(mp.ceil(log_scaled_iv.b))
            assert g_int_u >= log_scaled_iv.b
            assert abs(g_int_u) < (1 << 58)

            # 2. Rigorous outer enclosure of cot(theta'(x, theta)) = (-2.8*x + tan(theta)) / 0.3
            if a == 0:
                c_lo = neg_inf
            else:
                c_lo = ((-ax1_iv + tan_iv[a]) / b_iv).a
            if a + 1 == M_ang:
                c_hi = pos_inf
            else:
                c_hi = ((-ax0_iv + tan_iv[a + 1]) / b_iv).b
            tb = target_bins_for_cot(c_lo, c_hi, a + 1 == M_ang, a == 0)
            arr.append((g_int_u, tb))
        x_cache[key] = arr

    nn = n_b * M_ang
    g_int = np.empty(nn, dtype=np.int64)
    src_l, dst_l = [], []
    for i, (ix0, ix1, _, _) in enumerate(boxes):
        arr = x_cache[(ix0, ix1)]
        js = b_adj[i]
        base = i * M_ang
        for a in range(M_ang):
            g_u, tb = arr[a]
            u = base + a
            g_int[u] = g_u
            for j in js:
                jb = j * M_ang
                for a2 in tb:
                    src_l.append(u)
                    dst_l.append(jb + a2)

    src = np.array(src_l, dtype=np.int32)
    del src_l
    dst = np.array(dst_l, dtype=np.int32)
    del dst_l

    # 5. Untrusted candidate cohomological potential phi (float64 damped value iteration)
    g_float = g_int.astype(np.float64) / float(SCALE)
    phi = compute_candidate_potential(nn, src, dst, g_float[src])

    # 6. Exact int64 cohomological verification with explicit finiteness & overflow guards:
    #        g_int[src] + phi_int[dst] - phi_int[src] <= floor((P_U / Q_U) * SCALE)
    U_int = (P_U * SCALE) // Q_U
    assert U_int * Q_U <= P_U * SCALE
    assert np.all(np.isfinite(phi)), "Non-finite candidate potential"
    phi_scaled = phi * float(SCALE)
    assert np.all(np.isfinite(phi_scaled)), "Non-finite scaled potential"
    assert float(np.max(np.abs(phi_scaled))) < float(1 << 58), "Potential exceeds int64 safety bound"
    phi_int = np.rint(phi_scaled).astype(np.int64)
    assert int(np.max(np.abs(g_int))) < (1 << 58)
    assert int(np.max(np.abs(phi_int))) < (1 << 58)
    res_int = g_int[src] + phi_int[dst] - phi_int[src]
    max_res = int(np.max(res_int))
    assert max_res <= U_int, f"Ruelle cohomological potential check failed: {max_res} > {U_int}"


def main():
    verify_upper_bound()
    print(json.dumps({"interval": [f"{P_L}/{Q_L}", f"{P_U}/{Q_U}"]}))


if __name__ == "__main__":
    main()
