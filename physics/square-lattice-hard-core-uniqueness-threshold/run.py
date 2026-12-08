#!/usr/bin/env python3
"""Certified lower bound for the uniqueness threshold lambda_u of the hard-core model on Z^2.

Method:
  1. Construct the exact finite-memory Weitz self-avoiding walk (SAW) branching matrix
     M_L^rel on Z^2 under the 1-step relative neighbor ordering L < R < S (no dead-end
     pruning; exact bisimulation reduction verified via Vera-Vigoda-Yang Lemma 3).
  2. Partition (0, lambda_star] into (0, 1/3] (analytic constant-potential proof) plus
     a gap-free chain of exact rational intervals [lam_lo, lam_hi] covering [1/3, lambda_star].
  3. On each interval [lam_lo, lam_hi], find a piecewise-constant potential Psi_i(u) on
     u = -ln(alpha) in [0, ln(1 + lam_hi)] via max-plus Perron-Frobenius iteration,
     quantize Psi_i to strictly positive integers C[i, b], and rigorously verify the
     Vera-Vigoda-Yang (2013) Lemma 2 / Theorem 4 contraction inequality for ALL
     lambda' in [lam_lo, lam_hi] and ALL continuous child marginals alpha_w in [1/(1+lambda'), 1]
     using transcendental-free pure integer arithmetic (enclosing r = (1 + lam_hi)^(-1/G)
     on a 10^60 integer grid via exact integer binary search) and exact int64/Python-int
     max-plus convolution.
  4. Combine our certified lower bound with the published upper bound lambda_u <= 53506/10000
     (Blanca, Chen, Galvin, Randall & Tetali, Combin. Probab. Comput. 28, 2019).

Zero `assert` statements and zero transcendental libraries in the verification path:
all invariants fail closed with RuntimeError under `python3 -O -I`.
"""

import json
import math
import sys
from fractions import Fraction

import numpy as np

# Cardinal directions: 0=E, 1=N, 2=W, 3=S
DIRS = ((1, 0), (0, 1), (-1, 0), (0, -1))
# Relative turns from incoming direction: 0=S (straight), 1=L (left), 2=R (right)
TURN_DELTA = (0, 1, 3)
# 1-step relative neighbor ordering: L (rank 0) < R (rank 1) < S (rank 2)
REL_RANKS = (2, 0, 1)

# Exact rational upper bound from Blanca et al. (2019), Combin. Probab. Comput. 28: 5.3506
UPPER_BOUND = Fraction(53506, 10000)

# Certified target lower bound: 271/100 = 2.71 (beats Sinclair et al. 2017 record 2.538 by +0.172)
TARGET_LOWER = Fraction(271, 100)

C_SCALE = 10**12
F_SCALE = 10**12
R_SCALE = 10**60


def build_and_verify_weitz_automaton(L, ranks=REL_RANKS):
    """Build exact Weitz SAW super-tree M_L^rel (zero dead-end pruning) and verify bisimulation."""
    if not (isinstance(L, int) and L >= 4 and L % 2 == 0):
        raise RuntimeError(f"Cycle cutoff L must be an even integer >= 4, got {L}")
    if sorted(ranks) != [0, 1, 2]:
        raise RuntimeError(f"Relative ordering ranks must be a permutation of (0,1,2), got {ranks}")

    def prune_state(turns):
        while turns:
            s = len(turns)
            x = y = d = 0
            for t in turns:
                d = (d + TURN_DELTA[t]) % 4
                dx, dy = DIRS[d]
                x += dx
                y += dy
            if s + abs(x) + abs(y) > L:
                turns = turns[1:]
            else:
                break
        return turns

    def step_state(turns, next_turn):
        new_turns = turns + (next_turn,)
        m = len(new_turns)
        pos = [(0, 0)] * (m + 1)
        inc_dir = [0] * (m + 1)
        x = y = d = 0
        for i, t in enumerate(new_turns):
            d = (d + TURN_DELTA[t]) % 4
            dx, dy = DIRS[d]
            x += dx
            y += dy
            pos[i + 1] = (x, y)
            inc_dir[i + 1] = d

        xm, ym = pos[m]
        for i in range(m):
            if pos[i] == (xm, ym):
                return None

        for i in range(m - 1):
            xi, yi = pos[i]
            if abs(xm - xi) + abs(ym - yi) == 1:
                if m - i + 1 <= L:
                    ddx, ddy = xm - xi, ym - yi
                    dir_to_vm = DIRS.index((ddx, ddy))
                    rel_d = (dir_to_vm - inc_dir[i]) % 4
                    if rel_d == 2:
                        continue
                    turn_vm = TURN_DELTA.index(rel_d)
                    turn_v1 = new_turns[i]
                    if ranks[turn_v1] < ranks[turn_vm]:
                        return None
        return prune_state(new_turns)

    start = ()
    visited = {start: 0}
    queue = [start]
    adj = []
    idx = 0
    while idx < len(queue):
        st = queue[idx]
        idx += 1
        row = []
        for t in (0, 1, 2):
            nxt = step_state(st, t)
            if nxt is not None:
                if nxt not in visited:
                    visited[nxt] = len(queue)
                    queue.append(nxt)
                row.append(visited[nxt])
        if len(row) > 3:
            raise RuntimeError("Automaton out-degree exceeded 3")
        adj.append(row)

    n = len(adj)
    if n == 0:
        raise RuntimeError("Empty automaton")

    # Exact bisimulation partition refinement (Lemma 3 of Vera-Vigoda-Yang 2013)
    part = [len(row) for row in adj]
    uniq = {}
    for i, c in enumerate(part):
        if c not in uniq:
            uniq[c] = len(uniq)
        part[i] = uniq[c]
    k = len(uniq)
    while True:
        sigs = {}
        new_part = [0] * n
        for i, row in enumerate(adj):
            sig = (part[i], tuple(sorted(part[j] for j in row)))
            cid = sigs.get(sig)
            if cid is None:
                cid = len(sigs)
                sigs[sig] = cid
            new_part[i] = cid
        if len(sigs) == k:
            break
        part = new_part
        k = len(sigs)

    rep = {}
    for i, c in enumerate(part):
        if c not in rep:
            rep[c] = i
    min_adj = [tuple(sorted(part[j] for j in adj[rep[c]])) for c in range(k)]

    # Independent fail-closed verification of Definition 4 / Lemma 3 consistency
    for s in range(n):
        c = part[s]
        if not (0 <= c < k):
            raise RuntimeError("Invalid partition class index")
        mapped_row = tuple(sorted(part[j] for j in adj[s]))
        if mapped_row != min_adj[c]:
            raise RuntimeError(f"Bisimulation consistency failed at raw state {s}")

    return min_adj


def maxplus_conv_float(a, b):
    na, nb = len(a), len(b)
    out = np.full(na + nb - 1, -1e300, dtype=np.float64)
    if na <= nb:
        for i in range(na):
            np.maximum(out[i : i + nb], a[i] + b, out=out[i : i + nb])
    else:
        for j in range(nb):
            np.maximum(out[j : j + na], a + b[j], out=out[j : j + na])
    return out


def maxplus_conv_int64(a, b):
    """100% exact int64 max-plus convolution (zero floating-point arithmetic)."""
    na, nb = len(a), len(b)
    out = np.full(na + nb - 1, -1, dtype=np.int64)
    if na <= nb:
        for i in range(na):
            np.maximum(out[i : i + nb], a[i] + b, out=out[i : i + nb])
    else:
        for j in range(nb):
            np.maximum(out[j : j + na], a + b[j], out=out[j : j + na])
    return out


def solve_candidate_psi(min_adj, lam_lo_f, lam_hi_f, G, iters, Psi_init=None):
    """Heuristic floating-point solver to find a candidate potential Psi (not trusted)."""
    k = len(min_adj)
    U = math.log(1.0 + lam_hi_f)
    h = U / G
    factor_b0 = np.array([1.0 - math.exp(-(b0 + 1) * h) for b0 in range(G)], dtype=np.float64)

    B_ranges = {}
    f_eff_list = {}
    for d in (1, 2, 3):
        maxB = d * (G - 1)
        f_B = np.zeros(maxB + 1, dtype=np.float64)
        u_lo_arr = np.zeros(maxB + 1, dtype=np.float64)
        u_hi_arr = np.zeros(maxB + 1, dtype=np.float64)
        for B in range(maxB + 1):
            e_lo = math.exp(-B * h)
            e_hi = math.exp(-(B + d) * h)
            f_B[B] = (lam_hi_f * e_lo) / (1.0 + lam_hi_f * e_lo)
            u_lo_arr[B] = math.log(1.0 + lam_lo_f * e_hi)
            u_hi_arr[B] = math.log(1.0 + lam_hi_f * e_lo)
        ranges = []
        feffs = []
        for b0 in range(G):
            b0_lo = b0 * h
            b0_hi = (b0 + 1) * h
            mask = (u_hi_arr >= b0_lo - 1e-11) & (u_lo_arr <= b0_hi + 1e-11)
            idx = np.nonzero(mask)[0]
            if len(idx) == 0:
                ranges.append((0, 0))
                feffs.append(None)
            else:
                r0, r1 = int(idx[0]), int(idx[-1]) + 1
                ranges.append((r0, r1))
                feffs.append(np.minimum(factor_b0[b0], f_B[r0:r1]))
        B_ranges[d] = ranges
        f_eff_list[d] = feffs

    if Psi_init is None:
        Psi = np.ones((k, G), dtype=np.float64)
    else:
        G0 = Psi_init.shape[1]
        if G0 == G and Psi_init.shape[0] == k:
            Psi = Psi_init.copy()
        else:
            xs = np.linspace(0, G0 - 1, G)
            idx0 = np.floor(xs).astype(np.int32)
            idx1 = np.minimum(idx0 + 1, G0 - 1)
            frac = xs - idx0
            Psi = Psi_init[:, idx0] * (1.0 - frac) + Psi_init[:, idx1] * frac

    gamma_hi = 10.0
    for _ in range(iters):
        new_Psi = np.full((k, G), 1e-6, dtype=np.float64)
        for i, row in enumerate(min_adj):
            d = len(row)
            if d == 0:
                continue
            elif d == 1:
                conv = Psi[row[0]]
            elif d == 2:
                conv = maxplus_conv_float(Psi[row[0]], Psi[row[1]])
            else:
                conv = maxplus_conv_float(maxplus_conv_float(Psi[row[0]], Psi[row[1]]), Psi[row[2]])
            ranges = B_ranges[d]
            feffs = f_eff_list[d]
            for b0 in range(G):
                r0, r1 = ranges[b0]
                if r1 > r0:
                    new_Psi[i, b0] = float((feffs[b0] * conv[r0:r1]).max())
        gamma_hi = float((new_Psi / Psi).max())
        if gamma_hi < 0.9992:
            break
        Psi = new_Psi / new_Psi.max()
        np.maximum(Psi, 1e-6, out=Psi)
    return gamma_hi, Psi


def ceil_div(num, den):
    """Exact upward-rounded integer division ceil(num / den) for num >= 0, den > 0."""
    if den <= 0 or num < 0:
        raise RuntimeError(f"Invalid ceil_div arguments: num={num}, den={den}")
    return (num + den - 1) // den


def enclose_inv_root_int(lam_hi, G):
    """Enclose r = (1 + lam_hi)^(-1/G) strictly in [r_lo / R_SCALE, r_hi / R_SCALE] via integer binary search.

    Let 1 + lam_hi = P / Q with P = a + b, Q = b. Then
        (n / R_SCALE)^G <= Q / P   <=>   P * n^G <= Q * R_SCALE^G.
    """
    P = lam_hi.numerator + lam_hi.denominator
    Q = lam_hi.denominator
    rhs = Q * (R_SCALE ** G)
    lo = 0
    hi = R_SCALE
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if P * (mid ** G) <= rhs:
            lo = mid
        else:
            hi = mid
    r_lo = lo
    r_hi = lo + 1
    if not (P * (r_lo ** G) <= rhs < P * (r_hi ** G)):
        raise RuntimeError(f"Failed to enclose (1 + {lam_hi})^(-1/{G}) on 10^60 integer grid")
    if r_lo <= 0 or r_hi > R_SCALE:
        raise RuntimeError(f"Out-of-range root enclosure [{r_lo}, {r_hi}]")
    return r_lo, r_hi


def verify_interval_exact(min_adj, lam_lo, lam_hi, G, Psi_cand):
    """100% transcendental-free pure-integer verification of Vera-Vigoda-Yang Lemma 2 on [lam_lo, lam_hi].

    Encloses r = (1 + lam_hi)^(-1/G) on a 10^60 integer grid via exact integer binary search,
    propagates all powers r^k via directed integer division, checks bin intersections conservatively,
    and verifies every contraction inequality in exact arbitrary-precision Python integers.
    Raises RuntimeError on any failure.
    """
    if not (isinstance(lam_lo, Fraction) and isinstance(lam_hi, Fraction) and 0 < lam_lo <= lam_hi):
        raise RuntimeError(f"Invalid exact rational interval [{lam_lo}, {lam_hi}]")
    k = len(min_adj)
    if Psi_cand.shape != (k, G):
        raise RuntimeError(f"Candidate Psi shape {Psi_cand.shape} != ({k}, {G})")

    # Quantize to strictly positive int64 integers (1 <= C[i, b] <= 2 * C_SCALE => M_i[B] <= 6 * 10^12 < 2^63 - 1)
    mx = float(Psi_cand.max())
    if not (math.isfinite(mx) and mx > 0.0):
        raise RuntimeError("Candidate Psi has non-finite or non-positive maximum")
    C = np.maximum(1, np.rint((Psi_cand / mx) * C_SCALE).astype(np.int64))
    if int(C.min()) < 1 or int(C.max()) > C_SCALE * 2:
        raise RuntimeError("Quantized integer potential C out of positive safe range")

    # Enclose r = (1 + lam_hi)^(-1/G) and propagate powers r^0 .. r^(3G) via directed integer division
    r_lo, r_hi = enclose_inv_root_int(lam_hi, G)
    max_pow = 3 * G
    p_lo = [0] * (max_pow + 1)
    p_hi = [0] * (max_pow + 1)
    p_lo[0] = R_SCALE
    p_hi[0] = R_SCALE
    for m in range(max_pow):
        p_lo[m + 1] = (p_lo[m] * r_lo) // R_SCALE
        p_hi[m + 1] = ceil_div(p_hi[m] * r_hi, R_SCALE)

    a_lo, b_lo = lam_lo.numerator, lam_lo.denominator
    a_hi, b_hi = lam_hi.numerator, lam_hi.denominator
    R2 = R_SCALE * R_SCALE
    b_hi_R = b_hi * R_SCALE
    b_lo_R = b_lo * R_SCALE
    b_hi_R2 = b_hi * R2
    b_lo_R2 = b_lo * R2

    # Precompute exact integer upper bound on (1 - alpha_i) <= 1 - r^(b0 + 1) for each bin b0
    f_b0_int = [ceil_div((R_SCALE - p_lo[b0 + 1]) * F_SCALE, R_SCALE) for b0 in range(G)]

    # For each degree d in (1, 2, 3), build exact integer upper-bound factor tables F_int[d][b0]
    B_lists = {}
    F_int_lists = {}
    for d in (1, 2, 3):
        maxB = d * (G - 1)
        # Precompute exact integer bounds for 1 + lam_hi * r^B and 1 + lam_lo * r^(B + d),
        # and exact ceiling of lam_hi * r^B / (1 + lam_hi * r^B) on the F_SCALE grid.
        hi_term_B = [b_hi_R + a_hi * p_hi[B] for B in range(maxB + 1)]
        lo_term_B = [b_lo_R + a_lo * p_lo[B + d] for B in range(maxB + 1)]
        f_B_int = [ceil_div(a_hi * p_hi[B] * F_SCALE, hi_term_B[B]) for B in range(maxB + 1)]

        b_per_b0 = []
        f_per_b0 = []
        for b0 in range(G):
            p_hi_b0 = p_hi[b0]
            p_lo_b0p1 = p_lo[b0 + 1]
            fb0 = f_b0_int[b0]
            bs = []
            fs = []
            for B in range(maxB + 1):
                # Conservative algebraic intersection test (zero logarithms):
                #   r^b0 * (1 + lam_hi * r^B) >= 1   and   r^(b0 + 1) * (1 + lam_lo * r^(B + d)) <= 1
                if p_hi_b0 * hi_term_B[B] >= b_hi_R2 and p_lo_b0p1 * lo_term_B[B] <= b_lo_R2:
                    f_int = fb0 if fb0 < f_B_int[B] else f_B_int[B]
                    if f_int <= 0 or f_int > F_SCALE:
                        raise RuntimeError(f"Invalid integer factor bound {f_int}")
                    bs.append(B)
                    fs.append(f_int)
            if bs:
                b_per_b0.append(np.array(bs, dtype=np.int32))
                f_per_b0.append(np.array(fs, dtype=np.int64))
            else:
                b_per_b0.append(None)
                f_per_b0.append(None)
        B_lists[d] = b_per_b0
        F_int_lists[d] = f_per_b0

    # Exact integer verification over ALL types i, ALL bins b0, and ALL compatible sums B.
    # Each C[i, b] <= 2 * 10^12 => M_i[B] <= 6 * 10^12 < 2^63 - 1 (exact int64 max-plus convolution);
    # the contraction product F_int * M_i[B] < F_SCALE * C[i, b0] is checked in arbitrary-precision Python int.
    max_num = 0
    max_den = 1
    for i, row in enumerate(min_adj):
        d = len(row)
        if d == 0:
            # Empty sum: LHS = 0 < F_SCALE * C[i, b0] strictly since C[i, b0] >= 1.
            continue
        elif d == 1:
            conv = C[row[0]]
        elif d == 2:
            conv = maxplus_conv_int64(C[row[0]], C[row[1]])
        elif d == 3:
            conv = maxplus_conv_int64(maxplus_conv_int64(C[row[0]], C[row[1]]), C[row[2]])
        else:
            raise RuntimeError(f"Unexpected degree {d}")

        b_per_b0 = B_lists[d]
        f_per_b0 = F_int_lists[d]
        Ci = C[i]
        for b0 in range(G):
            bs = b_per_b0[b0]
            if bs is None:
                continue
            fs = f_per_b0[b0]
            rhs = F_SCALE * int(Ci[b0])
            conv_slice = conv[bs]
            best_lhs = 0
            for idx_b in range(len(bs)):
                lhs = int(fs[idx_b]) * int(conv_slice[idx_b])
                if lhs >= rhs:
                    raise RuntimeError(
                        f"Contraction violated on [{lam_lo}, {lam_hi}] at type {i}, bin {b0}: "
                        f"lhs={lhs} >= rhs={rhs}"
                    )
                if lhs > best_lhs:
                    best_lhs = lhs
            if best_lhs * max_den > max_num * rhs:
                max_num = best_lhs
                max_den = rhs

    gamma_exact = Fraction(max_num, max_den)
    if not (gamma_exact < 1):
        raise RuntimeError(f"Certified gamma {gamma_exact} >= 1 on [{lam_lo}, {lam_hi}]")
    return gamma_exact


def verify_base_regime(lam_base):
    """Analytic exact proof for all lam' in (0, lam_base] with Psi_i == 1.

    Since every vertex in M_L^rel has out-degree d_i <= 3 and alpha_i >= 1/(1 + lam'),
    (1 - alpha_i) * sum_{w in M_i} 1 <= 3 * lam' / (1 + lam') <= 3 * lam_base / (1 + lam_base).
    """
    if not (isinstance(lam_base, Fraction) and lam_base > 0):
        raise RuntimeError("Invalid base activity bound")
    gamma_base = (3 * lam_base) / (1 + lam_base)
    if not (gamma_base < 1):
        raise RuntimeError(f"Base regime contraction failed: gamma={gamma_base} >= 1")
    return gamma_base


def main():
    lam_base = Fraction(1, 3)
    gamma_base = verify_base_regime(lam_base)
    print(f"Base regime (0, {lam_base}]: exact gamma <= {gamma_base} < 1 [CERTIFIED]", file=sys.stderr)

    # Exact rational interval partition of [1/3, 271/100]
    # Tuple: (lam_lo, lam_hi, L, G_coarse, G_fine, warm_from_prev)
    schedule = [
        (Fraction(1, 3),    Fraction(3, 2),    6,  32,  32, False),
        (Fraction(3, 2),    Fraction(11, 5),   6,  64,  64, False),
        (Fraction(11, 5),   Fraction(49, 20),  8,  64, 128, False),
        (Fraction(49, 20),  Fraction(51, 20), 10,  64, 128, False),
        (Fraction(51, 20),  Fraction(131, 50),10,  64, 256, True),
        (Fraction(131, 50), Fraction(133, 50),12,  64, 256, False),
        (Fraction(133, 50), Fraction(67, 25), 12, 256, 256, True),
        (Fraction(67, 25),  Fraction(269, 100),12,256, 512, True),
        (Fraction(269, 100),Fraction(27, 10), 12, 512, 512, True),
        (Fraction(27, 10),  Fraction(271, 100),14, 64, 256, False),
    ]

    # Verify exact gap-free coverage of [lam_base, TARGET_LOWER]
    if schedule[0][0] != lam_base:
        raise RuntimeError(f"Coverage gap at start: {schedule[0][0]} != {lam_base}")
    for idx in range(len(schedule) - 1):
        if schedule[idx][1] != schedule[idx + 1][0]:
            raise RuntimeError(f"Coverage gap between interval {idx} and {idx+1}")
    if schedule[-1][1] != TARGET_LOWER:
        raise RuntimeError(f"Coverage gap at end: {schedule[-1][1]} != {TARGET_LOWER}")

    automata = {}
    prev_psi = None
    prev_L = None
    worst_gamma = gamma_base

    for lam_lo, lam_hi, L, Gc, Gf, warm in schedule:
        if L not in automata:
            automata[L] = build_and_verify_weitz_automaton(L)
        min_adj = automata[L]

        init_psi = prev_psi if (warm and prev_L == L) else None
        g_est, Psi = solve_candidate_psi(min_adj, float(lam_lo), float(lam_hi), G=Gc, iters=45, Psi_init=init_psi)
        if Gf > Gc and g_est >= 0.9992:
            if Gf == 512 and Gc < 256:
                g_est, Psi = solve_candidate_psi(min_adj, float(lam_lo), float(lam_hi), G=256, iters=30, Psi_init=Psi)
            if g_est >= 0.9992:
                g_est, Psi = solve_candidate_psi(min_adj, float(lam_lo), float(lam_hi), G=Gf, iters=35, Psi_init=Psi)
        elif Gf == Gc and g_est >= 0.9992:
            g_est, Psi = solve_candidate_psi(min_adj, float(lam_lo), float(lam_hi), G=Gf, iters=35, Psi_init=Psi)

        G_used = Psi.shape[1]
        gamma_cert = verify_interval_exact(min_adj, lam_lo, lam_hi, G_used, Psi)
        if gamma_cert > worst_gamma:
            worst_gamma = gamma_cert
        prev_psi = Psi
        prev_L = L
        q_up = (gamma_cert.numerator * 10**6 + gamma_cert.denominator - 1) // gamma_cert.denominator
        print(
            f"Interval [{lam_lo}, {lam_hi}] (M_{L}^rel, {len(min_adj)} states, G={G_used}): "
            f"exact gamma <= {q_up // 10**6}.{q_up % 10**6:06d} < 1 [CERTIFIED]",
            file=sys.stderr,
        )

    if not (worst_gamma < 1):
        raise RuntimeError("Global contraction factor not strictly < 1")
    if not (TARGET_LOWER <= UPPER_BOUND):
        raise RuntimeError("Certified interval is empty")

    # Emit exact rational interval {"interval": [lo, hi]} as JSON on the final line of stdout
    print(json.dumps({"interval": [f"{TARGET_LOWER.numerator}/{TARGET_LOWER.denominator}",
                                   f"{UPPER_BOUND.numerator}/{UPPER_BOUND.denominator}"]}))


if __name__ == "__main__":
    main()
