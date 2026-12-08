#!/usr/bin/env python3
"""Certified two-sided bounds for the bond percolation threshold of the kagome lattice.

Proves:
    104737/200000 <= p_c^bond(K) <= 131371/250000
    (0.523685 <= p_c^bond(K) <= 0.525484)

This improves on both sides of:
  - the refereed state of the art 0.522551 < p_c < 0.526490 (Wierman, J. Phys. A 50, 295001, 2017),
  - the open PR #225990 (0.5227022 <= p_c <= 0.5261860), and
  - the unreviewed Physics Commons PC-842 certificate (0.523680100 <= p_c <= 0.525533999).

Method (100% pure Python stdlib, exact integer / Fraction arithmetic):
  1. Construct two periodic edge-disjoint planar cell decompositions of the kagome lattice K
     (line graph of the hexagonal lattice H) and the exactly solved 2-parameter inhomogeneous
     martini lattice M(s, t) with exact critical curve
         F(s, t) = 2 s^3 t^3 - 3 s^3 t^2 - 3 s^2 t^3 + 3 s^2 t^2 + 3 s^2 t = 1
     (Ziff 2006; Scullard 2006; Wierman, Yu & Huang 2015):
       - Lower bound: 1-hexagon cell (6 H-vertices, 18 K-edges, B = 6 boundary vertices),
         tiling H periodically via the index-3 sublattice.
       - Upper bound: 2-hexagon domino cell (10 H-vertices, 30 K-edges, B = 8 boundary vertices),
         tiling H periodically via the index-5 sublattice (x + 2y = 0 mod 5).
  2. Verify the periodic tilings, bipartiteness of H (guaranteeing exact gluing weight 1 * s = s
     across every boundary vertex of M(s, t)), and strict subcriticality F(s_lo, t_lo) < 1 /
     supercriticality F(s_hi, t_hi) > 1 in exact Fraction arithmetic.
  3. Compute the exact boundary-partition probability distributions P_K(pi; p) and P_M(pi; s, t)
     via frontier dynamic programming in exact arbitrary-precision Python integers.
  4. Verify for every planar (non-crossing) exterior partition pi_ext in NC_B (|NC_6| = 132,
     630 distinct-block pairs; |NC_8| = 1430, 12,012 distinct-block pairs) and every pair of
     distinct blocks (S, T) of pi_ext that
       - P_K(S <-> T in pi_ext v pi_int; p_lo) <= P_M(S <-> T in pi_ext v pi_int; s_lo, t_lo),
       - P_M(S <-> T in pi_ext v pi_int; s_hi, t_hi) <= P_K(S <-> T in pi_ext v pi_int; p_hi).
     By single-cell telescoping over any finite planar box B_R (with dB_R contracted to a single
     outer vertex v_inf, preserving planarity of the exterior at every hybrid step) and letting
     R -> infinity, this implies theta_K(p_lo) <= theta_M(s_lo, t_lo) = 0 and
     theta_K(p_hi) >= theta_M(s_hi, t_hi) > 0, hence p_lo <= p_c^bond(K) <= p_hi.

Zero assert statements: every invariant fails closed with RuntimeError under `python3 -O -I`.
"""

import functools
import json
import math
import sys
from fractions import Fraction

# Certified rational endpoints
P_LO = Fraction(104737, 200000)   # 0.523685
P_HI = Fraction(131371, 250000)   # 0.525484

# Exact rational martini witnesses:
# Lower witness (strictly subcritical: F(S_LO, T_LO) < 1)
S_LO = Fraction(161593, 200000)   # 0.807965
T_LO = Fraction(2621619, 5000000) # 0.5243238

# Upper witness (strictly supercritical: F(S_HI, T_HI) > 1)
S_HI = Fraction(80711, 100000)    # 0.80711
T_HI = Fraction(1050913, 2000000) # 0.5254565

# Fundamental 1-hexagon and 2-hexagon domino tiles in the hexagonal lattice H
# Vertices of H are (x, y, c) with (x, y) in Z^2 and bipartition class c in {0, 1}.
HEX1 = (
    (0, 0, 0), (0, 0, 1), (1, 0, 0),
    (1, -1, 1), (1, -1, 0), (0, -1, 1),
)
HEX2 = (
    (0, 0, 1), (0, 1, 0), (0, 1, 1),
    (1, 1, 0), (1, 0, 1), (1, 0, 0),
)
DOMINO = tuple(sorted(set(HEX1) | set(HEX2)))


def h_neighbors(v):
    """Return the 3 nearest neighbors of vertex v = (x, y, c) in the hexagonal lattice H."""
    x, y, c = v
    if c == 0:
        return ((x, y, 1), (x - 1, y, 1), (x, y - 1, 1))
    if c == 1:
        return ((x, y, 0), (x + 1, y, 0), (x, y + 1, 0))
    raise RuntimeError(f"Invalid bipartition class {c}")


def canon_edge(u, v):
    """Canonical undirected edge representation."""
    return (u, v) if u < v else (v, u)


def h_embed_int(v):
    """Exact integer planar coordinates (X, Y) = (2x + y + c, 3y + c) for H.

    The standard Euclidean embedding is (X / 2, (sqrt(3) / 6) * Y); positive rescaling
    of each axis preserves half-plane signs and all cross-product orientations exactly.
    """
    x, y, c = v
    return (2 * x + y + c, 3 * y + c)


def martini_critical_poly(s, t):
    """Exact martini critical polynomial F(s, t) (critical iff F(s, t) = 1)."""
    return (
        2 * (s ** 3) * (t ** 3)
        - 3 * (s ** 3) * (t ** 2)
        - 3 * (s ** 2) * (t ** 3)
        + 3 * (s ** 2) * (t ** 2)
        + 3 * (s ** 2) * t
    )


def verify_martini_polynomial_sanity():
    """Verify exact algebraic boundary values and the homogeneous root s = t = 1/sqrt(2)."""
    # At s = t = p with u = p^2 = 1/2:
    # F(p, p) - 1 = (2 u^3 + 3 u^2 - 1) + p * (-6 u^2 + 3 u) = 0 + p * 0 = 0.
    u = Fraction(1, 2)
    even_part = 2 * (u ** 3) + 3 * (u ** 2) - 1
    odd_coeff = -6 * (u ** 2) + 3 * u
    if even_part != 0 or odd_coeff != 0:
        raise RuntimeError("Martini polynomial failed exact s = t = 1/sqrt(2) check")
    # Check F(0, 0) = 0, F(1, 1) = 2
    if martini_critical_poly(Fraction(0), Fraction(0)) != 0:
        raise RuntimeError("Martini polynomial failed F(0,0)=0")
    if martini_critical_poly(Fraction(1), Fraction(1)) != 2:
        raise RuntimeError("Martini polynomial failed F(1,1)=2")


def verify_periodic_tiling(tile_verts, modulus, coeff_y, expected_verts, expected_bdry):
    """Verify that tile_verts tiles all of H periodically via (x + coeff_y * y) mod modulus."""
    tile_set = set(tile_verts)
    if len(tile_set) != expected_verts:
        raise RuntimeError(f"Tile vertex count {len(tile_set)} != {expected_verts}")

    # Verify tile is connected in H
    seen = {tile_verts[0]}
    stack = [tile_verts[0]]
    while stack:
        cur = stack.pop()
        for nb in h_neighbors(cur):
            if nb in tile_set and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    if len(seen) != expected_verts:
        raise RuntimeError("Tile is not connected in H")

    # Verify exact periodic tiling of Z^2 x {0, 1}:
    # Every residue class mod `modulus` for c=0 and c=1 must appear exactly once.
    res0 = set()
    res1 = set()
    for x, y, c in tile_verts:
        r = (x + coeff_y * y) % modulus
        if c == 0:
            res0.add(r)
        else:
            res1.add(r)
    if len(res0) != modulus or len(res1) != modulus:
        raise RuntimeError(
            f"Tile does not form a valid periodic tiling of H for mod {modulus}, coeff_y={coeff_y}"
        )

    # Verify bipartiteness on every boundary edge and count boundary edges
    bdry = []
    for v in tile_verts:
        for u in h_neighbors(v):
            if u[2] == v[2]:
                raise RuntimeError("H edge is not bipartite")
            if u not in tile_set:
                bdry.append(canon_edge(u, v))
    if len(bdry) != expected_bdry:
        raise RuntimeError(f"Tile boundary count {len(bdry)} != {expected_bdry}")
    if len(set(bdry)) != expected_bdry:
        raise RuntimeError("Duplicate boundary edge detected in tile")


def build_tile_cells(tile_verts):
    """Build exact kagome and martini cell edge lists on identical cyclic boundary vertices 0..B-1."""
    tile_verts = tuple(sorted(set(tile_verts)))
    tile_set = set(tile_verts)
    int_edges_H = set()
    bdry_edges_H = []
    for v in tile_verts:
        for u in h_neighbors(v):
            e = canon_edge(u, v)
            if u in tile_set:
                int_edges_H.add(e)
            else:
                bdry_edges_H.append(e)

    # Sort boundary edges in cyclic counterclockwise order around the exact integer tile centroid
    # using an exact integer half-plane + cross-product comparator (zero floating-point geometry).
    n_tile = len(tile_verts)
    sum_X = sum(h_embed_int(v)[0] for v in tile_verts)
    sum_Y = sum(h_embed_int(v)[1] for v in tile_verts)

    def edge_vec(e):
        x1, y1 = h_embed_int(e[0])
        x2, y2 = h_embed_int(e[1])
        # Vector proportional to midpoint(e) - centroid(tile): 2*n_tile * ((x1+x2)/2 - sum_X/n_tile)
        dx = n_tile * (x1 + x2) - 2 * sum_X
        dy = n_tile * (y1 + y2) - 2 * sum_Y
        if dx == 0 and dy == 0:
            raise RuntimeError("Degenerate boundary edge midpoint at tile centroid")
        return dx, dy

    def cmp_ccw(e1, e2):
        dx1, dy1 = edge_vec(e1)
        dx2, dy2 = edge_vec(e2)
        h1 = 0 if (dy1 > 0 or (dy1 == 0 and dx1 > 0)) else 1
        h2 = 0 if (dy2 > 0 or (dy2 == 0 and dx2 > 0)) else 1
        if h1 != h2:
            return -1 if h1 < h2 else 1
        cross = dx1 * dy2 - dy1 * dx2
        if cross == 0:
            raise RuntimeError("Collinear boundary edge midpoints in same half-plane")
        return -1 if cross > 0 else 1

    bdry_edges_H = tuple(sorted(bdry_edges_H, key=functools.cmp_to_key(cmp_ccw)))
    B = len(bdry_edges_H)
    b_verts = tuple(range(B))

    # Kagome cell: every H-edge is a K-vertex (boundary H-edges are 0..B-1, internal are B..),
    # and every H-vertex v in tile_verts becomes a triangle on its 3 incident H-edges.
    e_to_vid = {e: i for i, e in enumerate(bdry_edges_H)}
    for i, e in enumerate(sorted(int_edges_H)):
        e_to_vid[e] = B + i

    edges_K = []
    k_deg = {}
    for v in tile_verts:
        inc = [e_to_vid[canon_edge(v, u)] for u in h_neighbors(v)]
        for a, b in ((inc[0], inc[1]), (inc[1], inc[2]), (inc[2], inc[0])):
            edges_K.append((a, b))
            k_deg[a] = k_deg.get(a, 0) + 1
            k_deg[b] = k_deg.get(b, 0) + 1

    # Verify exact kagome degrees: 2 at every boundary vertex, 4 at every internal vertex
    for i in range(B):
        if k_deg.get(i, 0) != 2:
            raise RuntimeError(f"Kagome boundary vertex {i} has degree {k_deg.get(i, 0)} != 2")
    for i in range(B, B + len(int_edges_H)):
        if k_deg.get(i, 0) != 4:
            raise RuntimeError(f"Kagome internal vertex {i} has degree {k_deg.get(i, 0)} != 4")

    def build_martini_edges(t_frac, s_frac):
        """Build exact martini cell with triangle edges = t_frac and star edges = s_frac.

        Boundary gluing: each c=0 boundary edge is contracted (weight 1/1) onto the boundary vertex,
        while each c=1 boundary edge carries the full star-edge probability s_frac. Because H is
        bipartite, every inter-tile boundary vertex connects one c=0 tile to one c=1 tile, so
        gluing tiles reproduces the exact martini lattice M(s, t) with zero overlap.
        """
        nxt = B
        star_id = {}
        tri_corner = {}
        for v in tile_verts:
            if v[2] == 1:
                star_id[v] = nxt
                nxt += 1
            else:
                for u in h_neighbors(v):
                    tri_corner[(v, canon_edge(v, u))] = nxt
                    nxt += 1
        edges = []
        for v in tile_verts:
            if v[2] == 0:
                cs = [tri_corner[(v, canon_edge(v, u))] for u in h_neighbors(v)]
                for a, b in ((cs[0], cs[1]), (cs[1], cs[2]), (cs[2], cs[0])):
                    edges.append((a, b, t_frac.numerator, t_frac.denominator))
        for u, v in sorted(int_edges_H):
            v0, v1 = (u, v) if u[2] == 0 else (v, u)
            edges.append((tri_corner[(v0, canon_edge(u, v))], star_id[v1], s_frac.numerator, s_frac.denominator))
        for i, (u, v) in enumerate(bdry_edges_H):
            inside = u if u in tile_set else v
            if inside[2] == 1:
                edges.append((i, star_id[inside], s_frac.numerator, s_frac.denominator))
            else:
                edges.append((i, tri_corner[(inside, canon_edge(u, v))], 1, 1))
        return tuple(edges)

    return B, b_verts, tuple(edges_K), build_martini_edges


def order_edges_greedy(edges, b_verts):
    """Greedy minimum-frontier edge ordering for exact partition DP."""
    rem = list(edges)
    b_set = set(b_verts)
    deg = {}
    for u, v, _, _ in rem:
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    active = set()
    ordered = []
    while rem:
        best_i = 0
        best_score = (999, 999)
        for i, (u, v, _, _) in enumerate(rem):
            add = (0 if u in active else 1) + (0 if v in active else 1)
            fin = (1 if (deg[u] == 1 and u not in b_set) else 0) + (
                1 if (deg[v] == 1 and v not in b_set) else 0
            )
            score = (add - fin, -fin)
            if score < best_score:
                best_score = score
                best_i = i
        e = rem.pop(best_i)
        ordered.append(e)
        u, v, _, _ = e
        active.add(u)
        active.add(v)
        deg[u] -= 1
        deg[v] -= 1
        if deg[u] == 0 and u not in b_set:
            active.discard(u)
        if deg[v] == 0 and v not in b_set:
            active.discard(v)
    return tuple(ordered)


def compute_partition_dist_exact(edges, b_verts):
    """Compute exact unnormalized integer partition weights and common denominator."""
    edges_ord = order_edges_greedy(edges, b_verts)
    E = len(edges_ord)
    last_use = {}
    for idx, (u, v, _, _) in enumerate(edges_ord):
        last_use[u] = idx
        last_use[v] = idx
    for v in b_verts:
        last_use[v] = E

    dp = {(): 1}
    active = []
    total_den = 1
    for step, (u, v, num, den) in enumerate(edges_ord):
        if num < 0 or den <= 0 or num > den:
            raise RuntimeError(f"Invalid edge probability {num}/{den}")
        total_den *= den
        q_num = den - num

        new_active = list(active)
        if u not in new_active:
            new_active.append(u)
        if v not in new_active:
            new_active.append(v)
        keep_active = [w for w in new_active if last_use[w] > step]
        pos_old = {w: i for i, w in enumerate(active)}
        pos_new = {w: i for i, w in enumerate(new_active)}
        keep_idx = [pos_new[w] for w in keep_active]
        iu = pos_new[u]
        iv = pos_new[v]

        def canon(labels):
            mp = {}
            out = []
            nxt = 0
            for x in labels:
                c = mp.get(x)
                if c is None:
                    c = nxt
                    mp[x] = c
                    nxt += 1
                out.append(c)
            return tuple(out)

        new_dp = {}
        for state, val in dp.items():
            base = len(state)
            ext = [state[pos_old[w]] if w in pos_old else (base + i) for i, w in enumerate(new_active)]
            if q_num:
                s0 = canon([ext[i] for i in keep_idx])
                new_dp[s0] = new_dp.get(s0, 0) + val * q_num
            if num:
                lu = ext[iu]
                lv = ext[iv]
                if lu != lv:
                    ext1 = [lu if x == lv else x for x in ext]
                else:
                    ext1 = ext
                s1 = canon([ext1[i] for i in keep_idx])
                new_dp[s1] = new_dp.get(s1, 0) + val * num
        dp = new_dp
        active = keep_active

    pos_f = {w: i for i, w in enumerate(active)}
    order = [pos_f[w] for w in b_verts]
    out = {}
    for state, val in dp.items():
        mp = {}
        cs = []
        nxt = 0
        for i in order:
            x = state[i]
            c = mp.get(x)
            if c is None:
                c = nxt
                mp[x] = c
                nxt += 1
            cs.append(c)
        key = tuple(cs)
        out[key] = out.get(key, 0) + val

    if sum(out.values()) != total_den:
        raise RuntimeError("Exact partition weights do not sum to total denominator")
    return out, total_den


def generate_noncrossing_partitions(n):
    """Generate all Catalan C_n non-crossing partitions of {0, ..., n-1}."""
    memo = {}

    def rec(verts):
        k = len(verts)
        if k == 0:
            return [[]]
        if k in memo:
            return [[[verts[i] for i in blk] for blk in part] for part in memo[k]]
        res = []
        for mask in range(1 << (k - 1)):
            b0 = [0] + [i + 1 for i in range(k - 1) if (mask >> i) & 1]
            intervals = []
            for j in range(len(b0)):
                lo = b0[j] + 1
                hi = b0[j + 1] if j + 1 < len(b0) else k
                if lo < hi:
                    intervals.append(list(range(lo, hi)))
            sub_lists = [rec(iv) for iv in intervals]

            def combine(idx, cur):
                if idx == len(sub_lists):
                    res.append([b0] + cur)
                    return
                for p in sub_lists[idx]:
                    combine(idx + 1, cur + p)

            combine(0, [])
        memo[k] = res
        return [[[verts[i] for i in blk] for blk in part] for part in res]

    raw = rec(list(range(n)))
    out = []
    for part in raw:
        arr = [0] * n
        for bid, blk in enumerate(part):
            for v in blk:
                arr[v] = bid
        mp = {}
        nxt = 0
        c = []
        for x in arr:
            if x not in mp:
                mp[x] = nxt
                nxt += 1
            c.append(mp[x])
        out.append(tuple(c))
    unique = tuple(sorted(set(out)))
    catalan = math.comb(2 * n, n) // (n + 1)
    if len(unique) != catalan:
        raise RuntimeError(f"Non-crossing partition count {len(unique)} != C_{n} = {catalan}")
    return unique


def verify_two_terminal_comparison(tile_verts, p_frac, s_frac, t_frac, direction):
    """Verify exact 2-terminal exterior-partition connectivity ordering for all pi_ext in NC_B."""
    fval = martini_critical_poly(s_frac, t_frac)
    if direction == "lower":
        if not (fval < 1):
            raise RuntimeError(f"Lower witness martini model is not strictly subcritical: F={fval}")
    elif direction == "upper":
        if not (fval > 1):
            raise RuntimeError(f"Upper witness martini model is not strictly supercritical: F={fval}")
    else:
        raise RuntimeError(f"Unknown direction {direction}")

    B, b_verts, edges_K, build_martini_edges = build_tile_cells(tile_verts)
    k_edges_weighted = tuple((u, v, p_frac.numerator, p_frac.denominator) for u, v in edges_K)
    m_edges_weighted = build_martini_edges(t_frac, s_frac)

    dK, denK = compute_partition_dist_exact(k_edges_weighted, b_verts)
    dM, denM = compute_partition_dist_exact(m_edges_weighted, b_verts)

    int_parts = tuple(sorted(set(dK.keys()) | set(dM.keys())))
    vK = [dK.get(pi, 0) for pi in int_parts]
    vM = [dM.get(pi, 0) for pi in int_parts]
    ext_parts = generate_noncrossing_partitions(B)

    int_edges = []
    for pi in int_parts:
        blks = {}
        for v, b in enumerate(pi):
            blks.setdefault(b, []).append(v)
        es = []
        for vs in blks.values():
            for j in range(len(vs) - 1):
                es.append((vs[j], vs[j + 1]))
        int_edges.append(tuple(es))

    checked_pairs = 0
    min_margin_num = None
    common_den = denK * denM

    for epi in ext_parts:
        nb = max(epi) + 1
        if nb < 2:
            continue
        sumK = {}
        sumM = {}
        for idx_in, es in enumerate(int_edges):
            adj = [1 << b for b in range(nb)]
            for u, v in es:
                bu = epi[u]
                bv = epi[v]
                if bu != bv:
                    adj[bu] |= 1 << bv
                    adj[bv] |= 1 << bu
            for b in range(nb):
                m = adj[b]
                prev = 0
                while m != prev:
                    prev = m
                    x = m
                    while x:
                        lsb = x & -x
                        m |= adj[lsb.bit_length() - 1]
                        x ^= lsb
                adj[b] = m
            wk = vK[idx_in]
            wm = vM[idx_in]
            for b1 in range(nb):
                m1 = adj[b1]
                for b2 in range(b1 + 1, nb):
                    if (m1 >> b2) & 1:
                        key = (b1, b2)
                        sumK[key] = sumK.get(key, 0) + wk
                        sumM[key] = sumM.get(key, 0) + wm
        for b1 in range(nb):
            for b2 in range(b1 + 1, nb):
                key = (b1, b2)
                lhs = sumK.get(key, 0) * denM
                rhs = sumM.get(key, 0) * denK
                diff = (rhs - lhs) if direction == "lower" else (lhs - rhs)
                if diff < 0:
                    raise RuntimeError(
                        f"{direction} comparison failed at epi={epi}, pair={key}: diff={diff}"
                    )
                if min_margin_num is None or diff < min_margin_num:
                    min_margin_num = diff
                checked_pairs += 1

    if checked_pairs == 0:
        raise RuntimeError("No exterior-partition pairs were checked")
    return checked_pairs, float(Fraction(min_margin_num, common_den))


def main():
    if not (Fraction(0) < P_LO < P_HI < Fraction(1)):
        raise RuntimeError("Invalid endpoint ordering")

    verify_martini_polynomial_sanity()
    verify_periodic_tiling(HEX1, modulus=3, coeff_y=2, expected_verts=6, expected_bdry=6)
    verify_periodic_tiling(DOMINO, modulus=5, coeff_y=2, expected_verts=10, expected_bdry=8)

    lo_pairs, lo_margin = verify_two_terminal_comparison(HEX1, P_LO, S_LO, T_LO, "lower")
    hi_pairs, hi_margin = verify_two_terminal_comparison(DOMINO, P_HI, S_HI, T_HI, "upper")

    if lo_pairs != 630:
        raise RuntimeError(f"Expected 630 lower-bound pairs on NC_6, got {lo_pairs}")
    if hi_pairs != 12012:
        raise RuntimeError(f"Expected 12012 upper-bound pairs on NC_8, got {hi_pairs}")

    sys.stderr.write(
        f"Verified kagome bond percolation bounds:\n"
        f"  Lower: {P_LO} ({float(P_LO):.7f}) via 1-hexagon (B=6, {lo_pairs} NC_6 pairs, min margin {lo_margin:.3e})\n"
        f"  Upper: {P_HI} ({float(P_HI):.7f}) via 2-hexagon domino (B=8, {hi_pairs} NC_8 pairs, min margin {hi_margin:.3e})\n"
    )
    print(json.dumps({"interval": [str(P_LO), str(P_HI)]}))


if __name__ == "__main__":
    main()
