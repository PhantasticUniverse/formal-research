#!/usr/bin/env python3
"""
Certified rational enclosure for the growth constant lambda_T of fixed polyiamonds
(site animals of the honeycomb lattice, OEIS A001420):

    7427/2500 <= lambda_T <= 16117/5000
    (2.9708 <= lambda_T <= 3.2234)

Self-contained exact-integer verification:
  1. Lower bound (lambda_T >= 7427/2500 = 2.9708):
     Constructs the exact 2-step compressed-frontier transfer matrix M(x) of the
     honeycomb twisted cylinder H_W of width W = 25 (m = 13 active sites, 5,351,932 states),
     computes a positive candidate vector v > 0, and verifies
         M(Q_L / P_L) v >= v
     in bit-exact 2-limb integer arithmetic (zero overflow, zero float trust).
     By the spanning-tree covering-map lift (Barequet-Moffie-Ribo-Rote 2006, Lemma 1),
     Z_25(n) <= T(n) for all n >= 1, and divergence of sum_n Z_25(n) (Q_L/P_L)^n implies
     lambda_T >= lambda_25 >= P_L / Q_L = 7427/2500.
  2. Upper bound (lambda_T <= 16117/5000 = 3.2234):
     Independently verifies a 988-pattern convolutional recurrence system on the
     honeycomb lattice from first principles (checking every dead, peel, split, cut5b,
     and cut5a combinatorial rule, acyclicity of the split DAG, half-plane coverage of
     the root patterns, and every supersolution inequality in exact Python int arithmetic).
"""
import base64
import json
import zlib
from itertools import permutations
import numpy as np

P_L, Q_L = 7427, 2500
P_U, Q_U = 16117, 5000

UB_CERT_B64 = (
    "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"

)

D3 = list(permutations([0, 1, 2]))


def h_nbrs(pt):
    a, b, c = pt
    if a + b + c == 0:
        return ((a + 1, b, c), (a, b + 1, c), (a, b, c + 1))
    return ((a - 1, b, c), (a, b - 1, c), (a, b, c - 1))


def is_connected(pts):
    if len(pts) <= 1:
        return True
    s = set(pts)
    start = next(iter(s))
    vis = {start}
    st = [start]
    while st:
        cur = st.pop()
        for u in h_nbrs(cur):
            if u in s and u not in vis:
                vis.add(u)
                st.append(u)
    return len(vis) == len(s)


def is_relaxation(O_big, F_big, pat_small):
    """Verify pat_small = (Os, Fs) is a D6-image of (O_big, F') for some F' subset F_big."""
    Os_set = set(pat_small[0])
    Fs_set = set(pat_small[1])
    if len(O_big) != len(Os_set):
        return False
    t0 = pat_small[0][0]
    t0_inv = (sum(t0) == 1)
    for v in O_big:
        vx, vy, vz = v
        inv = (vx + vy + vz == 1)
        if inv:
            O0 = [(vx - a, vy - b, vz - c) for (a, b, c) in O_big]
            F0 = [(vx - a, vy - b, vz - c) for (a, b, c) in F_big]
        else:
            O0 = [(a - vx, b - vy, c - vz) for (a, b, c) in O_big]
            F0 = [(a - vx, b - vy, c - vz) for (a, b, c) in F_big]
        for p0, p1, p2 in D3:
            if t0_inv:
                O1 = {(t0[0] - q[p0], t0[1] - q[p1], t0[2] - q[p2]) for q in O0}
            else:
                O1 = {(q[p0] + t0[0], q[p1] + t0[1], q[p2] + t0[2]) for q in O0}
            if O1 == Os_set:
                if t0_inv:
                    F1 = {(t0[0] - q[p0], t0[1] - q[p1], t0[2] - q[p2]) for q in F0}
                else:
                    F1 = {(q[p0] + t0[0], q[p1] + t0[1], q[p2] + t0[2]) for q in F0}
                if Fs_set.issubset(F1):
                    return True
    return False


def verify_upper_bound():
    data = json.loads(zlib.decompress(base64.b64decode(UB_CERT_B64)).decode("ascii"))
    assert data["P_U"] == P_U and data["Q_U"] == Q_U
    D = int(data["D"])
    assert D > 0, "Certificate denominator D must be strictly positive"
    pats = [(tuple(tuple(p) for p in pat[0]), tuple(tuple(p) for p in pat[1])) for pat in data["pats"]]
    wit = data["wit"]
    V = [int(x) for x in data["V"]]
    M = len(pats)
    assert len(wit) == M and len(V) == M
    assert all(v > 0 for v in V), "Supersolution must be strictly positive"

    # 1. Verify root patterns 0 and 1 are valid relaxations of the lexicographic half-planes
    #    L(a, b, c) = (b - c, 2a - b - c) for sublattice-0 and sublattice-1 L-minimum cells.
    def L_key(p):
        a, b, c = p
        return (b - c, 2 * a - b - c)

    dist = {(0, 0, 0): 0}
    q = [(0, 0, 0)]
    for u in q:
        if dist[u] == 4:
            continue
        for v in h_nbrs(u):
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    F0_a = frozenset(p for p in dist if L_key(p) < (0, 0))
    F0_b = frozenset(p for p in dist if L_key(p) > (0, 0))
    assert is_relaxation(frozenset({(0, 0, 0)}), F0_a, pats[0]), "Root pattern 0 fails half-plane check"
    assert is_relaxation(frozenset({(0, 0, 0)}), F0_b, pats[1]), "Root pattern 1 fails half-plane check"

    # 2. Verify every pattern is valid (O non-empty, connected, disjoint from F, valid honeycomb coords)
    for i, (O_t, F_t) in enumerate(pats):
        assert len(O_t) >= 1 and is_connected(O_t), f"Pattern {i} has disconnected O"
        for p in O_t:
            assert sum(p) in (0, 1), f"Invalid honeycomb coord {p}"
        for p in F_t:
            assert sum(p) in (0, 1), f"Invalid honeycomb coord {p}"
        assert set(O_t).isdisjoint(set(F_t)), f"Pattern {i} has O cap F != empty"

    # 3. Verify every combinatorial rule witness and exact Python int supersolution inequality
    split_adj = [[] for _ in range(M)]
    for i, w in enumerate(wit):
        O_list = pats[i][0]
        O = frozenset(O_list)
        F = frozenset(pats[i][1])
        kind = w[0]
        if kind == 0:  # dead
            k = int(w[1])
            assert k == len(O)
            for p in O:
                for u in h_nbrs(p):
                    assert u in O or u in F, f"Pattern {i} not dead: open neighbor {u}"
            assert V[i] * (P_U ** k) >= D * (Q_U ** k), f"Dead inequality failed at {i}"
        elif kind == 1:  # peel
            j, ci = int(w[1]), int(w[2])
            c = O_list[ci]
            for u in h_nbrs(c):
                assert u in O or u in F, f"Peel vertex {c} at {i} has undecided neighbor {u}"
            O_rem = O - {c}
            assert len(O_rem) >= 1 and is_connected(O_rem), f"Peel disconnects O at {i}"
            assert is_relaxation(O_rem, F | {c}, pats[j]), f"Peel target mismatch at {i}"
            assert V[i] * P_U >= Q_U * V[j], f"Peel inequality failed at {i}"
        elif kind == 2:  # split
            j1, j2, u_lst = int(w[1]), int(w[2]), w[3]
            u = (int(u_lst[0]), int(u_lst[1]), int(u_lst[2]))
            assert u not in O and u not in F, f"Split cell {u} already decided at {i}"
            assert any(u in h_nbrs(p) for p in O), f"Split cell {u} not adjacent to O at {i}"
            assert is_relaxation(O, F | {u}, pats[j1]), f"Split forb target mismatch at {i}"
            assert is_relaxation(O | {u}, F, pats[j2]), f"Split occ target mismatch at {i}"
            assert V[i] >= V[j1] + V[j2], f"Split inequality failed at {i}"
            split_adj[i].extend([j1, j2])
        elif kind == 3:  # cut5b
            j1, j2, ci, o1_mask, s1 = int(w[1]), int(w[2]), int(w[3]), int(w[4]), int(w[5])
            c = O_list[ci]
            for u in h_nbrs(c):
                assert u in O or u in F, f"Cut5b vertex {c} at {i} has undecided neighbor {u}"
            O1 = frozenset(O_list[k] for k in range(len(O_list)) if (o1_mask >> k) & 1)
            O2 = O - {c} - O1
            assert c not in O1 and len(O1) >= 1 and len(O2) >= 1
            assert is_connected(O1) and is_connected(O2), f"Cut5b components not connected at {i}"
            N1 = {u for p in O1 for u in h_nbrs(p)}
            N2 = {u for p in O2 for u in h_nbrs(p)}
            assert N1.isdisjoint(O2), f"Cut5b O1 and O2 are adjacent at {i}"
            shared = (N1 & N2) - O - F
            F1 = F | {c} | O2 | (N2 - N1) | (set() if s1 else shared)
            F2 = F | {c} | O1 | (N1 - N2) | (shared if s1 else set())
            assert is_relaxation(O1, F1, pats[j1]), f"Cut5b target 1 mismatch at {i}"
            assert is_relaxation(O2, F2, pats[j2]), f"Cut5b target 2 mismatch at {i}"
            assert V[i] * P_U * D >= Q_U * V[j1] * V[j2], f"Cut5b inequality failed at {i}"
        elif kind == 4:  # cut5a
            j1, j2, o1_mask, s1 = int(w[1]), int(w[2]), int(w[3]), int(w[4])
            O1 = frozenset(O_list[k] for k in range(len(O_list)) if (o1_mask >> k) & 1)
            O2 = O - O1
            assert len(O1) >= 1 and len(O2) >= 1
            assert is_connected(O1) and is_connected(O2), f"Cut5a components not connected at {i}"
            N1 = {u for p in O1 for u in h_nbrs(p)}
            N2 = {u for p in O2 for u in h_nbrs(p)}
            shared = (N1 & N2) - O - F
            F1 = F | O2 | (N2 - N1) | (set() if s1 else shared)
            F2 = F | O1 | (N1 - N2) | (shared if s1 else set())
            assert is_relaxation(O1, F1, pats[j1]), f"Cut5a target 1 mismatch at {i}"
            assert is_relaxation(O2, F2, pats[j2]), f"Cut5a target 2 mismatch at {i}"
            assert V[i] * D >= V[j1] * V[j2], f"Cut5a inequality failed at {i}"
        else:
            raise ValueError(f"Unknown rule kind {kind}")

    # 4. Verify the split subgraph is strictly acyclic (Kahn topological sort)
    indeg = [0] * M
    for u in range(M):
        for v in split_adj[u]:
            indeg[v] += 1
    queue = [i for i in range(M) if indeg[i] == 0]
    visited = 0
    while queue:
        u = queue.pop()
        visited += 1
        for v in split_adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    assert visited == M, "Split subgraph contains a cycle!"


def verify_lower_bound():
    W = 25
    m = (W + 1) // 2  # 13 active odd sites in the compressed frontier

    def canon(arr):
        mp = [0] * 16
        nxt = 1
        res = 0
        for x in arr:
            if x:
                v = mp[x]
                if not v:
                    v = nxt
                    nxt += 1
                    mp[x] = v
                res = (res << 4) | v
            else:
                res <<= 4
        return res

    init_k = canon((0,) * (m - 1) + (1,))
    s2i = {init_k: 0}
    keys = [init_k]
    t00, t01, t10, t11 = [], [], [], []
    idx = 0
    while idx < len(keys):
        k = keys[idx]
        idx += 1
        st = [(k >> (4 * (m - 1 - j))) & 0xF for j in range(m)]
        c0 = st[0]
        cm = st[m - 1]
        tail = st[1:]
        c0_ok = (c0 == 0) or (c0 in tail)

        if c0_ok and any(tail):
            nk = canon(tail + [0])
            nid = s2i.get(nk)
            if nid is None:
                nid = len(keys)
                s2i[nk] = nid
                keys.append(nk)
            t00.append(nid)
        else:
            t00.append(-1)

        if c0_ok:
            nk = canon(tail + [15])
            nid = s2i.get(nk)
            if nid is None:
                nid = len(keys)
                s2i[nk] = nid
                keys.append(nk)
            t01.append(nid)
        else:
            t01.append(-1)

        if c0 == 0 and cm == 0:
            mtail, klbl, ka = tail, 15, False
        elif c0 != 0 and cm == 0:
            mtail, klbl, ka = tail, c0, (c0 in tail)
        elif c0 == 0 and cm != 0:
            mtail, klbl, ka = tail, cm, True
        else:
            rep, oth = (c0, cm) if c0 < cm else (cm, c0)
            mtail = [rep if q_ == oth else q_ for q_ in tail]
            klbl, ka = rep, True

        if ka:
            nk = canon(mtail + [0])
            nid = s2i.get(nk)
            if nid is None:
                nid = len(keys)
                s2i[nk] = nid
                keys.append(nk)
            t10.append(nid)
        else:
            t10.append(-1)

        nk = canon(mtail + [klbl])
        nid = s2i.get(nk)
        if nid is None:
            nid = len(keys)
            s2i[nk] = nid
            keys.append(nk)
        t11.append(nid)

    n = len(keys)
    del s2i, keys
    a00 = np.array(t00, dtype=np.int32)
    del t00
    a01 = np.array(t01, dtype=np.int32)
    del t01
    a10 = np.array(t10, dtype=np.int32)
    del t10
    a11 = np.array(t11, dtype=np.int32)
    del t11
    m00 = a00 >= 0
    m01 = a01 >= 0
    m10 = a10 >= 0
    i00 = a00[m00]
    i01 = a01[m01]
    i10 = a10[m10]

    # Compute candidate positive eigenvector in float64 (untrusted heuristic)
    x = Q_L / P_L
    x2 = x * x
    v = np.ones(n, dtype=np.float64)
    for _ in range(480):
        nv = x2 * v[a11]
        nv[m00] += v[i00]
        nv[m01] += x * v[i01]
        nv[m10] += x * v[i10]
        v = nv / nv.max()

    # Exact 2-limb base-2^26 integer Collatz-Wielandt certification (zero overflow, zero float trust):
    # Verify: P_L^2 * (T00 v) + P_L*Q_L * (T01 v + T10 v) + Q_L^2 * (T11 v) >= P_L^2 * v
    B = np.int64(1 << 26)
    SCALE = float(1 << 50)
    vi = np.maximum(1, np.rint(v * SCALE).astype(np.int64))
    assert int(vi.min()) >= 1 and int(vi.max()) < (1 << 52)
    assert (P_L + Q_L) ** 2 * int(B) < (1 << 62), "Potential int64 overflow!"

    v_hi = vi >> np.int64(26)
    v_lo = vi & (B - np.int64(1))
    p2 = np.int64(P_L * P_L)
    pq = np.int64(P_L * Q_L)
    q2 = np.int64(Q_L * Q_L)

    d_lo = q2 * v_lo[a11] - p2 * v_lo
    d_hi = q2 * v_hi[a11] - p2 * v_hi
    d_lo[m00] += p2 * v_lo[i00]
    d_hi[m00] += p2 * v_hi[i00]
    d_lo[m01] += pq * v_lo[i01]
    d_hi[m01] += pq * v_hi[i01]
    d_lo[m10] += pq * v_lo[i10]
    d_hi[m10] += pq * v_hi[i10]

    carry = np.floor_divide(d_lo, B)
    d_hi_tot = d_hi + carry
    assert bool(np.all(d_hi_tot >= 0)), f"Collatz-Wielandt failed: min_hi={int(d_hi_tot.min())}"


def main():
    verify_upper_bound()
    verify_lower_bound()
    print(json.dumps({"interval": [f"{P_L}/{Q_L}", f"{P_U}/{Q_U}"]}))


if __name__ == "__main__":
    main()
