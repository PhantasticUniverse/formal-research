#!/usr/bin/env python3
"""
Rigorous enclosure of the monomer-dimer entropy h_hc of the honeycomb lattice
via exact Godsil path-tree matching moments (up to order R = 34, degree 68)
and Hermite-Radau polynomial bounds on the Heilmann-Lieb support [0, 8].

Method:
  1. By Heilmann-Lieb (1972), all roots of the matching polynomial of any
     finite brick-wall honeycomb graph H(m, n) (max degree <= 3) are real
     and lie in [-2*sqrt(2), 2*sqrt(2)], so the squared-root measure
     rho_{m,n} is supported on [0, 8] and
         ln M(m, n) / (m n) = (1/2) * int_0^8 ln(1 + t) d rho_{m,n}(t).
  2. By Godsil's path-tree theorem (1981), for every interior vertex v at
     distance > R from the boundary of H(m, n), the r-th moment of the local
     squared-root matching measure at v equals M_r = [z^r] G_0(z), where
     G_0(z) is the closed-walk generating function at the root of the
     self-avoiding walk (SAW) tree of the infinite honeycomb lattice.
     We compute M_0, ..., M_34 in exact arbitrary-precision Python integers
     via bottom-up tree recursion G_v(z) = 1 / (1 - z * sum_u G_u(z)),
     exploiting the D_3 vertex stabilizer (cross-checked bit-for-bit against
     an unsymmetrized DFS at R = 12 and against C_6 exact matching moments).
  3. Because f(t) = (1/2) ln(1 + t) satisfies f^{(2m+1)}(t) > 0 on [0, 8],
     for ANY choice of m = R/2 interior nodes in (0, 8):
       - The degree-R Hermite interpolant Q(t) matching f(0) and f, f' at m
         interior nodes satisfies Q(t) <= f(t) on [0, 8], giving a rigorous
         lower bound sum_{j=0}^R q_j M_j <= h_hc.
       - The degree-R Hermite interpolant P_8(t) matching f(8) and f, f' at m
         interior nodes satisfies P_8(t) >= f(t) on [0, 8], giving a rigorous
         upper bound h_hc <= sum_{j=0}^R p_j M_j.
     Optimal Gauss-Radau nodes are computed in 120-digit mpmath arithmetic,
     snapped to exact dyadic points strictly inside (0, 8), and the Hermite
     integrals are evaluated in 120-digit mpmath.iv interval arithmetic with
     exact Fraction directed-rounded output formatting.

Output on final stdout line:
    {"interval": ["lo", "hi"]}
"""

from fractions import Fraction
import json
import sys
import time
import mpmath as mp
from mpmath.libmp import finf, fninf, fnan, mpf_gt

# ---------------------------------------------------------------------------
# 1. Exact Fraction / directed-rounding helpers & fail-closed interval guards
# ---------------------------------------------------------------------------

def mpf_to_fraction(x):
    if x in (finf, fninf, fnan):
        raise ValueError(f"Non-finite mpf encountered: {x}")
    sign, man, exp, _bc = x
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(2) ** exp) if exp >= 0 else Fraction(man, 1 << (-exp))
    return -val if sign else val

def check_iv(x):
    lo, hi = x._mpi_
    if lo in (finf, fninf, fnan) or hi in (finf, fninf, fnan) or mpf_gt(lo, hi):
        raise ValueError(f"Invalid or non-finite mp.iv interval: {x}")
    return x

def format_directed_dec(q, decimals=16, mode="floor"):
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
        if not (parsed <= q):
            raise RuntimeError(f"Directed floor format failed: {parsed} > {q}")
    else:
        if not (parsed >= q):
            raise RuntimeError(f"Directed ceil format failed: {parsed} < {q}")
    return s

# ---------------------------------------------------------------------------
# 2. Exact integer honeycomb SAW-tree moment computation (Godsil path-tree)
# ---------------------------------------------------------------------------

STRIDE = 128
NGRID = STRIDE * STRIDE
NB0 = [0] * NGRID
NB1 = [0] * NGRID
NB2 = [0] * NGRID
for _y in range(1, STRIDE - 1):
    for _x in range(1, STRIDE - 1):
        _idx = _y * STRIDE + _x
        NB0[_idx] = _idx - 1
        NB1[_idx] = _idx + 1
        NB2[_idx] = _idx + STRIDE if ((_x + _y) & 1) == 0 else _idx - STRIDE

def poly_inv_1_minus_zS(S, deg):
    """Exact integer series 1 / (1 - z * S(z)) mod z^{deg+1}."""
    g = [0] * (deg + 1)
    g[0] = 1
    for k in range(1, deg + 1):
        acc = 0
        for j in range(k):
            acc += S[j] * g[k - 1 - j]
        g[k] = acc
    return g

def compute_moments_unsymmetrized(R):
    """Reference unsymmetrized DFS for startup cross-check."""
    visited = {(0, 0)}

    def dfs(x, y, rem):
        if rem == 0:
            return [1]
        nb = ((x - 1, y), (x + 1, y), (x, y + 1) if ((x + y) & 1) == 0 else (x, y - 1))
        S = [0] * rem
        for nx, ny in nb:
            if (nx, ny) not in visited:
                visited.add((nx, ny))
                ch = dfs(nx, ny, rem - 1)
                visited.remove((nx, ny))
                for i in range(rem):
                    S[i] += ch[i]
        return poly_inv_1_minus_zS(S, rem)

    return dfs(0, 0, R)

def compute_moments_fast(R):
    """
    Exact integer moments M_0, ..., M_R of the honeycomb squared-root matching
    measure via bottom-up SAW-tree recursion with D_3 stabilizer symmetry
    (3 equivalent neighbors of origin; 2 equivalent children at depth 1)
    and unrolled leaf depths rem = 2, 3.
    """
    if R < 5 or R >= 60:
        raise ValueError(f"Unsupported R={R} for grid stride {STRIDE}")
    vis = bytearray(NGRID)
    origin = 64 * STRIDE + 64
    p1 = origin + 1
    p2 = origin + 2
    vis[origin] = 1
    vis[p1] = 1
    vis[p2] = 1
    nb0, nb1, nb2 = NB0, NB1, NB2

    def dfs(u, rem):
        n0 = nb0[u]; n1 = nb1[u]; n2 = nb2[u]
        if rem == 2:
            d = 0; s1 = 0
            if not vis[n0]:
                d += 1
                vis[n0] = 1
                s1 += (not vis[nb0[n0]]) + (not vis[nb1[n0]]) + (not vis[nb2[n0]])
                vis[n0] = 0
            if not vis[n1]:
                d += 1
                vis[n1] = 1
                s1 += (not vis[nb0[n1]]) + (not vis[nb1[n1]]) + (not vis[nb2[n1]])
                vis[n1] = 0
            if not vis[n2]:
                d += 1
                vis[n2] = 1
                s1 += (not vis[nb0[n2]]) + (not vis[nb1[n2]]) + (not vis[nb2[n2]])
                vis[n2] = 0
            return (1, d, d * d + s1)
        if rem == 3:
            s0 = 0; s1 = 0; s2 = 0
            for v in (n0, n1, n2):
                if not vis[v]:
                    vis[v] = 1
                    vn0 = nb0[v]; vn1 = nb1[v]; vn2 = nb2[v]
                    d = 0; t1 = 0
                    if not vis[vn0]:
                        d += 1
                        vis[vn0] = 1
                        t1 += (not vis[nb0[vn0]]) + (not vis[nb1[vn0]]) + (not vis[nb2[vn0]])
                        vis[vn0] = 0
                    if not vis[vn1]:
                        d += 1
                        vis[vn1] = 1
                        t1 += (not vis[nb0[vn1]]) + (not vis[nb1[vn1]]) + (not vis[nb2[vn1]])
                        vis[vn1] = 0
                    if not vis[vn2]:
                        d += 1
                        vis[vn2] = 1
                        t1 += (not vis[nb0[vn2]]) + (not vis[nb1[vn2]]) + (not vis[nb2[vn2]])
                        vis[vn2] = 0
                    vis[v] = 0
                    s0 += 1
                    s1 += d
                    s2 += d * d + t1
            g1 = s0
            g2 = s0 * g1 + s1
            g3 = s0 * g2 + s1 * g1 + s2
            return (1, g1, g2, g3)

        S = [0] * rem
        rem1 = rem - 1
        if not vis[n0]:
            vis[n0] = 1
            ch = dfs(n0, rem1)
            vis[n0] = 0
            for i in range(rem):
                S[i] += ch[i]
        if not vis[n1]:
            vis[n1] = 1
            ch = dfs(n1, rem1)
            vis[n1] = 0
            for i in range(rem):
                S[i] += ch[i]
        if not vis[n2]:
            vis[n2] = 1
            ch = dfs(n2, rem1)
            vis[n2] = 0
            for i in range(rem):
                S[i] += ch[i]
        return poly_inv_1_minus_zS(S, rem)

    g2 = dfs(p2, R - 2)
    g1 = poly_inv_1_minus_zS([2 * c for c in g2], R - 1)
    g0 = poly_inv_1_minus_zS([3 * c for c in g1], R)
    return g0

def startup_self_test():
    """Verify D_3 symmetry reduction against unsymmetrized DFS and exact C_6 Godsil identity."""
    # 1) Exact match between unsymmetrized and fast D_3-reduced DFS at R = 12
    m_ref = compute_moments_unsymmetrized(12)
    m_fast = compute_moments_fast(12)
    if m_ref != m_fast:
        raise RuntimeError("Symmetry-reduced DFS mismatch vs reference!")
    if m_fast[:7] != [1, 3, 15, 87, 543, 3543, 23817]:
        raise RuntimeError(f"Unexpected M[:7]: {m_fast[:7]}")

    # 2) Godsil path-tree identity on single hexagon C_6
    visited = {0}
    def dfs_c6(v, rem):
        if rem == 0:
            return [1]
        S = [0] * rem
        for u in ((v - 1) % 6, (v + 1) % 6):
            if u not in visited:
                visited.add(u)
                ch = dfs_c6(u, rem - 1)
                visited.remove(u)
                for i in range(rem):
                    S[i] += ch[i]
        return poly_inv_1_minus_zS(S, rem)
    if dfs_c6(0, 7) != [1, 2, 6, 20, 70, 252, 922, 3404]:
        raise RuntimeError("C_6 Godsil identity failed!")

# ---------------------------------------------------------------------------
# 3. Gauss-Radau node finder & 120-digit mp.iv Hermite-Radau bound evaluator
# ---------------------------------------------------------------------------

def gauss_nodes_from_moments(mom, m):
    """
    Compute approximate Gauss quadrature nodes for a positive measure with
    moments mom[0..2m-1] via the Chebyshev algorithm and Jacobi eigensystem.
    Note: Rigor does NOT depend on node optimality; ANY m distinct nodes
    strictly in (0, 8) yield a 100% rigorous Hermite-Radau bound.
    """
    sigma = [[mp.mpf(0)] * (2 * m) for _ in range(m + 1)]
    for l in range(2 * m):
        sigma[0][l] = mp.mpf(mom[l])
    a = [mp.mpf(0)] * m
    b = [mp.mpf(0)] * m
    a[0] = sigma[0][1] / sigma[0][0]
    for k in range(1, m):
        for l in range(k, 2 * m - k):
            val = sigma[k - 1][l + 1] - a[k - 1] * sigma[k - 1][l]
            if k >= 2:
                val -= b[k - 1] * sigma[k - 2][l]
            sigma[k][l] = val
        a[k] = sigma[k][k + 1] / sigma[k][k] - sigma[k - 1][k] / sigma[k - 1][k - 1]
        b[k] = sigma[k][k] / sigma[k - 1][k - 1]
        if b[k] <= 0:
            raise ValueError(f"Non-positive recurrence coefficient b[{k}] = {b[k]}")
    J = mp.matrix(m, m)
    for i in range(m):
        J[i, i] = a[i]
        if i + 1 < m:
            s = mp.sqrt(b[i + 1])
            J[i, i + 1] = s
            J[i + 1, i] = s
    return sorted(mp.eigsy(J, eigvals_only=True))

def hermite_radau_bound_iv(M, nodes, endpoint):
    """
    Rigorous mp.iv evaluation of int_0^8 P(t) d rho(t) = sum_{j=0}^{2m} c_j M_j,
    where P(t) is the degree-2m Hermite interpolant of f(t) = (1/2) ln(1 + t)
    matching f(endpoint) (endpoint in {0, 8}) and f(x_j), f'(x_j) at exact
    dyadic interior nodes 0 < x_1 < ... < x_m < 8.
    """
    if endpoint not in (0, 8):
        raise ValueError(f"Endpoint must be 0 or 8, got {endpoint}")
    m = len(nodes)
    if len(M) < 2 * m + 1:
        raise RuntimeError(f"Need at least {2 * m + 1} moments, got {len(M)}")
    # Verify nodes are strictly ordered inside (0, 8) as exact dyadic mpf points
    prev = Fraction(0)
    exact_nodes = []
    for x in nodes:
        q = mpf_to_fraction(x._mpf_)
        if not (prev < q < Fraction(8)):
            raise ValueError(f"Node out of strict (0, 8) ordering: {q} after {prev}")
        prev = q
        exact_nodes.append(mp.iv.mpf(x))

    iv = mp.iv
    z = [iv.mpf(endpoint)]
    for xi in exact_nodes:
        z.append(xi)
        z.append(xi)
    n = len(z)  # 2m + 1

    dd = [check_iv(iv.log(iv.mpf(1) + zi) / 2) for zi in z]
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            if k == 1 and (i % 2 == 0):
                dd[i] = check_iv(iv.mpf(1) / (2 * (iv.mpf(1) + z[i])))
            else:
                dd[i] = check_iv((dd[i] - dd[i - 1]) / (z[i] - z[i - k]))

    poly = [iv.mpf(0)] * n
    basis = [iv.mpf(1)]
    for k in range(n):
        dk = dd[k]
        for j in range(len(basis)):
            poly[j] = check_iv(poly[j] + dk * basis[j])
        if k + 1 < n:
            zk = z[k]
            new_basis = [iv.mpf(0)] * (len(basis) + 1)
            for j in range(len(basis)):
                new_basis[j] = check_iv(new_basis[j] - basis[j] * zk)
                new_basis[j + 1] = check_iv(new_basis[j + 1] + basis[j])
            basis = new_basis

    total = iv.mpf(0)
    for j in range(n):
        total = check_iv(total + poly[j] * iv.mpf(M[j]))
    return total

def run_certification(R=34, dps=120, verbose=True):
    if R % 2 != 0 or R < 6:
        raise ValueError(f"R must be an even integer >= 6, got {R}")
    t0 = time.time()
    mp.mp.dps = dps
    mp.iv.dps = dps

    startup_self_test()
    t1 = time.time()
    M = compute_moments_fast(R)
    t_mom = time.time() - t1

    m = R // 2
    nodes_lo = gauss_nodes_from_moments(M[1:2 * m + 1], m)
    M_8 = [8 * M[k] - M[k + 1] for k in range(2 * m)]
    nodes_hi = gauss_nodes_from_moments(M_8, m)

    lb_iv = hermite_radau_bound_iv(M, nodes_lo, 0)
    ub_iv = hermite_radau_bound_iv(M, nodes_hi, 8)

    lb_lo, lb_hi = lb_iv._mpi_
    ub_lo, ub_hi = ub_iv._mpi_
    lb_frac = mpf_to_fraction(lb_lo)
    ub_frac = mpf_to_fraction(ub_hi)
    if not (lb_frac < ub_frac):
        raise RuntimeError(f"Inverted final enclosure: [{lb_frac}, {ub_frac}]")

    lo_str = format_directed_dec(lb_frac, decimals=16, mode="floor")
    hi_str = format_directed_dec(ub_frac, decimals=16, mode="ceil")

    if verbose:
        width = float(ub_frac - lb_frac)
        iv_noise_lo = float(mpf_to_fraction(lb_hi) - lb_frac)
        iv_noise_hi = float(ub_frac - mpf_to_fraction(ub_lo))
        print(f"R={R} (degree {2*R} in x): moments computed in {t_mom:.2f}s, total {time.time()-t0:.2f}s", file=sys.stderr)
        print(f"M[{R}] = {M[R]}", file=sys.stderr)
        print(f"Certified LB (16d floor): {lo_str} (iv roundoff {iv_noise_lo:.2e})", file=sys.stderr)
        print(f"Certified UB (16d ceil):  {hi_str} (iv roundoff {iv_noise_hi:.2e})", file=sys.stderr)
        print(f"Certified width: {width:.3e} (2015 record 3.12e-09 => {3.12e-9/width:.1f}x tighter!)", file=sys.stderr)

    return [lo_str, hi_str]

if __name__ == "__main__":
    interval = run_certification(R=34, dps=120, verbose=True)
    print(json.dumps({"interval": interval}))
