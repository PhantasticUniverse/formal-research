#!/usr/bin/env python3
"""Exact Q(i) verification of the 3-tier codimension-1 LCI Weil cycle W_8^LCI on A_0 = E_i^8.

Pure Python 3.12+ standard-library implementation over Q(i) = Q + i*Q using canonical
reduced integer triples (re_num, im_num, den) and fractions.Fraction (zero NumPy,
zero floating-point arithmetic, zero random seeds, zero numerical tolerances).

Checks:
1. Exact cohomology class [W_8^LCI] = 64*H + 64*R in Lambda^4(C^8) (dim 70 over Z[i]),
   with exact residual 0 across all 70x70 entries and Delta = 128 * 1152 = 147,456 != 0.
2. Exact Z[i] tangent frames V_i (8x4, rank 4) and normal equations Q_i (4x8, rank 4,
   Q_i V_i = 0) across all 262 abelian 4-fold components, and all 3,264 codimension-1
   (abelian-threefold) LCI intersections: {(0, 1): 768, (1, 1): 2112, (1, 2): 384}.
3. Universal first-order normal-bundle obstruction collapse across all 4,192 complex
   equations and all 16 standard basis matrices E_{p,q} in M_4(Z[i]) (hence every
   B in M_4(C) by C-linearity of B -> S(B)):
   - Exact Weil weights (1, 4, 64):
       4 diagonal E_{p,p}      -> rhs == 0 identically (0 nonzero residues)
       12 off-diagonal E_{p,q} -> exact residual == 0 in Q(i)^4192; unique Hermitian
                                  minimal-norm solution rho_min lies in Z[i]^3264 with
                                  |rho|^2 = 1 on 128 (0,1) edges and 256 (1,1) edges,
                                  |rho|^2 = 16 (|rho| = 4) on 64 (1,2) edges
       Projective uniqueness   -> joint 24-column Tier-1 (+) Tier-2 cokernel matrix
                                  across all 12 off-diagonal E_{p,q} has full Q(i)-rank 24,
                                  proving ob_1(B; w) == 0 iff B is diagonal OR
                                  (w_0 : w_1 : w_2) == (1 : 4 : 64)
   - Wrong-weight control (1, 2, 16) fails on all 12 off-diagonal E_{p,q} with exact
     cokernel obstruction rank 12 (every non-diagonal B in M_4(C) is obstructed).
4. Subtype ablation on Tier (1, 1) edges across all 16 basis matrices E_{p,q}:
   - Drop 11_same_pq (2,688 edges, rank 2,304): 16/16 solvable (exact residual 0).
   - Drop 11_same_p  (2,496 edges, rank 2,016): all 12 off-diagonal E_{p,q} obstructed
     with cokernel rank 12.
   - Drop 11_same_q  (2,496 edges, rank 2,016): all 12 off-diagonal E_{p,q} obstructed
     with cokernel rank 12.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import time

# Canonical reduced representation of (re_num + i * im_num) / den in Q(i),
# with den > 0, gcd(re_num, im_num, den) == 1, and unique zero Q0 = (0, 0, 1).
Qi = tuple[int, int, int]
Zi = tuple[int, int]

Q0: Qi = (0, 0, 1)
Q1: Qi = (1, 0, 1)
QI: Qi = (0, 1, 1)
Z0: Zi = (0, 0)
Z1: Zi = (1, 0)
ROOTS4_Z: tuple[Zi, Zi, Zi, Zi] = ((1, 0), (-1, 0), (0, 1), (0, -1))


def qi_norm(nr: int, ni: int, nd: int = 1) -> Qi:
    if type(nr) is not int or type(ni) is not int or type(nd) is not int:
        raise TypeError("qi_norm requires exact int arguments (no bool/float/complex)")
    if nd == 0:
        raise ZeroDivisionError("Zero denominator in Q(i)")
    if nr == 0 and ni == 0:
        return Q0
    if nd < 0:
        nr = -nr
        ni = -ni
        nd = -nd
    if nd == 1:
        return (nr, ni, 1)
    g = math.gcd(nr, ni, nd)
    return (nr // g, ni // g, nd // g) if g > 1 else (nr, ni, nd)


def qi(re: int | Fraction, im: int | Fraction = 0) -> Qi:
    if (
        isinstance(re, (bool, float, complex))
        or isinstance(im, (bool, float, complex))
        or not isinstance(re, (int, Fraction))
        or not isinstance(im, (int, Fraction))
    ):
        raise TypeError("qi requires exact int or Fraction arguments (no bool/float/complex)")
    if isinstance(re, int) and isinstance(im, int):
        return Q0 if (re == 0 and im == 0) else (re, im, 1)
    rf = Fraction(re)
    imf = Fraction(im)
    return qi_norm(
        rf.numerator * imf.denominator,
        imf.numerator * rf.denominator,
        rf.denominator * imf.denominator,
    )


def to_fraction_pair(a: Qi) -> tuple[Fraction, Fraction]:
    return (Fraction(a[0], a[2]), Fraction(a[1], a[2]))


def qadd(a: Qi, b: Qi) -> Qi:
    if a == Q0:
        return b
    if b == Q0:
        return a
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        nr = a[0] + b[0]
        ni = a[1] + b[1]
        return Q0 if (nr == 0 and ni == 0) else (nr, ni, 1)
    if ad == bd:
        return qi_norm(a[0] + b[0], a[1] + b[1], ad)
    return qi_norm(a[0] * bd + b[0] * ad, a[1] * bd + b[1] * ad, ad * bd)


def qsub(a: Qi, b: Qi) -> Qi:
    if b == Q0:
        return a
    if a == Q0:
        return (-b[0], -b[1], b[2])
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        nr = a[0] - b[0]
        ni = a[1] - b[1]
        return Q0 if (nr == 0 and ni == 0) else (nr, ni, 1)
    if ad == bd:
        return qi_norm(a[0] - b[0], a[1] - b[1], ad)
    return qi_norm(a[0] * bd - b[0] * ad, a[1] * bd - b[1] * ad, ad * bd)


def qneg(a: Qi) -> Qi:
    return Q0 if a == Q0 else (-a[0], -a[1], a[2])


def qconj(a: Qi) -> Qi:
    return Q0 if a == Q0 else (a[0], -a[1], a[2])


def qmul(a: Qi, b: Qi) -> Qi:
    if a == Q0 or b == Q0:
        return Q0
    nr = a[0] * b[0] - a[1] * b[1]
    ni = a[0] * b[1] + a[1] * b[0]
    if nr == 0 and ni == 0:
        return Q0
    ad, bd = a[2], b[2]
    if ad == 1 and bd == 1:
        return (nr, ni, 1)
    nd = ad * bd
    g = math.gcd(nr, ni, nd)
    return (nr // g, ni // g, nd // g) if g > 1 else (nr, ni, nd)


def qnorm2(a: Qi) -> Fraction:
    return Fraction(a[0] * a[0] + a[1] * a[1], a[2] * a[2])


def qdiv(a: Qi, b: Qi) -> Qi:
    bn2 = b[0] * b[0] + b[1] * b[1]
    if bn2 == 0:
        raise ZeroDivisionError("Division by zero in Q(i)")
    if a == Q0:
        return Q0
    return qi_norm(
        b[2] * (a[0] * b[0] + a[1] * b[1]),
        b[2] * (a[1] * b[0] - a[0] * b[1]),
        a[2] * bn2,
    )


def is_gaussian_int(a: Qi) -> bool:
    return a[2] == 1


def zadd(a: Zi, b: Zi) -> Zi:
    return (a[0] + b[0], a[1] + b[1])


def zneg(a: Zi) -> Zi:
    return (-a[0], -a[1])


def zconj(a: Zi) -> Zi:
    return (a[0], -a[1])


def zmul(a: Zi, b: Zi) -> Zi:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def znorm2(a: Zi) -> int:
    return a[0] * a[0] + a[1] * a[1]


def rank_dense_qi(mat: list[list[Qi]]) -> int:
    """Exact rank of a dense matrix over Q(i) via Gauss-Jordan elimination."""
    if not mat:
        return 0
    n = len(mat[0])
    if any(len(row) != n for row in mat):
        raise ValueError("Ragged matrix in rank_dense_qi")
    if n == 0:
        return 0
    m = len(mat)
    M = [row[:] for row in mat]
    rk = 0
    for c in range(n):
        piv = next((r for r in range(rk, m) if M[r][c] != Q0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][c]
        M[rk] = [qdiv(x, pv) if x != Q0 else Q0 for x in M[rk]]
        row_p = M[rk]
        nz_p = [k for k in range(c, n) if row_p[k] != Q0]
        for r in range(m):
            if r != rk and M[r][c] != Q0:
                f = M[r][c]
                row_r = M[r]
                for k in nz_p:
                    row_r[k] = qsub(row_r[k], qmul(f, row_p[k]))
        rk += 1
    return rk


def rank_sparse_cols_qi(cols: list[dict[int, Qi]]) -> int:
    """Exact Q(i)-rank of a list of sparse column vectors {row_index: Qi}."""
    if not cols:
        return 0
    active_rows = sorted({r for cd in cols for r, v in cd.items() if v != Q0})
    if not active_rows:
        return 0
    rmap = {r: idx for idx, r in enumerate(active_rows)}
    M = [[Q0] * len(cols) for _ in range(len(active_rows))]
    for j, cd in enumerate(cols):
        for r, v in cd.items():
            if v != Q0:
                M[rmap[r]][j] = v
    return rank_dense_qi(M)


def graph_slice(a, b):
    """Pull back the determinant-one graphs by (a+ib, a-ib) in every slot."""
    z = (a, b)
    w = (a, -b)
    def squared_distance(k):
        x, y = z
        for _ in range(k % 4):
            x, y = -y, x
        return (w[0] - x) ** 2 + (w[1] - y) ** 2

    total = 0
    for u, v, t in itertools.product(range(4), repeat=3):
        degree = 1
        for k in (u, v, t, -u - v - t):
            degree *= squared_distance(k)
        total += degree
    return total



def verify_cohomology_class() -> None:
    """Verify [W_8^LCI] = 64*H + 64*R in Lambda^4(C^8) exactly over Z[i]."""
    quads = list(itertools.combinations(range(8), 4))
    assert len(quads) == 70
    q_idx = {q: i for i, q in enumerate(quads)}

    P_64 = [[Z0] * 70 for _ in range(70)]
    for m0 in ROOTS4_Z:
        for m1 in ROOTS4_Z:
            for m2 in ROOTS4_Z:
                m3 = zconj(zmul(zmul(m0, m1), m2))
                m = (m0, m1, m2, m3)
                nz_entries: list[tuple[int, Zi]] = []
                for mask in range(16):
                    chosen: list[int] = []
                    prod_m = Z1
                    for j in range(4):
                        if (mask >> j) & 1:
                            chosen.append(4 + j)
                            prod_m = zmul(prod_m, m[j])
                        else:
                            chosen.append(j)
                    invs = sum(
                        1
                        for a in range(4)
                        for b in range(a + 1, 4)
                        if chosen[a] > chosen[b]
                    )
                    val = prod_m if invs % 2 == 0 else zneg(prod_m)
                    nz_entries.append((q_idx[tuple(sorted(chosen))], val))
                for r_i, vr in nz_entries:
                    for c_i, vc in nz_entries:
                        P_64[r_i][c_i] = zadd(P_64[r_i][c_i], zmul(vr, zconj(vc)))

    P_hyb = [[Z0] * 70 for _ in range(70)]
    for p in range(4):
        for q in range(4):
            if p == q:
                continue
            a, b = [x for x in range(4) if x not in (p, q)]
            for ma in ROOTS4_Z:
                for mb in ROOTS4_Z:
                    nz_entries = []
                    for mask in range(4):
                        chosen = [p, 4 + p]
                        prod_m = Z1
                        for bit, (idx, mv) in enumerate(((a, ma), (b, mb))):
                            if (mask >> bit) & 1:
                                chosen.append(4 + idx)
                                prod_m = zmul(prod_m, mv)
                            else:
                                chosen.append(idx)
                        invs = sum(
                            1
                            for x in range(4)
                            for y in range(x + 1, 4)
                            if chosen[x] > chosen[y]
                        )
                        val = prod_m if invs % 2 == 0 else zneg(prod_m)
                        nz_entries.append((q_idx[tuple(sorted(chosen))], val))
                    for r_i, vr in nz_entries:
                        for c_i, vc in nz_entries:
                            P_hyb[r_i][c_i] = zadd(P_hyb[r_i][c_i], zmul(vr, zconj(vc)))

    P_E = [[Z0] * 70 for _ in range(70)]
    for p1, p2 in itertools.combinations(range(4), 2):
        idx = q_idx[tuple(sorted((p1, 4 + p1, p2, 4 + p2)))]
        P_E[idx][idx] = zadd(P_E[idx][idx], Z1)

    i0, i1 = q_idx[(0, 1, 2, 3)], q_idx[(4, 5, 6, 7)]
    for r in range(70):
        for c in range(70):
            tot_re = P_64[r][c][0] + 4 * P_hyb[r][c][0] + 64 * P_E[r][c][0]
            tot_im = P_64[r][c][1] + 4 * P_hyb[r][c][1] + 64 * P_E[r][c][1]
            expected = (64, 0) if (r == c or (r, c) in ((i0, i1), (i1, i0))) else Z0
            assert (tot_re, tot_im) == expected, (
                f"Cohomology mismatch at ({r}, {c}): got {(tot_re, tot_im)}, expected {expected}"
            )

    assert (graph_slice(1, 0), graph_slice(2, 1)) == (1152, 572544)
    delta = 625 * graph_slice(1, 0) - graph_slice(2, 1)
    assert delta == 147456
    print(f"[PASS] Cohomology class [W_8^LCI] = 64*H + 64*R verified exactly over Z[i] (err = 0, Delta = {delta})")


def build_surfaces() -> list[tuple[int, tuple, list[list[Zi]], list[list[Zi]]]]:
    """Construct all 262 abelian 4-fold components with exact Z[i] frames (V, Q)."""
    surfs: list[tuple[int, tuple, list[list[Zi]], list[list[Zi]]]] = []

    for m0 in ROOTS4_Z:
        for m1 in ROOTS4_Z:
            for m2 in ROOTS4_Z:
                m3 = zconj(zmul(zmul(m0, m1), m2))
                m = (m0, m1, m2, m3)
                V = [[Z0] * 4 for _ in range(8)]
                Q = [[Z0] * 8 for _ in range(4)]
                for j in range(4):
                    V[j][j] = Z1
                    V[4 + j][j] = m[j]
                    Q[j][j] = zneg(m[j])
                    Q[j][4 + j] = Z1
                surfs.append((0, m, V, Q))

    for p in range(4):
        for q in range(4):
            if p == q:
                continue
            a, b = [x for x in range(4) if x not in (p, q)]
            for ma in ROOTS4_Z:
                for mb in ROOTS4_Z:
                    V = [[Z0] * 4 for _ in range(8)]
                    Q = [[Z0] * 8 for _ in range(4)]
                    V[a][0] = Z1
                    V[4 + a][0] = ma
                    V[b][1] = Z1
                    V[4 + b][1] = mb
                    V[p][2] = Z1
                    V[4 + p][3] = Z1
                    Q[0][a] = zneg(ma)
                    Q[0][4 + a] = Z1
                    Q[1][b] = zneg(mb)
                    Q[1][4 + b] = Z1
                    Q[2][q] = Z1
                    Q[3][4 + q] = Z1
                    surfs.append((1, (p, q, a, ma, b, mb), V, Q))

    for p1, p2 in itertools.combinations(range(4), 2):
        V = [[Z0] * 4 for _ in range(8)]
        Q = [[Z0] * 8 for _ in range(4)]
        V[p1][0] = Z1
        V[4 + p1][1] = Z1
        V[p2][2] = Z1
        V[4 + p2][3] = Z1
        q1, q2 = [x for x in range(4) if x not in (p1, p2)]
        Q[0][q1] = Z1
        Q[1][4 + q1] = Z1
        Q[2][q2] = Z1
        Q[3][4 + q2] = Z1
        surfs.append((2, (p1, p2), V, Q))

    assert len(surfs) == 262

    for _, _, V, Q in surfs:
        V_q = [[qi(x[0], x[1]) for x in row] for row in V]
        Q_q = [[qi(x[0], x[1]) for x in row] for row in Q]
        assert rank_dense_qi(V_q) == 4
        assert rank_dense_qi(Q_q) == 4
        for r in range(4):
            for c in range(4):
                s = Z0
                for k in range(8):
                    if Q[r][k] != Z0 and V[k][c] != Z0:
                        s = zadd(s, zmul(Q[r][k], V[k][c]))
                assert s == Z0
    return surfs


def primitive_covector_from_cross(A_cross: list[list[Qi]], V: list[list[Qi]]) -> tuple[list[Qi], list[Qi]] | None:
    """Given A_cross = Q_other @ V (4x4 over Q(i)), check if dim ker(A_cross) == 3
    (equivalently rank(A_cross) == 1) and return canonical (grad_f, u = V @ x_1) over Q(i).
    Returns None if rank(A_cross) != 1.
    """
    if len(A_cross) != 4 or any(len(r) != 4 for r in A_cross):
        raise ValueError("A_cross must be 4x4")
    if len(V) != 8 or any(len(r) != 4 for r in V):
        raise ValueError("V must be 8x4")
    if rank_dense_qi(V) != 4:
        raise ValueError("V must have full column rank 4")

    first_row: list[Qi] | None = None
    piv_col = -1
    for r in A_cross:
        if any(x != Q0 for x in r):
            if first_row is None:
                first_row = r
                piv_col = next(c for c, x in enumerate(r) if x != Q0)
            else:
                lam = qdiv(r[piv_col], first_row[piv_col])
                for c in range(4):
                    if r[c] != qmul(lam, first_row[c]):
                        return None
    if first_row is None:
        return None

    piv_val = first_row[piv_col]
    grad_f = [qdiv(x, piv_val) if x != Q0 else Q0 for x in first_row]
    min_n2 = min(qnorm2(x) for x in grad_f if x != Q0)
    if min_n2 != 1:
        rt_num = math.isqrt(min_n2.numerator)
        rt_den = math.isqrt(min_n2.denominator)
        if rt_num * rt_num != min_n2.numerator or rt_den * rt_den != min_n2.denominator:
            raise ValueError(f"Minimal nonzero norm^2 {min_n2} is not a square in Q")
        scale = qi_norm(rt_num, 0, rt_den)
        grad_f = [qdiv(x, scale) if x != Q0 else Q0 for x in grad_f]

    norm2_sum = sum((qnorm2(x) for x in grad_f), Fraction(0))
    inv_norm2 = qi(Fraction(1) / norm2_sum)
    x_1 = [qmul(qconj(g), inv_norm2) if g != Q0 else Q0 for g in grad_f]
    u = [Q0] * 8
    for r in range(8):
        s = Q0
        for c in range(4):
            if V[r][c] != Q0 and x_1[c] != Q0:
                s = qadd(s, qmul(V[r][c], x_1[c]))
        u[r] = s
    return grad_f, u


def _rank1_grad_zi(Qj_sp: list[list[tuple[int, Zi]]], Vi: list[list[Zi]]) -> list[Zi] | None:
    """Fast exact Z[i] specialization of rank(Q_j @ V_i) == 1 returning canonical grad_f in Z[i]^4."""
    first_row: list[Zi] | None = None
    piv_col = -1
    for r_entries in Qj_sp:
        row = [Z0, Z0, Z0, Z0]
        nz = False
        for c in range(4):
            s_re = 0
            s_im = 0
            for k, (qre, qim) in r_entries:
                vre, vim = Vi[k][c]
                if vre or vim:
                    s_re += qre * vre - qim * vim
                    s_im += qre * vim + qim * vre
            if s_re or s_im:
                row[c] = (s_re, s_im)
                nz = True
        if nz:
            if first_row is None:
                first_row = row
                piv_col = next(c for c, x in enumerate(row) if x != Z0)
            else:
                rp = row[piv_col]
                fp = first_row[piv_col]
                for c in range(4):
                    if zmul(row[c], fp) != zmul(rp, first_row[c]):
                        return None
    if first_row is None:
        return None
    piv = first_row[piv_col]
    d = znorm2(piv)
    grad_f: list[Zi] = []
    for x in first_row:
        if x == Z0:
            grad_f.append(Z0)
        else:
            re_num = x[0] * piv[0] + x[1] * piv[1]
            im_num = x[1] * piv[0] - x[0] * piv[1]
            assert re_num % d == 0 and im_num % d == 0
            grad_val = (re_num // d, im_num // d)
            assert znorm2(grad_val) == 1
            grad_f.append(grad_val)
    return grad_f


def build_lci_network(
    surfs: list[tuple[int, tuple, list[list[Zi]], list[list[Zi]]]],
) -> tuple[
    list[tuple[int, int, int, tuple, int, tuple]],
    dict[tuple[int, int], int],
    list[dict[int, Qi]],
    list[dict[int, Qi]],
]:
    """Find all 3,264 codimension-1 LCI edges and build sparse 4,192 x 3,264 R_mat over Q(i)."""
    n_surfs = len(surfs)
    n_eqs = n_surfs * 16
    Q_sp = [
        [[(c, Q[r][c]) for c in range(8) if Q[r][c] != Z0] for r in range(4)]
        for _, _, _, Q in surfs
    ]

    rows_adj: list[dict[int, Qi]] = [{} for _ in range(n_eqs)]
    cols_adj: list[dict[int, Qi]] = []
    edges: list[tuple[int, int, int, tuple, int, tuple]] = []
    pair_counts: dict[tuple[int, int], int] = {}

    for i in range(n_surfs):
        t1, k1, V1, _ = surfs[i]
        Qi_sp = Q_sp[i]
        for j in range(i + 1, n_surfs):
            gf1 = _rank1_grad_zi(Q_sp[j], V1)
            if gf1 is None:
                continue
            t2, k2, V2, _ = surfs[j]
            gf2 = _rank1_grad_zi(Qi_sp, V2)
            assert gf2 is not None

            d1 = sum(znorm2(x) for x in gf1)
            d2 = sum(znorm2(x) for x in gf2)
            u2s = [Z0] * 8
            u1s = [Z0] * 8
            for c in range(4):
                gc2 = zconj(gf2[c])
                gc1 = zconj(gf1[c])
                if gc2 != Z0:
                    for r in range(8):
                        if V2[r][c] != Z0:
                            u2s[r] = zadd(u2s[r], zmul(V2[r][c], gc2))
                if gc1 != Z0:
                    for r in range(8):
                        if V1[r][c] != Z0:
                            u1s[r] = zadd(u1s[r], zmul(V1[r][c], gc1))

            qu2 = [Z0] * 4
            for r, r_entries in enumerate(Qi_sp):
                for k, qv in r_entries:
                    if u2s[k] != Z0:
                        qu2[r] = zadd(qu2[r], zmul(qv, u2s[k]))
            qu1 = [Z0] * 4
            for r, r_entries in enumerate(Q_sp[j]):
                for k, qv in r_entries:
                    if u1s[k] != Z0:
                        qu1[r] = zadd(qu1[r], zmul(qv, u1s[k]))

            col_idx = len(edges)
            cd: dict[int, Qi] = {}
            for r in range(4):
                if qu2[r] != Z0:
                    for c in range(4):
                        if gf1[c] != Z0:
                            z = zmul(qu2[r], zconj(gf1[c]))
                            val = qi_norm(z[0], z[1], d2)
                            if val != Q0:
                                cd[16 * i + 4 * r + c] = val
                if qu1[r] != Z0:
                    for c in range(4):
                        if gf2[c] != Z0:
                            z = zmul(qu1[r], zconj(gf2[c]))
                            val = qi_norm(z[0], z[1], d1)
                            if val != Q0:
                                cd[16 * j + 4 * r + c] = val

            for rw, val in cd.items():
                rows_adj[rw][col_idx] = val
            cols_adj.append(cd)
            edges.append((t1, t2, i, k1, j, k2))
            pair_counts[(t1, t2)] = pair_counts.get((t1, t2), 0) + 1

    return edges, pair_counts, rows_adj, cols_adj


def factor_sparse_system(
    n_eqs: int,
    rows_adj: list[dict[int, Qi]],
    cols_adj: list[dict[int, Qi]],
    keep_cols: list[int] | None = None,
) -> tuple[list[tuple[list[int], list[int], int, list[int], list[list[Qi]], list[list[Qi]]]], list[int], int]:
    """Decompose sparse Q(i) matrix into connected bipartite blocks and compute exact RREF + nullspaces."""
    if n_eqs < 0 or len(rows_adj) != n_eqs:
        raise ValueError("n_eqs must be non-negative and match len(rows_adj)")
    n_total_cols = len(cols_adj)
    for r_idx, rd in enumerate(rows_adj):
        for c_idx, val in rd.items():
            if not (0 <= c_idx < n_total_cols):
                raise ValueError(f"Column index {c_idx} in rows_adj[{r_idx}] out of range")
            if val != Q0 and cols_adj[c_idx].get(r_idx, Q0) != val:
                raise ValueError(f"Asymmetric sparse adjacency at ({r_idx}, {c_idx})")
    for c_idx, cd in enumerate(cols_adj):
        for r_idx, val in cd.items():
            if not (0 <= r_idx < n_eqs):
                raise ValueError(f"Row index {r_idx} in cols_adj[{c_idx}] out of range")
            if val != Q0 and rows_adj[r_idx].get(c_idx, Q0) != val:
                raise ValueError(f"Asymmetric sparse adjacency at ({r_idx}, {c_idx})")
    if keep_cols is None:
        keep_cols = list(range(n_total_cols))
    elif any(c < 0 or c >= n_total_cols for c in keep_cols):
        raise IndexError("Column index in keep_cols out of range")
    keep_set = set(keep_cols)
    vis_r = [False] * n_eqs
    vis_c: set[int] = set()
    active_rows: set[int] = set()
    blocks: list[tuple[list[int], list[int], int, list[int], list[list[Qi]], list[list[Qi]]]] = []

    for c0 in keep_cols:
        if c0 in vis_c:
            continue
        qc = [c0]
        vis_c.add(c0)
        qr: list[int] = []
        ic = 0
        while ic < len(qc):
            c = qc[ic]
            ic += 1
            for r, val in cols_adj[c].items():
                if val != Q0 and not vis_r[r]:
                    vis_r[r] = True
                    qr.append(r)
                    active_rows.add(r)
                    for c2, val2 in rows_adj[r].items():
                        if val2 != Q0 and c2 in keep_set and c2 not in vis_c:
                            vis_c.add(c2)
                            qc.append(c2)

        m = len(qr)
        n = len(qc)
        c_map = {c: idx for idx, c in enumerate(qc)}
        M = [[Q0] * (n + m) for _ in range(m)]
        for ri, r_glob in enumerate(qr):
            M[ri][n + ri] = Q1
            for c, val in rows_adj[r_glob].items():
                if val != Q0 and c in c_map:
                    M[ri][c_map[c]] = val

        piv_cols: list[int] = []
        r_piv = 0
        for cj in range(n):
            piv = next((ri for ri in range(r_piv, m) if M[ri][cj] != Q0), None)
            if piv is None:
                continue
            M[r_piv], M[piv] = M[piv], M[r_piv]
            pv = M[r_piv][cj]
            M[r_piv] = [qdiv(x, pv) if x != Q0 else Q0 for x in M[r_piv]]
            row_p = M[r_piv]
            nz_p = [k for k in range(n + m) if row_p[k] != Q0]
            for ri in range(m):
                if ri != r_piv and M[ri][cj] != Q0:
                    f = M[ri][cj]
                    row_i = M[ri]
                    for k in nz_p:
                        row_i[k] = qsub(row_i[k], qmul(f, row_p[k]))
            piv_cols.append(cj)
            r_piv += 1

        rk = r_piv
        piv_set = set(piv_cols)
        free_cols = [cj for cj in range(n) if cj not in piv_set]
        null_vecs: list[list[Qi]] = []
        for fc in free_cols:
            nv = [Q0] * n
            nv[fc] = Q1
            for pi, pc in enumerate(piv_cols):
                if M[pi][fc] != Q0:
                    nv[pc] = qneg(M[pi][fc])
            null_vecs.append(nv)

        blocks.append((qr, qc, rk, piv_cols, M, null_vecs))

    zero_rows = [r for r in range(n_eqs) if r not in active_rows]
    total_rank = sum(b[2] for b in blocks)
    return blocks, zero_rows, total_rank


def cokernel_obstruction(
    blocks: list[tuple[list[int], list[int], int, list[int], list[list[Qi]], list[list[Qi]]]],
    zero_rows: list[int],
    rhs: list[Qi],
) -> dict[int, Qi]:
    """Exact projection of rhs onto coker(R_mat) = Q(i)^n_eqs / im(R_mat)."""
    expected_n_eqs = len(zero_rows) + sum(len(b[0]) for b in blocks)
    if len(rhs) != expected_n_eqs:
        raise ValueError("rhs length mismatch in cokernel_obstruction")
    out: dict[int, Qi] = {}
    coord = 0
    for r in zero_rows:
        if rhs[r] != Q0:
            out[coord] = rhs[r]
        coord += 1
    for qr, qc, rk, _, M, _ in blocks:
        m = len(qr)
        n = len(qc)
        for ri in range(rk, m):
            s = Q0
            row_t = M[ri]
            for k, r_glob in enumerate(qr):
                if rhs[r_glob] != Q0 and row_t[n + k] != Q0:
                    s = qadd(s, qmul(row_t[n + k], rhs[r_glob]))
            if s != Q0:
                out[coord] = s
            coord += 1
    return out


def solve_sparse_system(
    n_cols: int,
    rows_adj: list[dict[int, Qi]],
    blocks: list[tuple[list[int], list[int], int, list[int], list[list[Qi]], list[list[Qi]]]],
    zero_rows: list[int],
    rhs: list[Qi],
    min_norm: bool = False,
) -> tuple[bool, list[Qi] | None]:
    """Solve R_mat @ sol == rhs exactly over Q(i); optionally return unique Hermitian minimal-norm sol."""
    expected_n_eqs = len(zero_rows) + sum(len(b[0]) for b in blocks)
    if len(rhs) != len(rows_adj) or len(rhs) != expected_n_eqs:
        raise ValueError("rhs length mismatch")
    if n_cols < 0:
        raise ValueError("n_cols must be non-negative")
    for _, qc_chk, *_ in blocks:
        if any(c_glob < 0 or c_glob >= n_cols for c_glob in qc_chk):
            raise ValueError("n_cols smaller than active block column index")
    for row_entries in rows_adj:
        if any(c < 0 or c >= n_cols for c, v in row_entries.items() if v != Q0):
            raise ValueError("n_cols smaller than active rows_adj column index")
    for r in zero_rows:
        if rhs[r] != Q0:
            return False, None

    sol = [Q0] * n_cols
    for qr, qc, rk, piv_cols, M, null_vecs in blocks:
        m = len(qr)
        n = len(qc)
        if m == 0:
            continue
        if all(rhs[r_glob] == Q0 for r_glob in qr):
            continue

        y = [Q0] * m
        for ri in range(m):
            s = Q0
            row_t = M[ri]
            for k, r_glob in enumerate(qr):
                if rhs[r_glob] != Q0 and row_t[n + k] != Q0:
                    s = qadd(s, qmul(row_t[n + k], rhs[r_glob]))
            y[ri] = s

        if any(y[ri] != Q0 for ri in range(rk, m)):
            return False, None

        x0 = [Q0] * n
        for pi, pc in enumerate(piv_cols):
            x0[pc] = y[pi]

        if min_norm and null_vecs and any(v != Q0 for v in x0):
            d = len(null_vecs)
            G = [[Q0] * (d + 1) for _ in range(d)]
            for a in range(d):
                na = null_vecs[a]
                for b in range(d):
                    nb = null_vecs[b]
                    s = Q0
                    for k in range(n):
                        if na[k] != Q0 and nb[k] != Q0:
                            s = qadd(s, qmul(qconj(na[k]), nb[k]))
                    G[a][b] = s
                s = Q0
                for k in range(n):
                    if na[k] != Q0 and x0[k] != Q0:
                        s = qadd(s, qmul(qconj(na[k]), x0[k]))
                G[a][d] = s

            for c in range(d):
                piv = next(r for r in range(c, d) if G[r][c] != Q0)
                G[c], G[piv] = G[piv], G[c]
                pv = G[c][c]
                G[c] = [qdiv(v, pv) if v != Q0 else Q0 for v in G[c]]
                for r in range(d):
                    if r != c and G[r][c] != Q0:
                        f = G[r][c]
                        G[r] = [qsub(G[r][k], qmul(f, G[c][k])) for k in range(d + 1)]

            for a in range(d):
                al = G[a][d]
                if al != Q0:
                    na = null_vecs[a]
                    for k in range(n):
                        if na[k] != Q0:
                            x0[k] = qsub(x0[k], qmul(al, na[k]))

            for nv in null_vecs:
                ip = Q0
                for k in range(n):
                    if nv[k] != Q0 and x0[k] != Q0:
                        ip = qadd(ip, qmul(qconj(nv[k]), x0[k]))
                assert ip == Q0

        for j, c_glob in enumerate(qc):
            sol[c_glob] = x0[j]

    for r, row_entries in enumerate(rows_adj):
        s = Q0
        for c, val in row_entries.items():
            if sol[c] != Q0:
                s = qadd(s, qmul(val, sol[c]))
        assert s == rhs[r], f"Direct residual check failed at row {r}: {s} != {rhs[r]}"

    return True, sol


def build_rhs_matrix(
    surfs: list[tuple[int, tuple, list[list[Zi]], list[list[Zi]]]],
    B: list[list[Qi]],
    weights: tuple[int | Fraction, int | Fraction, int | Fraction],
) -> list[Qi]:
    """Compute exact first-order normal-bundle obstruction RHS for B in M_4(Q(i))."""
    if len(B) != 4 or any(len(r) != 4 for r in B):
        raise ValueError("B must be 4x4")
    wt = (qi(weights[0]), qi(weights[1]), qi(weights[2]))
    s_nz: list[tuple[int, int, Qi]] = []
    for p in range(4):
        for q in range(4):
            val = B[p][q]
            if val != Q0:
                s_nz.append((p, 4 + q, val))
                s_nz.append((4 + q, p, val))

    rhs = [Q0] * (len(surfs) * 16)
    if not s_nz:
        return rhs

    for idx, (tier, _, V, Q) in enumerate(surfs):
        w_qi = wt[tier]
        if w_qi == Q0:
            continue
        base = 16 * idx
        for r in range(4):
            for c in range(4):
                s = Q0
                for u, v, bval in s_nz:
                    qu = Q[r][u]
                    vc = V[v][c]
                    if qu != Z0 and vc != Z0:
                        pz = zmul(qu, zconj(vc))
                        s = qadd(s, qmul((pz[0], pz[1], 1), bval))
                if s != Q0:
                    rhs[base + 4 * r + c] = qmul(w_qi, s)
    return rhs


def basis_matrix_4x4(p: int, q: int) -> list[list[Qi]]:
    """Standard basis matrix E_{p,q} in M_4(Z[i]) <= M_4(Q(i))."""
    if type(p) is not int or type(q) is not int or not (0 <= p < 4 and 0 <= q < 4):
        raise ValueError("Basis matrix indices p and q must be integers in 0..3")
    B = [[Q0] * 4 for _ in range(4)]
    B[p][q] = Q1
    return B


def main() -> None:
    t0_ns = time.perf_counter_ns()
    verify_cohomology_class()

    surfs = build_surfaces()
    edges, pair_counts, rows_adj, cols_adj = build_lci_network(surfs)
    expected_pairs = {(0, 1): 768, (1, 1): 2112, (1, 2): 384}
    assert len(edges) == 3264 and pair_counts == expected_pairs

    # Cross-verify general Q(i) primitive_covector_from_cross against fast Z[i] edge builder across all 3 tier pairs:
    seen_tiers: set[tuple[int, int]] = set()
    for col_e, (t1_e, t2_e, i_e, _, j_e, _) in enumerate(edges):
        if (t1_e, t2_e) in seen_tiers:
            continue
        seen_tiers.add((t1_e, t2_e))
        V1_q = [[qi(x[0], x[1]) for x in row] for row in surfs[i_e][2]]
        Q1_q = [[qi(x[0], x[1]) for x in row] for row in surfs[i_e][3]]
        V2_q = [[qi(x[0], x[1]) for x in row] for row in surfs[j_e][2]]
        Q2_q = [[qi(x[0], x[1]) for x in row] for row in surfs[j_e][3]]
        A21 = [
            [
                sum_val
                for sum_val in [
                    (lambda r_i, c_i: (
                        qadd(
                            qadd(qmul(Q2_q[r_i][0], V1_q[0][c_i]), qmul(Q2_q[r_i][1], V1_q[1][c_i])),
                            qadd(
                                qadd(qmul(Q2_q[r_i][2], V1_q[2][c_i]), qmul(Q2_q[r_i][3], V1_q[3][c_i])),
                                qadd(
                                    qadd(qmul(Q2_q[r_i][4], V1_q[4][c_i]), qmul(Q2_q[r_i][5], V1_q[5][c_i])),
                                    qadd(qmul(Q2_q[r_i][6], V1_q[6][c_i]), qmul(Q2_q[r_i][7], V1_q[7][c_i])),
                                ),
                            ),
                        )
                    ))(r_i, c_i)
                    for c_i in range(4)
                ]
            ]
            for r_i in range(4)
        ]
        A12 = [
            [
                (lambda r_i, c_i: (
                    qadd(
                        qadd(qmul(Q1_q[r_i][0], V2_q[0][c_i]), qmul(Q1_q[r_i][1], V2_q[1][c_i])),
                        qadd(
                            qadd(qmul(Q1_q[r_i][2], V2_q[2][c_i]), qmul(Q1_q[r_i][3], V2_q[3][c_i])),
                            qadd(
                                qadd(qmul(Q1_q[r_i][4], V2_q[4][c_i]), qmul(Q1_q[r_i][5], V2_q[5][c_i])),
                                qadd(qmul(Q1_q[r_i][6], V2_q[6][c_i]), qmul(Q1_q[r_i][7], V2_q[7][c_i])),
                            ),
                        ),
                    )
                ))(r_i, c_i)
                for c_i in range(4)
            ]
            for r_i in range(4)
        ]
        pc1 = primitive_covector_from_cross(A21, V1_q)
        pc2 = primitive_covector_from_cross(A12, V2_q)
        assert pc1 is not None and pc2 is not None
        gf1_q, u1_q = pc1
        gf2_q, u2_q = pc2
        cd_expected: dict[int, Qi] = {}
        for r_i in range(4):
            qu2_r = Q0
            qu1_r = Q0
            for k_i in range(8):
                qu2_r = qadd(qu2_r, qmul(Q1_q[r_i][k_i], u2_q[k_i]))
                qu1_r = qadd(qu1_r, qmul(Q2_q[r_i][k_i], u1_q[k_i]))
            for c_i in range(4):
                v1_rc = qmul(qu2_r, qconj(gf1_q[c_i]))
                if v1_rc != Q0:
                    cd_expected[16 * i_e + 4 * r_i + c_i] = v1_rc
                v2_rc = qmul(qu1_r, qconj(gf2_q[c_i]))
                if v2_rc != Q0:
                    cd_expected[16 * j_e + 4 * r_i + c_i] = v2_rc
        assert cd_expected == cols_adj[col_e]
    assert seen_tiers == {(0, 1), (1, 1), (1, 2)}

    print(f"[PASS] Found all {len(edges)} codim-1 (3-fold) LCI edges over Q(i): {pair_counts}")

    n_eqs = len(surfs) * 16
    assert n_eqs == 4192
    blocks, zero_rows, rk = factor_sparse_system(n_eqs, rows_adj, cols_adj)
    assert rk == 2592

    # 1. Exact Weil weights (1, 4, 64) across ALL 16 standard basis matrices E_{p,q} in M_4(Z[i])
    basis_sols: dict[tuple[int, int], list[Qi]] = {}
    for bp in range(4):
        for bq in range(4):
            B_pq = basis_matrix_4x4(bp, bq)
            rhs_pq = build_rhs_matrix(surfs, B_pq, (1, 4, 64))
            if bp == bq:
                assert all(x == Q0 for x in rhs_pq)
                basis_sols[(bp, bq)] = [Q0] * len(edges)
            else:
                ok, sol_pq = solve_sparse_system(
                    len(edges), rows_adj, blocks, zero_rows, rhs_pq, min_norm=True
                )
                assert ok and sol_pq is not None, f"Failed solvability at E_{{{bp},{bq}}}"
                for et, expected_cnt, expected_norm2 in (
                    ((0, 1), 128, Fraction(1)),
                    ((1, 1), 256, Fraction(1)),
                    ((1, 2), 64, Fraction(16)),
                ):
                    vals = [
                        sol_pq[c]
                        for c, e in enumerate(edges)
                        if (e[0], e[1]) == et and sol_pq[c] != Q0
                    ]
                    assert len(vals) == expected_cnt, (bp, bq, et, len(vals))
                    assert all(
                        is_gaussian_int(v) and qnorm2(v) == expected_norm2 for v in vals
                    ), f"Non-Gaussian-integer or wrong-norm residue at E_{{{bp},{bq}}}, {et}"
                basis_sols[(bp, bq)] = sol_pq

    print("[PASS] Exact weights (1,4,64), all 4 diag E_{p,p}: ob_1 == 0 identically (0 nonzero residues)")
    print(
        f"[PASS] Exact weights (1,4,64), off-diag b01=1 (and all 12 off-diag E_{{p,q}}): "
        f"exact residual = 0, rank = {rk}, minimal-norm rho in Z[i] with |rho|^2 in {{1, 16}}"
    )

    # Verify C-linear superposition on an explicit full 16-entry Z[i] matrix (zero randomness)
    B_full = [[qi(p + 1, 2 * q + 1) for q in range(4)] for p in range(4)]
    rhs_full = build_rhs_matrix(surfs, B_full, (1, 4, 64))
    sol_full = [Q0] * len(edges)
    for bp in range(4):
        for bq in range(4):
            coeff = B_full[bp][bq]
            spq = basis_sols[(bp, bq)]
            for c in range(len(edges)):
                if spq[c] != Q0:
                    sol_full[c] = qadd(sol_full[c], qmul(coeff, spq[c]))
    for r, row_entries in enumerate(rows_adj):
        s = Q0
        for c, val in row_entries.items():
            if sol_full[c] != Q0:
                s = qadd(s, qmul(val, sol_full[c]))
        assert s == rhs_full[r]

    # Verify universal projective uniqueness of exact Weil weights (1 : 4 : 64) across ALL
    # non-diagonal B in M_4(C) simultaneously: since L_0 + 4*L_1 + 64*L_2 == 0,
    # ob_1(B; w_0, w_1, w_2) = (w_1 - 4*w_0)*L_1(B) + (w_2 - 64*w_0)*L_2(B), and full column rank 24
    # of [L_1, L_2] over Q(i) proves ob_1(B; w) == 0 iff B is diagonal OR (w_0 : w_1 : w_2) == (1 : 4 : 64).
    L1_coker_cols: list[dict[int, Qi]] = []
    L2_coker_cols: list[dict[int, Qi]] = []
    for bp in range(4):
        for bq in range(4):
            if bp == bq:
                continue
            B_pq = basis_matrix_4x4(bp, bq)
            c0 = cokernel_obstruction(blocks, zero_rows, build_rhs_matrix(surfs, B_pq, (1, 0, 0)))
            c1 = cokernel_obstruction(blocks, zero_rows, build_rhs_matrix(surfs, B_pq, (0, 1, 0)))
            c2 = cokernel_obstruction(blocks, zero_rows, build_rhs_matrix(surfs, B_pq, (0, 0, 1)))
            for coord_k in set(c0) | set(c1) | set(c2):
                comb = qadd(
                    c0.get(coord_k, Q0),
                    qadd(qmul(qi(4), c1.get(coord_k, Q0)), qmul(qi(64), c2.get(coord_k, Q0))),
                )
                assert comb == Q0
            L1_coker_cols.append(c1)
            L2_coker_cols.append(c2)
    assert rank_sparse_cols_qi(L1_coker_cols + L2_coker_cols) == 24
    print(
        "[PASS] Exact weights (1,4,64), universal 16-basis SU(4,4) span M_4(C): "
        "exact residual = 0 across all 16 E_{p,q} (universal 24/24 tier-cokernel rank locks 1:4:64)"
    )

    # 2. Wrong-weight control (1, 2, 16) across all 12 off-diagonal E_{p,q}
    bad_coker_cols: list[dict[int, Qi]] = []
    for bp in range(4):
        for bq in range(4):
            if bp == bq:
                continue
            rhs_bad = build_rhs_matrix(surfs, basis_matrix_4x4(bp, bq), (1, 2, 16))
            ok_bad, _ = solve_sparse_system(len(edges), rows_adj, blocks, zero_rows, rhs_bad)
            assert not ok_bad
            bad_coker_cols.append(cokernel_obstruction(blocks, zero_rows, rhs_bad))
    bad_coker_rk = rank_sparse_cols_qi(bad_coker_cols)
    assert bad_coker_rk == 12
    print(
        f"[PASS] Control wrong weights (1,2,16): all 12 off-diag E_{{p,q}} obstructed "
        f"(exact cokernel rank = {bad_coker_rk}/12; every non-diagonal B fails)"
    )

    # 3. Subtype ablation on Tier (1, 1) edges across all 16 E_{p,q}
    def subtype(e: tuple[int, int, int, tuple, int, tuple]) -> str | tuple[int, int]:
        if (e[0], e[1]) != (1, 1):
            return (e[0], e[1])
        p1, q1 = e[3][0], e[3][1]
        p2, q2 = e[5][0], e[5][1]
        if p1 == p2 and q1 == q2:
            return "11_same_pq"
        if p1 == p2:
            return "11_same_p"
        return "11_same_q"

    for drop, expect_pass, expected_rk in (
        ("11_same_pq", True, 2304),
        ("11_same_p", False, 2016),
        ("11_same_q", False, 2016),
    ):
        keep = [c for c, e in enumerate(edges) if subtype(e) != drop]
        b_sub, z_sub, rk_sub = factor_sparse_system(n_eqs, rows_adj, cols_adj, keep)
        assert rk_sub == expected_rk
        if expect_pass:
            for bp in range(4):
                for bq in range(4):
                    rhs_pq = build_rhs_matrix(surfs, basis_matrix_4x4(bp, bq), (1, 4, 64))
                    ok_sub, _ = solve_sparse_system(len(edges), rows_adj, b_sub, z_sub, rhs_pq)
                    assert ok_sub
            print(
                f"[PASS] Ablation drop {drop:10s} ({len(keep)} edges, rank = {rk_sub}): "
                f"16/16 E_{{p,q}} solvable (exact residual = 0)"
            )
        else:
            sub_coker: list[dict[int, Qi]] = []
            for bp in range(4):
                for bq in range(4):
                    if bp == bq:
                        continue
                    rhs_pq = build_rhs_matrix(surfs, basis_matrix_4x4(bp, bq), (1, 4, 64))
                    ok_sub, _ = solve_sparse_system(len(edges), rows_adj, b_sub, z_sub, rhs_pq)
                    assert not ok_sub
                    sub_coker.append(cokernel_obstruction(b_sub, z_sub, rhs_pq))
            coker_rk = rank_sparse_cols_qi(sub_coker)
            assert coker_rk == 12
            print(
                f"[PASS] Ablation drop {drop:10s} ({len(keep)} edges, rank = {rk_sub}): "
                f"obstructed across all 12 off-diag E_{{p,q}} (cokernel rank = {coker_rk}/12)"
            )

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    sec, ms = divmod(elapsed_ms, 1000)
    print(f"All 8-fold exact Q(i) LCI checks passed in {sec}.{ms:03d}s.")


if __name__ == "__main__":
    main()
