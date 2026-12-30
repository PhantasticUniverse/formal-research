#!/usr/bin/env python3
"""Standalone deterministic verification script for:
"Higher-Order Gauss-Manin Prolongation, Universal Apolarity Vector-Bundle
 Obstructions, and Second-Order Kuranishi Cones on Hypersurface Fourfolds"

Run with:
    PYTHONDONTWRITEBYTECODE=1 python3 track4_verify_all.py

Independently replays and verifies every exact Jacobian-ring dimension,
Macaulay duality threshold across degrees d = 3..7, PGL_6 calibration of
the 2nd-order Gauss-Manin/Kuranishi obstruction Ob_2, the Fermat K3 P_1 === 0
counterexample, the naive rigid-Z over-constraint on a plane, and the exact
2nd-order obstructed-locus separation for a*[Pi_1] + b*[Pi_2] in Sections 2-4
using exact rational arithmetic (Python standard library only).
"""

from fractions import Fraction


def jacobian_ring_dims(N, d, max_deg):
    base = [1] * (d - 1)
    res = [1]
    for _ in range(N + 1):
        nxt = [0] * (len(res) + len(base) - 1)
        for i, a in enumerate(res):
            for j, b in enumerate(base):
                nxt[i + j] += a * b
        res = nxt
    return [res[k] if k < len(res) else 0 for k in range(max_deg + 1)]


def monomials(n_vars, deg):
    if n_vars == 1:
        return [(deg,)]
    out = []
    for k in range(deg + 1):
        for rest in monomials(n_vars - 1, deg - k):
            out.append((k,) + rest)
    return out


def rg_monomials(deg):
    return [m for m in monomials(6, deg) if max(m) <= 2]


def poly_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(m1[i] + m2[i] for i in range(6))
            v = out.get(m, Fraction(0)) + c1 * c2
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return out


def poly_add(p, q, scale=Fraction(1)):
    out = dict(p)
    for m, c in q.items():
        v = out.get(m, Fraction(0)) + scale * c
        if v:
            out[m] = v
        else:
            out.pop(m, None)
    return out


def poly_diff(p, var):
    out = {}
    for m, c in p.items():
        e = m[var]
        if e > 0:
            nm = m[:var] + (e - 1,) + m[var + 1:]
            out[nm] = c * e
    return out


def reduce_mod_J(p, signs):
    rem = {}
    A = [{} for _ in range(6)]
    for m, c in p.items():
        piv = next((i for i in range(6) if m[i] >= 3), None)
        if piv is None:
            rem[m] = rem.get(m, Fraction(0)) + c
        else:
            nm = m[:piv] + (m[piv] - 3,) + m[piv + 1:]
            coeff = c / Fraction(4 * signs[piv])
            A[piv][nm] = A[piv].get(nm, Fraction(0)) + coeff
    return {m: c for m, c in rem.items() if c != 0}, A


def div_vec(A):
    out = {}
    for i in range(6):
        out = poly_add(out, poly_diff(A[i], i))
    return out


def grad_dot(H, A):
    out = {}
    for i in range(6):
        out = poly_add(out, poly_mul(poly_diff(H, i), A[i]))
    return out


def sparse_rank_and_nullspace(cols, basis_rows):
    row_idx = {m: i for i, m in enumerate(basis_rows)}
    pivots = {}
    nulls = []
    for j, col in enumerate(cols):
        v = {row_idx[m]: c for m, c in col.items() if c != 0 and m in row_idx}
        combo = {j: Fraction(1)}
        while v:
            p = min(v.keys())
            if p not in pivots:
                inv = Fraction(1) / v[p]
                pivots[p] = (
                    {k: val * inv for k, val in v.items()},
                    {k: val * inv for k, val in combo.items()},
                )
                break
            pv, pc = pivots[p]
            f = v[p]
            for k, val in pv.items():
                nv = v.get(k, Fraction(0)) - f * val
                if nv:
                    v[k] = nv
                else:
                    v.pop(k, None)
            for k, val in pc.items():
                nc = combo.get(k, Fraction(0)) - f * val
                if nc:
                    combo[k] = nc
                else:
                    combo.pop(k, None)
        else:
            nulls.append(combo)
    return len(pivots), nulls


def jacobian_det_6(polys):
    J = [[poly_diff(polys[r], c) for c in range(6)] for r in range(6)]
    memo = {}

    def det_sub(row, col_mask):
        if row == 6:
            return {(0, 0, 0, 0, 0, 0): Fraction(1)}
        key = (row, col_mask)
        if key in memo:
            return memo[key]
        out = {}
        sgn = 1
        for c in range(6):
            if not (col_mask & (1 << c)):
                if J[row][c]:
                    sub = det_sub(row + 1, col_mask | (1 << c))
                    if sub:
                        out = poly_add(out, poly_mul(J[row][c], sub), Fraction(sgn))
                sgn = -sgn
        memo[key] = out
        return out

    return det_sub(0, 0)


def main():
    # Section 2: All-degree Macaulay vector-bundle thresholds on smooth fourfolds X_d subset P^5 (d = 3..7)
    expected_thresholds = {
        3: (6,  3, 2,  15,   20),
        4: (12, 6, 5, 126,  141),
        5: (18, 9, 8, 546,  580),
        6: (24,12,11,1686, 1751),
        7: (30,15,14,4221, 4332),
    }
    for d, (soc, s2, p_vb, dim_pvb, dim_s2) in expected_thresholds.items():
        R = jacobian_ring_dims(5, d, soc + 2)
        assert soc == 6 * (d - 2)
        assert s2 == 3 * d - 6
        assert p_vb == s2 - 1
        assert R[soc] == 1 and R[soc + 1] == 0
        assert R[soc - 1] == 6  # Macaulay dual of R_G(1) (dim 6)
        assert R[p_vb] == dim_pvb
        assert R[s2] == dim_s2
    print("[OK] Section 2: All-degree Macaulay duality & vector-bundle thresholds verified for X_d subset P^5 (d = 3..7).")

    # Setup Fermat-type quartic fourfold G = x0^4 - x1^4 + x2^4 - x3^4 + x4^4 - x5^4
    signs = [1, -1, 1, -1, 1, -1]
    B1, B4, B5, B6, B7, B10, B11, B12 = [rg_monomials(k) for k in (1, 4, 5, 6, 7, 10, 11, 12)]
    assert (len(B1), len(B4), len(B5), len(B6), len(B10), len(B11), len(B12)) == (6, 90, 126, 141, 21, 6, 1)

    def var(i):
        t = [0] * 6
        t[i] = 1
        return {tuple(t): Fraction(1)}

    x = [var(i) for i in range(6)]
    def p_add(a, b, s=1): return poly_add(a, b, Fraction(s))
    def p_pow(a, k):
        r = {(0, 0, 0, 0, 0, 0): Fraction(1)}
        for _ in range(k):
            r = poly_mul(r, a)
        return r
    def sum3(u, v):
        return p_add(p_add(p_pow(u, 3), poly_mul(p_pow(u, 2), v)),
                     p_add(poly_mul(u, p_pow(v, 2)), p_pow(v, 3)))
    def alt3(u, v):
        return p_add(p_add(p_pow(u, 3), poly_mul(p_pow(u, 2), v), -1),
                     p_add(poly_mul(u, p_pow(v, 2)), p_pow(v, 3), -1))

    Pi1 = reduce_mod_J(jacobian_det_6([
        p_add(x[0], x[1], -1), p_add(x[2], x[3], -1), p_add(x[4], x[5], -1),
        sum3(x[0], x[1]), sum3(x[2], x[3]), sum3(x[4], x[5])]), signs)[0]
    Pi2_line = reduce_mod_J(jacobian_det_6([
        p_add(x[0], x[1], -1), p_add(x[2], x[3], -1), p_add(x[4], x[5], 1),
        sum3(x[0], x[1]), sum3(x[2], x[3]), alt3(x[4], x[5])]), signs)[0]
    Pi2_pt = reduce_mod_J(jacobian_det_6([
        p_add(x[0], x[1], 1), p_add(x[2], x[3], 1), p_add(x[4], x[5], -1),
        alt3(x[0], x[1]), alt3(x[2], x[3]), sum3(x[4], x[5])]), signs)[0]
    Pi3_disj = reduce_mod_J(jacobian_det_6([
        p_add(x[0], x[1], 1), p_add(x[2], x[3], 1), p_add(x[4], x[5], 1),
        alt3(x[0], x[1]), alt3(x[2], x[3]), alt3(x[4], x[5])]), signs)[0]
    dP4 = reduce_mod_J(jacobian_det_6([
        p_add(p_pow(x[0], 2), p_pow(x[1], 2), 1), p_add(p_pow(x[2], 2), p_pow(x[3], 2), 1), p_add(x[4], x[5], -1),
        p_add(p_pow(x[0], 2), p_pow(x[1], 2), -1), p_add(p_pow(x[2], 2), p_pow(x[3], 2), -1), sum3(x[4], x[5])]), signs)[0]
    K3 = reduce_mod_J(jacobian_det_6([
        p_add(p_pow(x[0], 2), p_pow(x[1], 2), 1), p_add(p_pow(x[2], 2), p_pow(x[3], 2), 1), p_add(p_pow(x[4], 2), p_pow(x[5], 2), 1),
        p_add(p_pow(x[0], 2), p_pow(x[1], 2), -1), p_add(p_pow(x[2], 2), p_pow(x[3], 2), -1), p_add(p_pow(x[4], 2), p_pow(x[5], 2), -1)]), signs)[0]

    # Section 3: Exact Macaulay duality on X_4, PGL_6 calibration, Fermat K3 P_1 === 0, and plane rigid over-constraint
    for Sig, exp_rk4, exp_rk5, exp_dim_I1 in [
        (Pi1,                     6, 3, 3),
        (poly_add(Pi1, Pi2_pt),  11, 5, 1),
        (poly_add(Pi1, Pi3_disj),12, 6, 0),
        (dP4,                    11, 5, 1),
        (K3,                     15, 6, 0),
    ]:
        rk4, _ = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, Sig), signs)[0] for m in B4], B10)
        rk5, _ = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, Sig), signs)[0] for m in B5], B11)
        rk1, _ = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, Sig), signs)[0] for m in B1], B7)
        rk6, _ = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, Sig), signs)[0] for m in B6], B12)
        assert (rk4, rk5, 6 - rk1, rk6) == (exp_rk4, exp_rk5, exp_dim_I1, 1)

    # PGL_6 calibration: x_0 -> x_0 + eps*x_1
    H1_triv = {(3, 1, 0, 0, 0, 0): Fraction(4)}
    H2_triv = {(2, 2, 0, 0, 0, 0): Fraction(6)}
    A1_triv = [poly_mul({(0, 1, 0, 0, 0, 0): Fraction(1)}, Pi1), {}, {}, {}, {}, {}]
    lhs = reduce_mod_J(poly_mul(H2_triv, Pi1), signs)[0]
    rhs = reduce_mod_J(poly_mul(poly_add(grad_dot(H1_triv, A1_triv), poly_mul(H1_triv, div_vec(A1_triv)), Fraction(-1)),
                                {(0, 0, 0, 0, 0, 0): Fraction(1, 2)}), signs)[0]
    assert lhs == rhs

    # Fermat K3 CI(2,2,2): Sigma_K3 = 512 * x0*x1*x2*x3*x4*x5 and P_1(H_1) === 0 on all 75 dims of K_4
    assert K3 == {(1, 1, 1, 1, 1, 1): Fraction(512)}
    rk4_k3, nulls4_k3 = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, K3), signs)[0] for m in B4], B10)
    assert rk4_k3 == 15 and len(nulls4_k3) == 75
    for combo in nulls4_k3:
        H1 = {B4[j]: c for j, c in combo.items()}
        rem, A1 = reduce_mod_J(poly_mul(H1, K3), signs)
        assert not rem and not reduce_mod_J(div_vec(A1), signs)[0]

    # Plane Pi_1 naive rigid-Z prolongation over-constraint check: rank = 42 > 21 = h^0(Pi_1, O(5))
    rk4_p1, nulls4_p1 = sparse_rank_and_nullspace([reduce_mod_J(poly_mul({m: Fraction(1)}, Pi1), signs)[0] for m in B4], B10)
    assert rk4_p1 == 6 and len(nulls4_p1) == 84
    piv_p1, p1_basis = {}, []
    for combo in nulls4_p1:
        H1 = {B4[j]: c for j, c in combo.items()}
        _, A1 = reduce_mod_J(poly_mul(H1, Pi1), signs)
        vec = reduce_mod_J(div_vec(A1), signs)[0]
        v = dict(vec)
        while v:
            p = min(v)
            if p not in piv_p1:
                inv = Fraction(1) / v[p]
                piv_p1[p] = {k: val * inv for k, val in v.items()}
                p1_basis.append(vec)
                break
            pv = piv_p1[p]
            f = v[p]
            for k, val in pv.items():
                nv = v.get(k, Fraction(0)) - f * val
                if nv:
                    v[k] = nv
                else:
                    v.pop(k, None)
    p1_basis = [Pi1] + p1_basis
    assert len(p1_basis) == 25
    st_rows = [(t, m) for t in range(len(p1_basis)) for m in B11]
    st_cols = []
    for m5 in B5:
        col = {}
        for t, pt in enumerate(p1_basis):
            for m11, c in reduce_mod_J(poly_mul({m5: Fraction(1)}, pt), signs)[0].items():
                col[(t, m11)] = c
        st_cols.append(col)
    rk5_rigid_plane, _ = sparse_rank_and_nullspace(st_cols, st_rows)
    assert rk5_rigid_plane == 42 > 21
    print("[OK] Section 3: PGL_6 calibration, Fermat K3 P_1 === 0 (75/75), and plane rigid over-constraint (42 > 21) verified.")

    # Section 4: Exact 2nd-order Kuranishi separation for a*Pi_1 + b*Pi_2 (planes meeting along a line L)
    stacked_rows = [(0, m) for m in B10] + [(1, m) for m in B10]
    stacked_cols = []
    for m in B4:
        col = {}
        for k, v in reduce_mod_J(poly_mul({m: Fraction(1)}, Pi1), signs)[0].items():
            col[(0, k)] = v
        for k, v in reduce_mod_J(poly_mul({m: Fraction(1)}, Pi2_line), signs)[0].items():
            col[(1, k)] = v
        stacked_cols.append(col)
    codim_inter, _ = sparse_rank_and_nullspace(stacked_cols, stacked_rows)
    assert codim_inter == 11

    for a, b, exp_ob_exc, exp_ob_tot, exp_b2_rk in [
        (1,  1, 0, 0, 0),
        (1, -1, 1, 2, 3),
        (1,  2, 1, 2, 3),
        (2,  3, 1, 2, 3),
        (1,  5, 1, 2, 3),
    ]:
        Sig = poly_add(poly_mul(Pi1, {(0, 0, 0, 0, 0, 0): Fraction(a)}),
                       poly_mul(Pi2_line, {(0, 0, 0, 0, 0, 0): Fraction(b)}))
        cols4 = [reduce_mod_J(poly_mul({m: Fraction(1)}, Sig), signs)[0] for m in B4]
        rk4, nulls4 = sparse_rank_and_nullspace(cols4, B10)
        assert rk4 == 8

        piv_r1, exc, inter = {}, [], []
        for combo in nulls4:
            H1 = {B4[j]: c for j, c in combo.items()}
            r1 = reduce_mod_J(poly_mul(H1, Pi1), signs)[0]
            v = dict(r1)
            h_cur = dict(H1)
            while v:
                p = min(v)
                if p not in piv_r1:
                    inv = Fraction(1) / v[p]
                    piv_r1[p] = ({k: val * inv for k, val in v.items()}, {k: val * inv for k, val in h_cur.items()})
                    exc.append({k: val * inv for k, val in h_cur.items()})
                    break
                pv, ph = piv_r1[p]
                f = v[p]
                for k, val in pv.items():
                    nv = v.get(k, Fraction(0)) - f * val
                    if nv:
                        v[k] = nv
                    else:
                        v.pop(k, None)
                h_cur = poly_add(h_cur, ph, -f)
            else:
                inter.append(h_cur)
        assert len(exc) == 3 and len(inter) == 79

        def ob2(H):
            rem, A1 = reduce_mod_J(poly_mul(H, Sig), signs)
            assert not rem
            return reduce_mod_J(poly_add(grad_dot(H, A1), poly_mul(H, div_vec(A1)), Fraction(-1)), signs)[0]

        def b2(H, Hp):
            _, A1 = reduce_mod_J(poly_mul(H, Sig), signs)
            _, A2 = reduce_mod_J(poly_mul(Hp, Sig), signs)
            t1 = poly_add(grad_dot(H, A2), grad_dot(Hp, A1))
            t2 = poly_add(poly_mul(H, div_vec(A2)), poly_mul(Hp, div_vec(A1)))
            return reduce_mod_J(poly_add(t1, t2, Fraction(-1)), signs)[0]

        # Check K_inter unobstructed:
        rk_int, _ = sparse_rank_and_nullspace(cols4 + [ob2(Hi) for Hi in inter], B10)
        assert rk_int == rk4
        exc_obs = [ob2(e) for e in exc] + [b2(exc[i], exc[j]) for i in range(3) for j in range(i + 1, 3)]
        rk_exc, _ = sparse_rank_and_nullspace(cols4 + exc_obs, B10)
        cross_obs = [b2(e, Hi) for e in exc for Hi in inter]
        rk_tot, _ = sparse_rank_and_nullspace(cols4 + exc_obs + cross_obs, B10)
        assert (rk_exc - rk4, rk_tot - rk4) == (exp_ob_exc, exp_ob_tot)

        # Check exact rank of B_2(E_exc, -) on K_inter inside Coker^3:
        piv4 = {}
        row_idx = {m: i for i, m in enumerate(B10)}
        for col in cols4:
            v = {row_idx[m]: c for m, c in col.items() if c != 0}
            while v:
                p = min(v)
                if p not in piv4:
                    inv = Fraction(1) / v[p]
                    piv4[p] = {k: val * inv for k, val in v.items()}
                    break
                pv = piv4[p]
                f = v[p]
                for k, val in pv.items():
                    nv = v.get(k, Fraction(0)) - f * val
                    if nv:
                        v[k] = nv
                    else:
                        v.pop(k, None)

        def proj(p10):
            v = {row_idx[m]: c for m, c in p10.items() if c != 0}
            for p in sorted(piv4):
                if p in v:
                    f = v[p]
                    for k, val in piv4[p].items():
                        nv = v.get(k, Fraction(0)) - f * val
                        if nv:
                            v[k] = nv
                        else:
                            v.pop(k, None)
            return {B10[k]: val for k, val in v.items() if val != 0}

        c3_rows = [(t, m) for t in range(3) for m in B10]
        c3_cols = []
        for Hi in inter:
            col = {}
            for t in range(3):
                for m, val in proj(b2(exc[t], Hi)).items():
                    col[(t, m)] = val
            c3_cols.append(col)
        rk_c3, _ = sparse_rank_and_nullspace(c3_cols, c3_rows)
        assert rk_c3 == exp_b2_rk

    print("[OK] Section 4: Exact 2nd-order Kuranishi separation verified for (a,b) = (1,1), (1,-1), (1,2), (2,3), (1,5).")
    print("ALL TRACK 4 VERIFICATIONS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
