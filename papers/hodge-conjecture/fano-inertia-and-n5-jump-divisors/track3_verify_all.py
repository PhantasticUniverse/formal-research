#!/usr/bin/env python3
"""Standalone deterministic verification script for:
"Ambient Euler-Form Inertia on Fano Fourfolds and Dual-Divisor Obstructions
 to Rank-2 Secant Bundles on Abelian Fivefolds"

Run with:
    PYTHONDONTWRITEBYTECODE=1 python3 track3_verify_all.py

Independently replays and verifies every exact Schubert intersection number,
Hirzebruch chi_y-genus Hodge triple, Kuznetsov ambient Euler-form inertia,
Serre operator order/unipotency, dual-divisor Chern-class master identity,
and Schwarzenberger/End/Lambda^2 integrality check in Sections 2-4
using exact rational arithmetic (Python standard library only).
"""

from fractions import Fraction
from math import factorial


def poly_mul(p, q, deg=4):
    res = [Fraction(0)] * (deg + 1)
    for i in range(deg + 1):
        for j in range(deg + 1 - i):
            res[i + j] += p[i] * q[j]
    return res


def inv_series(a, deg=4):
    assert a[0] == 1
    inv = [Fraction(0)] * (deg + 1)
    inv[0] = Fraction(1)
    for k in range(1, deg + 1):
        inv[k] = -sum(a[j] * inv[k - j] for j in range(1, k + 1))
    return inv


def poly_exp(a, deg=4):
    return [Fraction(a) ** k / factorial(k) for k in range(deg + 1)]


def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_inv(A):
    n = len(A)
    M = [list(row) + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv_p = Fraction(1) / M[col][col]
        M[col] = [x * inv_p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_pow(A, k):
    n = len(A)
    res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = mat_mul(res, A)
    return res


def symmetric_inertia(M):
    """Exact Sylvester inertia (n_pos, n_zero, n_neg) of a symmetric rational matrix."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    pos = zero = neg = 0
    i = 0
    while i < n:
        piv = next((k for k in range(i, n) if A[k][k] != 0), None)
        if piv is not None:
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                for r in range(n):
                    A[r][i], A[r][piv] = A[r][piv], A[r][i]
            d = A[i][i]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                f = A[r][i] / d
                for c in range(i + 1, n):
                    A[r][c] -= f * A[i][c]
            i += 1
        else:
            pair = next(((r, c) for r in range(i, n) for c in range(r + 1, n) if A[r][c] != 0), None)
            if pair is None:
                zero += n - i
                break
            r, c = pair
            for k in range(n):
                A[r][k] += A[c][k]
            for k in range(n):
                A[k][r] += A[k][c]
    return (pos, zero, neg)


def nullspace_right(rows, n_cols):
    R = [list(r) for r in rows]
    piv_cols = []
    r_idx = 0
    for col in range(n_cols):
        if r_idx >= len(R):
            break
        piv = next((r for r in range(r_idx, len(R)) if R[r][col] != 0), None)
        if piv is None:
            continue
        R[r_idx], R[piv] = R[piv], R[r_idx]
        inv_p = Fraction(1) / R[r_idx][col]
        R[r_idx] = [x * inv_p for x in R[r_idx]]
        for r in range(len(R)):
            if r != r_idx and R[r][col] != 0:
                f = R[r][col]
                R[r] = [R[r][j] - f * R[r_idx][j] for j in range(n_cols)]
        piv_cols.append(col)
        r_idx += 1
    free_cols = [c for c in range(n_cols) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_i, pc in enumerate(piv_cols):
            vec[pc] = -R[row_i][fc]
        basis.append(vec)
    return basis


def chi_y_ci_fourfold(degrees):
    """Exact Hirzebruch chi_y-genus Hodge triple (h^{4,0}, h^{3,1}, h^{2,2}) for smooth CI in P^{4+c}."""
    N = 4 + len(degrees)
    deg_X = 1
    for d in degrees:
        deg_X *= d

    def eval_chi_y(y_val):
        a = Fraction(1 + y_val)
        num1 = [Fraction(1)] + [Fraction(y_val) * ((-a) ** k) / (a * factorial(k)) for k in range(1, 5)]
        den1 = [((-a) ** k) / factorial(k + 1) for k in range(5)]
        Q1 = poly_mul(num1, inv_series(den1, 4), 4)
        res = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
        for _ in range(N + 1):
            res = poly_mul(res, Q1, 4)
        for d in degrees:
            da = d * a
            num_d = [Fraction(1)] + [Fraction(y_val) * ((-da) ** k) / (a * factorial(k)) for k in range(1, 5)]
            den_d = [((-da) ** k) / factorial(k + 1) for k in range(5)]
            res = poly_mul(res, poly_mul(den_d, inv_series(num_d, 4), 4), 4)
        return res[4] * deg_X

    c0, c1, c2 = eval_chi_y(0), eval_chi_y(1), eval_chi_y(2)
    chi0 = c0
    chi1 = (c2 - 4 * c1 - 9 * c0) / 2
    chi2 = c1 - 2 * chi0 - 2 * chi1
    return (int(chi0 - 1), int(-1 - chi1), int(chi2))


def analyze_ci_fourfold(degrees):
    N = 4 + len(degrees)
    deg_X = 1
    for d in degrees:
        deg_X *= d
    index = N + 1 - sum(degrees)
    u1 = [Fraction((-1) ** k, factorial(k + 1)) for k in range(5)]
    td_H = inv_series(u1, 4)
    td = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    for _ in range(N + 1):
        td = poly_mul(td, td_H, 4)
    for d in degrees:
        td = poly_mul(td, [Fraction((-d) ** k, factorial(k + 1)) for k in range(5)], 4)

    def chi(c1, c2):
        c1d = [((-1) ** k) * c1[k] for k in range(5)]
        return poly_mul(poly_mul(c1d, c2, 4), td, 4)[4] * deg_X

    assert chi(poly_exp(0), poly_exp(0)) == 1
    rows = [
        [chi(poly_exp(k), [Fraction(1 if i == j else 0) for i in range(5)]) for j in range(5)]
        for k in range(index)
    ]
    basis = nullspace_right(rows, 5)
    rk = len(basis)
    assert rk == 5 - index
    G = [[chi(basis[i], basis[j]) for j in range(rk)] for i in range(rk)]
    G_T = [[G[j][i] for j in range(rk)] for i in range(rk)]
    M_S = mat_mul(mat_inv(G), G_T)
    G_sym = [[(G[i][j] + G[j][i]) / 2 for j in range(rk)] for i in range(rk)]
    return {
        "hodge": chi_y_ci_fourfold(degrees),
        "rk": rk,
        "inertia": symmetric_inertia(G_sym),
        "M_S": M_S,
        "tr_S": sum(M_S[i][i] for i in range(rk)),
    }


def verify_gm4():
    """Exact Schubert & Kuznetsov-Perry verification on Gushel-Mukai fourfold X_GM4."""
    def ring_mul(x, y):
        r = [Fraction(0)] * 6
        r[0] = x[0] * y[0]
        r[1] = x[0] * y[1] + x[1] * y[0]
        r[2] = x[0] * y[2] + x[2] * y[0] + x[1] * y[1]
        r[3] = x[0] * y[3] + x[3] * y[0]
        r[4] = (x[0] * y[4] + x[4] * y[0]
                + x[1] * y[2] + x[2] * y[1]
                + Fraction(2, 5) * (x[1] * y[3] + x[3] * y[1]))
        r[5] = (x[0] * y[5] + x[5] * y[0]
                + 10 * (x[1] * y[4] + x[4] * y[1])
                + 10 * x[2] * y[2]
                + 4 * (x[2] * y[3] + x[3] * y[2])
                + 2 * x[3] * y[3])
        return r

    def dual_ch(x):
        return [x[0], -x[1], x[2], x[3], -x[4], x[5]]

    ch_Uv = [Fraction(2), Fraction(1), Fraction(1, 2), Fraction(-1), Fraction(-1, 30), Fraction(-2, 24)]
    def ch_Ok(k):
        return [Fraction(1), Fraction(k), Fraction(k**2, 2), Fraction(0), Fraction(k**3, 6), Fraction(10 * k**4, 24)]

    ch_U = dual_ch(ch_Uv)
    ch_UvU = ring_mul(ch_Uv, ch_U)
    ch_O1, ch_O2 = ch_Ok(1), ch_Ok(2)
    ch_TX = [5 * ch_Uv[i] - ch_UvU[i] - ch_O1[i] - ch_O2[i] for i in range(6)]
    assert ch_TX[0] == 4 and ch_TX[1] == 2

    p1 = [Fraction(0), ch_TX[1], Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    p2 = [Fraction(0), Fraction(0), 2 * ch_TX[2], 2 * ch_TX[3], Fraction(0), Fraction(0)]
    p3 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), 6 * ch_TX[4], Fraction(0)]
    p4 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), 24 * ch_TX[5]]
    c1 = p1
    c1_2 = ring_mul(c1, c1)
    c2 = [(c1_2[i] - p2[i]) / 2 for i in range(6)]
    c1_3 = ring_mul(c1_2, c1)
    c1c2 = ring_mul(c1, c2)
    c3 = [(p3[i] - c1_3[i] + 3 * c1c2[i]) / 3 for i in range(6)]
    c1_4 = ring_mul(c1_3, c1)
    c1_2c2 = ring_mul(c1_2, c2)
    c2_2 = ring_mul(c2, c2)
    c1c3 = ring_mul(c1, c3)
    c4 = [(c1_4[i] - 4 * c1_2c2[i] + 2 * c2_2[i] + 4 * c1c3[i] - p4[i]) / 4 for i in range(6)]
    assert c4[5] == 28  # e_top(X_GM4) = 28

    td_GM4 = [
        Fraction(1),
        c1[1] / 2,
        (c1_2[2] + c2[2]) / 12,
        (c1_2[3] + c2[3]) / 12,
        c1c2[4] / 24,
        (-c1_4[5] + 4 * c1_2c2[5] + 3 * c2_2[5] + c1c3[5] - c4[5]) / 720,
    ]
    assert td_GM4[5] == 1

    def chi_GM(x, y):
        return ring_mul(ring_mul(dual_ch(x), y), td_GM4)[5]

    exc = [ch_Ok(0), ch_Uv, ch_O1, ring_mul(ch_Uv, ch_O1)]
    for i in range(4):
        assert chi_GM(exc[i], exc[i]) == 1
        for j in range(i):
            assert chi_GM(exc[i], exc[j]) == 0

    rows = [[chi_GM(e, [Fraction(1 if k == j else 0) for k in range(6)]) for j in range(6)] for e in exc]
    basis = nullspace_right(rows, 6)
    assert len(basis) == 2
    G = [[chi_GM(basis[i], basis[j]) for j in range(2)] for i in range(2)]
    G_T = [[G[j][i] for j in range(2)] for i in range(2)]
    M_S = mat_mul(mat_inv(G), G_T)
    assert M_S == [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert symmetric_inertia([[(G[i][j] + G[j][i]) / 2 for j in range(2)] for i in range(2)]) == (0, 0, 2)


def main():
    # Section 2: X_GM4 and all 10 smooth prime Fano hypersurface / CI fourfolds
    verify_gm4()
    expected_fano = {
        (3,):          ((0, 1, 21),   2, (0, 0, 2),  2),
        (2, 2):        ((0, 0, 8),    2, (0, 1, 1), -2),
        (2, 2, 2):     ((0, 3, 38),   3, (1, 0, 2),  3),
        (2, 3):        ((0, 8, 70),   3, (1, 0, 2),  0),
        (4,):          ((0, 21, 142), 3, (1, 2, 0), -1),
        (2, 2, 2, 2):  ((0, 27, 166), 4, (2, 1, 1), -4),
        (2, 2, 3):     ((0, 42, 236), 4, (2, 1, 1), -3),
        (3, 3):        ((0, 49, 267), 4, (2, 0, 2), -2),
        (2, 4):        ((0, 77, 394), 4, (2, 1, 1), -2),
        (5,):          ((0, 120, 581),4, (2, 0, 2), -1),
    }
    psd_count = 0
    for degs, (h_exp, rk_exp, inert_exp, tr_exp) in expected_fano.items():
        info = analyze_ci_fourfold(degs)
        assert info["hodge"] == h_exp
        assert info["rk"] == rk_exp
        assert info["inertia"] == inert_exp
        assert info["tr_S"] == tr_exp
        if inert_exp[2] == 0:
            psd_count += 1
        if degs == (2, 2, 2):
            I3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
            MmI = [[info["M_S"][i][j] - I3[i][j] for j in range(3)] for i in range(3)]
            assert any(x != 0 for r in mat_pow(MmI, 2) for x in r)
            assert all(x == 0 for r in mat_pow(MmI, 3) for x in r)
        if degs == (2, 3):
            I3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
            assert mat_pow(info["M_S"], 3) == I3
    assert psd_count == 1  # X_4 subset P^5 is UNIQUE with zero negative eigenvalues!
    print("[OK] Section 2: X_GM4 and all 10 Fano hypersurface/CI fourfolds verified (X_4 uniquely PSD (1,2,0)).")

    # Section 3: Exact closed-form dual-divisor master identity and universal rank <= 3 no-go
    for r in range(1, 11):
        for d in [Fraction(3, 4), Fraction(1), Fraction(7, 4), Fraction(2), Fraction(3), Fraction(6), Fraction(8)]:
            m = (d * d) / r
            a = d / (6 * m) + m * d * d / 24
            rhs = Fraction(1, 60) - (m ** 5) * r / 960 + (m ** 3) * a / 12
            b = (a * a - (6 / m) * rhs) / 2
            formula = (16 * (r ** 3) * (5 * r - 18) - 40 * r * (6 - r) * (d ** 5)
                       - (Fraction(42, r) - 5) * (d ** 10)) / (5760 * d * d * r * r)
            assert b == formula
            if r <= 3:
                assert b < 0
    print("[OK] Section 3: Exact dual-divisor c_4(G_0) master identity and universal rank <= 3 no-go verified.")

    # Section 4: Exhaustive integral scan for d in [1..12] and Schwarzenberger/End/Lambda^2 invariants
    hits = []
    for d in range(1, 13):
        for m in range(1, d * d + 1):
            if (d * d) % m != 0:
                continue
            r = (d * d) // m
            a = Fraction(d, 6 * m) + Fraction(m * d * d, 24)
            rhs = Fraction(1, 60) - Fraction(m ** 5 * r, 960) + Fraction(m ** 3, 12) * a
            b = (a * a - Fraction(6, m) * rhs) / 2
            c2_G = a + Fraction(r * (r - 1), 2) * (Fraction(m, 2) ** 2)
            int_c4 = 120 * m * b
            if r >= 4 and (2 * c2_G).denominator == 1 and int_c4.denominator == 1:
                hits.append((d, m, r, a, b, int_c4))
    assert len(hits) == 8
    assert hits[0] == (6, 2, 18, Fraction(7, 2), Fraction(7, 2), Fraction(840))
    assert hits[1] == (8, 1, 64, Fraction(4), Fraction(143, 20), Fraction(858))

    # Verify exact End(G_0), Lambda^2(G), G, G(Theta), and Bogomolov invariants for the 6 benchmark hits:
    expected_invs = {
        (6, 2, 18):  (-3072,   -1544,   1, 121, 126),
        (8, 1, 64):  (-2048,   -1032,   1, 241, 512),
        (8, 2, 32):  (-8704,   -4360,   1, 241, 384),
        (8, 4, 16):  (-50432,  -25224,  1, 241, 352),
        (8, 8, 8):   (-363136, -181576, 1, 241, 344),
        (12, 1, 144):(-8448,   -4232,   1, 601, 2304),
    }
    for (d, m, r), (e_end, e_l2, e_g0, e_g1, e_del) in expected_invs.items():
        a = Fraction(d, 6 * m) + Fraction(m * d * d, 24)
        rhs = Fraction(1, 60) - Fraction(m ** 5 * r, 960) + Fraction(m ** 3, 12) * a
        b = (a * a - Fraction(6, m) * rhs) / 2
        ch_G0 = [Fraction(r), Fraction(0), -a, Fraction(0), (a * a - 2 * b) / 12]
        td_D = [Fraction((-m) ** k, factorial(k + 1)) for k in range(5)]
        ch_End = poly_mul(ch_G0, ch_G0, 4)
        chi_End = poly_mul(ch_End, td_D, 4)[4] * 120 * m
        psi2 = [ch_G0[k] * (2 ** k) for k in range(5)]
        ch_L2_G = poly_mul([(ch_End[k] - psi2[k]) / 2 for k in range(5)], poly_exp(m, 4), 4)
        chi_L2_G = poly_mul(ch_L2_G, td_D, 4)[4] * 120 * m
        ch_G = poly_mul(ch_G0, poly_exp(Fraction(m, 2), 4), 4)
        chi_G = poly_mul(ch_G, td_D, 4)[4] * 120 * m
        chi_G1 = poly_mul(poly_mul(ch_G, poly_exp(1, 4), 4), td_D, 4)[4] * 120 * m
        assert (chi_End, chi_L2_G, chi_G, chi_G1, 2 * r * a) == (e_end, e_l2, e_g0, e_g1, e_del)
    print("[OK] Section 4: Integral higher-rank smooth-divisor targets (d=6,m=2,r=18; d=8,m=1,r=64) & End/Lambda^2 checks.")
    print("ALL TRACK 3 VERIFICATIONS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
