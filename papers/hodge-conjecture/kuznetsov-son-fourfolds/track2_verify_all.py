#!/usr/bin/env python3
"""Standalone deterministic verification script for:
"Kuznetsov Components, Fractional Calabi-Yau Obstructions, and the SO(N)
 Determinant Line on Hypersurface Fourfolds"

Run with:
    PYTHONDONTWRITEBYTECODE=1 python3 track2_verify_all.py

Independently replays and verifies every exact Hodge number, Todd class,
Hochschild homology group, Serre operator matrix, Euler-form inertia,
surface projection, cyclotomic identity, and SO(N) dimension in Sections 2-5
using exact rational arithmetic (Python standard library only).
"""

from fractions import Fraction
from math import factorial, gcd


def poly_mul(p, q, deg):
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


def poly_exp_H(a, deg=4):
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


def hypersurface_hodge_middle(m, d):
    N = 2 * m + 1
    R = jacobian_ring_dims(N, d, (2 * m + 1) * d)
    h_prim = []
    for p in range(2 * m + 1):
        s = (p + 1) * d - (2 * m + 2)
        h_prim.append(R[s] if 0 <= s < len(R) else 0)
    b_prim = sum(h_prim)
    assert b_prim == ((d - 1) ** (2 * m + 2) + (d - 1)) // d
    return h_prim, b_prim


def td_hypersurface_P5(d):
    u1 = [Fraction((-1) ** k, factorial(k + 1)) for k in range(5)]
    td_H = inv_series(u1, 4)
    td_P5 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    for _ in range(6):
        td_P5 = poly_mul(td_P5, td_H, 4)
    ud = [Fraction((-d) ** k, factorial(k + 1)) for k in range(5)]
    return poly_mul(td_P5, ud, 4)


def chi_X4(ch1, ch2, d, td):
    ch1_dual = [((-1) ** k) * ch1[k] for k in range(5)]
    return poly_mul(poly_mul(ch1_dual, ch2, 4), td, 4)[4] * d


def analyze_fourfold(d):
    h_prim, b_prim = hypersurface_hodge_middle(2, d)
    td = td_hypersurface_P5(d)
    assert td[4] * d == 1 + h_prim[0]
    exc_len = max(0, 6 - d)
    hh_A = {
        4: h_prim[0],
        2: h_prim[1],
        0: 5 + h_prim[2] - exc_len,
        -2: h_prim[3],
        -4: h_prim[4],
    }
    res = {"d": d, "h_prim": h_prim, "b_prim": b_prim, "exc_len": exc_len, "hh_A": hh_A, "td": td}
    if d <= 6:
        c = gcd(d, 6)
        p_pow = d // c
        q_shift = (6 * (d - 2)) // c
        res["fCY"] = (q_shift, p_pow)

        rows = []
        for k in range(exc_len):
            ch_Ok = poly_exp_H(k, 4)
            rows.append([chi_X4(ch_Ok, [Fraction(1 if i == j else 0) for i in range(5)], d, td) for j in range(5)])

        R = [list(r) for r in rows]
        piv_cols = []
        r_idx = 0
        for col in range(5):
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
                    R[r] = [R[r][j] - f * R[r_idx][j] for j in range(5)]
            piv_cols.append(col)
            r_idx += 1

        free_cols = [c_ for c_ in range(5) if c_ not in piv_cols]
        basis = []
        for fc in free_cols:
            vec = [Fraction(0)] * 5
            vec[fc] = Fraction(1)
            for row_i, pc in enumerate(piv_cols):
                vec[pc] = -R[row_i][fc]
            basis.append(vec)

        rk = len(basis)
        assert rk == 5 - exc_len
        G = [[chi_X4(basis[i], basis[j], d, td) for j in range(rk)] for i in range(rk)]
        G_T = [[G[j][i] for j in range(rk)] for i in range(rk)]
        M_S = mat_mul(mat_inv(G), G_T)
        M_Sp = mat_pow(M_S, p_pow)
        expected_sign = (-1) ** q_shift
        assert M_Sp == [[Fraction(expected_sign if i == j else 0) for j in range(rk)] for i in range(rk)]
        G_sym = [[(G[i][j] + G[j][i]) / 2 for j in range(rk)] for i in range(rk)]
        res.update({
            "rk_amb": rk,
            "G": G,
            "G_sym": G_sym,
            "M_S": M_S,
            "tr_S": sum(M_S[i][i] for i in range(rk)),
            "inertia": symmetric_inertia(G_sym),
        })
    return res


def main():
    # Section 2: Exact atlas on X_d subset P^5 (d = 3..7)
    expected = {
        3: ([0, 1, 20, 1, 0], 22, {4: 0, 2: 1, 0: 22, -2: 1, -4: 0}, (2, 1), (0, 0, 2), 2),
        4: ([0, 21, 141, 21, 0], 183, {4: 0, 2: 21, 0: 144, -2: 21, -4: 0}, (6, 2), (1, 2, 0), -1),
        5: ([0, 120, 580, 120, 0], 820, {4: 0, 2: 120, 0: 584, -2: 120, -4: 0}, (18, 5), (2, 0, 2), -1),
        6: ([1, 426, 1751, 426, 1], 2605, {4: 1, 2: 426, 0: 1756, -2: 426, -4: 1}, (4, 1), (3, 0, 2), 5),
        7: ([6, 1161, 4332, 1161, 6], 6666, {4: 6, 2: 1161, 0: 4337, -2: 1161, -4: 6}, None, None, None),
    }
    for d, (hp, bp, hh, fcy, inert, trs) in expected.items():
        info = analyze_fourfold(d)
        assert info["h_prim"] == hp
        assert info["b_prim"] == bp
        assert info["hh_A"] == hh
        if fcy is not None:
            assert info["fCY"] == fcy
            assert info["inertia"] == inert
            assert info["tr_S"] == trs
    print("[OK] Section 2: Hodge diamonds, HH_*(A_{X_d}), fCY Serre powers, and G_sym inertias (d = 3..7).")

    # Section 3: Cubic fourfold contrast & Quartic fourfold Theorem 3.1
    td3 = td_hypersurface_P5(3)
    td3_inv = inv_series(td3, 4)
    chO, chO1, chO2 = poly_exp_H(0, 4), poly_exp_H(1, 4), poly_exp_H(2, 4)
    for m, exp_chi in [(-1, -38), (0, -14), (1, -2), (2, -2), (3, -14)]:
        rhs = [Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3), Fraction(m + 1, 3)]
        f = poly_mul(rhs, td3_inv, 4)
        for e_ch in [chO2, chO1, chO]:
            c = chi_X4(e_ch, f, 3, td3)
            f = [f[j] - c * e_ch[j] for j in range(5)]
        assert chi_X4(f, f, 3, td3) == exp_chi

    info4 = analyze_fourfold(4)
    assert info4["G_sym"] == [
        [Fraction(16, 9), Fraction(16, 3), Fraction(0)],
        [Fraction(16, 3), Fraction(16, 1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    td4 = td_hypersurface_P5(4)
    td4_inv = inv_series(td4, 4)
    surfaces = [
        ("Plane",        1, -3, 9,  3, 1, 7,  Fraction(27, 4), Fraction(1, 4),  7),
        ("Quadric",      2, -4, 8,  4, 1, 10, Fraction(9),     Fraction(0),     9),
        ("Cubic scroll", 3, -5, 8,  4, 1, 15, Fraction(51, 4), Fraction(1, 4), 13),
        ("Veronese",     4, -6, 9,  3, 1, 22, Fraction(18),    Fraction(1),    19),
        ("Del Pezzo 4",  4, -4, 4,  8, 1, 16, Fraction(12),    Fraction(16),   28),
        ("Del Pezzo 5",  5, -5, 5,  7, 1, 23, Fraction(67, 4), Fraction(81, 4),37),
        ("CI K3",        4,  0, 0, 24, 2, 4,  Fraction(0),     Fraction(144), 144),
    ]
    for name, deg_S, kh, k2, c2_S, chi_S, exp_S2, exp_a2, exp_amb, exp_chiE in surfaces:
        assert 12 * chi_S == k2 + c2_S
        S2 = 7 * deg_S + 2 * kh + k2 - c2_S
        a2 = Fraction(S2) - Fraction(deg_S * deg_S, 4)
        rhs = [Fraction(0), Fraction(0), Fraction(deg_S, 4), Fraction(-kh, 8), Fraction(chi_S, 4)]
        ch_S = poly_mul(rhs, td4_inv, 4)
        c1 = chi_X4(chO1, ch_S, 4, td4)
        f1 = [ch_S[j] - c1 * chO1[j] for j in range(5)]
        c0 = chi_X4(chO, f1, 4, td4)
        ch_E = [f1[j] - c0 * chO[j] for j in range(5)]
        chi_amb = chi_X4(ch_E, ch_E, 4, td4)
        assert (S2, a2, chi_amb, chi_amb + a2) == (exp_S2, exp_a2, exp_amb, exp_chiE)

    # Verify twisted projections O_Pi(m) and O_Q(m) achieve minima 7 and 9:
    for deg_S, kh, k2, c2_S, chi_S, exp_vals in [
        (1, -3, 9, 3, 1, [79, 19, 7, 7, 7, 19, 79, 247]),
        (2, -4, 8, 4, 1, [585, 153, 25, 9, 9, 25, 153, 585]),
    ]:
        S2 = 7 * deg_S + 2 * kh + k2 - c2_S
        a2 = Fraction(S2) - Fraction(deg_S * deg_S, 4)
        ch_S = poly_mul([Fraction(0), Fraction(0), Fraction(deg_S, 4), Fraction(-kh, 8), Fraction(chi_S, 4)], td4_inv, 4)
        got = []
        for m in range(-3, 5):
            ch_Sm = poly_mul(ch_S, poly_exp_H(m, 4), 4)
            c1 = chi_X4(chO1, ch_Sm, 4, td4)
            f1 = [ch_Sm[j] - c1 * chO1[j] for j in range(5)]
            c0 = chi_X4(chO, f1, 4, td4)
            ch_E = [f1[j] - c0 * chO[j] for j in range(5)]
            got.append(int(chi_X4(ch_E, ch_E, 4, td4) + a2))
        assert got == exp_vals
    print("[OK] Section 3: Cubic fourfold line contrast & Quartic fourfold PSD Euler form + 7 surface projections.")

    # Section 4: Quintic fourfold cyclotomic Serre obstruction
    info5 = analyze_fourfold(5)
    M5 = info5["M_S"]
    cyc5 = [[sum(mat_pow(M5, k)[i][j] for k in range(5)) for j in range(4)] for i in range(4)]
    assert all(x == 0 for r in cyc5 for x in r)
    print("[OK] Section 4: Quintic fourfold cyclotomic Serre identity Phi_5(M_S) = 0.")

    # Section 5: SO(N) determinant dimensions and Griffiths non-classicality for d >= 4
    for m, d, r, exp_nN, exp_mu in [(2, 4, 1, 162, 27), (2, 5, 2, 716, 64), (2, 7, 4, 5922, 216)]:
        n_N = ((d - 1) ** (2 * m) * ((d - 1) ** 2 - r) + (1 - r) * (d - 1)) // d
        mu = (d - 1) ** (2 * m - 1)
        assert (n_N, mu) == (exp_nN, exp_mu)
        assert n_N > 2 * mu and n_N % 2 == 0
    for d in range(4, 12):
        hp, _ = hypersurface_hodge_middle(2, d)
        assert hp[1] >= 21
    print("[OK] Section 5: SO(N) determinant dimensions and Griffiths non-classical period bounds (d >= 4).")
    print("ALL TRACK 2 VERIFICATIONS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
