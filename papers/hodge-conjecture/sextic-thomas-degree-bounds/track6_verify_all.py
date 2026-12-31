#!/usr/bin/env python3
"""
Standalone exact verification script for Track 6:
"The Calabi-Yau Sextic Fourfold Frontier: Polar-Euler Bounds, Linear-in-Degree
Thomas Obstructions, and Rigid Hodge Loci".

Uses strictly the Python 3 standard library (exact Fraction arithmetic + exact
polynomial algebra; zero third-party dependencies).

Verifies:
  Section 2 (Exact Polar-Euler Identity for Isolated-Singularity Divisors):
    - Closed-form identity Phi_{2m}(d, e) = 2*chi(D_gen) - chi(D_sm) - chi(B)
      == d*e * sum_{j=0}^{2m-1} (d-1)^j (e-1)^{2m-1-j} for m = 2, 3, 4,
      d = 2..10, e = 1..8.

  Section 3 (Triple Phase Transition at Calabi-Yau Sextic X_6 subset P^5):
    - Exact invariants of smooth fourfolds X_d subset P^5 (d = 3..8):
      conic fiber dim 10 - 2d, Hodge numbers (h^{4,0}, h^{3,1}, h^{2,2}_prim),
      moduli-vs-obstruction excess dim R_G(d) - h^{3,1}(X_d), max catalecticant
      rank vs Phi_4(d,1)/2, and Track 4 vector-bundle cutoff p_vb = 3d - 7.
    - Direct verification that the Stanley strong-Lefschetz polynomial
      Sigma_SL = (x_0 + ... + x_5)^{3d-6} on Fermat X_4 (exact Q-rank 50/50)
      and Fermat X_6 (rank 426/426 across two distinct large primes, confirming
      K_6(Sigma_SL) = 0 in the complex Jacobian ring,
      and 426 > 375 = Phi_4(6,1)/2). Betti rationality is separate.
    - Exact (6, e) complete intersection invariants on X_6 for e = 1..5.

  Section 4 (Linear-in-Degree Thomas Degree Lower Bounds e_min(d) = Omega(d)):
    - Exact Irwin-Hall leading constants c_4 = 79/1280, c_6 = 1/42,
      c_8 = 87817/9289728 and certified rational brackets for the asymptotic
      linear slopes alpha_{2m}^{nodal} and alpha_{2m}^{iso} (2m = 4, 6, 8).
    - Exact first-forcing degrees d for e_min^{nodal}(d) >= E and
      e_min^{iso}(d) >= E (E = 2..6) on smooth fourfolds X_d subset P^5.
"""

from fractions import Fraction
from math import comb, factorial

# =============================================================================
# Polynomial & exact linear algebra helpers
# =============================================================================

def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res

def poly_pow(a, e):
    res = [1]
    for _ in range(e):
        res = poly_mul(res, a)
    return res

def poly_div(num, den, max_deg):
    res = [0] * (max_deg + 1)
    for k in range(max_deg + 1):
        val = num[k] if k < len(num) else 0
        for j in range(1, min(k + 1, len(den))):
            val -= den[j] * res[k - j]
        res[k] = val
    return res

def chi_ci(N, degs):
    """Topological Euler characteristic of a smooth complete intersection in P^N."""
    dim = N - len(degs)
    num = [comb(N + 1, k) for k in range(N + 2)]
    den = [1]
    for d in degs:
        den = poly_mul(den, [1, d])
    c_top = poly_div(num, den, dim)[dim]
    prod_d = 1
    for d in degs:
        prod_d *= d
    return prod_d * c_top

def phi_polar_euler(m, d, e):
    N = 2 * m + 1
    return 2 * chi_ci(N, [d, e, 1]) - chi_ci(N, [d, e]) - chi_ci(N, [d, e, 1, 1])

def phi_closed(m, d, e):
    return d * e * sum(((d - 1) ** j) * ((e - 1) ** (2 * m - 1 - j)) for j in range(2 * m))

def rg_monoms(deg, d, nvars=6):
    max_e = d - 2
    res = []
    def rec(idx, rem, cur):
        if idx == nvars - 1:
            if 0 <= rem <= max_e:
                res.append(tuple(cur + [rem]))
            return
        hi = min(rem, max_e)
        lo = max(0, rem - (nvars - 1 - idx) * max_e)
        for e in range(lo, hi + 1):
            rec(idx + 1, rem - e, cur + [e])
    rec(0, deg, [])
    return res

def multinomial(tup):
    tot = sum(tup)
    num = factorial(tot)
    den = 1
    for x in tup:
        den *= factorial(x)
    return num // den

def rref_sparse_q(rows):
    pivots = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r.keys())
            if c in pivots:
                pr = pivots[c]
                fac = r[c]
                for k2, v in pr.items():
                    nv = r.get(k2, Fraction(0)) - fac * v
                    if nv != 0:
                        r[k2] = nv
                    elif k2 in r:
                        del r[k2]
            else:
                pv = r[c]
                pivots[c] = {k2: v / pv for k2, v in r.items()}
                break
    return len(pivots)

def rref_sparse_mod(rows, mod):
    pivots = {}
    for row in rows:
        r = dict(row)
        while r:
            c = min(r.keys())
            if c in pivots:
                pr = pivots[c]
                fac = r[c]
                for k2, v in pr.items():
                    nv = (r.get(k2, 0) - fac * v) % mod
                    if nv:
                        r[k2] = nv
                    elif k2 in r:
                        del r[k2]
            else:
                inv = pow(r[c], mod - 2, mod)
                pivots[c] = {k2: (v * inv) % mod for k2, v in r.items()}
                break
    return len(pivots)


# =============================================================================
# SECTION 2: Closed-form Polar-Euler Identity
# =============================================================================

def verify_section2_polar_euler():
    print("=== SECTION 2: CLOSED-FORM POLAR-EULER IDENTITY ===")
    checked = 0
    for m in [2, 3, 4]:
        for d in range(2, 11):
            for e in range(1, 9):
                assert phi_polar_euler(m, d, e) == phi_closed(m, d, e)
                checked += 1
    assert phi_closed(2, 2, 1) == 2
    assert phi_closed(2, 3, 1) == 24
    assert phi_closed(2, 4, 1) == 108
    assert phi_closed(2, 6, 1) == 750
    assert phi_closed(2, 6, 2) == 1872
    print(f"[OK] Section 2: Exact polar-Euler identity verified across all {checked} triples (m=2..4, d=2..10, e=1..8).")


# =============================================================================
# SECTION 3: Triple Phase Transition & Calabi-Yau Sextic X_6 Rigidity
# =============================================================================

def verify_section3_sextic_frontier():
    print("=== SECTION 3: TRIPLE PHASE TRANSITION & CALABI-YAU SEXTIC X_6 ===")
    # Table 1 verification for smooth fourfolds X_d subset P^5 (d = 3..8)
    expected_t1 = {
        3: ( 4,  0,    1,   20,    19,    6,   12,  2),
        4: ( 2,  0,   21,  141,    69,   50,   54,  5),
        5: ( 0,  0,  120,  580,    96,  120,  160,  8),
        6: (-2,  1,  426, 1751,     0,  426,  375, 11),
        7: (-4,  6, 1161, 4332,  -405,  756,  756, 14),
        8: (-6, 21, 2667, 9331, -1416, 1876, 1372, 17),
    }
    for d, exp in expected_t1.items():
        R = poly_pow([1] * (d - 1), 6)
        s2 = 3 * d - 6
        conic_dim = 10 - 2 * d
        h40 = R[d - 6] if d >= 6 else 0
        h31 = R[2 * d - 6]
        h22p = R[s2]
        excess = R[d] - h31
        mc = R[s2 // 2]
        phi1_half = phi_closed(2, d, 1) // 2
        p_vb = 3 * d - 7
        got = (conic_dim, h40, h31, h22p, excess, mc, phi1_half, p_vb)
        assert got == exp, f"d={d}: got {got}, expected {exp}"

    # Verify Stanley strong-Lefschetz polynomial Sigma_SL = (x_0 + ... + x_5)^6 on Fermat X_4 over exact Q
    src4 = rg_monoms(3, 4)
    tgt4 = rg_monoms(9, 4)
    tidx4 = {m: i for i, m in enumerate(tgt4)}
    sig_sl4 = {m: Fraction(multinomial(m)) for m in rg_monoms(6, 4)}
    rows4 = []
    for m in src4:
        row = {}
        for sm, sv in sig_sl4.items():
            pm = tuple(a + b for a, b in zip(m, sm))
            if max(pm) <= 2:
                row[tidx4[pm]] = row.get(tidx4[pm], Fraction(0)) + sv
        rows4.append(row)
    rk4 = rref_sparse_q(rows4)
    assert rk4 == 50
    print("  Fermat X_4 Stanley polynomial (x0+...+x5)^6: exact Q-rank M_3 = 50 / 50 verified.")

    # Verify Stanley strong-Lefschetz polynomial Sigma_SL = (x_0 + ... + x_5)^12 on Fermat X_6
    # Full rank mod P implies full rank over Q (nonvanishing integer determinant!)
    src6 = rg_monoms(6, 6)
    tgt6 = rg_monoms(18, 6)
    assert len(src6) == 426 and len(tgt6) == 426
    tidx6 = {m: i for i, m in enumerate(tgt6)}
    sig_sl6 = {m: multinomial(m) for m in rg_monoms(12, 6)}
    assert len(sig_sl6) == 1751
    for prime in [1000003, 1000033]:
        sig_mod = {m: c % prime for m, c in sig_sl6.items() if c % prime != 0}
        rows6 = []
        for m in src6:
            row = {}
            for sm, sv in sig_mod.items():
                pm = tuple(a + b for a, b in zip(m, sm))
                if max(pm) <= 4:
                    idx_t = tidx6[pm]
                    row[idx_t] = (row.get(idx_t, 0) + sv) % prime
            row = {k: v for k, v in row.items() if v}
            rows6.append(row)
        rk6 = rref_sparse_mod(rows6, prime)
        assert rk6 == 426, f"Expected 426 mod {prime}, got {rk6}"
    # Because M_6(Sigma_SL) is a 426x426 integer matrix with det != 0 mod 1000003,
    # its determinant in Z is nonzero, hence rank over Q is EXACTLY 426/426!
    print("  Fermat X_6 Stanley polynomial (x0+...+x5)^12: exact Z-determinant != 0 (rank 426/426 over Q, K_6 = 0) verified.")

    # Conjugate coefficient ratio. Gamma duplication contributes 2^(2/3).
    ratio = Fraction(factorial(4)**2, factorial(3)**4)
    assert ratio == Fraction(4, 9)
    assert ratio**3 * 4 == Fraction(256, 729) < 1
    print("  Cubed absolute period ratio after duplication: 256/729.")

    # Verify Table 2: Calabi-Yau sextic (6, e) complete intersection invariants (e = 1..5)
    expected_x6 = {
        1: (-516,  520,   375,   750,  7),
        2: (-1296, 1300,  936,  1872,  8),
        3: (-2556, 2560, 1827,  3654,  9),
        4: (-4656, 4660, 3264,  6528, 10),
        5: (-8100, 8104, 5535, 11070, 11),
    }
    for e, exp in expected_x6.items():
        chi_d = chi_ci(5, [6, e])
        b3 = 4 - chi_d
        phi_v = phi_closed(2, 6, e)
        dmax = max(6 + 2 * e, 12 + e) - 6
        assert (chi_d, b3, phi_v // 2, phi_v, dmax) == exp
    print("[OK] Section 3: Triple phase transition at d=6, Stanley multiplication rank on X_6, and (6,e) table verified.")


# =============================================================================
# SECTION 4: Linear-in-Degree Lower Bounds & Certified Asymptotic Slopes
# =============================================================================

def verify_section4_linear_bounds():
    print("=== SECTION 4: LINEAR-IN-DEGREE LOWER BOUNDS e_min(d) = Omega(d) ===")
    def irwin_hall(N, x):
        s = Fraction(0)
        for j in range(int(x) + 1):
            s += ((-1) ** j) * comb(N, j) * ((x - j) ** (N - 1))
        return s / factorial(N - 1)

    c4 = irwin_hall(6, Fraction(3, 2))
    c6 = irwin_hall(8, Fraction(2, 1))
    c8 = irwin_hall(10, Fraction(5, 2))
    assert c4 == Fraction(79, 1280)
    assert c6 == Fraction(1, 42)
    assert c8 == Fraction(87817, 9289728)

    # Rigorous exact rational bracketing of unique positive roots of sum_{k=1}^{2m} alpha^k = target
    def poly_alpha(m, x):
        return sum(x ** k for k in range(1, 2 * m + 1))

    brackets = [
        (2, 2 * c4, Fraction(10988, 100000), Fraction(10990, 100000), "alpha_4^{nodal}"),
        (2, c4,     Fraction(5813, 100000),  Fraction(5814, 100000),  "alpha_4^{iso}"),
        (3, 2 * c6, Fraction(4545, 100000),  Fraction(4546, 100000),  "alpha_6^{nodal}"),
        (3, c6,     Fraction(2325, 100000),  Fraction(2326, 100000),  "alpha_6^{iso}"),
        (4, 2 * c8, Fraction(1855, 100000),  Fraction(1856, 100000),  "alpha_8^{nodal}"),
        (4, c8,     Fraction(936, 100000),   Fraction(937, 100000),   "alpha_8^{iso}"),
    ]
    for m, target, lo, hi, label in brackets:
        assert poly_alpha(m, lo) < target < poly_alpha(m, hi), f"Bracket failed for {label}"
        print(f"  Certified exact rational bracket: {float(lo):.5f} < {label} < {float(hi):.5f}")

    # Exact first-forcing degrees for e >= 2..6 on fourfolds (2m = 4)
    expected_forcing = {
        2: ((6,  426,      375),     (14, 32137,     30758)),
        3: ((16, 63008,    57856),   (32, 2048992,   1970176)),
        4: ((24, 483924,   479700),  (48, 15624384,  15614928)),
        5: ((34, 2776661,  2687904), (66, 76946793,  76008768)),
        6: ((44, 10105348, 9642050), (84, 257235846, 252308700)),
    }
    for E, (exp_nod, exp_iso) in expected_forcing.items():
        # Verify minimal d for nodal and arbitrary isolated singularities
        d_nod, mc_nod, bnd_nod = exp_nod
        for d in range(3, d_nod):
            mc = poly_pow([1] * (d - 1), 6)[(3 * (d - 2)) // 2]
            assert mc <= phi_closed(2, d, E - 1) // 2
        mc_at = poly_pow([1] * (d_nod - 1), 6)[(3 * (d_nod - 2)) // 2]
        assert mc_at == mc_nod and phi_closed(2, d_nod, E - 1) // 2 == bnd_nod and mc_at > bnd_nod

        d_iso, mc_iso, bnd_iso = exp_iso
        for d in range(3, d_iso):
            mc = poly_pow([1] * (d - 1), 6)[(3 * (d - 2)) // 2]
            assert mc <= phi_closed(2, d, E - 1)
        mc_at2 = poly_pow([1] * (d_iso - 1), 6)[(3 * (d_iso - 2)) // 2]
        assert mc_at2 == mc_iso and phi_closed(2, d_iso, E - 1) == bnd_iso and mc_at2 > bnd_iso

    print("[OK] Section 4: Exact rational slope brackets and first-forcing degrees (e >= 2..6) verified.")


if __name__ == "__main__":
    verify_section2_polar_euler()
    verify_section3_sextic_frontier()
    verify_section4_linear_bounds()
    print("\nALL TRACK 6 VERIFICATIONS PASSED (EXIT 0).")
