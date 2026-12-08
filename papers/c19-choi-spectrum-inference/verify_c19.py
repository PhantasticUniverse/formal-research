#!/usr/bin/env python3
"""
Standalone exact symbolic and numerical verifier for C19:
"Sharp Dimensional Threshold for Inferring an Error Channel's Choi Spectrum
from Scrambled Conditional States" (Yu & Kos, arXiv:2610.31580v1).

Verifies:
  1. Rank-4 D=2 collision (q^6 = q^2 + q + 1): exact symbolic equality of G_A, G_B
     and strict inequality of Choi purities.
  2. Interior exponential-base cancellation (q^11 = q^2 + q + 1) at rank 4.
  3. Selected multiplicity-partition separation identities for rank r <= 4 at D = 2.
  4. General-rank r >= 4 deleted-node non-injectivity (symbolic f_r(q) check for
     r = 4..10 and exact G equality for r = 4, 5, 6; all-r proof is analytic).
  5. Rank-6 tensor-product joint-error collision (q^8 = q^2 + 1) for two local
     single-qubit Pauli channels, with distinct joint Choi purities.
  6. Analytic r=1 check of the D >= 3 universal 3-expectation Choi purity formula,
     plus optional (--monte-carlo) regression checks for the optimal R-1 bounded
     fractional-grid inversion (R=4, 3 bounded expectations), D >= R+1 radical-free
     h_k inversion, and D=2 Monte Carlo collision check.

Dependencies: Python 3 standard library, sympy, numpy.
"""

from __future__ import annotations

import argparse
import math
import sys
import numpy as np
import sympy as sp


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def G_coeffs_grid(exponents: list[int], q: sp.Symbol) -> dict[int, sp.Expr]:
    """Return exact dict {d: coeff} of G_lam(s) = (1/S) sum_{i,j} c_i c_j x_j (x_i/x_j)^s
    for unnormalized distinct positive nodes x_i = q^{exponents[i]}."""
    xs = [q**a for a in exponents]
    S = sum(xs)
    r = len(xs)
    cs = []
    for i in range(r):
        c = xs[i] ** (r - 1)
        for j in range(r):
            if j != i:
                c /= xs[i] - xs[j]
        cs.append(sp.together(c))
    out: dict[int, sp.Expr] = {}
    for i in range(r):
        for j in range(r):
            d = exponents[i] - exponents[j]
            out[d] = out.get(d, sp.Integer(0)) + cs[i] * cs[j] * xs[j] / S
    return {d: sp.together(v) for d, v in out.items()}


def verify_G_equal_mod(
    expA: list[int], expB: list[int], minpoly: sp.Expr, q: sp.Symbol
) -> None:
    GA = G_coeffs_grid(expA, q)
    GB = G_coeffs_grid(expB, q)
    mpoly = sp.Poly(sp.expand(minpoly), q)
    for d in sorted(set(GA) | set(GB)):
        diff = sp.together(GA.get(d, sp.Integer(0)) - GB.get(d, sp.Integer(0)))
        num, den = sp.fraction(diff)
        # Ensure denominator is nonzero at the root (coprime to minpoly)
        g = sp.gcd(sp.Poly(sp.expand(den), q), mpoly)
        _require(g.degree() == 0, f"Denominator vanishes at root for d={d}")
        rem = sp.rem(sp.Poly(sp.expand(num), q), mpoly)
        _require(rem == 0, f"G_A - G_B != 0 mod minpoly at d={d}: rem={rem}")


def verify_rank4_collision(q: sp.Symbol) -> float:
    print("[1/6] Verifying exact rank-4 D=2 collision (q^6 = q^2 + q + 1)...")
    poly4 = q**6 - q**2 - q - 1
    minpoly4 = q**5 - q**4 + q**3 - q**2 - 1
    _require(sp.expand((q + 1) * minpoly4 - poly4) == 0, "Minimal polynomial factorization failed")
    verify_G_equal_mod([0, 1, 2, 4], [0, 1, 3, 4], minpoly4, q)

    # Check exact purity difference
    xsA = [q**a for a in [0, 1, 2, 4]]
    xsB = [q**a for a in [0, 1, 3, 4]]
    pA = sum(x**2 for x in xsA) / sum(xsA) ** 2
    pB = sum(x**2 for x in xsB) / sum(xsB) ** 2
    pdiff = sp.factor(sp.together(pA - pB))
    # Verify complete factorization and positivity of every remaining factor
    expected_num = 2 * q**2 * (q - 1) ** 2 * (q**7 - q**2 - q - 1) * (q**4 + q**3 + q**2 + q + 1)
    expected_den = (q + 1) ** 4 * (q**2 - q + 1) ** 2 * (q**4 + q**2 + q + 1) ** 2
    _require(sp.simplify(pdiff - expected_num / expected_den) == 0, "Exact rank-4 purity factorization mismatch")
    # At q^6 = q^2 + q + 1, q^7 - q^2 - q - 1 = (q - 1)(q^2 + q + 1) > 0 for q > 1
    _require(
        sp.expand((q**7 - q**2 - q - 1) - q * poly4 - (q - 1) * (q**2 + q + 1)) == 0,
        "Algebraic identity for q^7 - q^2 - q - 1 failed",
    )
    # Negative control: replacing q4 by 5/4 must destroy the exact collision
    GA_num = {d: float(v.subs(q, sp.Rational(5, 4))) for d, v in G_coeffs_grid([0, 1, 2, 4], q).items()}
    GB_num = {d: float(v.subs(q, sp.Rational(5, 4))) for d, v in G_coeffs_grid([0, 1, 3, 4], q).items()}
    neg_ctrl_diff = max(abs(GA_num.get(d, 0.0) - GB_num.get(d, 0.0)) for d in set(GA_num) | set(GB_num))
    _require(neg_ctrl_diff > 1e-4, f"Negative control at q=5/4 unexpectedly small: {neg_ctrl_diff}")

    q4 = float(sp.nsolve(poly4, q, 1.25))
    _require(q4 > 1.0 and abs(q4**6 - q4**2 - q4 - 1) < 1e-14, "Root q4 inaccurate")
    vA = float(pA.subs(q, q4))
    vB = float(pB.subs(q, q4))
    _require(vA > vB, "Purity A must strictly exceed Purity B")
    print(f"      PASS: q4 = {q4:.15f}, Tr(M_A^2) = {vA:.12f} > Tr(M_B^2) = {vB:.12f}, neg_ctrl(5/4)={neg_ctrl_diff:.3e}")
    return q4


def verify_interior_cancellation(q: sp.Symbol) -> None:
    print("[2/6] Verifying exact interior base cancellation (q^11 = q^2 + q + 1)...")
    GA = G_coeffs_grid([0, 1, 2, 4], q)
    c2 = sp.factor(GA[2])
    poly11 = q**11 - q**2 - q - 1
    num, _ = sp.fraction(c2)
    rem = sp.rem(sp.Poly(sp.expand(num), q), sp.Poly(poly11, q))
    _require(rem == 0, "q^2 coefficient does not vanish at q^11 = q^2 + q + 1")
    q11 = float(sp.nsolve(poly11, q, 1.12))
    _require(q11 > 1.0 and abs(q11**11 - q11**2 - q11 - 1) < 1e-14, "Root q11 inaccurate")
    print(f"      PASS: coeff(q^2) vanishes identically at q11 = {q11:.15f}")


def verify_all_11_partitions() -> None:
    print("[3/6] Verifying selected multiplicity-partition separation identities for r <= 4 at D=2...")
    z, s, R, a, b, c = sp.symbols("z s R a b c", positive=True)

    # (a) r = 3, partitions (2,1) vs (1,2): roots of Q_max(s) differ by 4 identically
    f_a = (z / R) ** s * z**2 / (z - 1)
    p1_21 = sp.simplify(sp.diff(f_a, z).subs(z, R))
    root_21 = sp.solve(sp.Eq(p1_21, 0), s)[0]
    f_b = z ** (1 - s) * z**2 / (z - R)
    p2_12 = sp.simplify(sp.diff(f_b, z).subs(z, 1))
    root_12 = sp.solve(sp.Eq(p2_12, 0), s)[0]
    _require(sp.simplify(root_12 - root_21) == 4, "r=3 (2,1) vs (1,2) root diff != 4")

    # (b) r = 3, partition (1,1,1) reflection check
    S1 = a * b + b + 1
    S2 = a * b + a + 1
    xs1 = [a * b / S1, b / S1, 1 / S1]
    xs2 = [a * b / S2, a / S2, 1 / S2]

    def lead_simple(xs):
        r_len = len(xs)
        c0 = xs[0] ** (r_len - 1) / sp.prod(xs[0] - xs[j] for j in range(1, r_len))
        cr = xs[-1] ** (r_len - 1) / sp.prod(xs[-1] - xs[j] for j in range(r_len - 1))
        return sp.together(c0 * cr * xs[-1])

    diff_r3 = sp.factor(sp.together(lead_simple(xs2) / lead_simple(xs1) - 1))
    # Numerator must be -(a - b)*(strictly positive)
    _require(
        sp.simplify(diff_r3.subs(a, b)) == 0,
        "r=3 reflection diff should vanish at a=b",
    )
    quot_r3 = sp.cancel(diff_r3 / (b - a))
    # Check all numerator/denominator coefficients of quot_r3 are positive
    p_num = sp.Poly(sp.expand(sp.numer(quot_r3)), a, b)
    p_den = sp.Poly(sp.expand(sp.denom(quot_r3)), a, b)
    _require(
        all(co > 0 for co in p_num.coeffs()) and all(co > 0 for co in p_den.coeffs()),
        f"r=3 reflection factor not sign-definite: {quot_r3}",
    )

    # (c) r = 4, two-node partitions (3,1), (2,2), (1,3)
    def Q_max_4(k1: int, k2: int) -> sp.Poly:
        S = k1 * R + k2
        m1, m2 = R / S, 1 / S
        f1 = (z / m1) ** s * z**3 / (z - m2) ** k2
        p1 = sp.diff(f1, z, k1 - 1).subs(z, m1) / sp.factorial(k1 - 1)
        f2 = (z / m2) ** (1 - s) * z**3 / (z - m1) ** k1
        p2 = sp.diff(f2, z, k2 - 1).subs(z, m2) / sp.factorial(k2 - 1)
        return sp.Poly(sp.expand(sp.simplify(p1 * p2 * m2)), s)

    q31, q22, q13 = Q_max_4(3, 1), Q_max_4(2, 2), Q_max_4(1, 3)
    sr31 = sp.simplify(-q31.nth(1) / q31.nth(2))
    sr22 = sp.simplify(-q22.nth(1) / q22.nth(2))
    sr13 = sp.simplify(-q13.nth(1) / q13.nth(2))
    # (3,1) vs (1,3): sum of roots differs by 10 identically
    _require(sp.simplify(sr13 - sr31) == 10, "(3,1) vs (1,3) sum_roots diff != 10")
    # (3,1) vs (2,2): sr22 - sr31 = (6R - 4)/(R - 1) > 0 for R > 1
    _require(sp.simplify(sr22 - sr31 - (6 * R - 4) / (R - 1)) == 0, "(3,1) vs (2,2) check failed")
    # (2,2) vs (1,3): sr13 = sr22 iff R = 3/2, where lc(1,3)/lc(2,2) = 5/6 != 1
    _require(sp.solve(sp.Eq(sr13, sr22), R) == [sp.Rational(3, 2)], "(2,2) vs (1,3) root sum eq")
    lc_ratio = sp.simplify((q13.nth(2) / q22.nth(2)).subs(R, sp.Rational(3, 2)))
    _require(lc_ratio == sp.Rational(5, 6), "(2,2) vs (1,3) lc ratio at R=3/2 != 5/6")

    # (d) r = 4, three-node partitions (1,2,1), (2,1,1), (1,1,2)
    S121_1 = a * b + 2 * b + 1
    S121_2 = a * b + 2 * a + 1

    def L121(x1, x2, x3):
        return sp.together((x1**3 / ((x1 - x2) ** 2 * (x1 - x3))) * (x3**4 / ((x3 - x1) * (x3 - x2) ** 2)))

    r121 = sp.cancel((L121(a * b / S121_2, a / S121_2, 1 / S121_2) / L121(a * b / S121_1, b / S121_1, 1 / S121_1) - 1) / (b - a))
    _require(
        all(co > 0 for co in sp.Poly(sp.expand(sp.numer(r121)), a, b).coeffs())
        and all(co > 0 for co in sp.Poly(sp.expand(sp.denom(r121)), a, b).coeffs()),
        "(1,2,1) reflection check failed",
    )

    # (d2) r = 4, three-node repeated-endpoint partitions (2,1,1) vs (1,1,2)
    f_211 = (z / (a * b)) ** s * z**3 / ((z - b) * (z - 1))
    p1_211 = sp.simplify(sp.diff(f_211, z).subs(z, a * b))
    zeta_211 = sp.solve(sp.Eq(p1_211, 0), s)[0]
    f_112 = z ** (1 - s) * z**3 / ((z - a * b) * (z - b))
    p3_112 = sp.simplify(sp.diff(f_112, z).subs(z, 1))
    zeta_112 = sp.solve(sp.Eq(p3_112, 0), s)[0]
    _require(
        sp.simplify(zeta_211.subs({a: b, b: a}, simultaneous=True) - zeta_211 - (a - b) / ((a - 1) * (b - 1))) == 0,
        "(2,1,1) reversal root shift mismatch",
    )
    _require(
        sp.simplify(zeta_112.subs({a: b, b: a}, simultaneous=True) - zeta_112 + (a - b) / ((a - 1) * (b - 1))) == 0,
        "(1,1,2) reversal root shift mismatch",
    )
    _require(
        sp.simplify(zeta_112.subs({a: b, b: a}, simultaneous=True) - zeta_211) == 5,
        "(2,1,1) vs (1,1,2) reversed-ratio root shift != 5",
    )
    S_211 = 2 * a * b + b + 1
    S_112 = a * b + b + 2
    x1_211, x2_211, x3_211 = a * b / S_211, b / S_211, 1 / S_211
    x1_112, x2_112, x3_112 = a * b / S_112, b / S_112, 1 / S_112
    lc_211 = (x1_211**2 / ((x1_211 - x2_211) * (x1_211 - x3_211))) * (
        x3_211**4 / ((x3_211 - x1_211) ** 2 * (x3_211 - x2_211))
    )
    lc_112 = (-x3_112**3 / ((x3_112 - x1_112) * (x3_112 - x2_112))) * (
        x1_112**3 / ((x1_112 - x2_112) * (x1_112 - x3_112) ** 2)
    )
    _require(
        sp.simplify(lc_112 / lc_211 - a * b * (2 * a * b + b + 1) / (a * b + b + 2)) == 0,
        "(1,1,2)/(2,1,1) same-ratio lc ratio mismatch",
    )

    # (e) r = 4, four-node (1,1,1,1): reflection check + other grid orientation check
    Sr4_1 = a * b * c + b * c + c + 1
    Sr4_2 = a * b * c + a * b + a + 1
    xr4_1 = [a * b * c / Sr4_1, b * c / Sr4_1, c / Sr4_1, 1 / Sr4_1]
    xr4_2 = [a * b * c / Sr4_2, a * b / Sr4_2, a / Sr4_2, 1 / Sr4_2]
    rr4 = sp.cancel((lead_simple(xr4_2) / lead_simple(xr4_1) - 1) / (c - a))
    _require(
        all(co > 0 for co in sp.Poly(sp.expand(sp.numer(rr4)), a, b, c).coeffs())
        and all(co > 0 for co in sp.Poly(sp.expand(sp.denom(rr4)), a, b, c).coeffs()),
        "(1,1,1,1) reflection check failed",
    )

    # Other grid orientation (1, q^2, q^3, q^4) vs (1, q, q^3, q^4): deletions k=1, l=2 from {0,1,2,3,4}
    q = sp.Symbol("q", positive=True)
    T = sum(q**i for i in range(5))
    L = q**4
    eq_12 = sp.factor((L + 1 - q - q**2) * T + q**3 - L)
    # Must factor as (q - 1)*(q + 1)*(q^5 + q^3 - q^2 + q - 1) or similar with no root > 1
    # Check: for q > 1, q^5 + q^3 - q^2 + q - 1 = q^5 + q^2*(q - 1) + (q - 1) > 0!
    other_fac = q**5 + q**3 - q**2 + q - 1
    _require(
        sp.rem(sp.Poly(sp.expand(eq_12), q), sp.Poly(other_fac, q)) == 0,
        "Unexpected factorization for (k=1, l=2) grid pair",
    )
    _require(
        sp.expand(other_fac - (q**5 + q**2 * (q - 1) + (q - 1))) == 0,
        "Positivity decomposition of q^5 + q^3 - q^2 + q - 1 failed",
    )
    print("      PASS: Selected symbolic partition separation identities for r <= 4 verified.")


def verify_general_rank_noninjectivity(q: sp.Symbol) -> None:
    print("[4/6] Verifying general-rank r >= 4 deleted-node non-injectivity...")
    for r in range(4, 11):
        k, l = r - 2, r - 1
        T = sum(q**i for i in range(r + 1))
        L = q**r
        fr = sp.expand((L + 1 - q**k - q**l) * T + q ** (k + l) - L)
        _require(fr.subs(q, 1) == 0, f"f_{r}(1) != 0")
        d1 = sp.diff(fr, q).subs(q, 1)
        _require(d1 == r * (3 - r) and d1 < 0, f"f_{r}'(1) = {d1} != {r*(3-r)}")
        if r in (4, 5, 6):
            # Extract the irreducible factor with a root > 1 and verify full G equality
            facs = sp.factor_list(fr, q)[1]
            # Find factor that changes sign on (1, 10)
            chosen = None
            for fac, _ in facs:
                if fac.subs(q, 1) < 0 and fac.subs(q, 10) > 0:
                    chosen = fac
                    break
            _require(chosen is not None, f"No sign-changing factor found for r={r}")
            expA = [i for i in range(r + 1) if i != k]
            expB = [i for i in range(r + 1) if i != l]
            verify_G_equal_mod(expA, expB, chosen, q)
    print("      PASS: Finite symbolic checks for r=4..10 (f_r) and r=4,5,6 (full G_A==G_B) passed (all-r proof is analytic).")


def verify_rank6_tensor_product_collision(q: sp.Symbol) -> None:
    print("[5/6] Verifying rank-6 tensor-product joint-error collision (q^8 = q^2 + 1)...")
    poly6 = q**8 - q**2 - 1
    expA = sorted(a + b for a in [0, 1, 2] for b in [0, 4])
    expB = sorted(a + b for a in [0, 2, 5] for b in [0, 1])
    _require(expA == [0, 1, 2, 4, 5, 6] and expB == [0, 1, 2, 3, 5, 6], "Tensor exponents mismatch")
    verify_G_equal_mod(expA, expB, poly6, q)

    xsA = [q**a for a in expA]
    xsB = [q**a for a in expB]
    pA = sum(x**2 for x in xsA) / sum(xsA) ** 2
    pB = sum(x**2 for x in xsB) / sum(xsB) ** 2
    pdiff = sp.factor(sp.together(pB - pA))
    # Verify complete factorization and positivity of every factor
    expected_num = (
        2 * q**3 * (q - 1) ** 2 * (q**2 + q + 1) * (q**9 - q**2 - 1) * sum(q**j for j in range(7))
    )
    expected_den = ((1 + q + q**2) * (1 + q**4) * (1 + q**2 + q**5) * (1 + q)) ** 2
    _require(sp.simplify(pdiff - expected_num / expected_den) == 0, "Exact rank-6 purity factorization mismatch")
    _require(
        sp.expand((q**9 - q**2 - 1) - q * poly6 - (q - 1) * (q**2 + 1)) == 0,
        "Algebraic identity for q^9 - q^2 - 1 failed",
    )
    q6 = float(sp.nsolve(poly6, q, 1.105))
    _require(q6 > 1.0 and abs(q6**8 - q6**2 - 1) < 1e-14, "Root q6 inaccurate")
    vA = float(pA.subs(q, q6))
    vB = float(pB.subs(q, q6))
    _require(vB > vA, "Purity B must strictly exceed Purity A at rank 6")
    print(f"      PASS: q6 = {q6:.15f}, Tr(M_A^2) = {vA:.12f} < Tr(M_B^2) = {vB:.12f}")


def verify_analytic_purity_boundary() -> None:
    print("[6/6] Verifying exact analytic r=1 boundary for universal 3-expectation purity formula...")
    D_sym = sp.Symbol("D", positive=True)
    A = sp.gamma(3) * sp.gamma(sp.Rational(1, 2)) ** 2 / D_sym
    B = sp.gamma(sp.Rational(3, 2)) ** 2 / D_sym
    C = sp.gamma(2) * sp.gamma(sp.Rational(3, 2)) * sp.gamma(sp.Rational(1, 2)) / D_sym
    _require(sp.simplify(A * B / C**2 - 1) == 1, "r=1 analytic purity check failed")
    print("      PASS: Exact r=1 analytic check A*B/C^2 - 1 = 1.")


def verify_monte_carlo_regression(q4: float) -> None:
    print("[MC]  Running optional Monte Carlo regression suite (N=400,000)...")
    rng = np.random.default_rng(20261208)
    lam = np.array([0.45, 0.28, 0.17, 0.10])
    r = len(lam)
    D = 5
    N = 400000
    G = (rng.standard_normal((N, D, r)) + 1j * rng.standard_normal((N, D, r))) / np.sqrt(2.0)
    U = np.sum((np.abs(G) ** 2) * lam[None, None, :], axis=2)
    trW_tilde = np.sum(U, axis=1)
    trW = trW_tilde / D
    X = U / trW_tilde[:, None]

    # (a) Universal 3-expectation Choi purity formula
    eA = np.mean(trW * (X[:, 0] ** 2) / np.sqrt(X[:, 1] * X[:, 2]))
    eB = np.mean(trW * np.sqrt(X[:, 0] * X[:, 1]))
    eC = np.mean(trW * X[:, 0] * np.sqrt(X[:, 1] / X[:, 2]))
    pur_est = eA * eB / (eC**2) - 1.0
    pur_true = float(np.sum(lam**2))
    _require(abs(pur_est - pur_true) < 0.01, f"Purity MC mismatch: {pur_est} vs {pur_true}")

    # (b) Optimal R - 1 = 3 bounded expectations recovery (R = 4), including repeated-eigenvalue test
    for label, test_lam in [("distinct", lam), ("repeated", np.array([0.4, 0.4, 0.2]))]:
        rt = len(test_lam)
        Gt = (rng.standard_normal((N, D, rt)) + 1j * rng.standard_normal((N, D, rt))) / np.sqrt(2.0)
        Ut = np.sum((np.abs(Gt) ** 2) * test_lam[None, None, :], axis=2)
        trWt_tilde = np.sum(Ut, axis=1)
        trWt = trWt_tilde / D
        Xt = Ut / trWt_tilde[:, None]
        bA = float(np.mean(trWt * (Xt[:, 0] ** 0.25) * (Xt[:, 1] ** 0.75)))
        bB = float(np.mean(trWt * np.sqrt(Xt[:, 0] * Xt[:, 1])))
        bC = float(np.mean(trWt * ((Xt[:, 0] * Xt[:, 1] * (Xt[:, 2] ** 2)) ** 0.25)))
        m2_est = math.sqrt(D * bB)
        m1_est = math.sqrt(D * bC / m2_est)
        m3_est = D * bA / m1_est
        m1_true = float(np.mean(Ut[:, 0] ** 0.25))
        m2_true = float(np.mean(Ut[:, 0] ** 0.5))
        m3_true = float(np.mean(Ut[:, 0] ** 0.75))
        _require(abs(m1_est - m1_true) < 0.005, f"Optimal 3-exp m1 mismatch ({label}): {m1_est} vs {m1_true}")
        _require(abs(m2_est - m2_true) < 0.005, f"Optimal 3-exp m2 mismatch ({label}): {m2_est} vs {m2_true}")
        _require(abs(m3_est - m3_true) < 0.005, f"Optimal 3-exp m3 mismatch ({label}): {m3_est} vs {m3_true}")

    # (c) Algebraic D >= R + 1 formula for h_2, h_3, h_4
    for k in (2, 3, 4):
        ak = 1.0 - 1.0 / k
        Ak = np.mean(trW * (X[:, 0] ** k) * np.prod(X[:, 1 : k + 1] ** (-ak), axis=1))
        Bk = np.mean(trW * (X[:, 0] ** ak) * (X[:, 1] ** (1.0 / k)))
        Ck = np.mean(trW * X[:, 0] * (X[:, 1] ** (-ak)) * (X[:, 2] ** ak))
        Ek = np.mean(trW * np.prod(X[:, :k] ** (1.0 / k), axis=1))
        hk_est = (Ak * (Bk**k)) / ((Ck**k) * Ek * math.factorial(k))
        # Exact h_k(lam)
        h = np.zeros(k + 1)
        h[0] = 1.0
        for x in lam:
            for m in range(1, k + 1):
                h[m] += x * h[m - 1]
        _require(abs(hk_est - h[k]) / h[k] < 0.03, f"h_{k} MC mismatch: {hk_est} vs {h[k]}")

    # (d) Direct D=2 Monte Carlo check on the colliding rank-4 pair
    lamA = np.array([1.0, q4, q4**2, q4**4])
    lamA /= lamA.sum()
    lamB = np.array([1.0, q4, q4**3, q4**4])
    lamB /= lamB.sum()
    G2 = (rng.standard_normal((N, 2, 4)) + 1j * rng.standard_normal((N, 2, 4))) / np.sqrt(2.0)
    moms = []
    for lvec in (lamA, lamB):
        GL = G2 * np.sqrt(lvec)[None, None, :]
        W2 = np.einsum("nij,nkj->nik", GL, GL.conj()) / 2.0
        tr2 = np.real(W2[:, 0, 0] + W2[:, 1, 1])
        tr2_sq = np.real(np.einsum("nij,nji->n", W2, W2))
        r2 = 2.0 * tr2_sq / (tr2**2) - 1.0
        moms.append(np.array([np.mean(tr2 * (r2**k)) for k in range(1, 5)]))
    max_rel = float(np.max(np.abs(moms[0] - moms[1]) / moms[0]))
    _require(max_rel < 0.005, f"D=2 colliding pair MC mismatch: {max_rel}")
    print(f"      PASS: Purity MC={pur_est:.5f} (true {pur_true:.5f}), m1={m1_est:.5f} (true {m1_true:.5f}), D=2 max rel diff={max_rel:.2e}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify C19 symbolic identities (and optional Monte Carlo regression).")
    parser.add_argument(
        "--monte-carlo",
        action="store_true",
        help="Also run the optional Monte Carlo regression suite.",
    )
    args = parser.parse_args()

    q = sp.Symbol("q", positive=True)
    q4 = verify_rank4_collision(q)
    verify_interior_cancellation(q)
    verify_all_11_partitions()
    verify_general_rank_noninjectivity(q)
    verify_rank6_tensor_product_collision(q)
    verify_analytic_purity_boundary()
    if args.monte_carlo:
        verify_monte_carlo_regression(q4)
        print("\nALL 6 EXACT SYMBOLIC SUITES + OPTIONAL MONTE CARLO REGRESSION PASSED.")
    else:
        print("\nALL 6 EXACT SYMBOLIC VERIFICATION SUITES PASSED (pass --monte-carlo for optional MC regression).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
