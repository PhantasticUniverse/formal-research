#!/usr/bin/env python3
"""
Rigorous two-sided certified enclosure for the BB84 one-way secret-key error threshold p*:
    p* in [1311510107076601/10000000000000000, 1464466094067263/10000000000000000]
          = [0.1311510107076601, 0.1464466094067263].

Both endpoints are independently certified from scratch:
1. Lower bound (80-digit outward-rounded mpmath.iv): noisy preprocessing (q = (1 - 10^-9)/2)
   + m-bit repetition (cat) code, using the Smith-Renes-Smolin (2008) / Kern-Renes (2008)
   data-processing reduction to independent bit/phase errors (t = p^2), Audenaert (2014, Thm. 14)
   H(V|U E^m) >= 2 P_err(sigma_0, sigma_1), and the Nussbaum-Szkola (2009, Thm. 2.2) Quantum
   Chernoff bound with explicit finite block-length witness m = 10^72.
2. Upper bound (100% exact algebraic arithmetic over Q(sqrt(2), i)): explicit 3-qubit (8x8)
   Bell-twirled Y-equator phase-covariant 1->2 cloner symmetric extension rho_{ABB'}
   (Moroder-Curty-Lutkenhaus 2006) verified via exact equality (==) to be positive
   semidefinite, trace-1, B<->B'-symmetric, and having Bell-diagonal marginal with
   bit and phase error rates both equal to (2 - sqrt(2))/4 < u.
"""
from fractions import Fraction
import json
import mpmath as mp


def certify_lower_bound(p_num, p_den, delta_num=1, delta_den=10**9):
    """
    Certify p* >= p = p_num / p_den via the exact finite-q Quantum Chernoff inequality
        Q_{1/2}(rho_{pq}, Z rho_{pq} Z) > 2 * sqrt(p_tilde * (1 - p_tilde))
    at q = (1 - delta) / 2 in 80-digit outward-rounded mpmath.iv.
    """
    mp.iv.dps = 80
    p = mp.iv.mpf(p_num) / mp.iv.mpf(p_den)
    delta = mp.iv.mpf(delta_num) / mp.iv.mpf(delta_den)
    q = (1 - delta) / 2

    # Bob's effective bit-error rate p_tilde = p*(1-q) + (1-p)*q = (1 - delta*(1 - 2p)) / 2
    p_tilde = p * (1 - q) + (1 - p) * q
    B_base = 2 * mp.iv.sqrt(p_tilde * (1 - p_tilde))

    # Eve's qubit state rho_{pq} = (1/2)(I + r_z sigma_z + r_x sigma_x)
    # Exact closed-form Q_{1/2}(rho_{pq}, Z rho_{pq} Z) = (r_z^2 + r_x^2 * sqrt(1 - r^2)) / r^2
    rz = 1 - 2 * p
    rx = 2 * delta * mp.iv.sqrt(p * (1 - p))
    r2 = rz * rz + rx * rx
    assert (1 - r2).a > 0
    Q12 = (rz * rz + rx * rx * mp.iv.sqrt(1 - r2)) / r2

    # Cross-check Q12 directly from explicit 2x2 matrix square root in mpmath.iv
    r = mp.iv.sqrt(r2)
    lam_p = (1 + r) / 2
    lam_m = (1 - r) / 2
    alpha = (mp.iv.sqrt(lam_p) + mp.iv.sqrt(lam_m)) / 2
    beta = (mp.iv.sqrt(lam_p) - mp.iv.sqrt(lam_m)) / 2
    # rho_{pq}^{1/2} = [[alpha + beta*rz/r, beta*rx/r], [beta*rx/r, alpha - beta*rz/r]]
    s00 = alpha + beta * rz / r
    s11 = alpha - beta * rz / r
    s01 = beta * rx / r
    # Tr(rho^{1/2} Z rho^{1/2} Z) = s00^2 + s11^2 - 2*s01^2
    Q12_mat = s00 * s00 + s11 * s11 - 2 * s01 * s01
    assert abs(Q12.mid - Q12_mat.mid) < mp.mpf("1e-70")

    gap = Q12_mat - B_base
    assert gap.a > 0, f"Lower bound failed: Q12 - B_base = {gap} is not strictly positive"

    # Explicit finite block-length witness m = 10^72 (Nussbaum-Szkola 2009, Thm. 2.2 / eq. (10) + Chebyshev):
    # H(V | U E^m) >= (3/8) * Q_{1/2}^m * exp(-8*sqrt(m)) > B_base^m
    assert (lam_p / lam_m).b < 8, "Eigenvalue ratio lam_p / lam_m >= 8"
    m_wit = mp.iv.mpf(10) ** 72
    sqrt_m_wit = mp.iv.mpf(10) ** 36
    fin_margin = m_wit * mp.iv.log(Q12_mat / B_base) - 8 * sqrt_m_wit - mp.iv.log(mp.iv.mpf(8) / 3)
    assert fin_margin.a > 0, f"Finite block-length witness m=10^72 failed: {fin_margin}"
    return gap


def certify_upper_bound(u_num, u_den):
    """
    Certify p* <= u_num / u_den in 100% exact algebraic arithmetic over Q(sqrt(2), i):
    constructs the 8x8 3-qubit Bell-twirled Y-equator phase-covariant 1->2 cloner state
    rho_{ABB'} = (1/4) sum_{P in {I,X,Y,Z}} |v_P><v_P|, and proves via exact equality (==):
      - exact normalization <psi_y | psi_y> = 1 (hence PSD with trace 1),
      - exact B <-> B' swap symmetry of rho_{ABB'},
      - exact Bell-diagonality of rho_AB = Tr_{B'}(rho_{ABB'}) with eigenvalues
        ((3+2*sqrt(2))/8, 1/8, (3-2*sqrt(2))/8, 1/8),
      - exact e_X = e_Z = (2 - sqrt(2))/4 < u_num / u_den (via exact integer squaring).
    """
    F = Fraction

    class Q2I:
        __slots__ = ("a", "b", "c", "d")  # (a + b*sqrt(2)) + i*(c + d*sqrt(2))

        def __init__(self, a=0, b=0, c=0, d=0):
            self.a = F(a)
            self.b = F(b)
            self.c = F(c)
            self.d = F(d)

        def __add__(self, o):
            return Q2I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

        def __sub__(self, o):
            return Q2I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

        def __neg__(self):
            return Q2I(-self.a, -self.b, -self.c, -self.d)

        def __mul__(self, o):
            ra = self.a * o.a + 2 * self.b * o.b - (self.c * o.c + 2 * self.d * o.d)
            rb = self.a * o.b + self.b * o.a - (self.c * o.d + self.d * o.c)
            ia = self.a * o.c + 2 * self.b * o.d + (self.c * o.a + 2 * self.d * o.b)
            ib = self.a * o.d + self.b * o.c + (self.c * o.b + self.d * o.a)
            return Q2I(ra, rb, ia, ib)

        def conj(self):
            return Q2I(self.a, self.b, -self.c, -self.d)

        def __eq__(self, o):
            return self.a == o.a and self.b == o.b and self.c == o.c and self.d == o.d

    ZERO = Q2I(0)
    ONE = Q2I(1)
    HALF = Q2I(F(1, 2))
    QUARTER = Q2I(F(1, 4))
    INV_S2 = Q2I(0, F(1, 2))
    I_INV_S2 = Q2I(0, 0, 0, F(1, 2))

    c0 = HALF
    c1 = HALF * INV_S2
    psi = [ZERO] * 8
    psi[0] = c0
    psi[1] = c1
    psi[2] = c1
    psi[5] = c1
    psi[6] = c1
    psi[7] = c0

    Uy = [[INV_S2, INV_S2], [I_INV_S2, -I_INV_S2]]
    Uy_c = [[x.conj() for x in row] for row in Uy]

    psi_y = [ZERO] * 8
    for i in range(2):
        for j in range(2):
            for k in range(2):
                acc = ZERO
                for a in range(2):
                    for b in range(2):
                        for c_ in range(2):
                            val = psi[4 * a + 2 * b + c_]
                            if val != ZERO:
                                acc = acc + Uy_c[i][a] * Uy[j][b] * Uy[k][c_] * val
                psi_y[4 * i + 2 * j + k] = acc

    norm_sq = ZERO
    for x in psi_y:
        norm_sq = norm_sq + x * x.conj()
    assert norm_sq == ONE

    I2 = [[ONE, ZERO], [ZERO, ONE]]
    X = [[ZERO, ONE], [ONE, ZERO]]
    Y = [[ZERO, Q2I(0, 0, -1, 0)], [Q2I(0, 0, 1, 0), ZERO]]
    Z = [[ONE, ZERO], [ZERO, -ONE]]

    rho3 = [[ZERO for _ in range(8)] for _ in range(8)]
    for P in (I2, X, Y, Z):
        Pc = [[x.conj() for x in row] for row in P]
        v = [ZERO] * 8
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    acc = ZERO
                    for a in range(2):
                        for b in range(2):
                            for c_ in range(2):
                                acc = acc + Pc[i][a] * P[j][b] * P[k][c_] * psi_y[4 * a + 2 * b + c_]
                    v[4 * i + 2 * j + k] = acc
        for r in range(8):
            for c_ in range(8):
                rho3[r][c_] = rho3[r][c_] + QUARTER * v[r] * v[c_].conj()

    for a in range(2):
        for b in range(2):
            for c_ in range(2):
                for d in range(2):
                    for e in range(2):
                        for f in range(2):
                            assert rho3[4 * a + 2 * b + c_][4 * d + 2 * e + f] == rho3[4 * a + 2 * c_ + b][4 * d + 2 * f + e]

    rho_AB = [[ZERO for _ in range(4)] for _ in range(4)]
    for a in range(2):
        for b in range(2):
            for d in range(2):
                for e in range(2):
                    rho_AB[2 * a + b][2 * d + e] = (
                        rho3[4 * a + 2 * b + 0][4 * d + 2 * e + 0]
                        + rho3[4 * a + 2 * b + 1][4 * d + 2 * e + 1]
                    )

    bell = [
        [INV_S2, ZERO, ZERO, INV_S2],
        [ZERO, INV_S2, INV_S2, ZERO],
        [ZERO, INV_S2, -INV_S2, ZERO],
        [INV_S2, ZERO, ZERO, -INV_S2],
    ]
    Bmat = [[ZERO for _ in range(4)] for _ in range(4)]
    for r in range(4):
        for c_ in range(4):
            acc = ZERO
            for i in range(4):
                for j in range(4):
                    acc = acc + bell[r][i] * rho_AB[i][j] * bell[c_][j]
            Bmat[r][c_] = acc

    for r in range(4):
        for c_ in range(4):
            if r != c_:
                assert Bmat[r][c_] == ZERO

    qI, qX, qY, qZ = [Bmat[r][r] for r in range(4)]
    assert qI == Q2I(F(3, 8), F(1, 4))
    assert qX == Q2I(F(1, 8))
    assert qY == Q2I(F(3, 8), F(-1, 4))
    assert qZ == Q2I(F(1, 8))
    assert qI + qX + qY + qZ == ONE
    eX = qX + qY
    eZ = qZ + qY
    assert eX == eZ == Q2I(F(1, 2), F(-1, 4))

    lhs = 2 * u_den - 4 * u_num
    assert lhs <= 0 or lhs * lhs < 2 * u_den * u_den, f"Upper bound failed: u={u_num}/{u_den}"
    return eX


def main():
    p_num, p_den = 1311510107076601, 10**16
    u_num, u_den = 1464466094067263, 10**16
    certify_lower_bound(p_num, p_den)
    certify_upper_bound(u_num, u_den)
    print(json.dumps({"interval": [f"{p_num}/{p_den}", f"{u_num}/{u_den}"]}))


if __name__ == "__main__":
    main()
