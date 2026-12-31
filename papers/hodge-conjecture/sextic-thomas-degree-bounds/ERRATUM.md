# Correction to Theorem 3.1(1) · 31 December 2026

The 30 December version identified a rational vector of the Jacobian ring with a rational Betti class. We retract that identification. The distinction and the conjugate pair below were pointed out in the circulated draft *Seven degrees*, p. 8. The argument is included here so the correction can be checked independently.

On the Fermat sextic write $F=\sum x_i^6$, and use ordinary Griffiths residues of $x^{\beta-1}\Omega/F^3$, where $\Omega$ is the standard projective volume numerator. The entries of $\beta$ lie between 1 and 5 and sum to 18. For the Stanley polynomial the coefficient is $c_\beta=12!/\prod_i(\beta_i-1)!$.

Take the nonnegative real simplex on $F=1$ and apply the product of differences $1-g_i$ on chains, where $g_i$ multiplies coordinate $i$ by a primitive sixth root $\zeta$. Each face is fixed by the corresponding rotation. Thus the result projects to a closed integral cycle in the complement. Substitution $t_i=x_i^6$ and the Dirichlet integral give the period, up to a common nonzero scalar,

$$
P_\beta=\prod_i(1-\zeta^{\beta_i})\Gamma(\beta_i/6).
$$

Conjugation exchanges the two character projectors for $\beta=(1,1,4,4,4,4)$ and $\bar\beta=6-\beta$. If a single scalar made the class real, their weighted absolute periods on this cycle would agree. This criterion is unchanged by the common Tate normalization in the residue isomorphism. The cyclotomic absolute values cancel. Instead we get

$$
\frac{|c_\beta P_\beta|}{|c_{\bar\beta}P_{\bar\beta}|}
=\frac{(4!)^2}{(3!)^4}
\left(\frac{\Gamma(1/6)\Gamma(2/3)^2}{\Gamma(5/6)\Gamma(1/3)^2}\right)^2
=\frac49\,2^{2/3}.
$$

The last equality follows by dividing the gamma duplication identities at $1/6$ and $1/3$. The cube is $256/729$. The original vector fails even projective reality.

## Replacement

The multiplication matrix still has rank 426 in the polynomial basis. Therefore its determinant cuts out a proper closed subset of the complex middle residue space. The rational primitive Betti Hodge space spans this space over $\mathbf C$. Indeed both units modulo six preserve the middle character condition. Equivalently see the basis in [Braun, Fortin, Lopez Garcia and Villaflor Loyola, Theorem 1](https://arxiv.org/pdf/2401.00470#page=13). Rational points of this rational form are Zariski dense, so there exists a rational algebraic class with the required rank.

Use any such class in parts (2)–(4). The rigidity and support arguments use injectivity of multiplication. For lower degrees it follows by multiplying a putative annihilator up to degree six, using the perfect socle pairing. This also explains the scope of the sextic examples in Track 7. In other degrees a complex full-rank open set alone does not supply a rational point.

The [verifier](track6_verify_all.py) checks the matrix ranks and the rational arithmetic after duplication. The period integral and the density argument are mathematical arguments outside the program.
