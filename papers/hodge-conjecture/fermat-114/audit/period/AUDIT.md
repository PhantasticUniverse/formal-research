# Degree 114 · A period test for the three marked packets

The signed scalar $-72\gamma$ is a weighted sum of **ratios** of projective periods in a specified marking. Multiplying by $\gamma$ gives the rational Betti evaluation $216$. Neither number is the self-intersection of the proposed class. This note derives an explicit de Rham test and gives exact algebraic factors for all 108 periods. Its conclusions about periods are independent of the proposed geometric proof.

The objects being checked are the Hodge lab's [Pham trace construction](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/FERMAT-114-PHAM-TRACE-BETTI-BRIDGE-20261230.md), [marking audit](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/FERMAT-114-PHAM-MARKING-20261230.md) and [signed seed test](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/FERMAT-114-PHAM-SEED-TEST-20261231.md). We supply the comparison with projective residues and specify the chart and orientation.

## 1. Fixing the marking

Let $d=114$, $X=\{F=\sum_{j=0}^5 x_j^d=0\}\subset\mathbf P^5$, $\epsilon=\exp(\pi i/d)$, $\zeta=\epsilon^2$, $K=\mathbf Q(\zeta)$ and $U=(\mathbf Z/d)^\times$. The coordinate rotations $g_j$ by $\zeta$ generate $G=\mu_d^6/\Delta\mu_d$ of order $N=d^5$. They act by pushforward on homology. Write $\chi_b(g_j)=\zeta^{b_j}$ and
$$
 E_b=N^{-1}\sum_{g\in G}\chi_b(g)^{-1}g,\qquad P_O=\sum_{u\in U}E_{ua}.
$$
Each $O=Ua$ uses one of the ordered representatives
$$
 (1,7,78,79,86,91),\quad (1,13,43,72,103,110),\quad (1,13,43,80,102,103).
$$
Reduce entries to $1,\ldots,d-1$. All 108 words sum to $3d$. For the simplex $\Delta$ take $[\epsilon:y_1:\cdots:y_5]$ with real $y_j\ge0$ and $\sum y_j^d=1$, oriented by $dy_1\wedge\cdots\wedge dy_4$ on the interior. Set
$$
 \delta=\prod_{j=1}^5 (1-g_j)\Delta,\qquad
 z=P_O\delta,\qquad c=(g_0^{76}-g_0^{38})z .
$$
Each face cancels because its corresponding rotation fixes it. This gives a primitive integral cycle $\delta$ and rational cycles in singular homology $z,c$. For primitivity one can also use that the hyperplane bundle trivializes in this chart. The projector is rational by the Galois permutation of its terms.

[Pham's theorem as presented by Looijenga, Prop. 2.1 and Cor. 2.2](https://arxiv.org/pdf/1005.1733#page=4) gives the primitive rational homology presentation and intersection form. Over $K$ there is one line per character having no zero entry. See also [Sertöz, §§4.1–4.4, especially Cor. 4.8 and Thm. 4.19](https://arxiv.org/pdf/1803.08068#page=16) for the simplex and periods. His last slot is the constant slot, with a minus sign in the Fermat equation, and he uses inverse rotations. Replacing our five rotations with their inverses multiplies $\delta$ by $-g_0$, preserving the intersection form and changing each period by the phase $-\zeta^{b_0}$. The formulas below use our fixed marking throughout. Translating the simplex or reversing its orientation changes the target along with the denominator.

## 2. The projective period

Use $\Omega=\sum_{j=0}^5(-1)^j x_j\,dx_0\wedge\cdots\widehat{dx_j}\cdots\wedge dx_5$. Define
$$
 R_b=\mathrm{Res}_X\frac{x^{b-\mathbf 1}\Omega}{F^3},
 \qquad w_b=\prod_{j=0}^5(1-\zeta^{b_j}).
$$
Our residue integrates by $(2\pi i)^{-1}$ times a tube integral, with the positive normal circle first. The pullback $g^*R_b=\chi_b(g)R_b$. The exact period in this convention is
$$
 \boxed{D_b=\int_\delta R_b=-\frac{w_b}{4\pi i N}\prod_{j=0}^5\Gamma(b_j/d)\ne0.}
$$

Indeed put $t=\sum y_j^d$ and $A=\sum_{j=1}^5 b_j/d=3-b_0/d$. Sweep the simplex by $y\mapsto t^{1/d}y$ around a small circle about 1, using the branch equal to 1 at 1. On the chart the numerator becomes $\epsilon^{b_0}\prod_{j=1}^5 y_j^{b_j-1}\,dy_1\wedge\cdots\wedge dy_5$. On a positive real fiber substitute $s_j=y_j^d$. Moving $dt$ past four differentials gives sign $+1$. The [Dirichlet integral](https://dlmf.nist.gov/5.14) gives the radial factor
$$
 \frac{\epsilon^{b_0}}{N}\frac{\prod_{j=1}^5\Gamma(b_j/d)}{\Gamma(A)}
 \frac{t^{A-1}\,dt}{(t-1)^3}.
$$
The scaling gives the same factor on the circle by analytic continuation. The rotations contribute $\prod_{j=1}^5(1-\zeta^{b_j})$. The residue of the radial fraction is $(A-1)(A-2)/2$, leaving $1/(2\Gamma(1-b_0/d))$ in place of $1/\Gamma(A)$. [Euler reflection](https://dlmf.nist.gov/5.5#E3) and $\epsilon^{b_0}\sin(\pi b_0/d)=(\zeta^{b_0}-1)/(2i)$ give the box. Omitting the pole-order factor would give an affine integral of a different differential.

By the character identity, $\int_{E_{b'}\delta}R_b=\mathbf 1_{b=b'}D_b$. Thus every displayed projection of $\delta$ is nonzero, independently of the intersection calculation. In the convention of Poincaré duality, pushforward on homology corresponds to inverse pullback on cohomology. Inversion preserves each orbit. The pole order and balance give type $(2,2)$ on these lines, also seen from the primitive residue description and the complementary word $-b$ having the same pole order.

## 3. Reconstructing an actual class from its periods

For any $v\in H_4(X,\mathbf Q)$ put $r_b(v)=\int_v R_b/D_b$. This is exactly the coefficient of $E_b\delta$ in $E_bv$ by the preceding one-dimensional calculation. In particular, $r_b(v)\in K$ and $r_{ua}(v)=\sigma_u(r_a(v))$ for $\sigma_u(\zeta)=\zeta^u$. This Galois assertion concerns **ratios**, obtained in the Betti basis. No Galois action on unnormalized transcendental integrals is needed.

Let $\gamma=\zeta^{38}-\zeta^{76}$, so $\gamma^2=-3$ and $\sigma_u\gamma=\chi_3(u)\gamma$ for the nontrivial character modulo 3. Then
$$
 r_{ua}(z)=1,\qquad r_{ua}(c)=\zeta^{76u}-\zeta^{38u}=-\sigma_u\gamma .
$$
In particular, every one of the 36 components of $c$ is nonzero. For a rational surface cycle $Z$ on $X$ this gives a **necessary and sufficient** test for the projected homology class.
$$
 P_O[Z]=c\quad\Longleftrightarrow\quad
 \int_Z R_a=-\gamma D_a .
$$
The forward implication is evaluation and the reverse follows by Galois covariance. The equality tests the projection only. Also, if $r=r_a([Z])\ne0$, write $-\gamma/r=f(\zeta)$ for $f\in\mathbf Q[T]$ of degree below 36. Then $f(g_0)P_O Z$ is a rational algebraic cycle representing $c$. This uses ordinary translates of cycles and gives a normalization procedure once a cycle and its coefficient are known.

For the signed profile $p(b)_j=\#(b_i=j)-\#(b_i=d-j)$, $1\le j\le 56$, the marked image of $P_Ov$ is $\sum_u r_{ua}(v)p(ua)$. Using the normalized separator of the profile audit, $p(ua)\cdot z_\lambda=2\chi_3(u)$. Here is an independent characterization of the normalization. Extend the coordinates of $z_\lambda$ to an odd function on residues, taking $4\chi_3(j)/9$ for units $j$, $2\chi_3(j/2)/9$ when $\gcd(j,d)=2$, and zero elsewhere. Its squared norm on slots 1 through 56 is $40/9$. The script verifies orthogonality both to the rows $(2[uj]_d-d)_{j=1}^{56}$ for units $u$ and to all balanced four-letter profiles. It groups pairs $(i,j)$ by the vector of least-residue sums $([ui]_d+[uj]_d)_u$. Pair differences inside each group span the four-letter profiles by negating the last two letters of any balanced quadruple. These differences are orthogonal to the rows by construction. The two ranks modulo 101 are 18 and 37 respectively. These lower bounds over $\mathbf Q$ are exact since the two spaces and the nonzero separator are mutually orthogonal in dimension 56. This recovers the unique separator line, scaled to value 2 at the first representative.

Hence the profile pairing is exactly the integral of $\eta_O/\gamma$, where
$$
 \eta_O=\sum_{u\in U}2\sigma_u(\gamma)\frac{R_{ua}}{D_{ua}},\qquad
 \int_v\eta_O=\mathrm{Tr}_{K/\mathbf Q}(2\gamma r_a(v)).
$$
This proves $\eta_O$ is rational **in Betti cohomology**. It vanishes off this packet. In particular
$$
 \int_z\eta_O=0,\qquad
 \int_c\eta_O=\mathrm{Tr}(6)=216,\qquad
 \int_c\eta_O/\gamma=-72\gamma .
$$
The untwisted values $2\chi_3(u)$ cannot come from a rational Betti functional evaluated on $E_{ua}\delta$, because the rational value 2 would have to stay fixed under every embedding. The profile map depends on the marking and loses information. For example $z$ is nonzero while its profile is zero by cancellation under $u\mapsto -u$.

## 4. Intersection check and algebraic values

The coefficient of the identity in $\delta\star\delta=\prod_{j=0}^5(1-g_j)$ gives ordinary intersection, with the dimension-four sign positive. Applying the idempotents gives $(E_b\delta,E_{-b}\delta)=w_b/N$, and zero for other partners. In the coordinate $r_a$ the packet pairing is $N^{-1}\mathrm{Tr}(w_a r\overline{s})$. Since $\overline{w_a}=w_a$, the Betti dual to $\eta_O$ has coordinate $s=-2N\gamma/w_a$. For each orbit
$$
 \mathrm{Tr}(w_a)=152,\qquad
 (z,z)=152/N=1/126672012,\qquad
 (c,c)=456/N=1/42224004.
$$
The trace was checked both in the cyclotomic power basis and by summing the Ramanujan sums on all 64 subsets with alternating signs.

For use with algebraic de Rham calculations, [radicals.csv](radicals.csv) gives exact positive radical factors for every row.
$$
 H_b=\frac{\prod_j\Gamma(b_j/d)}{(2\pi)^3}
 =2^{e_2}3^{e_3}19^{e_{19}}\prod_{j=1}^{56}(2\sin(\pi j/d))^{e_{s_j}},
 \qquad \frac{D_b}{(2\pi i)^2}=-\frac{i w_b}{2N}H_b .
$$
The exponents come from the corresponding columns. All roots use their positive real branches. The normalized target for $c$ is the right hand side times $-\sigma_u\gamma$. No assertion that all radicals lie in $K$ is needed.

In particular we can write the **class itself** in the algebraic residue basis. Use Betti Poincaré duality with no Tate factor on $\mathrm{PD}(c)$, and identify complex de Rham and Betti cohomology by integration. Then
$$
 (2\pi i)^2\mathrm{PD}(c)
 =\sum_{u\in U}\frac{2i\,\sigma_u(\gamma)}{H_{ua}}R_{ua}.
$$
Indeed its Betti evaluation before the Tate factor on $E_{ua}\delta$ is $w_{ua}\sigma_u(\gamma)/N$, since the opposite component has coordinate $\sigma_u(\gamma)$. Dividing by $D_{ua}$ and restoring the factor gives the formula. Both sides vanish on other packets and the ambient direction. The coefficient is also $-2\sqrt3\,\chi_3(u)/H_{ua}$ with the chosen complex embedding. This explicitly specifies the algebraic de Rham vector corresponding to the marked rational Betti class.

To reproduce the reduction put $L_j=\log(\Gamma(j/d)/\sqrt{2\pi})$. Reflection gives $L_j+L_{d-j}=-\log(2\sin(\pi j/d))$, including $2L_{57}=-\log 2$. [Gauss multiplication](https://dlmf.nist.gov/5.5#E6) gives
$$
 \sum_{k=0}^{p-1}L_{j+kd/p}-L_{pj}=(1/2-pj/d)\log p
 \qquad (p=2,3,19,\ 1\le j<d/p).
$$
Rational elimination has rank 95 on the 113 formal $L_j$ symbols and reduces each $\sum_i L_{b_i}$ entirely to the displayed algebraic logarithms. This proves the radical formulas using only valid relations, with no independence assumption.

## Replay and scope

Run from this directory with Python 3.10 or newer.

~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 check_periods.py
PYTHONDONTWRITEBYTECODE=1 python3 check_periods.py --csv | cmp - radicals.csv
~~~

The [standalone check](check_periods.py) uses integer and rational arithmetic. The analytic formula and homology presentation are mathematical inputs. The proposed geometric argument is independent of the computation. The script verifies the finite arithmetic and exponent reductions. This is a local replay.

If the independent geometric argument establishes algebraicity of the rational packet, then $c$ has a rational algebraic cycle representative by linearity. Any such representative is necessarily a signed combination, since the nonzero primitive class has degree zero while nonzero effective surface cycles have positive degree. These formulas fix the target periods in advance. They do not exhibit a surface or evaluate periods of a separately constructed Chow representative. That distinction matters for [Amendment 2, step 2](https://github.com/theblobinc/Witness-State-Theory/blob/b7173a0afaa186954e64e170a0930604d7195e7b/labs/wst-hodge-lab/docs/FERMAT-114-BRIDGE-AMENDMENT-2-20261231.md). The universal support problem remains separate.
