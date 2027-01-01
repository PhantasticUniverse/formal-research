# A direct eightfold quotient with mixed motion

Fix the original splitting $X\times Y$ of the [diagonal model](GLUING.md). Set $T_\tau=\mathrm{Re}(i^\tau\Omega_X\Omega_Y)$ for $\tau=0,1$. A mixed direction joins a $z$ coordinate in one factor to a $w$ coordinate in the other. The disk has eight such coordinates and eight within the blocks.

| Simple bundle | Mixed directions attained | Other directions in its tangent image | Input |
|---|---|---|---|
| Rank 1023 signed-line quotient | Four prescribed coordinate entries | None, even over Artin bases | Explicit elliptic quotient lines |
| Rank $4r^2-1$ regrouped quotient | All eight | None to first order | The moving fourfold classes from [EIGHT.md](EIGHT.md) |

For suitable flat twists neither bundle has a filtration by external products of bundles on **the original** $X,Y$. We prove this in algebraic $K^0$ using a family of restrictions. The second construction deliberately uses a different splitting. These results do not exclude product descriptions relative to other isogenies or splittings. A union of moving loci is not a nine-dimensional family.

## A direct signed construction

Pair the four $z$ coordinates with the four $w$ coordinates in the following order,
$$
 (z_0^X,w_0^Y),\quad (z_1^X,w_1^Y),\quad
 (z_0^Y,w_0^X),\quad (z_1^Y,w_1^X).
$$
In slot $j$ let $D_{j,t}$ be the origin divisor pulled back under $z+t w$, for $t\in\mu_4$. For each tuple $t=(t_j)$ form $b=\mathrm{Re}(i^\tau\prod t_j)$. Skip zero. For every tuple $\epsilon_j=\pm1$ with $\prod\epsilon_j=b$, take one line of divisor $\sum_j\epsilon_j D_{j,t_j}$. Give the lines independent general flat twists. Let $U$ be their sum.

There are 128 tuples and eight choices of signs on each. The sum of the line **characters**, with each line taken once, is $8+8b\prod_j D_{j,t_j}$ for a fixed tuple. Indeed each slot divisor squares to zero and the sign averages kill the three intermediate degrees. The root-of-unity sums select precisely the two determinant monomials. Thus
$$
                \mathrm{ch}(U)=1024+128 T_\tau .
$$
[The verifier](verify_crossed.py) works with the antiholomorphic basis $(i/2)d\bar z$ and checks both signs, including the reordering across the two original factors.

With $L$ the principal polarization and $N$ sufficiently large take a general subline and cokernel
$$
 0\longrightarrow L^{-N}\xrightarrow{s}U\longrightarrow G\longrightarrow0,\qquad
 \mathrm{ch}(G)=1024-e^{-N\Theta}+128 T_\tau .
$$
The [one-line argument](EIGHT.md) applies to any fixed $U$ of rank greater than eight. Sections of $U(N)$ interpolate enough distinct vectors to separate every endomorphism of $U$, and a general section is nowhere zero. The vanishings $\mathrm{Ext}^{0,1,2}(U,L^{-N})=0$ imply simplicity of $G$ and equivalence of the Artin periods of $U$ and $G$. In particular simplicity here requires no Hom-orthogonality among the 1024 lines.

## The actual motion

There are 64 all-positive lines $P$. For any other line $Q$, $\mathrm{Ext}^{0,1}(P,Q)=0$. If the difference degenerates a general flat twist kills cohomology on the connected kernel. In full rank each of the four slot differences contributes at least one negative eigenvalue. Indeed the target signed rank-one divisor has the positive source divisor subtracted, with independent directions in the full-rank case. The index is at least four by diagonalization and elliptic Künneth as in [NONSPLIT.md](NONSPLIT.md).

Consequently each $P$ persists as a subbundle in every lift of $U$ by the vanishing of $\mathrm{Ext}^1(P,U/P)$ at the central point. The divisor conditions in the [polarized graph coordinates](README.md) are exactly linear. They have joint rank 12. To see the kernel, the four phases in each slot vary uniformly and any two slots vary independently under the constraint $\prod t_j=i^{-\tau}$. Taking a character average of the all-positive divisors isolates both off-diagonal forms in each slot. Requiring these to stay of type $(1,1)$ leaves just the entry joining that slot's two coordinates. Conversely every $D_{j,t}$ stays of type $(1,1)$ along the four indicated entries, since $|t|^2=1$. Thus exactly these four entries survive over every Artin base.

On this locus the lines actually extend. Locally this follows from the line bundle criterion on polarized tori, or from the exponential sequence on a small contractible Stein period base. The fixed integral classes have zero image in the relative $H^2(\mathcal O)$ and the prescribed flat twists extend. The section $s$ extends by vanishing of $H^1(U(N))$ and the open subbundle condition. This gives joint motion in the four mixed directions.

## All eight mixed directions with the fourfold input

Here assume the [fourfold spread and bundle construction](EIGHT.md), which uses [Markman, Corollary 1.6.1](https://arxiv.org/pdf/2502.03415#page=9). Regroup the coordinates into
$$
                  X'=(z^X,w^Y),\qquad Y'=(z^Y,w^X).
$$
On the new fourfolds use the four phases with characters $r+mW_i^{X'}$ and $r+mW_{\tau-i}^{Y'}$, with the common integers $r,m$ supplied by the spread. The sum of their four products has character $4r^2+2m^2 T_\tau$. The exchanged antiholomorphic pairs have even length, so the determinant sign is unchanged. Twist corner zero by a general flat line pulled back from the first $z^X$ coordinate. This does not change the character or the available product motion. Take the same one-line quotient as above, now giving character
$$
                   4r^2-e^{-N\Theta}+2m^2 T_\tau .
$$

The block disk for the new splitting is exactly the mixed disk for the old one. The moving bundles and the quotient extend over it. For the tangent upper bound, in a first-order lift of the sum the obstruction vanishes on each diagonal corner. Already the derivative of the second character of corner zero, $rm(W_0^{X'}+W_\tau^{Y'})$, has rank eight on the original within-block entries and vanishes on the mixed entries. This is checked independently in [the exterior calculation](verify_crossed.py). The [quotient equivalence](EIGHT.md) transfers the bound. No claim on higher-order departures from this disk is needed.

## Detecting failure of every original external-product filtration

The ordinary cohomological characters above are sums of external products. The following test uses the **variation of the restrictions in algebraic $K^0$**. It applies even to a putative rational linear combination of external products in $K^0(X\times Y)_{\mathbb Q}$.

Freeze all data except one elliptic flat twist, with parameter $t$ in a dual elliptic curve identified with $E$. Use a normalized Poincaré bundle for this twist. Let $y$ run through an indicated elliptic curve or surface inside $Y$. Over the product $S$ of the $t,y$ parameter spaces consider on $X\times S$ the difference
$$
      [U_t|_{X\times\{y\}}]-[U_t|_{X\times\{0\}}].
$$
The subtracted polarization line in the construction of $G$ is external, so its two restrictions agree in each individual fibre. No family of choices of the quotient map is required.

**Why the test works.** Work over a countable algebraically closed subfield of $\mathbb C$ defining all the frozen data. Take $t$ generic over it and then $y$ generic over the enlarged field. If $[G_t]$ were a finite rational combination of external products, the displayed difference would vanish in $K^0(X)_{\mathbb Q}$ at that pair. Indeed a bundle on $Y$ restricts at either point to a vector space of its rank.

After clearing denominators an equality in $K^0$ uses finitely many exact sequences and isomorphisms. Their data descend to a finitely generated extension of the function field of $S$. Spreading the data and shrinking gives the same relation over a variety dominating $S$. This uses finite presentation, with failures of local freeness or exactness removed by properness of $X$. Take a closed point of its generic fibre and shrink again to get a finite étale cover of a nonempty open $V\subset S$ carrying the relation. On complex points the rational cohomology pullback along that cover is injective by transfer. Thus the Chern character of the displayed difference vanishes over $X\times V$.

In particular each Künneth coefficient on $S$ vanishes on $V$. A class in $H^d(S)$ supported on a proper closed subset cannot have a nonzero $(d,0)$ part, by [Voisin, Lemma 2.17](https://cmsa.fas.harvard.edu/media/Voisin_HSTAVharvardrevision.pdf#page=23). Equivalently for $d=\dim S$ pair with an antiholomorphic top form, which restricts to zero on every lower-dimensional stratum. This argument works for complex linear combinations of the rational coefficients.

**Two nonzero coefficients.** Write $u$ for holomorphic and $v$ for normalized antiholomorphic generators. The variable twist contributes a mixed Poincaré term $u_t v_x$ up to a nonzero normalization. Positive-degree constant classes from fixed flat twists vanish in this calculation.

* For the signed construction vary just one all-positive line along $x=z_1^X$, absorbing its other fixed flat components into the frozen data. Take $y=w_0^Y$. In $\mathrm{ch}_2$ the product of $u_t v_x$ with the first slot's $u_y v_{z_0^X}$ has a nonzero coefficient, a unit in the verifier convention. This gives a $(2,0)$ term on $S$. No other summand depends on $t$ and the zero restriction has no $y$ leg.
* For the regrouped construction take $x=z_0^X$ and $y=(z_0^Y,z_1^Y)$. In $\mathrm{ch}_3$ the product of $u_t v_x$ with $rm W_\tau^{Y'}$ has a nonzero $u_t u_{z_0^Y}u_{z_1^Y}$ coefficient on $S$, with three distinct antiholomorphic indices on $X$. This gives a $(3,0)$ term. The other primitive form contains no holomorphic $Y$ pair and cannot cancel it.

Both contradict the necessary vanishing. The choice of generic $t$ is compatible with the finitely many open conditions on twists used above. Thus for these choices even the rational algebraic $K^0$ class is outside the span of original external products, which rules out any such filtration. The conclusion depends on the chosen splitting. It does not prove stability, an extra ninth simultaneous direction, or algebraicity on the full Weil disk.
