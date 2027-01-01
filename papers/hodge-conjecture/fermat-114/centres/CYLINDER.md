# A marked cylinder detecting the first packet

**Claim for independent review.** The single marked coefficient curve of [CURVES §4](CURVES.md#4-a-smooth-mark-and-an-actual-swept-surface) gives a cylinder detecting the full first invariant space of dimension 54, including the 36 primitive directions. This argument uses only the coefficient construction and the smooth mark of that note. It is independent of the extraction from a resolution in §§1–3. The comparison works on an ordinary smooth ambient cover of an open neighbourhood of each parametrized line. The singular weighted ambient space as a whole is never used for a Hodge computation.

## 1. A complete rational curve in a smooth open

Let $P$ have weighted projective coordinates $(A,B,C,Q,g)$ of weights $(7,2,3,12,1)$. Write $Q$ for the polynomial previously called $Y_f$. Take
$$
 W=\{F=A^3C+ABC^5+A^2B^5+Q^2+BCg^{19}=0\}\subset P.
$$
Every term has degree 24, the weights sum to 25, and on the locus with trivial stabilizers the ambient and hypersurface canonical bundles are $\mathcal O(-25)$ and $\mathcal O(-1)$ respectively where smooth. These formulas follow from the quotient Euler sequence and adjunction.

Write $C_0$ for the normalization and completion of the irreducible component through the Hensel lift with $B=u^2-1$, in the equations with $B=u^2+\beta$. Thus the coefficient $\beta$ varies on $C_0$. Use a nonempty open $C^\circ$ about the mark where coefficients are regular. Homogenize $A,B,C,Q$ to their specified degrees in $[u:v]$ and use $g=v$. We get a morphism $h:\Sigma=C^\circ\times\mathbf P^1\to W$, after shrinking as needed. Write $\ell$ for its marked parametrization.

Here are all boundary checks. At finite $u$ the polynomials $A,B,C$ are pairwise coprime. Modulo 5, $A,C$ are nonzero at $u=\pm1$. Modulo $u^2+3$ the reduction of $A$ is $2+3u$, coprime to $u^2+3$. Although $C$ may lose its leading term, $A$ and $B$ retain theirs, so the projective common-root tests hold. Consequently the five terms of $F$ never vanish simultaneously. If $Q=0$, all $A,B,C$ must be nonzero, so $g F_g\ne0$. If $Q\ne0$, use $QF_Q$. At infinity the leading coefficients of $A,B,Q$ are units modulo 5, hence $A^2B^5\ne0$, $QF_Q\ne0$ and $\gcd(7,2)=1$ ensures trivial stabilizer. The parameter derivative at infinity is nonzero because $g=v$ has a simple zero in a local trivialization. At finite points $B'=2u$ and $A'(0)\ne0$. Thus $\ell$ is immersive, with $\ell^*\mathcal O_P(1)=\mathcal O_{\mathbf P^1}(1)$. These assertions persist on shrinking by properness of the source line. No embeddedness assumption is needed.

## 2. Two line computations

Use $P^\circ$ for the open with trivial stabilizer and some term of $F$ nonzero, restricted further along $W$ by the condition $QF_Q\ne0$ or $gF_g\ne0$. Put $W^\circ=W\cap P^\circ$. The entire parametrization lies there. For a weight-23 form $M$, define $\eta_W(M)\in H^1(W^\circ,\Omega^2)$ by the connecting map
$$
 0\longrightarrow \Omega^2_{W^\circ}\longrightarrow
 \Omega^3_{P^\circ}(W)|_{W^\circ}\longrightarrow
 K_{P^\circ}(2W)|_{W^\circ}\longrightarrow0 .
 \tag{1}
$$
This is the exterior cube of the conormal sequence twisted by the normal line. The quotient identifies with $\Omega^3_{W^\circ}(W)$ by adjunction. By contraction with top forms (1) is the tangent-normal sequence tensored by $K_{W^\circ}$, up to a uniform sign. The section on the right is $M$ under the weighted volume convention in §3.

The unrestricted tangent-normal map along $\ell$ is surjective on global sections. Indeed variations of $A,C,Q$ alone give the invertible 25 by 25 Jacobian from the mark, since the target is $H^0(\mathcal O(24))$. The weighted Euler sequence gives $H^1(\ell^*T_{P^\circ})=0$, hence $H^1(\ell^*T_{W^\circ})=0$. The immersion has a rank-two normal bundle of degree $1-2=-1$ and vanishing $H^1$. Splitting on $\mathbf P^1$ forces
$$
 N_\ell=\mathcal O\oplus\mathcal O(-1).
$$
Varying $\beta$ gives a nonzero normal section by the transverse minor at $u=0$. It generates the trivial summand everywhere. It follows that the differential of $h$ along this fibre embeds $T_\Sigma|_\ell$ as a subbundle with quotient $\mathcal O(-1)$. More explicitly the source along this fibre is $\mathcal O\oplus\mathcal O(2)$, using the one-dimensional base tangent as a constant line. Exterior pullback of two-forms is, under contraction, the quotient map
$$
 \ell^*T_{W^\circ}(-1)\longrightarrow
 (\ell^*T_{W^\circ}/T_\Sigma|_\ell)(-1)=\mathcal O(-2).
$$
Its kernel $\mathcal O(-1)\oplus\mathcal O(1)$ has zero $H^1$, so the map on $H^1$ is an isomorphism. The same holds in an open neighbourhood of the mark in the parameter curve.

To compute the restriction of (1), take the twisted Euler sequence. The $\mathcal O(-1)$ term has zero $H^0,H^1$, so the map on sections into $H^0(\mathcal O(23))$ is exactly
$$
 (\delta x_i)\longmapsto\sum_{i=1}^5\delta x_i F_{x_i}|_\ell,
 \qquad \deg\delta x_i\le w_i-1.
$$
It has rank 23, since the cokernel is $H^1(\ell^*T_{W^\circ}(-1))$ of dimension one and the twisted ambient tangent has zero $H^1$. Use the first 23 columns in coordinate order $(A,B,C,Q,g)$, by ascending powers in each block. Append one column as follows, taking coefficient rows $u^0,\ldots,u^{23}$ on $v=1$.

| $M$ | determinant modulo 5 |
|---|---:|
| $B^2 C g^{16}$ | 2 |
| $A^0 B C^3 g^{12}$ | 3 |

The [checker](check_curves.py) verifies both minors by integer perturbation modulo 25 and elimination modulo 5. These determinants are nonzero on the characteristic-zero lift and at a general nearby parameter. Thus $h^*\eta_W(M)$ restricts nontrivially to $H^1(\ell,\Omega_\Sigma^2|_\ell)$ for both numerators and likewise on a general fibre. The operation is restriction of the sheaf on the surface to the fibre. It would be wrong to take the exterior square of the cotangent bundle of the curve itself.

## 3. Comparison to the actual Fermat classes

Let $X\subset\mathbf P^4_z$ be the Fermat threefold of degree 114. On $X$ use the analogous connecting class $\eta_X(\alpha)$ from the ordinary homogeneous numerator $\prod_i z_i^{\alpha_i-1}$, multiplied by the standard projective volume form and divided by the square of the Fermat equation. The notation for this meromorphic top form specifies its section of $K_{\mathbf P^4}(2X)|_X$. Use the two labels
$$
 \alpha=(1,25,43,57,102),\qquad
 \alpha'=(3,75,15,57,78)=[3\alpha]_{114}.
$$
Both have sum 228. The associated classes have diagonal pullback character $\alpha$ and $\alpha'$ respectively, by equivariance of (1), including the determinant on the volume form.

Here is a comparison across all boundary points of our line. Use the ordinary projective space with coordinates $s_i$, and the finite map to $P$ defined by $x_i=s_i^{114w_i}$ for $x=(A,B,C,Q,g)$. Let $m_j$ be the exponent rows of the five monomials of $F$, and define a second map to $\mathbf P^4_z$ by
$$
 z_j=\prod_i s_i^{w_i m_{ji}} .
$$
Its coordinates have common degree 24, and its base locus is absent over $P^\circ$. The two ambient pullbacks of the hypersurface equations agree. The common inverse image $\widehat W$ over $P^\circ$ is smooth. Indeed when some $x_i F_{x_i}$ is nonzero the corresponding ordinary logarithmic derivative on the cover is $114w_i x_i F_{x_i}\ne0$. Write $p:\widehat W\to W^\circ$ and $q:\widehat W\to X$.

The pullbacks of the two ambient meromorphic top forms coincide up to a nonzero constant. To see this on the torus, write the Fermat form as the monomial $\prod z_i^{\alpha_i}$ times the projective logarithmic volume divided by the squared equation. For the weighted space use the analogous volume, contracting $\bigwedge_i d\log x_i$ with the weighted Euler vector. The exponent vectors $\sum_j\alpha_j m_j/114$ are $(1,3,2,1,17)$ and $(1,2,4,1,13)$ respectively. Subtracting one in each slot gives exactly the two $M$ in §2. Both torus maps have full differential rank because the exponent rows are independent. In fact the first four columns with a final column of ones have determinant of absolute value 114 and the final column of $m$ is obtained using $m w=24\mathbf1$. Thus the logarithmic volumes pull back to nonzero multiples of each other. Equality on the torus extends over the common open as equality of sections with prescribed pole order. Taking the exterior conormal sequences (1) is functorial for these ambient maps, since the inverse image divisor has exactly the pulled-back local equation and is smooth. Consequently
$$
 q^*\eta_X(\alpha)=c_\alpha\,p^*\eta_W(M)\quad
 \text{in }H^1(\widehat W,\Omega^2),\qquad c_\alpha\ne0 ,
$$
and likewise for $\alpha'$. With the orders as displayed, logarithmic volumes contracted by the corresponding Euler fields and matching conormal convention, $c_{\alpha}=c_{\alpha'}=-1/114^3$. Indeed for $D=\mathop{\mathrm{diag}}\nolimits(w)$ the factors relative to the ordinary logarithmic volume in the $s$ variables are $\det(mD)/24$ and $\det(114D)/114$, since the Euler fields scale by 24 and 114 respectively. Here $\det m=-24\cdot114$. This sign control, independently suggested in the support audit, concerns the ambient forms alone. It gives no normalization against an integral Betti cycle.

## 4. The cylinder and its scope

Take a component of $\Sigma\times_{W^\circ}\widehat W$ dominating $\Sigma$, and a smooth projective resolution $Z$ of its compactified graph with maps to $C_0\times\mathbf P^1$ and to $X$. Over the open base we may take its map to $\widehat W$ as well, since the fibre product is finite over $\Sigma$ and the graph into $X$ is already defined there. Shrink $C^\circ$ until the source surface is smooth over it. On a general fibre the pullback of $H^1(\Omega_\Sigma^2|_\ell)$ to $H^1(\Omega_Z^2|_{Z_c})$ is injective. Indeed these are the $H^1$ of curve canonical bundles tensored with the same one-dimensional base cotangent. At least one connected covering curve has positive degree over the line, so the trace of pullback is multiplication by that degree. Thus each of the two classes pulls back nontrivially to $H^1(Z,\Omega^2_Z)$, by §§2–3. By the Hodge decomposition on smooth projective varieties this is nonzero pullback on third cohomology.

Finally let $Y=X/\ker\chi_\alpha$. The map $p_X:X\to Y$ identifies $H^3(Y)$ with invariants by finite averaging. The evaluation on $\Sigma$ defines a morphism to $Y$ by the [finite quotient coordinates](../ruled/SUPPORT.md#2-coordinates-that-work-on-the-boundary). Equivalently the map $p_X q$ descends along $p$ since rescaling the $s_i$ by the roots of unity defining $p$ changes the $z_j$ by a kernel rotation. This follows from integrality of $\sum_j\alpha_j m_j/114$. Resolve the rational evaluation on $C_0\times\mathbf P^1$ by point blowups to get $f:S\to Y$, and take $Z$ also to dominate $S$ by resolving the graph if necessary. The two maps to $Y$ agree by density. Thus both classes on $Y$ pull back nontrivially to $H^3(S)$.

In fact the pullback to $S$ is injective on **all 54 invariant dimensions for this single family**. Use the translated-age test suggested by SEGFAULT's pairing work. Under $p_X^*$ the rational kernel is a Hodge substructure of $H^3(X)^{\ker\chi_\alpha}$. To see this without any purity input about singular varieties, the pullback of $H^3(X)^{\ker\chi_\alpha}$ to $Z$ equals the pullback through $S$ by the commuting square. The generically finite map from $Z$ to $S$ has injective pullback by degree, and the outer map $Z\to X$ is between smooth projective varieties.

The orthogonal projector to this kernel is a rational Hodge endomorphism. Indeed $H^3(X)$ is primitive by weak Lefschetz, hence polarized up to sign by its cup pairing. The invariant subspace and the further kernel have nondegenerate restricted pairings. Let $U=(\mathbf Z/114)^\times$. The Fermat character decomposition gives one line per $k\alpha$, $k$ odd and not divisible by 19. A Hodge endomorphism with a nonzero entry between $k$ and $l$ forces equal ages there. Moreover the character projectors have cyclotomic coefficients on rational cohomology. Conjugating the nonzero entry by all field automorphisms thus forces the equalities
$$
 \sum_i[uk\alpha_i]_{114}=\sum_i[ul\alpha_i]_{114}\qquad (u\in U).
$$
This uses rationality of the endomorphism, without asserting Galois invariance of the Hodge decomposition. The [exhaustive check](checks.txt) gives 54 distinct signatures. Thus the kernel projector is diagonal with entries zero or one, constant on each of the two Galois orbits $U$ and $3U$. Both are zero by the two nonvanishings. In particular $g(C_0)\ge27$ since $H^3(S)=H^1(C_0)(-1)$ by the point blowup formula.

By duality the associated cylinder from $C_0$ spans the invariant space. Its integral correspondence to $X$ can be taken using closure of the full torus fibre product as in [the resolution calculation](../mixed/RESOLUTION.md#4-integral-correspondences-on-the-fermat-threefold), replacing the dominant threefold map there by this map from $S$. Indeed the fibre product over the torus has degree $114^3$ over the open in $S$ and is invariant under the kernel rotations. Pushing to $S\times Y$ gives that degree times the graph, so its transpose on $p_X^*\gamma$ is $114^3 f^*\gamma$. Integration along the ruling, after blowdown, recovers the curve map in degree one.

This argument supplies a marked support curve family with a nonvanishing test. It does not compute the polarized retraction on these new cylinders, an independent mixed divisor on their product with the line curve of the other quotient, or the actual fourfold period.
