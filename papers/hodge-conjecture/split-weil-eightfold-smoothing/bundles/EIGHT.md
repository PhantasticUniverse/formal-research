# A simple bundle moving in exactly eight tangent directions

**Result.** Assuming [Markman's fourfold algebraicity result, Corollary 1.6.1](https://arxiv.org/pdf/2502.03415#page=9), the block-diagonal disk of dimension eight is attained by a simple bundle with nonzero slice difference. We use the [diagonal coordinates and fourfold phases](GLUING.md). This is a local existence argument over $\mathbb C$. It does not compute the rank or the cycle denominator.

There are positive integers $m,r$ common to all phases, with $r$ as large as needed. Write $D=4r^2$, $T_0=R_8$ and $T_1=-I_8$. For either $\tau=0,1$ we obtain on the split eightfold and over a neighborhood in the block disk

* a four-corner bundle $U$ with $\mathrm{ch}(U)=D+2m^2T_\tau$,
* a locally free **simple** quotient $G$ of rank $D-1$, for suitable arbitrarily large $N$, with
$$
 \mathrm{ch}(G)=D-e^{-N\Theta}+2m^2T_\tau .
$$

The full characters are Hodge throughout the sixteen-dimensional polarized Weil disk. For **each** bundle the image of the period tangent map at the central point is exactly the eight-dimensional block space. In particular $G$ improves the [four-direction example](README.md). Simplicity comes from one extra line in a presentation on the whole eightfold. This changes the polar character and is a different operation from gluing the sixteen shared-factor edges. The precise coefficient $m=1$ is not asserted.

## Getting a common moving class on the fourfold

Here are the spread details, since algebraicity of classes on individual fibres does not directly give a family of specified bundles.

1. **A smooth base through the split point.** Use the [fine moduli space of principally polarized abelian fourfolds with full symplectic level](https://arxiv.org/pdf/1101.3647#page=38), say level five. Take the connected component through the marked split point of the fixed locus of the level change induced by $J$ on homology. The fixed locus is smooth by local linearization of a finite group in characteristic zero. Locally in Siegel space the action fixing the chosen lift is $J$ (or its inverse, with the same fixed locus). The fixed germ is precisely the polarized Weil disk with a free two-by-two complex matrix of period entries. The universal polarization-preserving automorphism exists by the fine moduli property applied to the level change. Its square is $-1$, since this holds at the split point and endomorphisms act on the integral local system. Shrink to a smooth connected affine neighborhood $S$ of that point and write $\mathcal X\to S$ for the abelian scheme.
2. **No determinant monodromy.** Monodromy commutes with $J$, hence acts by Gaussian integral matrices on a free rank-four $\mathbb Z[i]$-module. Their determinants are units congruent to one modulo five, so are one. The two determinant classes and all $W_k$ therefore extend as rational flat sections. They remain Hodge, since the eigenspace has Hodge multiplicities $(2,2)$.
3. **Spread through the special fibre.** For a fixed $W_k$ consider the countably many finite tuples of relative Hilbert schemes of surfaces in the fibres, with integer weights and a common positive denominator. These schemes are projective over $S$. On a connected component of a tuple the weighted cohomology class of the flat families is locally constant under parallel transport. One way to see this is to restrict to curves through the component, normalize each curve and use the cycle class of the total flat family on the smooth pulled-back abelian scheme. Intersection with any fibre gives the fibre cycle by flatness. Chains of curves suffice on an irreducible component. Thus equality with the denominator times $W_k$ holds on a whole irreducible component if it holds at one point.
4. By fourfold algebraicity the images of the qualifying components cover $S(\mathbb C)$. They are closed. By Baire, at least one dominates $S$. Take the closure in it of a closed point over the function field of $S$. This gives a proper generically finite parameter space over $S$, say of degree $d$. Over a dense open where it is finite étale, push the weighted family down to $\mathcal X$. Its class there is $d$ times the denominator times $W_k$. Take the cycle closure in the smooth total space. Its cohomology class restricts to a flat section on **all** of $S$, so the identity persists at the split point. No flatness of that closure at the special fibre is needed. We use its total class and later restrict vector bundles.

This produces for each phase an integral codimension-two cycle whose fibrewise class is $c_k W_k$ for some positive $c_k$. Negative weights are allowed. The argument uses neither a simultaneous choice of effective cycles on all fibres nor an unramified cover through the split point.

## From cycles to bundles, with no unwanted polar terms

On the smooth quasi-projective total space take the same integral combination of structure sheaves of the cycle components. This is a vector-bundle $K^0$ class by finite locally free resolution. Its Chern character starts in degree two with the cycle class by the [support filtration formula](https://www.math.stonybrook.edu/~fgreer/IntersectionTheoryNotes.pdf#page=22). Here and below degree $j$ in the character means cohomological degree $2j$.

Apply the integral operator
$$
 ([2]^*-64)([2]^*-256)
$$
in $K^0$, where $[2]$ is multiplication by two on the abelian scheme. On fibrewise degree $j$ it evaluates at $4^j$. Consequently degrees three and four vanish and degree two is multiplied by $11520$. No higher degree survives on a fourfold. Take positive multiples to get the same $m$ for every phase.

Write the resulting class as $[P]-[Q]$. For a relatively ample line $L$ and large $b$, choose a surjection $(L^{-b})^s\to Q$ with kernel $K$. Also choose a subbundle inclusion $(L^{-b})^s\to\mathcal O^t$ with cokernel $C$ by dualizing a generating map. These choices exist by relative generation on the affine base. Then
$$
 [P\oplus K\oplus C]=[P]-[Q]+t[\mathcal O].
$$
Pad with trivial lines to common rank $r$. This gives actual bundles with fibrewise characters $r+mW_k$ on the same base. They need not be simple. Apply the construction on two independent copies of $S$. The phase sum of the four external products on $S\times S$ gives $U$ by the [character identity](GLUING.md). The degree-zero term is $D$ and both primitive signs are as stated.

## One line to enforce simplicity

Let $L$ now have class $\Theta$ on the eightfold, working locally on the base so the principal line exists. Equivalently use the canonical twice-polarization line from the Poincaré bundle and take even $N$. Use central-fibre notation first. We will choose a nowhere-zero $s\in H^0(U(N))$ for which
$$
 H^0(\mathrm{End}\,U)\longrightarrow H^0(U(N)),\qquad a\longmapsto a s
$$
is injective.

Indeed endomorphisms are separated by evaluation on finitely many vectors at **distinct** points. While the residual kernel is nonzero choose one of its nonzero elements, a fresh point where it is nonzero, and a vector on which it is nonzero. The kernel dimension drops. After trivializing the line at these points prescribe those vector values for $s$. Serre vanishing gives interpolation for all sufficiently large $N$. Hence injectivity is a nonempty open condition. Global generation and $D>8$ make nowhere-vanishing another nonempty open condition by the incidence dimension bound. Their intersection is nonempty.

Take the sequence
$$
 0\longrightarrow L^{-N}\xrightarrow{s}U\xrightarrow{p}G\longrightarrow 0 .
$$
For large $N$, Serre duality and vanishing give $\mathrm{Ext}^j(U,L^{-N})=0$ for $j=0,1,2$. Any endomorphism of $G$, precomposed with $p$, lifts uniquely to an endomorphism of $U$. The latter preserves the subline and acts on it by a scalar. Subtract that scalar. Injectivity above forces the difference to vanish. Thus $G$ is simple.

The same vanishing of higher cohomology of $U(N)$ gives extension of $s$ locally over the block base by cohomology and base change. Properness preserves the nowhere-zero condition after shrinking. Simplicity persists by upper semicontinuity. This realizes eight actual simultaneous parameters at the split point.

## Exactly eight at first order

Each corner of $U$ has [the mixed Atiyah obstruction](YONEDA.md), with the contraction multiplied by $m\ne 0$. Its rank on mixed directions is eight. The diagonal obstruction of the direct sum contains that corner. For $G$ use naturality of the obstruction under $p$. If $G$ lifts in a first-order direction then
$$
 p_*\mathrm{ob}(U)=p^*\mathrm{ob}(G)=0\quad\text{in }\mathrm{Ext}^2(U,G).
$$
The left map out of $\mathrm{Ext}^2(U,U)$ is injective by the degree-two vanishing above. Therefore $G$ cannot have a mixed tangent direction either. No lifting of $p$ is assumed.

The [slice differences](README.md) are $36864m^2$ and $-10752m^2$ respectively, unchanged by the added polar term. Also
$$
 \chi(\mathrm{End}\,G)=512m^4-2D N^8,
$$
negative for large $N$. If desired take $N$ divisible by $D-1$ and twist $G$ by $L^{-N/(D-1)}$ to remove $c_1$, then by a flat root to trivialize the determinant locally. This preserves simplicity and the period calculation, and $\Theta T_\tau=0$ preserves the primitive term.

## Equivalence of the allowed Artin periods of $G$ and $U$

Fix a local Artin deformation of the polarized torus. Then $G$ admits a lift if and only if $U$ does. The statement concerns existence over a fixed base, without identifying moduli functors.

Starting with any lift of $G$, proceed across small extensions of Artin rings, retaining $U$ and the map $p$ up to the preceding order. Over a small extension the obstruction of $U$ maps under $p_*$ to the pullback of the obstruction of $G$, hence to zero. This naturality follows by composing local lifts of the map with the transition matrices. The difference between the two composed triple-overlap errors is the coboundary of the double-overlap map error. All obstruction groups are on the central fibre tensored with the small kernel. The same degree-two vanishing as above gives injectivity, so $U$ lifts. The remaining obstruction to lifting the map lies in $\mathrm{Ext}^1(U,G)$ tensored with the kernel. Changing the lift of $U$ can cancel it because $\mathrm{Ext}^1(U,U)\to\mathrm{Ext}^1(U,G)$ is surjective by $\mathrm{Ext}^2(U,L^{-N})=0$. The lifted map stays surjective. The kernel line may change by a flat twist.

Conversely, for a lift of $U$ choose an extension of $L^{-N}$ from the polarization. The map $s$ lifts at each step by $\mathrm{Ext}^1(L^{-N},U)=H^1(U(N))=0$. The subbundle condition and local freeness of the quotient persist by reduction of the maximal minors. This proves the equivalence. It does not imply that a lifted $U$ stays split. The [connected test](CONNECTED.md) uses other fourfold characters and does not settle this remaining problem.


The numerical identities are checked by [the replay](verify_moving.py). The existence and obstruction arguments are on paper. An eight-dimensional tangent image does not exclude a higher-order departure from the product locus for this quotient. The general sixteen-dimensional problem remains open.
