# Simple bundles with a nonzero slice invariant

**[Fifteen smooth parameters](E8_PRYM.md).** A paired degeneration gives a split Gaussian Weil hypersurface with invertible conormal. Its passage through the marked product is unknown. At that product [three Prym markings](MIXED.md) give a simultaneous second-order lift. The [one-arc criterion](UNIFORM.md) isolates the remaining generation bound.

**[Cyclic Prym family](PRYM.md).** A simple rank-eight bundle extends across two smooth branches of period rank eleven at the split point and twelve nearby. [Descent over their union](DESCENT.md) yields all sixteen first-order directions for one bundle. The parameter space is singular. Smooth motion over the full Weil disk remains open. [The second derivatives](PRYM_JETS.md) give a separate calculation in graph coordinates.

**Original slot construction.** On the central product we construct locally free, simple rank-eight bundles of trivial determinant. Their full Chern characters stay Hodge on the polarized Weil disk. **The bundles themselves move in only four of sixteen directions in the rotation model and none in the diagonal model.** This remains true for formal lifts, even after ramification. Simplicity, negative endomorphism Euler characteristic and the desired nonzero slice difference together are insufficient here. Stability is not asserted.

**[One-swap overlapping splittings](OVERLAP.md).** For two eight-dimensional disks spanning twelve directions, the new primitive derivatives survive the joint first-trace test. The fourth character still detects every direction outside the corresponding disk. [Actual signed products](SWAP_ARROWS.md) in a weighted variant realize all eight grouped first traces with zero determinant residual and no off-diagonal returns. A smaller diagonal trace still obstructs the full equation. The three-splitting test leaves no quadratic direction for the specified models.

**[Coupling complementary splittings](COUPLING.md).** The full exponential traces balance freely. Actual returns through a complementary moving bundle have zero primitive first Atiyah trace. A moving eight-corner realization excludes every nonzero quadratic period even with internal arrows, and a third transverse splitting cannot remove this obstruction. The [signed-line comparison](PAIR_CENSUS.md) includes exact Hom and Ext dimensions and an all-orders obstruction on the combined signed lists.

**[Four open axes](AXES.md).** The rank-283 quotient and kernel factors give all sixteen determinant returns. The full quadratic equation still fails in every nonzero mixed direction. The obstruction applies whenever the composition traces on one side carry only degree one. The [strict curvature calculation](STRICT.md) matches local Chern–Weil moments through degree four for rank 16 and rank 283.

**[Moving in the mixed directions](CROSSED.md).** A direct signed-line quotient has rank 1023 and moves in exactly four mixed directions. Regrouping the moving fourfold input gives a different quotient moving in all eight mixed directions. For general enough flat twists a relative cohomology argument excludes filtrations by external products on the original splitting. These crossed families alone reach at most eight.

**[Scaled characters](SCALED.md).** Adjacent Euler characteristics vanish. The curvature equality case excludes polystability at coefficient four. [Simple nonsplit rank-16 factors](NONSPLIT.md) have many maps on all four edges but their compositions miss the mixed directions. All iterated extensions with the specified graded lines have fixed period.

**[Connected four-corner test](CONNECTED.md).** Cross-pair arrows solve all listed corner traces and off-diagonal returns, but the full equation fails on the split rank-80 factors at every tensor rank. The [curvature bound](CURVATURE.md) independently rules out semistable factors at this normalization. The [simple quotient](EIGHT.md) has the same Artin periods as its four-corner source, which uses different characters.

**[Opposite-phase matching](MATCHING.md).** Rank-80 fourfold factors with positive paired discriminant give both Hom and reverse degree-one maps. The primitive traces can be matched simultaneously, while the full obstruction has rank eight. A partial-character argument excludes every disconnected partition of four corners under the stated positivity and invariance hypotheses.

**[Eight moving directions](EIGHT.md).** Assuming Markman's fourfold algebraicity result, spreading the phase cycles and taking a one-line quotient gives simple bundles moving in exactly eight tangent directions. The construction permits an integral multiple of the primitive term and an invariant polar correction. The rank and multiplier are unspecified.

**[Fourfold products and extensions](GLUING.md).** Four corners, eight bridges and a hub yield simple rank-1153 bundles with either primitive correction $2R$ or $-2I$ in the diagonal model. These examples have fixed period. The [mixed obstruction](YONEDA.md) gives an eight-direction upper bound for a wider class of gluings and an all-orders restriction for filtered products of mutually Hom-orthogonal simple factors.

Run `sh replay.sh` with Python 3.10+ and assertions enabled, then `python3 -B check_connected_mutations.py` for the negative controls on twelve verifiers. [Exterior and character checks](verify_presentation.py) and [period and Fourier checks](verify_periods.py) verify the finite computations. The geometric arguments follow below.

## Two integral models

Let $A=(E_i^2)^4$ with product principal line $L$ of class $\theta$. In each slot use real coordinate differentials $e_1,e_2,f_1,f_2$, in this order. Juxtaposition denotes exterior product. Write $\alpha_j=A_j+iB_j$ for the two-form in slot $j$ and $R+iI=\prod_j\alpha_j$. Here are two choices of the action $J$, the forms and the slice $j_{a,b}$ from $E_i^4$, specified slot by slot.

| Model | $J$ | $\alpha$ | Image of $t$ |
|---|---|---|---|
| Rotation | $(-y,x)$ | $(e_1+if_1)(e_2+if_2)$ | $(at,bt)$ |
| Diagonal | $(iz,-iw)$ | $dz\,d\bar w$ | $((a+ib)t,(a-ib)t)$ |

The forms in each product generate the determinant of the $i$-eigenspace on one-forms. This eigenspace has Hodge multiplicities $(4,4)$ throughout the disk. The real and imaginary parts of its determinant generator therefore remain of type $(4,4)$. In either model $\theta R=\theta I=RI=0$ and $\int R^2=\int I^2=128$. The isogeny $(z,w)=(x+iy,x-iy)$ in all slots has degree $4^4$. It pulls the diagonal polarization back to twice the rotation polarization and each diagonal $\alpha$ to $-2i$ times its rotation counterpart.

Set $T=-2R+7I$, so $\int T^2=6784$. Put $\Delta(F)=625\chi(j_{1,0}^*F)-\chi(j_{2,1}^*F)$. By Riemann–Roch this depends on $\mathrm{ch}_4(F)$ alone and kills $\theta^4$. The integral of the pulled-back determinant is $(a+ib)^8$ in the rotation model and sixteen times that in the diagonal model. Thus the pair of differences on $R,I$ is $(1152,336)$ in rotation coordinates, giving $\Delta(T)=48$, and $\Delta(T)=768$ in diagonal coordinates.

### Normalization of the graph cycle

The off-diagonal matrix with two unit entries used by [the graph calculation](../verify_eightfold_lci.py) represents
$(i/2)^4(\prod\alpha_j+\prod\bar\alpha_j)=R_{\rm diag}/8$.
Its pullback is $2R_{\rm rot}$. The factor two matters. Directly, the hybrids and coordinate tori have a free slot and give zero after restriction and integration. A graph contributes the degree of the four difference maps, with value zero for a degenerate map. Summing over the determinant-one slopes gives

$$
\sum_{\prod m_j=1}\prod_j|\bar u-m_j u|^2
=64(2|u|^2)^4+128\,\mathrm{Re}(u^8),\qquad u=a+ib.
$$

Indeed, expansion leaves only the three constant character choices across the four slots. The two slice integrals are 1152 and 572544. Their difference with multiplier 625 is **147456**. The former 73728 used one copy of $R_{\rm rot}$ per matrix unit pair.

## Realizing the character

In each slot let $D_s$ denote the pullback of the origin line on the elliptic curve by the map $s$, with $D_0=\mathcal O$. Use $x,y$ for the two projections in either model and the subscripts $+,i$ for $x+y,x+iy$. Form the following Gaussian combinations of line classes.

$$
F_{\rm rot}=D_x-D_y+i(D_+-D_x-D_y+D_0),\qquad
F_{\rm diag}=D_i-D_x-D_y+D_0-i(D_+-D_x-D_y+D_0).
$$

Since each first Chern class squares to zero, their characters are exactly the slot forms. Take the external product of four copies and apply $-2\,\mathrm{Re}+7\,\mathrm{Im}$ to the coefficients. Collect equal words. Split positive and negative multiplicities into two sums $P,Q$ of equal rank $N$, respectively 1264 and 3180 for the two models. Twist **each occurrence independently** by a general element of $\mathrm{Pic}^0(A)$. The equality $\mathrm{ch}(P)-\mathrm{ch}(Q)=T$ holds in cohomology.

For any two distinct occurrences the Ext groups in degrees 0, 1 and 2 vanish in both directions. Indeed, on a slot the difference of two nonproportional rank-one forms has signature $(1,1)$, so the only possible cohomology is in degree one by the [index theorem for line bundles on abelian varieties](https://www.math.ru.nl/~bmoonen/BookAV/CohomLB.pdf). For a degenerate difference a general flat twist has nontrivial restriction to the connected kernel, killing all cohomology. Apply Künneth in four slots. There are only finitely many pairs to avoid.

Write $F(a)=F\otimes L^a$, $r=N+8$. Take successive general maps

$$
0\to Q\to (L^4)^{\oplus r}\to C\to0,\qquad
0\to K=(L^{-4})^{\oplus N}\xrightarrow{(D,D_C)} H=P\oplus C\to G\to0,
$$

with $C,G$ defined as the two cokernels. Both maps are subbundle inclusions. In fact every slot form of a word has eigenvalues zero and one of $0,1,2$. Thus $L^4 Q_j^{-1}$ is a product of two ample lines (take one to be $L$), as is $P_j(4)$. Such a product is globally generated on an abelian variety, since at each point one can twist the two factors by opposite general flat lines to avoid both zero sets. Also $C(4)$ is a quotient of a generated bundle. Pointwise rank drop for either map has codimension nine, exceeding $\dim A=8$. The incidence bound gives the claim. Each $L^4Q_j^{-1}$ has at least $8^4$ sections by the slot determinants, more than $r$. The same lower bound holds for $P_j(4)$.

Twist $G$ by $L^{-m}$ with $m=N+4$ and then by a flat eighth root of the inverse residual determinant. Denote the result by $E$. We have

$$
\mathrm{ch}(E)=T+r e^{(4-m)\theta}-N e^{(-4-m)\theta},\qquad
\chi(\mathrm{End}\,E)=6784-2Nr\,8^8.
$$

The coefficient of $\theta^4/24$ is negative in both cases. The character gives the two claimed differences. This is an actual bundle obtained from two quotients.

## Simplicity

An endomorphism of $C$ lifts uniquely to a constant matrix on $(L^4)^{\oplus r}$ by the vanishing of $\mathrm{Hom}(L^4,Q)$ and $\mathrm{Ext}^1(L^4,Q)$ (duals of ample lines). It preserves $Q$, whose endomorphisms are diagonal. A general column for any one summand of $Q$ consists of $r$ independent sections, forcing that matrix to be scalar.

The first sequence gives $\mathrm{Hom}(C,P)=\mathrm{Ext}^1(C,P)=\mathrm{Ext}^1(P,C)=0$ by the same vanishings and the pairwise calculation. Moreover $H(4)$ has no higher cohomology, using the first sequence twisted by four. By duality $\mathrm{Ext}^j(H,K)=0$ for $j<8$. Hence an endomorphism of $G$ lifts uniquely to one of $H$ preserving $K$. Its matrix has diagonal blocks $a,c$, upper right zero and lower left $d$, where $a$ is diagonal and $c$ scalar. Write $X$ for its restriction to $K$. Then $aD=DX$. Each row of $D$ consists of $N$ independent sections, forcing $X=a=\lambda\,1$. Now $dD=(\lambda-c)D_C$. If $\lambda\ne c$, the subbundle inclusion would force $D$ everywhere invertible, impossible since $\det D$ is a section of an ample line. Thus $\lambda=c$, and $d=0$ since $D$ is generically invertible.

## Which periods allow a lift?

We work locally on polarized marked deformations, so the polarization line and flat twists extend. We show that **every** lift of $G$ forces lifts of the individual summands of $P$.

Induct across small Artin extensions, retaining a split source $H$ and a surjection $p:H\to G$ at the preceding step. Given a lift of $G$, the obstruction of $H$ maps to zero in $\mathrm{Ext}^2(H,G)$ by naturality with respect to $p$. This map from $\mathrm{Ext}^2(H,H)$ is injective since $\mathrm{Ext}^2(H,K)=0$. In transition matrices, one lifts the matrices and the local maps arbitrarily. The difference of the two triple-overlap defects composed with $p$ is the coboundary of the double-overlap map defect. This gives the naturality just used, with all groups on the central fibre tensored by the small kernel.

The obstruction for the split source is block diagonal, so choose split lifts. The remaining map defect is in $\mathrm{Ext}^1(H,G)$. It can be absorbed by changing the lift of $H$ because $\mathrm{Ext}^1(H,H)\to\mathrm{Ext}^1(H,G)$ is surjective, again by $\mathrm{Ext}^2(H,K)=0$. Every such change can be taken split by the off-diagonal degree-one vanishings. The lifted map remains surjective. This proves the induction without requiring the original presentation as part of the deformation data.

The occurrence vectors for positive words span all 12 rotation or 16 diagonal slot generators over $\mathbb Q$, checked by row reduction. Their classes must stay $(1,1)$. In graph coordinates for the antiholomorphic subspace, polarization makes $M$ symmetric and the Weil action imposes $M\bar J=JM$. A central $(1,1)$ matrix $B$ stays of that type precisely when $M^tB=B^tM$, by restricting the alternating form to the graph. These are exact linear equations. The two projections in every slot force $M$ diagonal. The sum maps equate the two diagonal entries per slot. In the diagonal model the imaginary sum maps force them to vanish. In rotation coordinates four parameters remain, attained by products of four varying elliptic curves, each repeated twice. There all the defining maps of the words persist. Flat twists lift locally and the two maps lift by vanishing of the corresponding first cohomology groups. The subbundle conditions are open.

Finally $G(5)$ has no higher cohomology after any flat twist, by both sequences. Its [Fourier–Mukai transform](https://doi.org/10.1017/S002776300001922X) is a simple bundle of rank $r9^8-N$. The principal transform fixes each primitive slot form and takes exponentials of $\theta$ to polar classes, as checked by exterior multiplication with the Poincaré character. These partners have the same $\Delta$. Relative transform and inversion preserve the local lifting problem, since a perfect complex with locally free central fibre in degree zero stays locally free there on nilpotent thickenings (apply inversion with its shift). The same period restriction therefore persists.

**Remaining target.** The construction retains too much information about the original line summands. A replacement must allow genuine off-diagonal deformation or avoid this recovery of the line classes.
