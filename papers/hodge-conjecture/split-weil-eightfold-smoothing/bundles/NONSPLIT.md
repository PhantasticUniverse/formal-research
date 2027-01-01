# Simple rank-16 factors with cross-pair maps

Use the [scaled characters](SCALED.md). We give a three-step construction on the central fourfolds. It avoids the two selected negative lines of the [rank-80 calculation](CONNECTED.md). The factors are simple, indecomposable and unstable. A different obstruction appears.

| Quantity for each adjacent odd $j$ and even $i$ | Value |
|---|---|
| $\dim\mathrm{Hom}(A_j,A_i)$ | 32 |
| $\dim\mathrm{Ext}^1(A_i,A_j)$ | at least 28 |
| $\dim\mathrm{Hom}(B_i,B_j)$ | 8 |
| $\dim\mathrm{Ext}^1(B_j,B_i)$ | at least 28 |
| Mixed dimension available to the determinant of a return | at most one, disjoint from the period image |
| Period image of any iterated extension of these four corners, each used once | zero over every Artin base |

All dimensions below use complex coefficients. The [verifier](verify_scaled.py) computes the indices and generic flat restrictions, with exact Gaussian arithmetic. The bundle and deformation arguments follow here.

## Sixteen lines per factor

Write $c=24,-8$ on $X$ and $4,12$ on $Y$ in even, odd order. For vertex $i$ use phase $k=i$ on $X$ and $k=\tau-i$ on $Y$. Precompose all first-slot quotients by $z_0\mapsto i_{\mathbb C}^k z_0$, where $i_{\mathbb C}=\sqrt{-1}$. Use [the original line notation](GLUING.md). Here are the sixteen lines before flat twists.

* Indices 0 through 4 are the first five $S$ words. Indices 5 through 9 are the first five $P$ words.
* In each slot $j=0,1$, with $m=1,3$ respectively, insert the following three single-slot lines in order at indices $10+3j,11+3j,12+3j$ in the following list.
$$
 -d_{z_j+(3+m i_{\mathbb C})w_j},\qquad
 (c-2-m)d_{z_j},\qquad (c+6-m+m^2)d_{w_j}.
$$

A signed divisor denotes the corresponding power of the pulled-back origin line. Before the rotation the first ten words have total first class $3d_{z_j+w_j}+m d_{z_j+i_{\mathbb C}w_j}$ per slot. The three extra lines bring it to the required scalar $c$. Each single-slot divisor squares to zero, and each two-slot divisor cubes to zero. The dropped pair of words had opposite cross terms. Thus the total character is exactly $16+c\theta+W_k$.

Let $S$ now denote the middle five lines, $T$ the five positive $P$ lines together with the positive singles, and $N$ the negative singles. We use the same letters for their direct sums.

## Joint choice of twists

An arrow $a\to b$ means an extension class in $\mathrm{Ext}^1(L_a,L_b)$. Among the singles and middle indices choose the following seven links per factor.

1. Take $10\to0,\ 10\to4,\ 13\to2$.
2. For the axis single at slot $j$ and coordinate $l=0,1$ (respectively $z,w$), let $n=11+3j+l$. If it is negative take $n\to 2j+1-l$. If it is positive take $2-2j\to n$.

The differences on these links have Hermitian rank three and negative index one. Each comes from three independent quotient directions, so the untwisted difference restricts trivially to the connected kernel. Vary the ratio of the two flat twists in the connected subtorus of flat lines trivial on that kernel.

To arrange the Hom groups, on $X$ join index 11 in all four phases to one auxiliary root, allowing independent changes of the flat twist pulled from $z_0$. On $Y$ use index 14 and $z_1$ instead. The seven links per vertex together with these root links form a forest. Attach each remaining connected component to the root once, with arbitrary full flat variation. This gives a tree. Choose the increments independently and generally on its edges.

Here is how genericity is checked.

* In the coordinates of [the matching calculation](MATCHING.md), the allowed tangent subspace for a divisor difference is its row space on antiholomorphic indices. The variation of a ratio of twists is the sum of the spaces on its unique tree path. If this increases the row rank of the divisor difference, a general twist is nontrivial on its connected kernel and kills cohomology. There are only finitely many tests.
* Otherwise the index calculation bounds the possible cohomology from below in **degree**. For a Hermitian form of rank $s$ with $n$ negative eigenvalues, the first possible nonzero degree is $n$. In full rank the dimension there is the absolute determinant. For these Gaussian forms this follows by Hermitian diagonalization over $\mathbb Q(i)$ and clearing denominators to obtain an isogeny. On the cover use elliptic Riemann–Roch and Künneth. Pullback is injective on cohomology by trace. In full rank use Riemann–Roch downstairs for the dimension. For the selected rank-three links the trivial kernel restriction gives nonzero degree one downstairs by descent to the quotient. Equivalently one can split off the primitive unused elliptic direction in the other slot. No nonvanishing is inferred for an arbitrary degenerate difference just from its rank.
* Within one phase all distinct lines are Hom-orthogonal and $\mathrm{Ext}^\bullet(N,T)=0$. Between phases the only possible degree-zero maps are between the two selected axis lines in the increasing direction. Every line of indices 5 through 9 has zero outgoing Hom and degree one to every other indexed line across all phases, excluding itself. The code checks all ordered pairs, including repeats of divisor classes.

## Constructing the factors

First form $0\to T\to M\to S\to0$. Use nonzero entries on the prescribed $S\to T$ links and all full-rank index-one edges from $S$ to the five $P$ lines. Then form $0\to M\to E\to N\to0$ by lifting the prescribed nonzero $N\to S$ entries. The obstruction lies in $\mathrm{Ext}^2(N,T)=0$. Both extensions are locally free. This defines $A_i$ and $B_i$.

Every endomorphism preserves the filtration by Hom-orthogonality of the distinct lines. Its action on each graded line is scalar. The nonzero links force equality along edges of a connected graph, including the two edges out of index 10. A map inducing zero on the graded pieces is zero by the same Hom vanishings. Hence $E$ is simple. It contains a positive $P$ subline of slope greater than its own, so stability is not claimed.

## Counting the arrows and testing compositions

On a given side write $E_-$ and $E_+$ for factors at lower and higher slope. The selected line at the lower endpoint is a quotient, and that at the higher endpoint is a subline. Their difference is pulled back from an elliptic curve and has degree 32 on $X$ or 8 on $Y$. Each section gives a map via that quotient and inclusion. The filtration bounds the dimension by the sum of the graded Hom dimensions, so these are **all** maps. In particular no maps go the other way, and distinct phases of the same parity are Hom-orthogonal.

Let $P_-$ be the direct sum of the five original positive lines in the lower factor. The full-rank index-one terms of $\mathrm{Ext}^1(S_+,P_-)$ have total dimension 28. These classes lift to $\mathrm{Ext}^1(E_+/T_+,P_-)$ since $\mathrm{Ext}^2(N_+,P_-)=0$. Pullback to $E_+$ is injective because $\mathrm{Hom}(T_+,P_-)=0$. Pushout to $E_-$ is injective because $\mathrm{Hom}(E_+,E_-/P_-)=0$. This supplies the stated lower bound, without guessing any remaining differentials in the filtration.

Thus the vertical and horizontal arrow spaces have dimensions at least $32\cdot28=896$ and $28\cdot8=224$ per edge. For the displayed subspaces, both directions factor on each side through a quotient by $T$ and into $T$ at the next vertex. Representatives can be chosen by pulling back and including Dolbeault forms. Every product of two arrows is then zero even before projection. This includes opposite-corner returns. Adding them gives integrable central gluings with the same graded lines, since all entries land in the sum of the $T_X\boxtimes T_Y$ subbundles and kill that sum.

For **arbitrary** reverse degree-one classes the following argument still works. A trace of a composition with a Hom map reduces by cyclicity to the trace on the two selected lines. If $D$ is the difference of their first classes, naturality across the line map gives $D\wedge h=0$ for the resulting scalar one-form $h$. Thus it is proportional to the antiholomorphic $z_0$ form on $X$ or the $z_1$ form on $Y$. Every corner determinant return lies in the one-dimensional tensor product of these lines. Loop squares have zero trace. This uses the full degree-one groups because Künneth and the Hom classification force the two orientations.

The obstruction trace at each corner is $16(a_i-b_i)\delta\theta_X$. Its mixed image pairs $z$ with $w$ or $w$ with $z$, whereas the return line pairs $z$ with $z$. The combined matrix has rank nine. Thus no nonzero mixed quadratic solution exists at this split sum. The obstruction does not rely on a failure to find enough arrows.

## Persistence after gluing

Consider any bundle filtered by the four corners, once each, or more generally by exactly their graded lines. Choose $L=P_a^X\boxtimes P_b^Y$ in corner zero with both indices in 5 through 9. By the outward vanishings and Künneth, $L$ occurs once and has zero outgoing Hom and degree one to every other graded line. Hence its filtration step splits over the lower layers and places $L$ as a subbundle. Also $\mathrm{Ext}^1(L,F/L)=0$ for the full bundle $F$. As in the [subbundle lifting argument](GLUING.md), every Artin lift of $F$ carries a lift of this subbundle, whether or not the filtration is retained.

The 25 resulting divisor conditions have joint rank 16 on the Weil disk. In each slot differences of indices 5 and 6, or 8 and 9, give the two coordinate divisors with opposite signs. Their vanishing conditions are exactly linear on the polarized graph of the period. The verifier also checks all 25 classes against all 16 entries. Thus the period remains fixed to all orders. This final conclusion uses the graded lines of this construction. It does not extend merely from equality of total characters.
