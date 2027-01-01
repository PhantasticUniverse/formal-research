# Connected cross-pair gluing on four corners

Use the [rank-80 factors](MATCHING.md) with the split line presentations. The four vertices are $C_i=A_i\boxtimes B_i$ with $i=0,1,2,3$. Connect each even vertex to each odd one. The sum has rank 25600 and character $25600+640\Theta+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y)$ for $\tau=0,1$.

**The full quadratic equation has no solution for a nonzero mixed period on these factors.** The reason is a trace on individual line summands. Even adding arbitrary arrows on the two opposite pairs and arbitrary loops cannot fix it. There is a separate [semistability obstruction](CURVATURE.md) for every realization of the eight prescribed characters. The two arguments have different hypotheses.

A notable control is that every corner determinant, every normalized first Atiyah trace on both sides, every pure return and every off-diagonal equation **can** hold simultaneously. These tests alone miss the failure.

## Problem and ranks

Take a first bundle change $e$ at the split sum and a period change $\xi$ at order two. In cohomology, absorbing a common nonzero constant in the period convention, the requirement is
$$
 e^2+\mathrm{ob}_\xi=0 .
$$
Let $\delta$ denote the period derivative replacing holomorphic generators by antiholomorphic ones. Put $D=\delta\theta_X=-\delta\theta_Y$. Write $d=\mathrm{rank}(B_{12})+\mathrm{rank}(B_{21})$, the matrix rank of $D$ in the two antiholomorphic spaces. One rank-one block and zero in the other give $d=1$. One rank-one block in **each** gives $d=2$. We test both, as well as a dense rank-four matrix. An order-two solution would be a ramified jet. It would not yet imply a ninth tangent direction.

The orientation compatible with the stated slopes is vertical from odd to even ($\mathrm{Hom}_X\otimes\mathrm{Ext}^1_Y$), horizontal back ($\mathrm{Ext}^1_X\otimes\mathrm{Hom}_Y$). Denote their tensor ranks on an edge by $p,q$.

| $d$ | Single-corner rank | Adjacent-pair rank | Necessary $\sum_{\rm edges}pq$ | $(p,q)$ per edge in the simultaneous trace control |
|---|---|---|---|---|
| 1 | 2 | 4 | 8 | $(3,3)$ |
| 2 | 4 | 8 | 16 | $(5,6)$ |
| 4 | 8 | 16 | 32 | $(9,6)$ |

The last column records actual arrows on the tested inputs. Rows use the eight coordinate periods, the first entry of each block with coefficients $1,i$, and the eight row-major off-block entries with coefficients $j+1+i(j^2-3)$ for $j=0,\ldots,7$, respectively. These are not minimal ranks. In particular one decomposable arrow each way fails already for $d=1$ and $(2,2)$ on all edges fails for $d=4$.

## A rank bound independent of the line presentation

This test applies to any bundles with the exact prescribed characters and the indicated two arrow types on $K_{2,2}$. It allows loops. Use the total Atiyah class in the trace in the following sense. For a mixed return $z$ at a vertex take
$$
 \mathrm{tr}\big(\exp(T_X)\exp(T_Y)z\big)
$$
with the two pulled-back, unshifted Atiyah classes. All operations here are in cohomology. For a decomposable return the result separates into the tensor product of the two individual traces with exponentials. The obstruction gives $M_i=\delta\,\mathrm{ch}(C_i)$ by differentiation and cyclicity. Retain the component with odd leg count on each factor. Block-diagonal period motion does not contribute.

The two traces of an edge return have opposite signs at its endpoints. This follows by moving the degree-zero map across the factor Atiyah class on each side, then using the odd exterior sign. Equivalently the full exponential is natural in total exterior grading. Loops cancel in the trace. A crossing edge can supply at most $pq$ simple tensors to the trace on one side of a cut. Consequently, for every set of vertices $S$,
$$
 \mathrm{rank}_{X|Y}\left(\sum_{i\in S} M_i\right)
 \le \sum_{\text{edges crossing }S}p q .
$$
Here the left rank separates all odd cohomology on $X$ from all odd cohomology on $Y$.

**Rank computation.** On a fourfold with character $F=r+c\theta+W_k$ and antiholomorphic one-form $h$, set
$$
 S_k(h)=hF,\qquad P_k(h)=\iota_{v_h}F,\qquad \iota_{v_h}\theta=h.
$$
The coefficient $c$ is the prescribed one at the relevant vertex and factor. The derivative matrix at a vertex is obtained from the two tensor terms $P_X\otimes S_Y-S_X\otimes P_Y$ applied to $D$. The maps $S_k,P_k$ together are injective on the direct sum of their two domains. In degree three their images are $c\theta h$ and the primitive contraction of $W_k$. Both are injective for $c\ne0$, and separated by Lefschetz decomposition. Thus the single-vertex rank is $2d$.

For adjacent phases the two joint images are disjoint on each factor. Indeed suppose
$S_k(h)+P_k(l)=S_j(h')+P_j(l')$.
The polar degree-three part gives $c_k h=c_j h'$, and degree five gives $W_k h=W_j h'$. Since $j-k$ is odd, on the two antiholomorphic two-planes the wedge maps change by opposite imaginary units. Their nonzero images come from disjoint determinant monomials. A real nonzero coefficient ratio cannot match either unit, so $h=h'=0$. Now degree one gives $c_k l=c_j l'$ and the primitive degree-three contraction gives the same imaginary-unit contradiction for $l,l'$. The rank of the adjacent sum is therefore $4d$.

Use the two cuts $\{0,1\}$ and $\{0,3\}$. Each crosses two edges and the crossing sets are disjoint. Adding gives $\sum pq\ge8d$. This restriction by itself leaves higher ranks open.

## A simultaneous positive control on all four edges

Here $a_i=6,-2$ and $b_i=1,3$ on even and odd vertices respectively. Let $Z_i$ be the three unshifted obstruction traces, determinant first, then the two first Atiyah traces. Direct differentiation gives
$$
 Z_i=\big(r(a_i-b_i)D,\quad r\delta W_i^X-a_i b_i\theta_X D,
 \quad r\delta W_{\tau-i}^Y+a_i b_i\theta_Y D\big).
$$
Passing to the normalized traces subtracts $a_i\theta_X/r$ or $b_i\theta_Y/r$ times the determinant. Thus matching the three entries includes the normalized polar-square terms. Their four-vertex sum before normalization is zero.

For $i$ even and $j$ odd put
$$
 F_{ij}=\tfrac12(Z_i-Z_j)+\tfrac14(Z_1+Z_3).
$$
The row sums are $Z_i$ and the column sums are $-Z_j$. On common product lines take the vertical arrow $\beta$ from $j$ to $i$ and horizontal $\alpha$ back. Then $\alpha\beta$ occurs at $j$ and $-\alpha\beta$ at $i$. Realize $F_{ij}$ as the three traces of $\alpha\beta$ by the following direct sums.

* Use the [four quotient characters](MATCHING.md) to synthesize the two primitive entries separately. For each quotient line take four trivial copies on the opposite factor. Use $\alpha$ equal to the indicated $X$ antiholomorphic basis vector and encode the corresponding row in $\beta$.
* For the polar terms use the same quotient lines. The unweighted average of the four divisors for $z_a+\lambda w_b$ is the sum of the two coordinate divisors. Taking the two disjoint coordinate pairs gives $\theta$. Add the rows for $-3\theta_X D$ and $3\theta_Y D$ on the respective sides. Their scalar traces cancel. Combine coefficients on each shared line before multiplying.
* Use trivial times trivial for the determinant entry. Give the two edges at each vertex disjoint groups of four trivial indices using the two perfect matchings as colours. This is possible even on the factor with only eight trivial copies.

Every occupied product-line copy now belongs to just one incident edge. In particular the path $0\to1\to2$ is zero because its two maps use disjoint summands at 1. The same holds for all off-diagonal paths. All nonzero returns are mixed. The [verifier](verify_connected.py) multiplies the sparse block matrices, including paths with different endpoints, and tests the three raw and both normalized traces at every vertex. These arrows are a control for projections of the equation. Their square is not zero at the central period.

## The missing equations on the split factors

Here is a useful test for **arbitrary sums of external products of lines**. Select all summands with a given first divisor class $d_0$ on $X$, with all multiplicities and all second factors. For each other first divisor $d'$ consider
$$
 H^1(\mathcal O_X)\longrightarrow H^{1,2}(X),\qquad h\longmapsto(d'-d_0)h .
$$
Choose a linear projection $\pi$ annihilating every such kernel. In the mixed component of the trace over the selected summands, applying $\pi$ on the $X$ leg kills **every possible square**.

Indeed internal paths cancel by graded trace. A mixed two-step return through an outside vertex uses an $X$ map of degree zero and a reverse class of degree one. Their composition on the line is a scalar one-form $h$. Naturality of the Atiyah class across the degree-zero map gives $(d'-d_0)h=0$. This argument is linear in each decomposable term and does not require the restricted orientation, a bound on tensor ranks or absence of additional arrows. No off-diagonal equation can change this necessary diagonal condition.

For slot $j=0,1$ choose
$$
 d_0=-3d_{z_j+w_j}
$$
and project to the two antiholomorphic coordinates of the other slot. A divisor difference of matrix rank at least two has injective wedge map on antiholomorphic one-forms. At rank one its kernel is the antiholomorphic row line. Here every rank-one difference has row line in slot $j$. For a single quotient this follows because two independent quotient directions give rank two. A two-slot word always has a nonzero term in the other slot and cannot match the coefficient $-3$ in the chosen slot. The exterior calculation also checks every difference directly.

| Selected slot | Copies on $X$ by phase | Rank-three wedge maps | Rank-four wedge maps | Coefficient of $\theta_Y$ after summing |
|---|---|---|---|---|
| 0 | $(1,1,0,0)$ | 72 | 246 | 4 |
| 1 | $(1,1,1,1)$ | 72 | 244 | 8 |

The phase-one copy in slot zero comes from the rotated $z_0+iw_0$ quotient. All copies with the indicated first class have to be included. The selected first characters contribute $r$ times the copy count times $d_0$ on $X$ and the last column times $\theta_Y$ on $Y$. The first term has zero projected mixed derivative. The two projections of the second term recover complementary rows of $-D$ with nonzero weights. Together they have rank eight, so **the full cohomology equation implies $\xi_{\rm mixed}=0$**.

This obstruction applies to the specific direct sum at the central point, including arbitrary flat choices with the stated divisors. It also applies to any presentation retaining the indicated selections and kernel conditions with injective combined projected derivative. It is independent of the [curvature obstruction](CURVATURE.md).

## Boundary of the result

The two tests exclude the explicit split sums and the semistable-factor route at this normalization. We have not ruled out all other unstable nonsplit factors, base objects already glued at the central period, or arcs whose first mixed term occurs after the quadratic test. The [simple quotient with eight directions](EIGHT.md) uses different fourfold characters. No necessity of irreducible eightfold objects or of more than four corners follows.

Run `sh replay.sh` in this directory, then `python3 -B check_connected_mutations.py` for [ten isolated negative controls](check_connected_mutations.py). The arithmetic checks use RoyceKB0's exact Gaussian routines via [the matching module](verify_matching.py). The proofs of naturality, the general rank calculation and the geometric bounds above are mathematical arguments.
