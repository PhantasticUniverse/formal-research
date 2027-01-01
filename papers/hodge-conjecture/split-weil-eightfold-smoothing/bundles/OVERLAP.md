# One swap passes the primitive test but fails at the fourth character

In the [diagonal model](GLUING.md) write $A=z^X$, $B=z^Y$ for the two pairs of $z$ coordinates. Write $c=w_0^X,s=w_1^X,d=w_0^Y,t=w_1^Y$. Use the ordered splittings
$$
 S_1=(A;cs)\mid(B;dt),\qquad
 S_2=(A;ct)\mid(B;ds),\qquad
 S_3=(A;dt)\mid(B;cs).
$$
Each $L_i$ consists of the eight matrix entries internal to $S_i$. Adjacent pairs have intersection dimension four and sum dimension twelve. $L_1$ and $L_3$ are complementary. For $S_2$ the phase labels are $k,\tau+2-k$ modulo four. This compensates exactly for the odd permutation of the antiholomorphic $w$ indices. Each phase sum contributes $2m^2 T_\tau$ with the [moving fourfold input](EIGHT.md).

**Results.** The proposed primitive survival holds, including the conjugate term. For the moving corners, the next nonzero character of the untwisted product supplies an independent obstruction. For the [explicit line realizations](SWAP_ARROWS.md) actual products depend on the sign. A weighted example realizes the entire first Atiyah trace target and still has no quadratic solution for the new direction.

| Moving-corner test | Rank on the 16 period entries |
|---|---:|
| Second variation of $\mathrm{ch}_2$ at one original corner, tests in an adjacent sum | 4 |
| Second variation of $\mathrm{ch}_4$ there | 8 |
| Joint fourth-character tests, two adjacent splittings | 12 |
| Endpoint tests in the three-splitting chain | 16 |

These ranks obstruct cross-splitting arrows with loops. We also give actual moving representatives where the bounds apply to **arbitrary** first-order arrows. For unspecified representatives the possibility of internal cancellation remains open. A quadratic jet here means a bundle change at order one and a period change at order two. The intersection of the tangent images of two summands is not their sum.

## The 12-direction kernel

Use $U=L_1+L_2$. For $u_i$ holomorphic and $v_i$ the normalized antiholomorphic generators let $\delta_{ij}$ replace $u_i$ by $v_j$ and $u_j$ by $v_i$ and extend by the product rule. The bipartite graph of allowed tests has neighborhoods $N(A)=\{c,s,t\}$ and $N(B)=\{d,s,t\}$. In particular $s,t$ have degree four and $c,d$ have degree two.

| Space | Dimension | Joint rank | Kernel | Polar subspace | Extra dimensions |
|---|---:|---:|---:|---:|---:|
| $H^{1,2}$ | 224 | 214 | 10 | 8 | 2 |
| $H^{1,3}$ | 448 | 403 | 45 | 28 | 17 |

Here is an explicit basis prescription in $H^{1,q}$.

* Start with $\Theta$ times all $(q-1)$-fold antiholomorphic monomials.
* Include $u_i v_J$ for every $q$-set $J$ containing $N(i)$. This adds two or sixteen monomials respectively.
* In $H^{1,3}$ also include $(\sum_{i\in A\cup\{c\}}u_iv_i)v_s v_t$.

Indeed each neighbor test either repeats a generator or cancels across its endpoints. In the last form the $s,t$ tests vanish by repetition and the remaining graph separates. [The exact elimination](verify_overlap.py) checks independence and nullity in the full exterior basis for both adjacent sums.

Let $X,Y$ be the halves of $S_1$ and take $\xi$ along $A_i\to t$. In $\delta_\xi W^X_k$ the holomorphic index left over is the other $A$ index and the anti-indices are $c,s,t$. In the second half it is the conjugate monomial that contributes. The remaining holomorphic index is $d$ and the anti-indices are both $B$ indices and $A_i$. These contain all neighbors of $d$. Both terms lie in the kernel. The other new column and the reverse swap follow by permutation. The four added directions have joint image rank four at every phase. This verifies survival in the linear test. It does not yet give a product of arrows.

## A higher obstruction at a single moving corner

Use $E$ with character $(r+mW_X)(r+mW_Y)$, $m\ne0$, and a bundle $F$ lifting along the other disk. Each summand must actually lift on its assigned space. In particular the signed-line models that move in only four directions are treated separately. For either a Hom and a reverse extension or two opposing degree-one arrows the [naturality lemma](COUPLING.md) gives
$$
 \delta_\eta \mathrm{tr}_E(\exp(T_E)\, yx)=0 \qquad (\eta\in U).
$$
It holds at **every** exterior degree. Trace the diagonal equation $e^2+\mathrm{ob}_\xi=0$ against $\exp T_E$. Loops vanish by cyclicity, including the trace over multiplicities. A path with different endpoints cannot enter this equation. If the other returns all go through the other splitting, a necessary condition is
$$
            \delta_\eta\delta_\xi (W_X W_Y)=0
                      \qquad\text{for every }\eta\in U.
$$
This is the $H^{3,5}$ exponential trace tested once more, in $H^{2,6}$. Polar twists do not change the test. Multiply the full traced equation by the inverse polar exponential at that vertex before projecting. It commutes with every variation because $\delta\Theta=0$.

**Why the rank jumps.** The equal-conjugation products in $W_X W_Y$ are invariant on the whole disk. One mixed-conjugation term is, up to a nonzero scalar and ordering,
$$
 \Omega_X\overline{\Omega_Y}=
 u_{A_0}u_{A_1}u_d u_t\,v_c v_s v_{B_0}v_{B_1}.
$$
Only the off-block matrix $P$ from $A$ to $(d,t)$ contributes to its first derivative. The other mixed-conjugation term tests the matrix from $B$ to $(c,s)$, with disjoint remaining holomorphic indices. On the four holomorphic indices shown the replacement matrix is
$$
                         \begin{pmatrix}0&P\\ P^t&0\end{pmatrix}.
$$
For a second direction with corresponding block $Q$, delete $u_{A_a},u_{w_b}$ and insert $v_{w_j},v_{A_i}$, where $w=(d,t)$. Up to sign the coefficient is
$$
                        P_{aj} Q_{ib}+Q_{aj} P_{ib}.
$$
Take $Q$ supported on one allowed entry $(i,b)$ with value one. The coefficient with $(a,j)=(i,b)$ reads $2P_{ib}$. Each other coefficient then recovers $P_{aj}$. Thus **one** test entry seeing that block detects the entire block. In particular for a single new coordinate $\xi$ even $\delta_\xi^2(W_XW_Y)$ is nonzero. The two replacements are coupled by polarization. Looking only at a minor of $P$ would miss their product.

The argument also gives a criterion for other lift spaces. If the allowed common tests contain a direction with nonzero projection on each off-block matrix, possibly different directions for the two, then both matrices must vanish. Indeed for any nonzero $Q$ the same symmetric product is injective in $P$.

It follows that $\xi\in L_1$ at the first vertex and $\xi\in L_2$ at the second. Only their four common entries can survive. In the three-splitting chain at endpoint 1 we may test in $(L_1+L_2)\cap(L_1+L_3)=L_1+L_2$. At endpoint 3 we use $L_2+L_3$. Thus $\xi\in L_1\cap L_3=0$, even with direct edges between the endpoints.

For general internal arrows the conclusion instead is that the internally generated returns at each vertex must supply this entire differentiated trace. Cross returns supply none of it. This is independent of factorization or ranks of the cross arrows.

## Moving realizations with internal arrows

Here we use the [quotient and compensation construction](COUPLING.md) based on the [moving classes](EIGHT.md), conditional on [Markman, Corollary 1.6.1](https://arxiv.org/pdf/2502.03415#page=9). On each fourfold use $Q_i\oplus D$ with $Q_i=F_i/K_i$, where $\mathrm{ch}(F_i)=r+mW_i$, $K_i$ has class $-N\theta$ and $D$ has the same class with a different flat twist. The separating sections and distinct twists in that construction ensure that $Q_i\boxtimes Q_j$ has no outgoing internal degree-one arrow except to copies of itself. The full character of each factor is restored.

We need a separate calculation on this selected summand. Write $x=\theta_X,y=\theta_Y$. Its second character before an overall polar twist is
$$
 (r-1)m(W_X+W_Y)-\frac{(r-1)N^2}{2}(x^2+y^2)+N^2xy .
$$
Since $\delta_\xi x=-\delta_\xi y=D_\xi$, the polar contribution to the second variation is $-2rN^2 D_\xi D_\eta$. It has two $z$ and two $w$ anti-indices, disjoint from the two pure types of the Weil contribution. For $\eta$ in the adjacent sum the $D_\eta$ include both entries from $A$ to $t$ and both from $B$ to $s$. A mixed two-form $D_\xi$ wedging to zero against all four must vanish. In the $A$ to $(d,t)$ block, wedging with both $B$ to $s$ entries recovers every coefficient, and conversely. The four-anti-index sets distinguish these terms from products within a single block. This proves the same rank-eight bound at the selected summand even before using the fourth character. The proof transfers to a global polar shift since its additional terms have zero second variation.

Thus for these representatives **all** arrows, all internal choices and all off-diagonal equations still allow only the intersection. That intersection really lifts by taking the two given families there. The conclusion also passes to the sufficiently negative [one-line quotient](EIGHT.md) by equivalence of Artin liftability. For three splittings the endpoint argument again gives zero.

## What actual cross maps can achieve on a shifted moving example

For a concrete test retaining nonzero maps, fix one family first. In the second, on each fourfold replace $F_i$ by $F_i(b)$ for $b$ sufficiently positive and take the quotient by $K_i$ at fixed exponent $-N$. Add back $D$ as above. The separating sections exist for $b$ large. The total of the four corners of this second family becomes $4r^2 e^{b\Theta}+2m^2 T_\tau$. The primitive normalization is unchanged. Use a common eightfold line $D\boxtimes D$ across the splittings.

For any fixed target summand $H$ on the lower side and $p=0,1$, every map from a higher summand to $H[p]$ factors in the derived category through a shift of a polar line. Here are details.

* If both higher factors are $Q$, resolve by the two subline presentations. In degrees zero and minus one the terms contain a high $F_i(b)$ on at least one side. Their Hom and degree-one groups to $H$ vanish by Serre duality and vanishing, relative to the opposite factor when just one factor is high. In the latter case the projection has four-dimensional fibres and the relative duals have vanishing higher cohomology uniformly for large $b$, so the original direct images vanish in degrees below four. The term in degree minus two is $K_i\boxtimes K_j$. It can contribute only starting in total degree two. Thus both map groups vanish.
* For $Q\boxtimes D$ or $D\boxtimes Q$ the same argument leaves only the boundary through $(K_i\boxtimes D)[1]$ or $(D\boxtimes K_j)[1]$. For the remaining summand the claim is immediate.

By cyclicity the return trace can therefore be taken on a shifted line of class $-N\Theta$. It is a scalar form times $e^{-N\Theta}$ up to sign. The common polar line actually realizes the polar first traces by the identity and a scalar extension, or by two scalar extensions. These compositions cannot produce a primitive first trace. This reasoning also works with three successively chosen shifts. It is a particular realization. The dimension-45 kernel by itself does not decide the raw first-trace image for arbitrary unshifted moving representatives.

Run `sh replay.sh` and `python3 -B check_connected_mutations.py` in this directory. The finite assertions, including the polar coefficient test, are in [verify_overlap.py](verify_overlap.py). The existence and trace arguments are on paper.
