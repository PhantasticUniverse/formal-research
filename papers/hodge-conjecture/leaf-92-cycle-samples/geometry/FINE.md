# Proper detectors and the exact FineWitness statement

Classical companion to [the geometric reduction](GEOMETRIC.md), using the `FineWitness` and `Fine` conventions in the Leaf 92 package and Hennyrick's OMA definitions. The argument is external to the Lean replay. Fix one admissible input before the output quantifiers of `FineWitness`. Write $d=s+1$, $q=d-k$, and $\alpha=[\mathop{\mathrm{Re}}\nolimits(\eta|_X)]$. Use the rational class and comparison with smooth periods explained in §1 of the reduction.

## A continuous detector gives the precise smooth witness

Suppose $Z\subsetneq X$ is projective with $\alpha|_Z\ne0$. Use this **same** $Z$ for every mesh. For every finite list of lifts from $Z$, including repetitions and points unused by the chains, the evaluation matrix factors through the degree-$e$ coordinate space of $Z$. Its Hilbert function is at most $C(e+1)^s$ for a single integer $C$, since $X$ is smooth connected and $\dim Z\le d-1$. This handles the first conjunct independently of the mesh.

Take a finite continuous rational singular cycle $b$ in $Z$ detected by $\alpha$, by universal coefficients. Choose a smooth tubular retraction $R$ onto $X$ near $X$ in the ambient real matrix space. Extend it as a smooth ambient-valued map by a cutoff, keeping the retraction on a smaller open tube $U$. The metric here is the OMA ambient norm metric. For any $\delta>0$, compactness supplies $\rho>0$ such that
$$
 x\in X,\quad \|y-x\|<\rho
 \quad\Longrightarrow\quad y\in U,\qquad \|R(y)-x\|<\delta/3.
$$
Subdivide $b$ until every simplex image has diameter below $\rho$. Replace each resulting simplex $\sigma$ with vertices $x_i$ by
$$
 \tau_\sigma(t)=R\left(\sum_i t_i x_i\right).
$$
Each affine combination is within $\rho$ of every point of $\sigma$, by convexity. Consequently the whole new simplex lies in $X$ within $\delta/3$ of $x_0$, and **all pairs of parameter points** have image distance less than $\delta$. Its vertices are unchanged in $Z$. Substituting $t_0=1-\sum_{i>0}t_i$ gives the global smooth extension on the full parameter space required by `IsSmoothSimplex`.

Both the replacement and the homotopy
$$
 R\left((1-u)\sigma(t)+u\sum_i t_i x_i\right),\qquad 0\le u\le1,
$$
commute with faces and stay in $X$. Thus the weighted sum is a cycle homologous in $X$ to $b$ by the prism formula. Combining equal simplices or cancelling coefficients preserves all support conditions. The new smooth chain has nonzero real period by the de Rham pairing. The choice of the extension in `simplexPeriod` is immaterial since derivatives agree on the interior and continue to the boundary. This proves the output of `FineWitness` without smooth triangulation of $Z$, a resolution, prescribed labels, or any integration on a continuous simplex.

## A converse without a limiting equation

Conversely, intersect the allowed vertex set with $X$ and take its projective Zariski closure $D$. In each degree its Hilbert function is the dimension of the span of evaluation rows on unit lifts of the allowed points in $X$, on a homogeneous monomial basis. Indeed the common kernel consists of the forms vanishing on the closure. A finite sublist spans this row space, so the first conjunct bounds $h_D(e)\le C(e+1)^s$ for every $e$. Therefore $D\ne X$. If $\alpha|_D=0$, it vanishes on an open neighborhood retracting to $D$ as in §1 of the reduction. Compactness places all sufficiently fine witness chains in that neighborhood, since every simplex contains a vertex in $D$ and has small full diameter. This contradicts the required period. Thus a proper detector and the exact fine output are equivalent for each input.

## A sharp consequence in codimension two

Suppose $q=2$, $d\ge4$. Here a proper detector exists **if and only if** an irreducible algebraic subvariety of dimension $d-2$ pairs nontrivially with $\alpha$. This specializes [Saito's resolution argument, §1.2](https://arxiv.org/pdf/0806.1461#page=5).

Indeed, enlarge a detector to a reduced hypersurface section of $X$. The pullback of $\alpha$ to a resolution of some component $T$ is nonzero by strictness and injectivity on the top weight quotient. Denote this class by $a\in H^{2d-4}(T,\mathbf Q)$, with $\dim T=d-1$. For an ample class $A$ on $T$, hard Lefschetz gives $a=A^{d-3}b$ for a nonzero rational $(1,1)$ class $b$. If $\int_T aA\ne0$, use $A$ as the pairing divisor. Otherwise $b$ is primitive and $\int_T ab<0$ by Hodge–Riemann, so Lefschetz $(1,1)$ gives a rational pairing divisor. A component of the divisor pushes forward with nonzero pairing, hence has image dimension $d-2$ by the projection formula. The reverse implication follows by evaluating on the fundamental class of the subvariety.

For a **fixed** smooth connected projective $X$ of dimension $d\ge4$, the fine output for all admissible $k=d-2$ inputs is therefore equivalent to the rational Hodge conjecture in codimension two on $X$. In one direction §2 of the reduction gives $\alpha=L^{d-4}\beta$ with $\beta$ primitive rational of type $(2,2)$. Algebraicity of $\beta$ supplies a nonzero pairing by Hodge–Riemann.

For the converse, let $P$ be the rational primitive $(2,2)$ space. The pairing $\int_X L^{d-4}uv$ is positive definite on $P$. If the primitive algebraic subspace is proper, take a nonzero rational orthogonal vector $\beta\in P$. Every rational algebraic degree-four class has algebraic primitive part, since the discarded Lefschetz summand is $L$ times a rational $(1,1)$ class. Therefore $\alpha=L^{d-4}\beta$ pairs to zero against all codimension-two algebraic cycles. Its restriction to every smooth divisor vanishes by the same ample-class and $(1,1)$ argument on that divisor. Represent $\alpha$ by a smooth real closed pure-type form extended to the ambient space, and take a smooth rational cycle representing the Poincaré dual of $\beta$. Its off-diagonal periods vanish by type and its $\alpha$ period is positive. These are admissible inputs, yet the preceding equivalence rules out the fine output. This contradiction proves algebraicity of $P$ and hence of all rational $(2,2)$ classes.

In particular on a fourfold, replacing surfaces by arbitrary vertex sets in the fine statement does not weaken the existence requirement for a single class. A surface with nonzero pairing suffices. One need not match a preassigned period normalization to obtain this witness.

## Unconditional family

This gives the fine output for $k=d-2$ on every smooth projective unirational $X$ over $\mathbf C$. More generally suppose there is a generically finite dominant rational map $M\dashrightarrow X$ from a smooth projective $d$-fold satisfying the rational Hodge conjecture in codimension two. Resolve its indeterminacy by smooth blowups of the source. At a blowup with smooth center $B$ of codimension $c$, the degree-four blowup formula adds only
$$
 H^2(B,\mathbf Q)(-1) \quad(c\ge2), \qquad
 H^0(B,\mathbf Q)(-2) \quad(c\ge3).
$$
Their rational Hodge classes are algebraic by Lefschetz $(1,1)$ and the classes of the components. The maps from these summands are pullback to the exceptional divisor, multiplication by powers of its relative hyperplane class, and proper pushforward, so algebraicity persists through each blowup. For the resolved map $f$, pull back any rational $(2,2)$ class on $X$ and push the resulting algebraic class back. The result is the original class times $\deg f>0$. Apply the fixed-variety criterion above. In the unirational case one starts with projective space, restricting the source to a general $d$-plane if necessary. This gives no domination claim for the degree-114 fourfold.
