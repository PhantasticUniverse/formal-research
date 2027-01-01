# Opposite partners cancel the primitive traces, but the matching fails

Consider exactly four corners $C_i=A_i\boxtimes B_i$ on the split [fourfold product](GLUING.md). Allow arbitrary Hom and degree-one classes. The minimal matching has two components, $\{0,2\}$ and $\{1,3\}$. We test a first bundle change $e$ with a period change $\xi$ at order two, so the equation in cohomology is
$$
 e^2+\mathrm{ob}_\xi=0.
$$
We absorb the common normalization of the Atiyah obstruction into $\xi$. We also test first-order period changes after actually gluing within each pair.

**Verdict.** With positive discriminant on every factor and invariant total character carrying a nonzero Weil term, no disconnected support on the four corners works. This includes the matching with arbitrary arrows in both directions. The proof below uses necessary equations of the full system. The explicit example attains **both primitive trace targets simultaneously** and illustrates precisely which other equations fail.

| Test on the example | Result for either phase shift |
|---|---|
| Hom and reverse degree-one classes | Both directions, both factors, both pairs |
| Nonzero individual Atiyah pairing | Yes |
| Primitive mixed targets on $X$ and $Y$ | All eight coupled directions attained |
| Pure two-form and off-diagonal equations for these arrows | Zero |
| Full normalized detector summed over either pair | Residual rank eight on each factor |
| Determinant of either pair | Residual rank eight |
| Nonzero mixed solutions of the full equation | None |

Here pure and mixed refer to the two Dolbeault degrees on $X,Y$. All statements concern the indicated support. The [connected four-phase graphs](YONEDA.md) remain a separate question.

## Explicit factors and the sign check

Use $r=80$. Put $(a_0,a_1)=(6,-2)$ and $(b_0,b_1)=(1,3)$ and extend with period two. We construct
$$
 \mathrm{ch}(A_i)=r+a_i\theta_X+W_i^X,\qquad
 \mathrm{ch}(B_i)=r+b_i\theta_Y+W_{\tau-i}^Y.
$$
For each factor take the **split** sum of the [sixteen phase lines](GLUING.md), then the following summands, writing $c=a_i$ or $b_i$.

1. For each of the four coordinate projections use $|c|$ copies of its origin line or its inverse according to the sign of $c$.
2. For every quotient $z_p+\lambda w_q$ with $p,q\in\{0,1\}$ and $\lambda\in\mu_4$ include its origin line and inverse.
3. Pad with $80-16-4|c|-32\ge 4$ trivial lines.

Each added divisor squares to zero. The sum of the four product characters is exactly
$$
 4r^2+8r\Theta+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y).
$$
Indeed the opposite phases cancel the terms linear in $W$, and $6\cdot1+(-2)\cdot3=0$. The total rank is 25600. On each fourfold the Bogomolov discriminant paired with $\theta^2$ is
$\int(c_1^2-2r\,\mathrm{ch}_2)\theta^2=24c^2>0$.
These explicit split factors are unstable. Positivity removes the zero-discriminant argument and does not entail semistability.

An identical line on two opposite factors gives a projection followed by inclusion $f$ and reverse degree-one maps $\alpha$ supported there, with $\alpha$ any scalar $(0,1)$ class. For that line of divisor $d$ the trace in question is
$$
 \mathrm{tr}(T^0\alpha f)=(d-c\theta/r)\wedge\alpha .
$$
For instance use $z_0+w_0$ and $d\bar w_1$. The coefficient with legs $dz_0,d\bar w_0,d\bar w_1$ is nonzero. Functoriality does not force this pairing to vanish. Two slope-stable bundles of the same slope would instead admit a nonzero map only if isomorphic, incompatible with their opposite nonzero primitive classes.

On an identical product line at $i,i+2$, use a vertical arrow $\beta$ from $i$ to $i+2$ and a horizontal arrow $\alpha$ back. These are exactly the products of a Hom map with an Ext class in the question. The diagonal returns are $\alpha\wedge\beta$ and $-\alpha\wedge\beta$. The minus sign is the exterior sign. All other entries of the square vanish on this two-line block.

### Simultaneous synthesis of both primitive targets

Use coordinates $u=dz$, $v=(i/2)d\bar z$ on all four coordinates, relabelled $0,1$ for the $z$ coordinates and $2,3$ for the $w$ coordinates. Then $\theta=\sum u_j v_j$. For $a$ of the first type and $b$ of the second, the common quotient divisor is
$$
 d_\lambda=(u_a+\lambda u_b)(v_a+\bar\lambda v_b),\quad
 \tfrac14\sum_\lambda\lambda d_\lambda=u_a v_b,\quad
 \tfrac14\sum_\lambda\bar\lambda d_\lambda=u_b v_a .
$$
The two sums of weights are zero. Every term in the mixed derivative of $W_i^X$ is, up to scalar and order, one of these cross forms times $v_j^X v_l^Y$. The analogous assertion holds on $Y$.

For the $X$ target take the common quotient line on $X$ times the $j$-th trivial line on $Y$. Fix the reverse arrow $\alpha=v_j^X$ and use the forward arrow $\beta$ to encode the weighted linear combination of the $v_l^Y$. Collect coefficients for the same line and $j$ **before** squaring. The four trivial lines allow all four independent rows. For the $Y$ target use the $j$-th trivial line on $X$ times the common quotient line on $Y$. These product summands are disjoint from the first ones, so no cross-products arise. On each set the summed scalar return vanishes by the zero weight sum. Thus neither the opposite detector nor the scalar subtraction in $T^0$ interferes.

This gives $-r\,\delta_\xi W_i^X$ and $-r\,\delta_\xi W_{\tau-i}^Y$ on the two detectors at $i$, with opposite signs at $i+2$. The construction works simultaneously for the two pairs. The reverse arrows can be kept fixed and the forward arrows depend linearly on the single polarization-coupled $\xi$. Consequently this is an actual family of Yoneda squares, beyond a linear span computation. Pure $(2,0)$ and $(0,2)$ returns and off-diagonal products vanish. We have so far matched only the primitive terms.

### Two independent failures of the full equation

The normalized class on $X$ satisfies
$$
 \tfrac12\mathrm{tr}((T_X^0)^2)=W_i^X-\frac{a_i^2}{2r}\theta_X^2 .
$$
The second term was absent for the exponential ansatz. Pairing with $T_X^0$ on both corners and summing kills the contribution of **any** Yoneda square supported within the pair. Indeed the slopes coincide on that factor at the two endpoints, so naturality across the degree-zero map and graded cyclicity apply as in [the component argument](YONEDA.md). This includes loops. The obstruction instead leaves
$$
 -a_i^2\delta_\xi(\theta_X^2),\qquad
 -b_i^2\delta_\xi(\theta_Y^2)
$$
on the two respective detectors. Each has rank eight. For example $\delta_\xi(\theta_X^2)=2\theta_X\delta_\xi\theta_X$, and multiplication by $\theta_X$ is injective on first cohomology of $X$.

Independently the first Chern class of the pair is $2r(a_i\theta_X+b_i\theta_Y)$. Its derivative is $2r(a_i-b_i)\delta_\xi\theta_X$, nonzero for every nonzero mixed period. The trace of a square of an odd matrix vanishes on each connected component. Hence no choice of arrows or second-order bundle correction solves the full equation. The determinant also obstructs any actual iterated extension within that pair. In a direct sum of the two glued pairs the obstruction remains on the diagonal even if first-order lifts forget the splitting. The separate pairs have constant mixed period coordinates over any Artin lift by linearity of the determinant condition in graph coordinates.

## Why changing the fourfold factors cannot rescue disconnected support

Here is a general statement independent of the split-line example. Assume exactly four positive-rank external products. Suppose their total character is invariant under $\mathrm{SU}(4,4)$ with nonzero Weil component, and each of the eight factors has strictly positive discriminant paired with its own squared polarization. There are no simplicity, Hom, prescribed slope or equal-rank assumptions.

**Claim.** For every partition of the four corners into two nonempty sets, at least one partial character has nonzero Hodge derivative for every period with a nonzero off-block component. In fact the obstruction below only uses the first two character degrees. Thus any successful quadratic gluing must connect the four corners. The same necessary condition applies to first-order motion of direct sums of actual gluings with the respective partial characters.

**Step 1. Restrict the character spaces.** The total invariant is a polynomial in $\Theta$ plus the real Weil term. Indeed the complexified special unitary group acts on the first cohomology as the standard eight-dimensional representation and its dual. The exterior powers of the standard representation are irreducible, pairwise nonisomorphic except for degrees zero and eight. Taking invariants in their tensor products with the dual exterior powers gives precisely the polarization powers and the two determinant lines.

Flatten the total character across $X,Y$, so each external product is a matrix of rank one. In the bases $1,\theta,\theta^2/2!,\dots,\theta^4/4!$ the polar block is the Hankel matrix $(p_{i+j})_{0\le i,j\le4}$, with $p_0>0$. The separate determinant block on the two real Weil planes has rank two for every nonzero real Weil term. Thus the polar block has rank one or two.

If it has rank one, the total matrix has rank three. On at least one side the four characters must span precisely the corresponding three-dimensional image space, since two lists of rank four would give matrix rank four. The polar line there is generated by the truncated exponential of slope $p_1/p_0$ by the rank-one minors. Each factor on that side has exponential polar part and a primitive correction, giving zero paired discriminant, a contradiction.

Hence the total has rank four. Both character lists span exactly the column and row spaces. In particular every normalized factor character has the form
$$
 \frac{\mathrm{ch}(A_i)}{\mathrm{rk}(A_i)}
 =1+x_i\theta_X+P_i\,\theta_X^2/2+u_i+\cdots,
 \qquad
 \frac{\mathrm{ch}(B_i)}{\mathrm{rk}(B_i)}
 =1+y_i\theta_Y+Q_i\,\theta_Y^2/2+v_i+\cdots ,
$$
where $u_i,v_i$ belong to the respective real Weil planes. Positivity means $x_i^2>P_i$ and $y_i^2>Q_i$. Write $w_i=\mathrm{rk}(A_i)\mathrm{rk}(B_i)>0$. The Weil block $\sum w_i u_i\otimes v_i$ has rank two, so both lists of plane vectors span. Absence of stray Weil terms gives
$$
 \sum w_i u_i=\sum w_i y_i u_i=0,\qquad
 \sum w_i v_i=\sum w_i x_i v_i=0 .
$$

**Step 2. Test a proper subset.** Suppose the partial character of a nonempty proper subset $S$ has zero Hodge derivative with nonzero mixed period. Looking at the mixed variation of its second character gives
$$
 \sum_{i\in S}w_i u_i=\sum_{i\in S}w_i v_i=0,\qquad
 \sum_{i\in S}w_i(P_i-x_i y_i)=\sum_{i\in S}w_i(Q_i-x_i y_i)=0 .
$$
To see the separation, take the component with three legs on $X$ and one on $Y$. It is the contraction of the first Weil sum plus the indicated polar coefficient times $\theta_X\delta_\xi\theta_X$, since $\delta_\xi\theta_Y=-\delta_\xi\theta_X$. The Weil contraction is primitive on $X$ by the explicit monomials, whereas the polar term lies in $\theta_X H^1(X)$. Every nonzero real combination of the two Weil forms has injective contraction, and $\delta_\xi\theta_X$ detects all eight mixed entries. Exchange $X,Y$ for the other two equations. Block-diagonal variations cannot contribute to these odd leg counts.

**Step 3. Force equal slopes.** The map $(t_i)\mapsto\sum w_i t_i u_i$ has a two-dimensional kernel. It already contains the constant vector and the indicator of $S$. Thus $y$ is constant on $S$ and on its complement. The other map gives the same conclusion for $x$. Vanishing of the first-character derivative now gives $x_i=y_i$ on $S$. But then $\sum_{i\in S}w_i(P_i-x_i y_i)<0$, a contradiction.

For a quadratic solution the same partial-character conditions follow by tracing the equation on the subset against the identity and the ordinary Atiyah class. The latter commutes cohomologically with degree-one morphisms in total exterior grading, by naturality with shifts (equivalently take the covariant derivative of a closed Dolbeault representative). Thus the traced square vanishes by graded cyclicity, and the remaining term is the derivative of the second character. This proves the claim for the full equation, even allowing arbitrary higher corrections at order two.

## Which changes might help?

**A common tensor factor cannot repair this failure.** Let $C$ denote the total character above, $C_S$ a partial one and $B$ any common twisting bundle of nonzero rank, even one that is not an external product. If $C\,\mathrm{ch}(B)$ is still invariant then $\mathrm{ch}(B)$ is invariant, since $C$ is a unit in rational cohomology by its nonzero constant term. Consequently
$$
 \delta_\xi(C_S\,\mathrm{ch}(B))=(\delta_\xi C_S)\,\mathrm{ch}(B)\ne 0
$$
whenever $\delta_\xi C_S\ne 0$. This applies to positive-rank semi-homogeneous twists in particular. It also works with just the vanishing of the total derivative before and after twisting in the tested direction. Distinct twists of different corners are outside this argument.

A Fourier–Mukai equivalence that extends together with its inverse over the tested base cannot create a lift of an obstructed object. Applying the relative inverse would give a perfect lift of the original bundle. A perfect complex with special fibre a bundle in degree zero stays a bundle locally on nilpotent thickenings, by canceling invertible blocks of the local differential and using Nakayama. This argument includes the relative principal transform under the polarization identification. It does not apply to a kernel defined only at the split point, or to a transform changing the tested period problem.

### If the fourfold factors are stable

Suppose the two plane vectors on each opposite pair point in opposite directions, with the two pair directions independent on each side, as in the question. Keep strict positivity and invariance. The identities of Step 1 then give constant $x$ and $y$ on each pair, without assuming any lift. Indeed the weighted vectors cancel separately in each pair, and the weighted slope identities force equality of the two slopes on each given factor.

Regard the four indices as a probability space with weights proportional to $w_i$. Invariance gives equal means of $x,y$, and
$$
 \mathbb E P=\mathbb E Q=\mathbb E(xy).
$$
Thus both variances strictly exceed the covariance. Neither slope is constant. Since each is constant on two groups, their correlation must be $-1$. Positive correlation would give covariance equal to the geometric mean of the two variances. In particular $x_i-y_i$ is nonzero on every vertex.

For slope-stable factors the opposite-pair Hom groups now vanish. All off-vertex degree-one arrows must cross between the groups. In the direction of increasing $x$ they are sums of $\mathrm{Hom}_X\otimes\mathrm{Ext}^1_Y$ terms, and in reverse they are sums of $\mathrm{Ext}^1_X\otimes\mathrm{Hom}_Y$ terms. This follows from the slope inequality for maps and Künneth. The graph of possible returns is contained in the complete bipartite graph with two vertices on either side.

There is a concrete size test for a future search. Write $p_{ij},q_{ij}$ for the tensor ranks of the two arrows across an edge, taking zero for a missing arrow. At each vertex $i$ it is necessary that
$$
 \sum_{j}p_{ij}q_{ij}\ \ge\
 \mathrm{rank}(B_{12})+\mathrm{rank}(B_{21}).
$$
Indeed the determinant equation on that vertex has a nonzero multiple of $\delta_\xi\theta_X$ on one side. Its matrix in $H^1(\mathcal O_X)\otimes H^1(\mathcal O_Y)$ has the displayed rank because its two off-block arrays use disjoint rows and columns. Each return contributes at most $p_{ij}q_{ij}$ simple tensors, obtained by tracing the two compositions on the separate factors. Loop squares have zero trace. Thus even with every available edge, a single decomposable arrow in each direction cannot handle a generic mixed period, whose rank is four. One needs a total budget $\sum_{\mathrm{edges}}p_{ij}q_{ij}\ge 8$ for such a period by summing the four inequalities. These are only necessary tests.


## Connected follow-up

The [connected calculation](CONNECTED.md) attains all the first traces simultaneously but finds a stronger obstruction on individual line summands, even with unrestricted arrows. The [curvature calculation](CURVATURE.md) excludes semistability for these characters. The stable arrow discussion above describes necessary conditions if the numerical data are changed to allow stable factors.

## Scope and replay

[Exact replay](verify_matching.py) uses [RoyceKB0's Gaussian rational arithmetic](../verify_eightfold_lci.py). It checks both phase choices, constructs the simultaneous products on the eight basis directions and a dense combination, and checks the residual ranks, primitive separation and the four-by-four determinant matrices. The general rank and deformation arguments are mathematical proofs. Run `sh replay.sh` in this directory.

Connecting all four corners is necessary here. A non-product or Fourier–Mukai modification is **not** shown necessary. Cross-pair arrows are another possibility. In the displayed split example every corner itself splits as lines, and the line construction only serves to test the projections. The question of a simple, connected object with genuine transverse motion remains open.
