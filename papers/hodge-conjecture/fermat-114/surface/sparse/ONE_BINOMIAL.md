# A surface with exceptional projection has no constant monomial ratio

**Proposed theorem for independent review.** Let $X$ be the smooth fourfold $\sum c_i x_i^{114}=0$ with any nonzero complex coefficients. Consider any permutation or unit multiple of
$$
 (1,7,78,79,86,91),\qquad
 (1,13,43,72,103,110),\qquad
 (1,13,43,80,102,103).
$$
If an irreducible surface on $X$ satisfies even **one** homogeneous binomial equation in these coordinates with distinct monomials and nonzero coefficients, its projection at that character vanishes. In particular, every irreducible surface on the degree-18 twist with nonzero projection has five multiplicatively independent coordinate ratios modulo constants.

The independent [two-equation argument](TWO_BINOMIALS.md) uses no period-field obstruction. This stronger argument uses the 3-adic part of the Fermat 114 period calculation. It excludes a family of candidates and supplies no surface. All cycle statements below use rational coefficients. We may rescale diagonally over $\mathbf C$ at the outset to take $c_i=1$. We do all arithmetic **after** that change, on the ordinary Fermat fourfold.

## 1. Open sets and binomial sections

Write $d=114$, $G=\mu_d^6/\Delta\mu_d$, and $a$ for the character word. Use pushforward on homology. On cohomology of a smooth variety use inverse pullback for the corresponding action under duality. We can test the class on any open set obtained by requiring a selection of coordinates to be nonzero. Indeed the kernel of restriction to Borel–Moore homology is supplied by the boundary. Filter the boundary by the set of zero slots. A rotation of any vanishing slot acts trivially on that stratum and nontrivially at $a$, so the localization sequences give zero at $a$ on the entire boundary. Character projection over $\mathbf C$ is exact.

It suffices to consider surfaces meeting the coordinate torus. Cancel common monomials and take a primitive relation
$$
 x^r=b,\qquad r\in\mathbf Z^6,\quad \sum r_i=0,\quad \gcd(r_i)=1,\quad b\in\mathbf C^* .
$$
An irreducible surface chooses a single value after taking any required root. Write $I$ for the support of $r$, $J$ for its complement, $s=|J|$. For $|I|=2$ one has a constant coordinate ratio. The corresponding hyperplane section is either a smooth threefold with ambient divisor classes by weak Lefschetz, or a cone on which arbitrary simultaneous scaling of the pair acts homotopically trivially. The pair sum is nonzero modulo 19, so either case gives zero projection.

Suppose $|I|\ge3$. Take the open set where slots in $I$ are nonzero, **allowing zeros in $J$**. Use a chart with one supported coordinate equal to one. The binomial cuts out a translate
$$
 A\simeq (\mathbf C^*)^k\times\mathbf C^s,\qquad k=4-s.
$$
Choose torus coordinates $t$ and affine coordinates $z_j$ for $j\in J$. The intersection threefold $Y$ has equation
$$
 f(t,z)=P(t)+\sum_{j\in J}z_j^d=0,\qquad
 P(t)=\sum_{i\in I} C_i t^{d v_i}.
$$
Here $x_i=b_i t^{v_i}$, $C_i=b_i^d$. The $k+2$ distinct $v_i$ affinely span dimension $k$, with unique affine relation $r$ up to scalars, and every entry on $I$ occurs in the relation. This follows by restriction of the projective character lattice to the primitive kernel. Every proper subset is affinely independent.

The singularities have $z=0$ and $[x_i^d]_{i\in I}=[r_i]_{i\in I}$, by the value and logarithmic derivatives. Thus they form a finite set, possibly empty. Near each one the analytic equation is
$$
 Q(u)+\sum_{j\in J}z_j^d=0
$$
with $Q$ a nondegenerate quadratic form in $k$ variables. Indeed the log-coordinate tangent space in the supported slots is $r^\perp/\langle\mathbf1\rangle$ with $r^\perp$ defined by the ordinary dot product on the supported slots. The Hessian is a nonzero scalar times the form $\sum r_i w_i^2$ on this quotient. On $r^\perp$ its radical is exactly the constants. Apply the holomorphic Morse lemma in the $t$ variables only.

Deleting the singular points does not change $H^{\rm BM}_4(Y)$ by localization. On $Y_{\rm reg}$ this group is $H^2(Y_{\rm reg})$ by duality. In particular a surface class is represented there by the first Chern class of its divisor.

## 2. Which classes can come from the links?

Here is the topological comparison used for $s=0,1,2$. If a class $\alpha\in H^2(Y_{\rm reg})$ restricts to zero on each singularity link, it comes on the exterior of small balls from $H^2$ of a nearby smooth fibre, as follows.

Vary one supported coefficient $C_i$ slightly. For a nearby generic value the hypersurface in the four-dimensional torus is nondegenerate for its full-dimensional Newton polytope, meaning that every face equation including the whole polynomial is smooth on its torus. In fact any face involving a $z_j$ term is smooth by differentiation in that slot. Any proper subset of the supported terms is affinely independent. For the face of all supported terms a singular point requires
$$
 \prod_{i\in I}C_i^{r_i}=\prod_{i\in I}r_i^{r_i},
$$
which holds at most at isolated parameter values. The polytope is the join of the supported polytope in $\mathbf R^k$ with the $s$ additional vertices $d e_j$. For $s=0$ the supported face is the whole polytope.

For precision about infinity, compactify using the normal fan and take a smooth toric refinement preserving all smooth cones as in [Cox–Little–Schenck, Theorem 11.1.9](https://pi.math.cornell.edu/~tsh/cornell-only/cox-little-schenck-toric.pdf#page=542). The cone normal to the supported face is the positive $s$-orthant in the $z$ directions. It is smooth and its affine chart is exactly $A$. No new orbit lies over that face's orbit. On each other orbit the restricted section is the corresponding face polynomial up to a monomial, pulled back by a torus map of full rank on the face directions. Thus outside $A$ even the central section meets every orbit transversely. The removed boundary of $A$ in the refinement is a union of toric divisors, since the cone of $A$ is simplicial and all its faces belong to this chart.

Take disjoint small balls in $A$ around the singularities in the displayed analytic coordinates. Positive real weighted scaling shows the punctured local pieces retract to their links and the spheres are transverse. The exterior family, including the compactifying boundary, is smoothly locally trivial for sufficiently small parameter changes. Indeed the compact exterior is a proper submersion, also on the sphere boundaries and all intersections of the removed normal-crossing divisors. In local coordinates lift the parameter direction tangent to these boundaries, glue the lifts by a partition of unity, and integrate on the compact exterior. Deleting the compactifying boundary gives the required identification of exteriors in $A$. For the finite rotations of the $z_j$ the balls can be chosen invariant and the lifts averaged, so this identification is equivariant.

The central exterior computes $H^2(Y_{\rm reg})$ by the link retractions. Transport a class with zero link restrictions to the nearby exterior. The transported class and the zero classes on the nearby interiors have equal restrictions on all sphere sections. Mayer–Vietoris with collars therefore lifts them to a class on the nearby fibre $Y'\subset A$. In a prescribed rotation character one may project the lift to that character.

On the open torus part of $Y'$, restriction from the four-torus is an isomorphism in degree two by [Batyrev, Theorems 4.3 and 4.7](https://swc-math.github.io/aws/2004/04BatyrevNotes.pdf#page=19), using duality. See also [Danilov–Khovanskii, Corollary 3.8 and Proposition 3.9](https://www.math.toronto.edu/askold/1986-Izvestiya-5-english-s-Danilovym.pdf#page=11) for the compactly supported comparison. Two consequences will be useful.

* For $s=0$ any $\alpha$ with zero link restrictions is the restriction of a class from $A$ itself. Indeed the ambient class on the nearby fibre restricts to the given exterior class on the central fibre by homotopy in $A$.
* For $s=1,2$ the group $H^2(Y')$ has no character nontrivial in **each** of the $s$ separate missing-slot rotations. The torus cohomology has trivial action by translation. The kernel of restriction is supplied under duality by $H^{\rm BM}_4$ of the removed boundary in $Y'$. Its strata each have a missing-slot rotation acting trivially, as in §1.

## 3. One, two or three missing slots

For $s=1,2$ take the restriction of the desired character to the missing-slot group $\mu_d^s$. Its value on simultaneous order-19 rotation of these slots is nontrivial, since no singleton or pair sum is zero modulo 19. On every link that rotation is homotopic to the identity. Indeed on the analytic normal form the circle acts by
$$
 (u,z)\longmapsto (\lambda^{57} u,\lambda z),
$$
and at $\lambda$ of order 19 this is exactly the required rotation. Thus the selected character has zero link restrictions. The comparison in §2 excludes it on $H^2(Y_{\rm reg})$, proving vanishing on the open part of $X$ and then on $X$.

For $s=3$ write the three supported slots in exponent order as $1,b_1 t^p,b_2 t^q$ with $0<p<q$ and $\gcd(p,q)=1$. The powers are coprime since the slots parametrize the translated torus isomorphically. The threefold fibres over $\mathbf C^*$ with
$$
 \sum_{j\in J} z_j^d=-P(t),\qquad P(t)=1+b_1^d t^{dp}+b_2^d t^{dq}.
$$
Over the complement of the roots of $P$ it is a fibre bundle with fibre $E=\{\sum z_j^d=1\}\subset\mathbf C^3$, trivialized by taking a $d$-th root of $-P$. The omitted fibres are irreducible cones over smooth Fermat curves. Their top Borel–Moore classes are fixed by the missing-slot rotations. Hence restriction to the bundle is injective on the desired missing-slot character in $H^{\rm BM}_4(Y)$.

The base is homotopy equivalent to a graph and $H^1(E)=0$. For the latter compactify to the smooth Fermat surface with a connected hyperplane curve removed and apply weak Lefschetz and the Gysin sequence, using the nonzero hyperplane class. By the cohomology spectral sequence of the bundle, $H^2$ of the total space identifies by restriction with the flat sections of the fibre $H^2$. Around a root of multiplicity $m$, monodromy is simultaneous rotation by $\zeta_d^m$ up to inversion. A simple root therefore excludes the character since no triple has sum zero modulo $d$.

All roots have multiplicity at most two by the trinomial derivative, or by Vandermonde inversion. If all are double then $dq/2\le d(q-p)$ by counting nonzero derivative roots, and similarly $dq/2\le dp$ for the reversed polynomial. Hence $q=2p$ and $(p,q)=(1,2)$. In the chart with the middle supported slot equal to one, the endpoints are constant multiples of $t^{-1},t$ and the Laurent polynomial on the right becomes a square
$$
 -P_{\rm middle}(t)=(A_1 t^{-57}+A_2 t^{57})^2.
$$
Indeed the quadratic in $t^d$ before changing charts has a repeated root. Scaling $t$ by a primitive 57th root fixes the displayed square root and leaves the missing coordinates unchanged. It acts trivially on flat sections. To see this, locally normalize the fibre to $E$ by taking a 57th root of the displayed square root. On the desired missing-slot character the choices differ trivially, since the double-root monodromy must act trivially for any flat section to survive. This gives a constant identification of the character local system preserved by the scaling. But the endpoint residues are distinct modulo 57, so this reciprocal rotation excludes the target as well.

## 4. All six supported slots

Now $s=0$. Write $X^\circ$ for the torus part of $X$. A surface class on $Y$ restricting trivially to every link has zero pushforward in $H^{\rm BM}_4(X^\circ)$. Indeed §2 makes the corresponding cohomology class on $Y_{\rm reg}$ ambient from $A$. It extends from $A$ to the projective coordinate torus because the primitive character defining $A$ splits. Cap its restriction with $[Y]$ and use localization at the finite singular set to recover the original Borel–Moore class. The projection formula gives zero since $Y$ is the principal divisor of $x^r-b$ on $X^\circ$ and is generically smooth. This already deals with every smooth fibre.

For a singular fibre all the singularities are ordinary threefold nodes. Fix the chart $x_0=1$. Every node has
$$
 x_i^d=r_i/r_0
$$
and $b=x^r$ at any one node. Consequently the fibre and every node are defined over a field obtained from $K=\mathbf Q(\zeta_{114})$ by adjoining finitely many $114$th roots of nonzero rational numbers. The quadratic forms of their tangent cones, in the tangent coordinates $dx_i/x_i$, are rational up to scalar by §1. Enlarge the field by square roots of rational numbers to split all these forms, by rational diagonalization and adjoining $i$ if necessary. Call the resulting field $L$.

Here it matters that a field of definition of the containing threefold need not define its divisors. We show instead that **conjugation over $L$ preserves their projected classes**. First one may replace a complex surface by a cycle over $\overline{\mathbf Q}$ with the same class inside the projective closure of $Y$. Indeed use a geometric irreducible component of the appropriate Hilbert scheme over $\overline{\mathbf Q}$ and a closed algebraic point on it. Its complex base change is connected, and flat projective fibres have algebraically equivalent fundamental cycles in $X$. Boundary terms have zero projection.

For a divisor on $Y$ over $\overline{\mathbf Q}$ blow up all the nodes, giving a smooth threefold with split exceptional quadrics $Q_p\simeq\mathbf P^1\times\mathbf P^1$. The strict transform defines a line bundle. Its restriction to each $Q_p$ has two integral degrees on the two rulings. Conjugating over $L$ preserves each degree since each ruling is defined over $L$ and intersection degrees are algebraic. Thus the difference of the divisor and its conjugate has strict-transform Chern class zero on each $Q_p$. A tubular neighbourhood retracts onto $Q_p$, and the punctured local neighbourhood downstairs identifies off $Q_p$ with its inverse image. It follows that this difference has zero Chern class on every sufficiently small link. By the first paragraph its pushforward is zero on $X^\circ$, hence its projection vanishes on $X$.

If the original projection were nonzero, averaging over a finite Galois extension of $L$ defining the cycle would therefore give a rational cycle on $X$ over $L$ with the **same nonzero projection**. This is impossible by the valuation calculation below. This concludes the geometric part of the proof.

## 5. The field obstruction and replay

The only arithmetic input needed from the Fermat 114 audit is the following specialization of `audit/period/AUDIT.md` and `audit/period/FIELD_CHECK.md`. For a rational cycle with nonzero projection, the normalized period of the corresponding rational residue is a nonzero $K$-multiple of
$$
 -i H_a,\qquad H_a=\prod_j\frac{\Gamma(a_j/114)}{\sqrt{2\pi}},
$$
using least positive residues. Indeed the one-dimensional character line has a nonzero projected Pham generator, and the coefficient of a rational class on that generator is in $K$. For clarity, take the residue of $x^{a-\mathbf1}\Omega/(\sum x_i^d)^3$ with $\Omega$ the standard projective volume form. On the chart $x_0=\epsilon=\exp(\pi i/d)$ use the positive simplex $\sum_{j=1}^5 x_j^d=1$ and apply $\prod_{j=1}^5(1-g_j)$ to close its faces, with $g_j$ rotation by $\zeta_d=\epsilon^2$. These operators contribute nonzero factors in $K$. Compare [Sertöz, Theorem 4.19 and §4.4](https://arxiv.org/pdf/1803.08068#page=21) for the Pham computation and the diagonal coefficient change.

Up to $K^\times$ the tube integration before Tate normalization gives
$$
 \epsilon^{a_0}\frac{\prod_{j=1}^5\Gamma(a_j/d)}{\Gamma(h)}
 \mathrm{Res}_{w=1}\frac{w^{h-1}\,dw}{(w-1)^3},
 \qquad h=3-a_0/d .
$$
Indeed substitute $x_j^d=w y_j$ with $\sum y_j=1$ and take the Dirichlet integral in $y$. The residue is $(h-1)(h-2)/2$. Applying Gamma recurrence and reflection leaves a factor $\epsilon^{a_0}\sin(\pi a_0/d)=(\zeta_d^{a_0}-1)/(2i)$. Dividing by $(2\pi i)^2$ gives the stated nonzero $K$-multiple of $-iH_a$. Since the form transforms by $a$, the simplex cycle projects nontrivially to that line. Multiplicity one also follows from generation of primitive homology by the translates of the Pham cycle.

The normalized period, including the factor $(2\pi i)^{-2}$, belongs to the field of definition of the rational algebraic cycle by de Rham comparison for cycle classes, as in [Movasati–Sertöz, §4](https://link.springer.com/article/10.1007/s12215-020-00562-x).

Normalize $v_3(3)=1$. For the three representatives, respectively,
$$
 v_3(H_a)=59/76,\quad 15/76,\quad 45/76 .
$$
All unit translates have denominator 76. To verify this directly, put $G_j=\Gamma(j/d)/\sqrt{2\pi}$. The identities used are
$$
 G_jG_{d-j}=(2\sin(\pi j/d))^{-1},\qquad
 \prod_{k=0}^{p-1}G_{j+kd/p}/G_{pj}=p^{1/2-pj/d}
$$
for $p=2,3,19$ and $1\le j<d/p$ in the second identity. These are [Euler reflection](https://dlmf.nist.gov/5.5#E3) and [Gauss multiplication](https://dlmf.nist.gov/5.5#E6). The sine factor is a root of unity times $1-\zeta_d^j$, of valuation $1/2$ when $\zeta_d^j$ has order 3 and zero otherwise for $0<j<d$. The checker eliminates formal $G_j$ symbols over $\mathbf Q$ and carries the valuation of the algebraic right side of each identity along with it. Every target reduces completely. Clearing denominators gives genuine identities of positive real numbers with algebraic right sides, proving algebraicity and the valuations without assigning valuations to individual Gamma values.

The field $K$ has absolute ramification index 2 at 3. Indeed $\zeta_{19}$ is unramified there and $\zeta_3-1$ satisfies an Eisenstein quadratic. Multiplication by a nonzero $K$-element adds an integral multiple of $1/2$ to the valuation, preserving denominator 76. Hence a cycle over $L$ as in §4 would force the absolute ramification index at 3 to be divisible by 76.

But over $K$ adjoining square roots of rationals is unramified at 3. The valuations of the radicands in the integer normalization of $K$ are even. After removing squares of uniformizers only units remain, whose square roots lie in unramified extensions since 2 is invertible. Adjoining $114$th roots of rationals then requires only $57$th roots of the corresponding square roots. Each extension has odd degree dividing 57 because the base contains $\mu_{57}$. Thus the absolute ramification index at 3 is twice an odd number, a contradiction.

Run the following in this directory.

~~~sh
python3 -IB check_sparse.py
python3 -IB check_valuation.py
~~~

The first checks all finite character tests. The second independently performs the rational elimination for the 108 words. The topology, cycle comparison, Pham period input and field argument are mathematical arguments for review. The scripts do not formalize them. The result leaves open equations involving sums of several monomials or binomials in changed coordinates mixing slots.
