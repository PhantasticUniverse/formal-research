# One transverse arc and the remaining cost of lifting

Work on a connected smooth fine-level chart $W$ of the split Gaussian eightfold space, of dimension sixteen. Write $L$ for a relative line of class $H=2\Theta$, with $\Theta$ principal. Use a sufficiently fine level, for instance five, and an affine neighborhood of a marked algebraic point. Work over $\overline{\mathbb Q}$ inside $\mathbb C$ in the K-theory construction. The degree estimates also work over $\mathbb C$.

**What can be fixed.** On every full order-$n$ neighborhood of the marked Gaussian product one can keep the same integral Weil multiple, a compatible virtual K-class, and the numerical type of an actual rank-24 bundle. The latter has the fixed Hilbert polynomial $24\cdot256t^8$. Its presentations may change with $n$. A single reduced Prym crossing suffices. At an algebraic point of the [fifteen-dimensional family](E8_PRYM.md), a single smooth divisor suffices.

**What would finish the determinant problem.** Fix the rank $r\ge8$, for instance eight. On the single arc in §1 let $c_n$ be the least positive determinant exponent of a generated rank-$r$ bundle with nonzero Gaussian determinant projection in $\mathrm{ch}_4$ on the central fibre. Allow any nonzero projection. Generation means by sections over the whole order-$n$ Artin base. The determinant may differ from $L^{c_n}$ by a relative flat line. Put $c_n=\infty$ for an empty set. Then the following are equivalent.

1. The determinant plane is algebraic at the geometric generic point of this component.
2. Some simple rank-eight bundle with nonzero determinant projection and trivial determinant moves over a smooth full-dimensional germ through the chosen point.
3. The costs $c_n$ are bounded.
4. $\displaystyle\liminf_{n\to\infty}\frac{(c_n+1)^8}{\log(n+1)}=0$.

Here geometric generic algebraicity means algebraic cycles after finite extension, with the prescribed rational classes on a spread. In (2) one can take an étale germ. We do not prove any of (1)–(4). **A fixed Hilbert polynomial alone does not give (3).**

## 1. A transverse arc with controlled contact

Use pointed **algebraic étale** coordinates $z_0,\ldots,z_{15}$. At a smooth point of the paired cover hypersurface take $z_0=0$ as its equation. One may first embed its immersed source germ as a divisor by the étale graph construction of [descent §5](DESCENT.md). At the original Gaussian product use any such coordinate system, without assuming that hypersurface passes through it.

Put $\lambda=2^{1/16}$ and take the unique pointed formal lift of
$$
 z_j=\exp(\lambda^j t)-1,\qquad 0\le j<16.
$$
All jet coefficients are algebraic. The derivative in $z_0$ is one. For a nonzero polynomial $h$ of total degree at most $d$, substitute $z=w-1$ and expand. The restriction to the arc is a linear combination of at most $\binom{d+16}{16}$ exponentials. Their frequencies are distinct since $1,\lambda,\ldots,\lambda^{15}$ are rationally independent by Eisenstein. Vandermonde applied to successive derivatives starting at order zero gives
$$
 \mathrm{ord}_t h(z(t))\ \le\ \binom{d+16}{16}-1 .
$$
Thus the arc is Zariski dense. Transversality to a single divisor alone would give no such control.

## 2. Why slow growth suffices

Take any candidate on an order-$n$ arc with cost $c$. A relatively flat determinant factor can be removed by translation. Indeed after rigidification, solve for the inverse factor using the polarization isogeny of $L^c$, finite étale in characteristic zero over the local Artin base with algebraically closed residue field. Translation preserves generation and central cohomology. A generated bundle with numerically trivial determinant has constant central Grassmannian map, so cannot have the required projection.

Choose $r+8$ generating sections among linear combinations of finitely many given ones. The bad locus at a point has codimension nine, greater than the fibre dimension eight, and Nakayama carries generation to the thickening. This gives a map to the Grassmannian of rank-$r$ quotients of a fixed space of dimension $r+8$. Its Plücker coordinates are a fixed number of sections of $L^c$, without common zeros, satisfying fixed quadrics.

### A bounded-degree system with $O((c+1)^8)$ variables

Choose nine sections of a fixed sufficiently high power $L^k$ with no common zero on the marked fibre and shrink once. They give a finite projection to relative $\mathbb P^8$ by properness and fibrewise ampleness. The graded section ring is finite as a module over the polynomial ring on those nine sections over the chart, by Serre finiteness for the pushforwards of $L^j$, $0\le j<k$. Fix homogeneous module generators, generating relations and expressions for the products of each pair of generators. The pieces in positive degree commute with base change by ample vanishing on the abelian fibres. Tensoring a presentation remains right exact.

Write each Plücker section as a combination of the fixed generators with unknown polynomial coefficients of the required weights. Write every expanded quadratic as a combination of the fixed module relations, again with unknown homogeneous polynomial coefficients. Equate coefficients in the nine variables. A homogeneous degree of size $O(c)$ contributes $O((c+1)^8)$ monomials. There are a fixed number of lists. All structure coefficients come from the fixed chart, so after including the affine chart equations and the sixteen coordinate functions, the resulting ideal $I$ has $N=O((c+1)^8)$ variables and $O((c+1)^8)$ equations of bounded total degree. This count includes auxiliary unknowns for relations. Right exactness ensures that an actual jet supplies these unknowns over the Artin base. On the open where the tuples have no base point, the converse construction gives the universal quotient. This is open by properness.

### Eliminating the coefficient variables, including nilpotents

Let $p$ be the central coefficient point supplied by the jet. Each reduced irreducible component through $p$ meets the good open densely. The determinant plane is a constant local system at level five, since Gaussian unit determinants congruent to one modulo five are one. Hence the projected character of the quotient is constant along that open in each such component. If a component dominates $W$, it supplies a nonzero algebraic determinant projection generically. Applying $U=[2+i]^*$ as well gives the whole plane by irreducibility of its quadratic polynomial there.

Otherwise every such component has a proper image closure in the sixteen coordinates. Let $D$ be the product of degrees of the nonzero nonconstant equations. The sum of the component degrees is at most $D$ by successive affine Bézout, retaining contained components. Each proper image has a nonzero equation of degree at most the degree of the source component. Indeed linear projection cannot increase degree, as seen by cutting the generic fibres to dimension zero and pulling back general linear sections. Project the image closure further to one dimension above its dimension to obtain a hypersurface equation. Multiplying these equations gives $0\ne h(z)$ of degree at most $D$ belonging to $\sqrt{I_p}$.

Apply [Kollár, Theorem 1.1](https://arxiv.org/pdf/math/9805091#page=3) to the separate principal ideals, each unmixed. The product of the indicated prime powers is contained in $I$, with exponent sum at most $ND$. Hence $(\sqrt I)^{ND}\subset I$. Localizing gives $h^{ND}\in I_p$. The Artin point is local at $p$, so this element vanishes modulo $t^{n+1}$. Section 1 yields
$$
 n+1\le ND\left(\binom{D+16}{16}-1\right)
 \le \exp\big(C(c+1)^8\big)
$$
for a constant depending only on the fixed chart, polarization and rank. Here $\log D=O((c+1)^8)$. On the full ambient jet the first bound improves to $ND^2$. This proves (4) implies (1) by contraposition. Treating the defining ideal as radical at the outset would lose control of nonreduced jets.

### From dominance to a new smooth representative

Take a closed point of the generic fibre of a dominant component and spread it over a finite étale multisection on a dense open. The trace of the universal quotient has projected character multiplied by the degree, since there is no determinant monodromy. Starting directly from generic cycles, trace them in the same way. Extend a coherent representative to the smooth quasi-projective total space and take a finite locally free resolution, or use structure sheaves of cycle closures. The total character restricts to a flat cohomology section. Applying the Gaussian projector below and clearing denominators preserves a nonzero determinant component everywhere, including over the original point. The [simple quotient construction](DESCENT.md#4-one-simple-bundle) now works over the smooth base after shrinking, padding the source rank above the target rank. For any fixed $r\ge8$ the rank-drop codimension is $r+1>8$. Take the twist divisible by $r$ and use an étale root for the residual flat determinant. A further fixed high twist gives relative generation. This proves (1) implies (2) and (3). Trivially (3) implies (4).

For (2) implies (3) one can also just pad the moving rank-eight bundle by trivial lines and twist. Even **one fixed central bundle** of trivial determinant with the required projection lifting to arbitrarily high orders on this arc would suffice. Choose a single twist giving generation and $H^1=0$ centrally. The sections lift by induction on the parameter powers using this vanishing, and Nakayama applies. The determinant after twisting differs from a fixed power of $L$ by a relative flat line. No compatibility between the chosen higher lifts is needed.

Dominance need not give a smooth section through the original tuple of Plücker coordinates. The trace, closure and quotient steps allow a different bundle and multiplier. This concerns the Gaussian determinant plane, with no assertion about extra Hodge classes at special points.

## 3. A single projector and integral virtual lifts

Here is how much of the cost in [the finite jet construction](DESCENT.md) can actually be removed. Use the polynomials $M,Q$ and projector $e$ there. In particular $M(t)=t^2+1054t+390625$ and the complementary $Q$ has degree 79. Take $e=1\bmod M$, $e=0\bmod Q$ of degree at most 80.

**Uniform polynomial identity.** On the abelian scheme over the regular connected level chart the correspondence $(MQ)(U)$ is a sum of transposed graphs of powers of $[2+i]$. It is symmetrically distinguished by pushforward of the unit under homomorphisms. Its cohomology class on a single fibre is zero by the exterior character calculation and Künneth. It is numerically zero relatively, since complementary intersections are measured in codimension zero on the base and detected on one fibre. Thus it vanishes in rational Chow by [O'Sullivan, §6 and Corollary 6.2.6](https://arxiv.org/pdf/0908.0626#page=65).

The graph embeddings all have the same Todd correction, pulled back from the inverse Todd class of the relative Lie bundle. Riemann–Roch and the rational Chern character isomorphism on the smooth total product give the corresponding zero relation on their structure sheaves in rational $K_0$. Derived pullback to any base over this chart preserves these graph sheaves by flatness over the chart. The perfect kernels act by the pullbacks of the stated powers. Hence $MQ(U)=0$ rationally on every such $K_0$, including singular or nonreduced bases, so $e(U)$ is a uniform projector.

**Affine nilpotent comparison.** For a nilpotent closed embedding of affine finite-type bases let $X\subset X'$ be the pulled back abelian schemes. In the argument of [descent §2](DESCENT.md#2-infinitesimal-comparison) affineness suffices in place of the Artin hypothesis. Indeed the base contributes no higher sheaf cohomology. The modules of invariant forms and the cohomology of the structure sheaf are locally free with base change, so tensoring with base cotangent homology creates no extra Tor. On Hochschild homology in degree $n$, Hodge index $j$, the two roots of $M$ require relative form degree $b=4$ and cohomological degree $q=4$ by the four-plus-four splitting. Since $b\le j\le q+n$, negative degrees exclude these characters. At zero only $H^4(\Omega^4_{\rm rel})$ contributes at these roots, and it surjects under restriction by base change and affineness. The cyclic exact sequence then gives surjectivity for $HC_0$ at these roots and absence in negative degrees of ordinary cyclic homology. The filtrations in each needed degree are finite.

By [nilpotent comparison and descent](https://arxiv.org/pdf/math/0703133#page=15), $M(U)$ is invertible on rational relative $K_0(X',X)$ and $K_{-1}(X',X)$. These relative groups are already uniquely divisible. Indeed on affine opens [Gabber rigidity with finite coefficients](https://arxiv.org/pdf/1803.10897#page=3) applies to nilpotent pairs, with nonpositive invariance by idempotent lifting and Bass delooping. Descent gives vanishing of the relative theory with every finite coefficient, hence unique divisibility.

Consequently restriction on the rational $eK_0$ summands is an isomorphism. In the [Kerz–Strunk–Tamme row (1.6)](https://arxiv.org/pdf/1611.08466#page=3) all maps commute with the projector. Both projected rational systems of thickened terms are constant from level one. Exactness in pro-groups therefore gives ordinary middle exactness at level one on this summand. This gives no bound on an unprojected pro-system.

Take the projected rational class on a fixed reduced Prym crossing, or on the smooth paired hypersurface. Clear denominators once and kill the single residual torsion element to get an integral $z$ with $M(U)z=0$ and nonzero central character $mT$ in the determinant plane. For any successive affine thickening its K-theory obstruction lies in relative $K_{-1}$ and is killed by $M$, hence vanishes. For an integral lift $x$, choose a preimage $v$ of $M(U)x$ in relative $K_0$. Subtract the image of $M(U)^{-1}v$ from $x$. This constructs compatible integral eigenlifts on the chosen tower. It asserts no integral uniqueness or torsion saturation.

**Which tower?** For the smooth divisor take its successive infinitesimal neighborhoods in the affine étale chart. These contain the full point jets and restrict to the transverse arc. At the marked Gaussian product the original two branches are abstract. For their maps $f_i:S_i\to W$ use pointed étale coordinates $u$ and impose
$$
 u(w)=u(f_1(s_1))+u(f_2(s_2))
$$
on $W\times S_1\times S_2$. This gives an étale neighborhood of the product of the two twelve-dimensional branches with their axes embedded by the graphs. The projection to $W$ is smooth at the centre because the two tangent images span sixteen. Shrink to a smooth affine chart. The reduced union of the axes is precisely the abstract crossing. Adjoin to it the full order-$n$ neighborhood in this smooth 24-dimensional chart by scheme-theoretic union. The resulting tower has fixed reduction and nilpotent successive inclusions. A formal section of the smooth projection through the centre pulls the point jets back to the sixteen-dimensional Weil jets. Thus this argument needs no additional curves or changing isogenies. The bases retaining both branches are nonreduced in general. The older construction gives reduced witnesses when that is required.

## 4. Actual representatives with a fixed polynomial

Write each lifted virtual class as $[P]-[Q']$ with ranks equal. Add trivial summands on both sides if the rank is below eight. If it is $r>8$, subtract the same $(L^{-a})^{r-8}$ by subbundle maps on both sides. High twists give sections and the incidence codimension for rank drop is nine. Properness permits shrinking near the central fibre. We are left with $P,Q'$ of rank eight. For large $b$ choose
$$
 (L^{-b})^{16}\twoheadrightarrow Q',\qquad
 (L^{-b})^{16}\hookrightarrow\mathcal O^{24}
$$
with kernel $K'$ and cokernel $C'$ locally free, by the same estimate and duality. Then $U_0=P\oplus K'\oplus C'$ is an actual bundle of rank 24 with class $24+z_n$. Its Hilbert polynomial is $24\cdot256t^8$, since $HT=0$ and $H^8/8!=256$. The rank and multiplier are fixed. These bundles need not restrict to one another.

The simple quotient in [descent §4](DESCENT.md#4-one-simple-bundle) still requires a large generation and interpolation twist $N$. After determinant normalization its polynomial is
$$
 P_N(t)=256\big[24(t-2N)^8-16(t-3N)^8\big].
$$
For general source rank $D>8$ the shifts are $(D-8)N/8$ and $DN/8$, with coefficients $D$ and $-(D-8)$. The $t^6$ coefficient is $-896D(D-8)N^2$. Thus in this recipe bounded polynomials bound the positive integers $D,N$. In rank 24 the unnormalized quotient $G(N)$ is generated by actual sections of $U_0(N)$ for the sufficiently large chosen $N$. Its determinant exponent is $24N$ up to a flat line. Therefore $N=o((\log n)^{1/8})$ on an unbounded subsequence would suffice.

Even on the fixed Gaussian fibre generation of $U_0(N)$ forces generation of $\det K'(N)$. On a coordinate elliptic curve $B$ this requires
$$
 8N\ \ge\ 16b+c_1(Q')\cdot B/2 .
$$
Letting $b$ grow with $Q'$ fixed produces unbounded examples at the same rank-24 polynomial. This explains why that polynomial does not force boundedness. It supplies no lower bound for optimized choices. The outstanding estimate concerns generation of **some** suitable representative, with no need to impose simplicity in the arc test itself.

## 5. Cost of the previous line interpolation

The homogeneous evaluation method on the repeated elliptic directions uses exactly $\binom{n+15}{15}$ independent functionals, starting at 16, 136, 816, 3876. Fewer lines cannot detect every degree-$n$ form. This dimension argument concerns the line method only.

For a grid matrix $D=(1+Z)(1-Z)^{-1}$ the least denominator $m_D$ is the least common multiple of the reduced real and imaginary entry denominators. It divides the norm of $\det(1-Z)$. With the usual skew-Hermitian basis the grid gives $\|Z\|\le16\sqrt2 n$, so $m_D\le(1+512n^2)^4$. The polarization multiplier is $2m_D^2$ and the isogeny degree is $(2m_D^2)^8$. No unique denominators are specified by the evaluation argument.

Conversely there are $O(M^{17})$ such unitary matrices with $m_D\le M$. At fixed denominator $m$ choose the Gaussian integral columns of $mD$ successively on spheres of radius $m$ in real dimensions $8,6,4,2$. In a $d$-dimensional subspace take $d$ independent real coordinate projections. There are at most $(2m+1)^{d-1}$ choices for the first $d-1$ values and at most two for the last by the norm equation. Multiply and sum over $m$. Thus $\max m_D=\Omega(n^{15/17})$ in the line method. This is an input height loss, independent of the uniform virtual construction above.

**Scope.** The eigenprojection is rational and the starting cycles are algebraic. Projectivity enters both generation and the finite presentation. These arguments give no lifting theorem for arbitrary real Hodge tensors or nonprojective Kähler tori, and give no integral Hodge assertion. Even generic determinant algebraicity here would settle only the indicated Weil problem.
