# Which support divisors can contribute on the two Fermat threefolds?

Let $X=\{\sum z_i^{114}=0\}\subset\mathbf P^4$. Consider either
$$
 \alpha_1=(1,25,43,57,102),\qquad
 \alpha_2=(39,63,68,80,92)
$$
or any unit multiple or permutation. If an irreducible surface $D\subset X$ satisfies a **single** homogeneous binomial with two distinct monomials and nonzero coefficients, the image of $H_3(D,\mathbf Q)\to H_3(X,\mathbf Q)$ has zero projection at that character. This includes the Gysin images from $H^1$ of any smooth projective resolution of $D$.

Consequently the [parameter-boundary support construction](../../ruled/SUPPORT.md) can discard every component on which a nontrivial torus character of the corresponding quotient is constant. Its pullback has a constant monomial ratio in the original slots. This includes special, singular and reducible pencil fibres. Each side needs a contributing component with four multiplicatively independent coordinate ratios modulo constants.

The proof adapts the [fourfold binomial argument](../../surface/sparse/ONE_BINOMIAL.md) to surface links. It needs no period-field computation. For the two words the pair sums modulo 57 in lexicographic pair order are
$$
 (26,44,1,46,11,25,13,43,31,45),\quad
 (45,50,5,17,17,29,41,34,46,1).
$$

## Reduction

Use complex coefficients for character projections. The diagonal rotations act by pushforward on homology and inverse pullback on cohomology under duality. It is enough to prove vanishing after restricting $X$ to an open obtained by requiring selected coordinates to be nonzero. Indeed the kernel on Borel–Moore homology comes from the boundary. Stratify by zero slots and use localization, since each stratum is pointwise fixed by at least one rotation nontrivial at the target character.

A coordinate-boundary surface is excluded immediately. Otherwise take a primitive monomial equation $z^r=b$ on the torus, $\sum r_i=0$, after cancellation and extraction of a root on the irreducible surface. Let $s$ be the number of missing slots. For $s=3$ the equation is a constant coordinate ratio. The hyperplane section is either a smooth surface with zero third homology by weak Lefschetz and duality, or a cone preserved by arbitrary simultaneous scaling of the two slots. This connected action on the cone induces the identity on homology. The order-114 scaling excludes the target by the pair sums.

For $0\le s\le2$, keep the supported slots nonzero and allow zeros in the missing ones. In a supported affine chart the monomial relation cuts out a translate
$$
 A\simeq(\mathbf C^*)^{3-s}\times\mathbf C^s
$$
and its intersection $Y$ with $X$ is
$$
 \sum_{i\in\mathrm{supp}r} c_i t^{114v_i}+\sum_{j=1}^s w_j^{114}=0 .
$$
The $5-s$ supported exponents span affine dimension $3-s$ with unique affine relation $r$, because restriction to the translated torus quotients the projective character lattice on supported slots by $\mathbf Zr$. Every proper subset is affinely independent. The surface part of $D$ on this open maps through $Y$ by a closed inclusion.

All singularities of $Y$ have $w=0$ and $[z_i^{114}]_{i\in\mathrm{supp}r}=[r_i]$ by the logarithmic derivatives and the equation. Thus there are finitely many. In supported logarithmic coordinates the Hessian is a nonzero scalar times $\sum r_i h_i^2$ on $r^\perp/\langle\mathbf1\rangle$. It is nondegenerate since the radical before the quotient consists of constants. The Morse lemma in these variables gives the local equation
$$
 \sum_{i=1}^{3-s}u_i^2+\sum_{j=1}^s w_j^{114}=0.
$$
Localization and duality identify $H^{\mathrm{BM}}_3(Y)=H^1(Y_{\rm reg})$.

## Link and deformation

For $s=0,1$ the links have $H^1=0$. The germs can be written $xy=w^m$ for $m=2,114$ respectively. They are the quotients of $\mathbf C^2$ by $(a,b)\mapsto(\zeta_m a,\zeta_m^{-1} b)$ via $(a^m,b^m,ab)$. The punctured local quotient retracts to the free sphere quotient, which has finite fundamental group. For $s=2$ the circle action
$$
 (u,w)\longmapsto(\lambda^{57}u,\lambda w)
$$
preserves the link. Simultaneously rotating the two missing coordinates by a primitive 57th root acts trivially on its cohomology. The pair sums therefore make the restriction to every link zero in the desired missing-slot character. In all cases with missing slots use the full character of the missing-slot group. That group preserves $Y$, so the projection to that character may be taken before pushing to the open in $X$.

Vary one supported coefficient slightly to obtain $Y'\subset A$. The nearby equation is nondegenerate for its full-dimensional Newton polytope. Faces involving a $w$ term are smooth on their tori by differentiation. Proper subsets of the supported terms are affinely independent. A singular supported face requires $\prod c_i^{r_i}=\prod r_i^{r_i}$, so a small generic change suffices.

Here the exterior comparison can be seen explicitly. The cone normal to the whole supported face is the positive $w$ orthant, with toric chart $A$ in the normal fan. Take a smooth toric refinement preserving that smooth cone and all its faces. Outside $A$ the central equation is already transverse to all orbits by the same face tests. The full compact exterior after removal of small disjoint open balls about the singularities thus gives a proper smooth family for small parameter changes, also on the sphere sections and intersections of boundary divisors. Local lifts tangent to these strata can be glued by partition of unity, averaged over the missing-slot group and integrated. Removing the toric boundary identifies exteriors inside $A$. Weighted radial retractions at the central singularities identify the exterior cohomology with that of $Y_{\rm reg}$. A class restricting to zero on each link transports to an exterior class extending to $Y'$ by Mayer–Vietoris with zero classes on the interiors. One may project the extension to the indicated character.

By [Danilov–Khovanskii, Corollary 3.8](https://www.math.toronto.edu/askold/1986-Izvestiya-5-english-s-Danilovym.pdf#page=11) on the open toric chart $A$ in the **original normal fan**, $H_c^3(Y')\to H_c^5(A)$ is an isomorphism. Duality identifies restriction $H^1(A)\to H^1(Y')$ as an isomorphism. For $s>0$ missing-slot rotations act trivially on $H^1(A)$ by homotopy, so the required character never occurs. For $s=0$ the original class on $Y_{\rm reg}$ is ambient from $A$, since the exterior transport is by a homotopy in $A$. This ambient class extends to the projective coordinate torus because the primitive monomial splits off a torus factor. Capping with $[Y]$ recovers the given Borel–Moore class by localization at the finite singular set. The pushforward to the open in $X$ is zero by the projection formula, since $Y$ is the generically reduced principal divisor of $z^r-b$. Boundary localization finishes the proof.

This is a restriction on possible supporting components. It provides no mixed divisor or exceptional surface.
