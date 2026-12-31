# Two binomial relations of arbitrary degree force zero projection

## Result

Set $d=114$ and $X=\{\sum c_i x_i^d=0\}\subset\mathbf P^5_\mathbf C$, with **any** $c_i\ne0$. This includes each of the degree-18 twists. Take any permutation or unit multiple modulo $d$ of
$$
 (1,7,78,79,86,91),\qquad
 (1,13,43,72,103,110),\qquad
 (1,13,43,80,102,103).
$$
Call it $a$. The diagonal group $G=\mu_d^6/\Delta\mu_d$ acts on homology by pushforward, with character $\chi_a(g)=\prod g_i^{a_i}$.

**Theorem.** If an irreducible surface $Z\subset X$ satisfies two homogeneous binomial equations with linearly independent exponent differences, its class has zero projection at $a$. The degrees are unbounded and the coefficients can be any nonzero complex numbers. Additional equations are unrestricted. Equivalently, on a surface giving a nonzero projection the group of constant monomial ratios has rank at most one.

This extends the degree-two obstruction in the Fermat 114 audit, `audit/transfer/EXPLICIT.md`. The scaling and valuation argument below draws on that proof. The new step is to recover a scaling from reducibility using the singular locus of a six-term Laurent polynomial. Binomials must be in the original slots, allowing diagonal rescaling and permutation.

## 1. Reduction to a torus section

If a diagonal symmetry of $X$ fixes the cycle class and has $\chi_a\ne1$, the projection vanishes. Every singleton and every pair of slots has nonzero sum modulo 19. Thus any surface on a coordinate hyperplane is excluded by rotating that coordinate alone.

We can also exclude any surface satisfying $x_i=b x_j$ for $b\ne0$. If $c_i b^d+c_j\ne0$, this hyperplane section is a smooth threefold in $\mathbf P^4$. By weak Lefschetz its divisor classes in rational cohomology are hyperplane multiples. Their pushforwards are ambient. If $c_i b^d+c_j=0$, the entire section is preserved by simultaneous scaling of slots $i,j$ by any complex nonzero number. This action is homotopic to the identity **on the section**, so its order-19 subgroup acts trivially on the image in $H_4(X)$. The pair sum excludes the character.

On the projective coordinate torus the two equations cut out a union of translated three-dimensional tori by integer diagonal reduction. Fix the translate $H$ containing $Z$ on this open set. Write its coordinates
$$
 x_i=b_i t^{v_i},\qquad t\in(\mathbf C^*)^3,\qquad v_i\in\mathbf Z^3,
$$
in projective notation. The differences of the exponents generate $\mathbf Z^3$ since the parametrization is an isomorphism onto $H$. The $v_i$ are pairwise distinct by the ratio case above. Thus
$$
 F(t)=\sum_i C_i t^{d v_i},\qquad C_i=c_i b_i^d,
$$
is nonzero and the open part of $Z$ is a component of its zero set.

If there is just one such component, its closure occurs with positive multiplicity in the proper intersection of $\overline H$ with $X$. Other possible components are on the coordinate boundary. The whole class on $X$ is a multiple of the hyperplane square by restriction from $\mathbf P^5$, and the boundary contributes zero at $a$. Thus only **reducible support on the torus** needs consideration.

## 2. Reducibility forces a block scaling

Put $M=((1,v_i)^t)_i$, a $4\times6$ matrix of rank four, and $L=\ker M$ over $\mathbf Q$. The lattice $L\cap\mathbf Z^6$ consists of all constant monomial ratios on $H$. A subset $S$ can be scaled simultaneously on $H$ precisely when $\sum_{i\in S}r_i=0$ for every $r\in L$. This follows by testing the defining characters of the translate.

**Claim.** Reducible support forces one of the following.

1. A singleton or pair can be scaled on $H$.
2. The slots split into two triples, with $L$ spanned by one nonzero relation on each triple, using all three entries in each relation.

To prove it, use the normal projective toric threefold $T$ of the lattice polytope $P=\mathrm{conv}(d v_i)$. The polynomial $F$ gives a section of the ample bundle of $P$. The restriction to each torus orbit is the sum over the corresponding face, up to an invertible monomial. Indeed in the chart at a vertex one divides by the vertex monomial, and the terms off a face containing that vertex vanish on its orbit. See [Cox, Lecture II, §1](https://dacox.people.amherst.edu/lectures/toric.pdf#page=13) for the polytope construction. Every vertex coefficient is nonzero, so no orbit lies entirely in the divisor $D$.

Two components of $D$ must meet along a curve if its support is reducible. Here is a connectedness argument spelling out the needed dimension. Otherwise a general very ample surface section $B$ of $T$ is integral by Bertini, misses all finite intersections and cuts the components into nonempty disjoint groups of curves. Pull $D|_B$ back to a projective resolution of $B$. The pullback splits into disjoint effective parts $U,V$ with both images containing curves. Then $U^2=(U+V)U>0$ by ampleness downstairs and the projection formula, and similarly $V^2>0$. This contradicts the [surface Hodge index theorem](https://www.math.umd.edu/~pbrosnan/notes/Surfaces/shit.html) since $UV=0$.

A curve of intersection has generic point in the big torus or a facet orbit, since no one-dimensional orbit lies in $D$. The ambient variety is smooth there. Indeed it is normal and its singular locus is a union of orbits of codimension at least two. At the intersection $D$ is singular, so its restriction to that orbit has a positive-dimensional singular locus.

For a face of dimension $k$, including $P$ itself, let $I$ index its terms. At singular points of the restriction the vector
$$
 [y_i]_{i\in I}=[C_i t^{d v_i}]_{i\in I}
$$
lies in the projectivized kernel of $M_I$, using ratios of face monomials on the orbit. This follows from the value and logarithmic derivatives after subtracting a fixed exponent on that face. The projective monomial map has finite fibres there, since the differences span rank $k$. A singular curve therefore requires $|I|-(k+1)\ge2$. For a facet, $|I|=5$ follows, and both independent relations are supported on the facet. The missing slot scales freely.

For the big torus the singular curve maps densely onto the projective line $\mathbf P(L_\mathbf C)$. No coordinate vanishes identically on this line, since the curve is in the big torus. The six coordinate functions on $L_\mathbf C$ are nonzero linear forms $\ell_i$. For every integral $r\in L$,
$$
 \prod_i\ell_i^{r_i}=\prod_i C_i^{r_i}
$$
as rational functions on the line, by density and $Mr=0$. Group the forms by proportionality. Taking orders of vanishing at each root gives $\sum_{i\in S}r_i=0$ for **each group** $S$. There are at least two groups because the restrictions of the coordinates span the dual plane. Unless a singleton or pair occurs, there are two groups of three. The two distinct forms are independent, and taking the dual basis gives the asserted disjoint relations. This proves the claim.

## 3. Small blocks

Suppose $S$ is a scalable singleton or pair. The subgroup splits as a torus factor, since a coordinate ratio across the cut has weight one. After choosing the projective chart outside $S$, the equation has the form
$$
 \lambda^{114}A(t_1,t_2)+B(t_1,t_2)=0.
$$
Both polynomials are nonzero because distinct exponents within each block remain distinct on the complementary torus. Neither has more than five terms. Vertical surface components have full generic $\lambda$-fibre over a curve in the base and are preserved by scaling $S$.

For components dominant over the base write $R=-B/A$. If $R$ is a Laurent monomial times a constant, each dominant component on the torus is a translated subtorus of dimension two. On such a translate the six slot exponents must occur in groups of size at least two for the Fermat sum to vanish identically. Their affine span has dimension two, so there are exactly three pairs. A constant coordinate ratio already excludes these.

Otherwise some irreducible Laurent factor has nonzero order in $R$ of absolute value at most four. Indeed no nonunit factor of an $n$-term Laurent polynomial can occur with multiplicity $n$. Choose a logarithmic directional derivative with distinct eigenvalues on the terms. Iterating it through order $n-1$ would leave the factor common to all these derivatives including order zero. Vandermonde inversion would then make it divide a monomial.

Over the base function field adjoining one root of $\lambda^{114}=R$ gives the splitting field. If its degree is $e$, the Galois action on the root is through $\mu_e$, so its $e$-th power is in the base field. The number of irreducible factors $114/e$ divides every valuation of $R$. Thus there are at most four dominant components. Scaling $S$ by an order-19 root fixes each of them, giving the desired vanishing.

## 4. Two triples

In case 2 of the claim each triple of distinct exponents is collinear. Their two directions together with a vector between the lines span dimension three. Take one endpoint in each triple as origin within its block. The two generators of the respective within-block difference lattices, together with the difference between origins, form a lattice basis since all differences generate $\mathbf Z^3$. In the corresponding coordinates the equation is
$$
 \lambda^{114} A(u)+B(v)=0,
$$
where both polynomials are trinomials with nonzero constant terms. There is no vertical surface component since common vanishing on the base is finite. By the valuation argument just given there are at most two components. Reducibility forces every nonzero root of both polynomials to have multiplicity two.

Write one trinomial as $a_0+a_1 u^p+a_2 u^q$ with $0<p<q$. Its $q/2$ distinct roots are nonzero roots of the derivative, giving $q/2\le q-p$. Applying the same argument to the reversed polynomial gives $q/2\le p$. Hence $q=2p$ and both triples are arithmetic progressions.

Each triple therefore admits reciprocal scaling of its endpoints on $H$, since the relation is $(1,-2,1)$ in progression order. At least one triple has three distinct residues of the target character modulo 19. Indeed the three words have respectively six, five and six distinct residues. Reciprocal scaling of those endpoints by a primitive 19th root preserves $X$, fixes each of the at most two components and acts nontrivially on the target. This proves the theorem.

## Arithmetic check and scope

Run `python3 -IB check_sparse.py` in this directory. The check concerns character arithmetic, including the last step for every ordering of the two triples. The geometric argument above is by hand. This proof alone leaves open one independent binomial relation. The [single-relation argument](ONE_BINOMIAL.md) addresses that case with additional arithmetic input. Equations with more terms and changes of coordinates mixing slots remain open. It also applies component by component to rational cycles whose summands each satisfy two such relations.
