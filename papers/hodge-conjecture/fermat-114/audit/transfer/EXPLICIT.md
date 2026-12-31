# Two binomial equations obstruct the degree-114 packets

**Proposition.** On $X=\{\sum_{i=0}^5 x_i^{114}=0\}\subset\mathbf P^5_{\mathbf C}$ take any permutation or unit multiple of
$$
(1,7,78,79,86,91),\quad (1,13,43,72,103,110),\quad (1,13,43,80,102,103).
$$
The corresponding character projection of a surface class vanishes if the surface satisfies two homogeneous binomial equations of degree at most two with linearly independent exponent differences. Coefficients are arbitrary nonzero constants. Additional equations are unrestricted. Also, a surface defined entirely by binomials in projective space has zero projection regardless of their degrees.

Here a binomial is a difference of scalar multiples of monomials in the original coordinates. The statement does not cover binomials in auxiliary variables representing sums of powers, arbitrary changes of coordinates, or components cut from $X$ by two higher-degree binomials.

## Proof

It suffices to treat irreducible surfaces. Write $a$ for the character. If a diagonal automorphism preserves a surface and $a$ is nontrivial on that automorphism, equivariance kills its projection. Coordinate-boundary surfaces are immediate by scaling a missing coordinate.

Use the projective torus with every coordinate nonzero. By integer row and column reduction of the exponent matrix, a system of binomials there gives a union of translates of subtori. On a translate of dimension $k$ the six coordinates, in an affine chart, have the form $c_i t^{v_i}$ with exponents affinely spanning dimension $k$. For the Fermat polynomial to vanish identically, each distinct exponent needs at least two slots. Thus $k\le2$. If $k=2$, exactly three pairs occur, each with opposite 114th powers. The closure is a plane, killed by simultaneous scaling of a pair since no two entries of $a$ add to zero modulo 114. This proves the all-binomial assertion.

Now impose just the two independent equations. The surface on the open torus lies in a translate $H$ of dimension three and is a component of $X\cap H$ by the preceding dimension bound. Write $r,q$ for the primitive exponent differences. Suppose a nonempty proper subset $S$ has $\sum_S r_i=\sum_S q_i=0$. Scaling those slots gives a primitive one-parameter subgroup preserving $H$ (a coordinate ratio across the cut has weight one). Split it off with parameter $\lambda$, and write the remaining two torus parameters as $t$. On $H$ the Fermat equation takes the form
$$
\lambda^{114} A(t)+ B(t)=0 ,
$$
where the two Laurent polynomials have at most $|S|$ and $6-|S|$ terms. Components failing to dominate the two-torus have full generic $\lambda$-fibre, so are invariant under the scaling. This kills their projections whenever $\sum_S a_i\ne0\bmod114$, true for **every** nonempty proper subset here. If one polynomial vanishes identically this exhausts the possibilities.

For dominant components set $R=-B/A$. If $R$ is a Laurent monomial times a constant, the dominant components are again torus translates and hence planes. Otherwise some irreducible Laurent factor has nonzero valuation $v(R)$ with $|v(R)|\le4$. Indeed a nonzero Laurent polynomial with $n$ terms cannot have a nonunit factor of multiplicity at least $n$. Choose a logarithmic directional derivative with distinct eigenvalues on the terms. The first $n$ iterates starting with order zero would all share the factor, contradicting Vandermonde inversion since monomials are units.

There are at most four dominant components. Over $\mathbf C(t_1,t_2)$, adjoining one root of $\lambda^{114}=R$ gives a splitting field of degree $e$ whose group scales the root by $\mu_e$. There are $114/e$ factors and the $e$-th power of the root belongs to the base field. Thus $114/e$ divides $v(R)$. Any order-19 diagonal automorphism preserving $H$ and the scaling fibration therefore fixes each dominant component, since it cannot have a nontrivial orbit of size at most four. Such an automorphism need only send fibres to fibres. A diagonal one commuting with the scaling always does.

## Finding the scaling

Up to sign, a primitive row has nonzero entries of shape $(1,-1)$, $(1,1,-2)$ or $(1,1,-1,-1)$. A missing slot gives a singleton $S$. Otherwise the supports cover all six slots. The following cases exhaust the possibilities.

* For support sizes 2 and 4 take the two-slot support. For 3 and 4 the four-slot support has three exclusive entries, including two opposite signs. Take those two.
* For 4 and 4, either there is an opposite pair exclusive to one row or both exclusive pairs have equal signs within each row. In the second case choose one slot from each exclusive pair and one from the two common slots. All eight resulting triples work.
* For 3 and 3 the supports are disjoint. Take either triple.

Every singleton and pair has nonzero sum modulo 19. Exactly two complementary triples have zero sum modulo 19. In the displayed orders these partitions are
$$
(1,79,91)\mid(7,78,86),\quad
(1,13,43)\mid(72,103,110),\quad
(1,13,43)\mid(80,102,103).
$$
The triple sums are respectively $171,171$ or $57,285$, all nonzero modulo 114. Thus apart from the disjoint rows on these partitions we can choose $S$ with nonzero sum modulo 19 and use an order-19 scaling of $S$.

In the exceptional disjoint cases the **first triple displayed in each partition** has three distinct residues modulo 19. Scale its two equal-sign slots by reciprocal 19th roots, taking the first root primitive. This preserves both binomials, acts within the same torus translate by connectedness of the reciprocal scaling subgroup, and is detected by $a$. It fixes the dominant components by the preceding bound. The vertical case already used the full triple scaling. This proves the proposition.

[The finite check](verify_binomials.py) tests 120 primitive rows, all 7,140 independent pairs, and all 720 permutations per target. For each order there are 7,131 direct choices of the first kind and nine disjoint exceptions. Unit multiplication preserves all divisibility tests. The proof requires no enumeration of coefficients.
