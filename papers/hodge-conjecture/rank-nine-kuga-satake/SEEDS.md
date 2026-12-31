# Deformations of the two Wick sums

Write $A_0=(\mathbf H/\mathbf Z^4)^8$ in the induced complex structure $-I$, with $I,J,K$ left quaternionic multiplication. Thus $A_0=E_i^{16}$. We identify skew matrices with two-forms by $A(x,y)=x^t A y$. The product polarization is $I$. Squares below are wedge squares.

Use the seven skew orthogonal Clifford matrices $m_a$ of [exterior.py](exterior.py) on $\mathbf R^8$. Put $M_a=m_a\otimes 1$, and define

$$
\Omega=I^2+J^2+K^2,\qquad F(q)=\sum_{a=1}^q M_a^2-\Omega.
$$

Here $F(7)=F_1=c_a-\theta^2$ in the pencil convention, with $\theta=I$. This is 32 times the Frobenius-normalized quartic. The tests at $q=2,4$ concern this **same split fiber**. Extending them to general products of elliptic curves or a general Weil fourfold requires a separate lattice and Hodge argument.

## Two identities

Let $A_{ij}=(E_{ij}-E_{ji})\otimes 1$, and let $R_s$ denote simultaneous right multiplication by an imaginary basis unit. Write $D$ for the 24 single-slot right multiplications. Write $B$ for all 112 off-diagonal skew block pairs $(Q,-Q^t)$, one for each unordered pair and $Q=1,R_i,R_j,R_k$ on one slot. Coefficient comparison in the free exterior algebra gives

$$
-\Omega=2\sum_{i<j}A_{ij}^2+\sum_s R_s^2,\qquad
-2\Omega=\sum_{b\in B} b^2+2\sum_{d\in D} d^2 .
$$

[torus.py](torus.py) expands both identities over the integers. The second list spans all of $\mathfrak{sp}(8)$, the invariant real two-forms. All these integral forms have type $(1,1)$ and zero slope. They define line bundles by the integral $(1,1)$ theorem. Their constant-curvature connections are hyperholomorphic.

For either list, repeat terms with their indicated multiplicities and include each Clifford summand once for the first list and twice for the second. Thus $\sum u_j^2=F(q)$ for the first list or $2F(q)$ for the second. Take independent variables $X_j$ on the 17 nodes

$$
0,\ \pm75,\ \pm151,\ \pm228,\ \pm307,\ \pm390,\ \pm478,\ \pm574,\ \pm689 .
$$

The exact Lagrange formula in [torus.py](torus.py) gives positive rational probabilities with Gaussian moments of variance $100^2$ through order 16. The smallest individual mass is about $1.07217\cdot10^{-10}$. For $\alpha=\sum X_j u_j$, commutativity in even degree and truncation above real degree 32 give

$$
\mathbb E\exp(\alpha)=\prod_j\exp(5000 u_j^2).
$$

Clear the probabilities by a common denominator $R$ to get a finite polystable sum with that normalized character. The construction is symbolic. Enumerating all summands is unnecessary.

## Obstruction for the short list

**Proposition.** No sufficiently small deformation of the first sum on the fixed torus is slope-stable. This also holds for any direct sum of line bundles with at least two distinct first classes contained in an affine translate of

$$
V=\mathfrak{so}(8)\otimes1+1\otimes\mathfrak{sp}(1)_{\rm right}.
$$

**Proof.** A nonzero difference is $A\otimes1+1\otimes R$. If $R=0$ its real rank is at least eight. Otherwise the complexification of $R$ has eigenvalues $\pm i b$ with multiplicity two each. The nullity of the sum is twice the total multiplicity of the two opposite eigenvalues in $A$, hence at most 16. Thus the real rank is at least 16 in this case.

The Hermitian form of the difference has paired nonzero eigenvalues because $J$ is antilinear and reverses the Hermitian endomorphism. Its negative index is one fourth the real rank, hence at least two. For clarity, pass by isogeny to the product of the connected radical and a complementary abelian variety. The pulled-back line bundle is an exterior product up to a flat twist, which itself splits. The nondegenerate factor has cohomology only in its index by the index theorem for line bundles on abelian varieties. Künneth and the split trace of the isogeny give $H^0=H^1=0$ downstairs. This argument allows arbitrary flat twists.

Group the summands by their first class. All off-block $\mathrm{Ext}^1$ vanish in both directions. In the Dolbeault Kuranishi construction take a block-orthogonal metric. The harmonic one-forms are block diagonal. The bracket, Green operator and adjoint preserve this subalgebra, so the convergent local recursion never leaves it. Every small deformation is isomorphic to a block sum. A nontrivial sum cannot be stable. Equivalently one can eliminate off-block terms successively over small Artin extensions using the same vanishing. This is a local obstruction at the specified sums. It says nothing about disjoint components of the moduli space. $\square$

In particular, the 66 squares for $q=7$ live in just 31 real directions. The rank-one forms spanning the ambient algebra do not give arrows between those vertices.

## A connected replacement with the same moments up to scale

**Proposition.** For every $q$ above there is a finite polystable sum with normalized character $\exp(aF(q))$, $a>0$, whose graph of distinct first classes is connected by nonzero $\mathrm{Ext}^1$ in both directions.

**Proof.** Start with the second list. Its support $S$ spans the two-form space in the following stronger sense. Evaluation on $S$ is injective on all polynomials of total degree at most 16. Indeed the map from the independent variables to the forms is surjective and the product grid has 17 distinct entries in each variable. Repeated univariate interpolation proves injectivity. Thus any rational evaluation functional on that polynomial space is a rational linear combination of evaluations on $S$.

Choose 136 linearly independent integral forms $b_i=p_i^*r_i$, where $p_i:A_0\to E_i^2$ is a coordinate projection or a sum of two such projections with a right unit on one factor. Here the subscript on $E_i$ denotes the fixed Gaussian elliptic curve. Each $r_i$ is right multiplication by an imaginary unit on one quaternionic slot. The 360 candidates in [torus.py](torus.py) have span rank 136 modulo 1009, hence over the rationals. Each map has a section and is a coordinate after an integral shear.

Dilate $S$ by an integer $N$ clearing the basis denominators. This multiplies the exponent coefficient by $N^2$ and preserves evaluation injectivity. Add a finite lattice path from zero to each vertex by unit steps $\pm b_i$. For each new point $w$, write its evaluation as $\sum_s c_{ws}\mathrm{ev}_s$ on the dilated original support. Give every new point a common small positive rational mass $\epsilon$ and subtract $\epsilon\sum_w c_{ws}$ from each old mass. Finiteness and strict initial positivity allow this. The constant polynomial preserves total mass. All coefficients of the Chern character are preserved.

For each basis vector choose the pullback line bundle, and use tensor products of these **same choices** at every lattice point. Adjacent quotients are pullbacks of a nondegenerate index-one line bundle or its inverse on an abelian surface. Künneth gives nonzero $H^1$ in both directions. Clear the new denominators. This proves the claim. $\square$

One may also dilate all the steps by a common factor to enlarge their arrow spaces. This does not supply an irreducible deformation. The next equations are the simultaneous Yoneda equations $\sum_j e_{kj}\cup e_{ji}=0$ for every ordered pair, with multiplicity spaces included. One must also establish stability. An isolated nonzero extension of equal-slope factors is insufficient. See [the sufficient quadratic test](SMOOTHING.md) for an analytic route from a simple system of arrows to a stable deformation.

## Conditional transport for smooth bundles

For $q=7$ use $B_a=M_a J$ and $C_a=M_a K$ as **matrix products**. Each is symmetric, preserves $I$ infinitesimally as a two-form and commutes with the indicated left unit. Its action $X^tW+WX$ exchanges the two corresponding forms with coefficient $-2$ and kills the others. Thus the signed quartic is invariant. The fourteen commutators with the complex structure have Gram matrix $128\,\mathrm{Id}$ in the Frobenius metric. These are exact integer checks. The Clifford commutators give the usual rotations of the three positive and seven negative directions. The subgroup fixing the polarization acts on the marked positive two-plane domain with these fourteen boost directions.

Assume a **smooth slope-stable bundle** with $c_1=0$, $\mathrm{ch}_2=aF(7)$ exists at the marked point. [Verbitsky, Theorem 2.5](https://arxiv.org/pdf/alg-geom/9307008#page=9) makes its Hermitian Yang–Mills connection hyperholomorphic. Its irreducibility persists on rotating the induced complex structure. At the complex structure given by $J$, change the flat metric by the inverse pullback of $g_1=\exp(\sum t_a B_a)$. This fixes that complex structure. The Hermitian Yang–Mills metric exists for small changes by the implicit function theorem. With determinant fixed, the linearization on trace-free Hermitian endomorphisms is the connection Laplacian, invertible by irreducibility. The initial determinant connection can be chosen flat. The new connection stays irreducible by the spectral gap. Invariance of the Chern classes for the conjugated triple permits another application of Theorem 2.5.

Rotate to the conjugate of $K$ and repeat with $g_1\exp(\sum s_a C_a)g_1^{-1}$. Rotate back to the resulting conjugate of $-I$. Smooth parameter dependence gives a neighborhood of the origin in both sets of variables. Its endpoint map has the above invertible derivative onto the marked domain, so it covers an open neighborhood. These linear changes specify tensors on the fixed real torus. They need not preserve its lattice.

The unchanged integral positive polarization gives projective endpoints, so GAGA makes their bundles algebraic. In a connected smooth projective algebraic family carrying the corresponding rational flat class, algebraicity on a complex open set spreads to every fiber. Indeed use countably many products of relative Hilbert schemes and rational combinations of universal classes. On each connected component matching the flat class is locally constant by compatibility of cycle classes with flat families. Properness gives closed images, and Baire forces a component to dominate the irreducible base. This argument requires the specified family and marking or descent. It makes no assertion about unrelated rational forms.

No stable seed has been obtained here. Singular reflexive sheaves require their own metric and deformation argument. On a K3 product one must separately realize compatible K3 metrics and diagonal rotations, control the Kähler cone, and check the mixed tensor. The flat calculation alone does not establish those hypotheses. This reduction for smooth bundles uses neither Perry's preprint nor a September preprint.
