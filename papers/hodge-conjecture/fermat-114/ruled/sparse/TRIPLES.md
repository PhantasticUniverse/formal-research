# Simultaneous degree bounds for every complementary pair of triples

Put $d=114$, $G=\mu_d^6/\Delta\mu_d$ and $y_i=c_i x_i^d$ on $X=\{\sum y_i=0\}\subset\mathbf P^5$, with nonzero complex coefficients. Use the character $a$ in any one of the three rows
$$
 (1,7,78,79,86,91),\quad (1,13,43,72,103,110),\quad
 (1,13,43,80,102,103).
$$
Let $H$ be the coordinate-power image of an irreducible surface with nonzero projection to the corresponding packet. Write $n_I$ for the degree of the rational projection $H\dashrightarrow\mathbf P^2$ using the three slots $y_i$ in $I$, with degree zero for a nondominant projection.

**Result under review.** All twenty projections are dominant. For **each** of the ten complementary pairs $I,J$,
$$
 n_I n_J\ \ge\ \max_{\tau:K\hookrightarrow\mathbf C}\tau(C),
$$
with $C$ defined below. Combining this with the [Fourier calculation](../period/FOURIER.md) gives **83** over $\mathbf C$. The [quadratic-model lattice](../../surface/lead/QUADRATIC.md) gives **160** when the full lift on the quadratic model has period in $\mathbf Q(\sqrt{57})$. In particular no nonzero homogeneous polynomial in only three of the original coordinates can vanish on the surface. Indeed the map on those plane coordinates given by scaling and taking $d$th powers is finite.

This extends the one-pair norm argument in the Fermat 114 package at commit `6c98ba148a8dd047f43edf25b01b84c17c07176b`, specifically [the quadratic model, §§2–4](../../surface/lead/QUADRATIC.md) and [the two-plane trace](../../surface/geometry/TRACE.md). We use the period lattice and numerical consequences proved there. The changes are the choice of character for each split and an isomorphism across the two quadratic embeddings.

## 1. The full lift and its coordinate degree

Write $K=\mathbf Q(\zeta_d)$ and $G_a=\ker\chi_a$ in $G$. Off the coordinate boundary $X$ is a $G$-cover of the open $y$ hyperplane. A surface giving nonzero projection meets this open set, since otherwise a coordinate rotation fixes it pointwise. Take its image in the quotient by $G_a$ and pull that image back in full with reduced multiplicities, taking closure on $X$. Denote the result by $Z$. It is the union of distinct $G_a$ translates and still has nonzero projection since all their $a$ components agree.

The stabilizer of the original surface in $G$ lies in $G_a$ by equivariance. The components of the full preimage of $H$ on the open set form one $G$-orbit, since over the generic geometric point the fibre is a torsor. Therefore the $d$ translates of $Z$ indexed by $G/G_a$ have disjoint generic fibres over $H$. Each has generic degree $|G_a|=d^4$ over $H$. Equivalently the corresponding quotient surface is birational to $H$. The same $Z$ works for **every** split and for every unit multiple of $a$. Under diagonal changes transporting the equation the power image, triple degrees and generic fibre counts are unchanged. We may work on the quadratic model.

## 2. Unit witnesses and the two holomorphic forms

Write $[x]_d$ for least positive residue when $d\nmid x$. For each pair choose $j$ prime to $d$ such that
$$
 p_i=[ja_i]_d\ (i\in I),\qquad q_l=[-ja_l]_d\ (l\in J),\qquad
 \sum p_i=\sum q_l=h<d.
$$
The equality follows from the total residue sum $3d$. The following table gives one $j$ per pair with $0\in I$ in the original zero-based ordering. Exchanging the blocks negates $j$.

| $I$ | 012 | 013 | 014 | 015 | 023 | 024 | 025 | 034 | 035 | 045 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Packet 0 | 1 | 35 | 7 | 49 | 25 | 31 | 79 | 65 | 13 | 23 |
| Packet 1 | 1 | 1 | 29 | 53 | 35 | 61 | 25 | 5 | 13 | 17 |
| Packet 2 | 1 | 53 | 37 | 29 | 77 | 17 | 61 | 13 | 29 | 7 |

Put $s=\sum_{i\in I} y_i$. The locus $s=0$ on $X$ admits unrestricted simultaneous scaling of the $I$ slots, acting homotopically trivially. This excludes nonzero projection there since $h\ne0\bmod d$. Over $s\ne0$ use the affine surfaces
$$
 P:\ \sum_{i\in I}c_i\alpha_i^d=1,\qquad
 Q:\ \sum_{l\in J}c_l\beta_l^d=1.
$$
Their product maps to $X$ by $[\alpha:\epsilon\beta]$ in block order, $\epsilon^d=-1$, with degree $d$. Write $L$ for the closure of the inverse image of $Z$ in $\bar P\times\bar Q$ after homogenizing each surface. The characters on the two factors have completed positive words
$$
 (p,d-h),\qquad (q,d-h).
$$
Both sum to $d$, so adjunction gives a holomorphic two-form on each factor, with numerator exponents the respective entries minus one. The tensor character corresponding to $ja$ pairs one holomorphic form with the conjugate of the other, up to interchanging the types according to the action convention. The lines have dimension one by the Fermat eigenspace decomposition.

For fixed general $\alpha$ the ratios of the $I$ powers are prescribed. For each of the $n_I$ points of $H$ over those ratios, normalize $s=1$. The $d^4$ choices on $Z$ then have unique representatives $[\alpha':\epsilon\beta']$ up to simultaneous $d$th-root scaling, hence $d^5$ ordered lifts in $L$. All $d^3$ choices of $\alpha'$ occur equally often. Indeed the $J$ entries of $a$ have gcd 1 together with $d$, so every rotation on $I$ can be completed on $J$ to lie in $G_a$. Thus the generic degrees of $L$ over $\bar P,\bar Q$ are $d^2 n_I,d^2 n_J$, including zero for nondominance.

## 3. Why the norm bound is independent of the height $h$

Write $w=\prod_i(1-\zeta_d^{a_i})$ and $z$ for the coefficient of the projection of $[Z]$ on the $a$-projected Pham cycle after transport to the ordinary Fermat fourfold. Put
$$
 C=\frac{wz\bar z}{d^8}.
$$
Let $\sigma_j$ act on $K$ by $\zeta_d\mapsto\zeta_d^j$. The intersection of the $ja$ component with its conjugate on the fourfold is $\sigma_j(wz\bar z)/d^5$ by the [Pham pairing](../../audit/period/AUDIT.md) and rationality of $[Z]$.

On the product the corresponding value for $L$ is
$$
 d\,\frac{\sigma_j(wz\bar z)}{d^5}.
$$
Indeed the rational map to $X$ is resolved by blowing up the product of the two infinity divisors, since locally these two homogenizing coordinates generate the base ideal. Pullback on the graph multiplies the pairing by its degree $d$. The exceptional summand from the blow-up is fixed by simultaneous rotation of the $I$ coordinates, which fixes the centre pointwise. This rotation acts by $\zeta_d^{\pm h}\ne1$ on the tensor line. Thus the exceptional summand is absent there. On the affine product the pulled-back cycle is exactly the inverse image used to define $L$. Any difference supported at infinity has no component at this character, by localization on the two boundary divisors and their intersection. Each such stratum is fixed pointwise by simultaneous rotation of at least one block. These arguments use only $0<h<d$.

Normalize the two holomorphic forms to norm one for the pairing obtained by integration against their conjugates. The squared absolute value of the integral on $L$ of the first times the conjugate of the second is the displayed product pairing. In fact the two tensor lines are conjugate, the unit tensors pair to 1 by the product formula, and the integral selects the coefficient on the dual line. Resolve the components of $L$ and sum their integrals. The squared norms of the two pulled-back forms in this direct sum are $d^2 n_I$ and $d^2 n_J$ by change of variables. Cauchy–Schwarz now gives
$$
 d^4 n_I n_J\ge d\,\frac{\sigma_j(wz\bar z)}{d^5},
 \qquad n_I n_J\ge\sigma_j(C)>0.
$$
In particular both projections are dominant. There is no height-dependent scalar from a residue comparison, since both sides here use the same unit tensors.

## 4. Obtaining all embeddings from a single witness

On the quadratic model $c_0=\lambda$, $c_i=1$ for $i>0$, where
$$
 F=\mathbf Q(\sqrt{57}),\quad \rho=(\sqrt{57}-3)/2,\quad
 \lambda=\rho^{57}2^A3^B19^{38}.
$$
Write $q(Z)=(2\pi i)^{-2}\int_Z R_a^\lambda$ for the original ordered residue period. The data $(A,B,h_i)$ in packet order are $(-14,-54,1),(22,-6,36),(22,-18,12)$. We use the identities from the quadratic model
$$
 q(Z)\in K,\qquad C=722(19-\sqrt{57})h_i\,q(Z)\overline{q(Z)}.
$$
Here $h_i$ is a model constant unrelated to the height $h$.

For any embedding $\sigma$ of $K$ extend it to an automorphism of $\mathbf C$. Conjugation of the algebraic cycle preserves the triple degrees and carries its normalized residue period to $\sigma(q(Z))$ by [de Rham comparison for cycle classes](https://link.springer.com/article/10.1007/s12215-020-00562-x). The full-lift property persists because conjugation permutes rotations by a common unit power, preserving $G_a$.

If $\sigma$ fixes $F$ this directly replaces $C$ by $\sigma(C)$, since $K$ is abelian over $\mathbf Q$. Otherwise put $\rho'=\sigma(\rho)$ and
$$
 r=2\sqrt{-3}/\rho\in K,\qquad
 r^2=\rho'/\rho,\qquad r^{114}=\sigma(\lambda)/\lambda,\qquad
 r\bar r=\frac{19+\sqrt{57}}{19-\sqrt{57}} .
$$
The equalities follow from $\rho\rho'=-12$. Scaling coordinate zero by $r$ sends the conjugate model back to the original one and preserves the $y_i$. The period becomes $r\sigma(q(Z))$ since $a_0=1$. The displayed absolute square gives exactly $\sigma(C)$ for the transported cycle. Applying §3 to this cycle with the **same** witness $j$ gives $n_I n_J\ge\sigma_j\sigma(C)$. As $\sigma$ varies this proves the claimed maximum. The argument does not require witnesses of both quadratic signs for the given split. In particular the companion Fourier bound applies with $U=C/12=wB\bar B$ in the notation of the earlier lattice calculation.

Run [the verifier](check_triples.py) with `python3 -IB check_triples.py` in this directory. The script reconstructs the table by minimizing $h$, verifies the slot gcd and adjunction tests, and checks the scale identities by rational arithmetic. The norm comparison and descent are mathematical arguments requiring independent review.
