# Locating support on the actual finite quotients

All cohomology below is rational, with scalar extension for individual characters. Put $d=114$, $X=X^3_d$, $\alpha_1=(1,25,43,57,102)$ and $\alpha_2=(39,63,68,80,92)$. For $i=1,2$ let $q_i:X\to Y_i$ be the projective quotient by the kernel of the corresponding diagonal character. We describe **where** to seek supporting divisors using the [first family](SOURCE.md) and [TBI's second family](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-EXPLICIT-ALPHA2-SOURCE-20261231.md). The geometric argument is under review.

One may use only the images of the boundaries of the two graphs over the parameter surfaces, plus the coordinate boundary. Even the critical values inside the graph need not be computed. This gives incidence descriptions, without a primary decomposition or an evaluation of the individual Gysin maps.

## 1. The second source, following TBI

Use $A=13\alpha_2\bmod d=(51,21,86,14,56)$. Multiplication by the unit 13 preserves the kernel. On the torus let $c=(1,c_1,c_2,c_3,-4)$ with $c_1+c_2+c_3=3$, and adjoin $w_c$ with $w_c^d=\prod_{i<4}(c_i/c_4)^{A_i}$. Take the component through $c_*=(1,1,1,1,-4)$ with any such root. This is a smooth surface locally since the covering is étale. Use the cubic
$$
 c_0tu^2+c_1t^3+c_2rs^2+c_3r^2u+c_4su^2=0
$$
in $[r:s:t:u]$, with the displayed five terms as projective power coordinates $X_i$. The normalized Kummer root is $w_c rt/u^2$.

At $u=1$, substitute $(r,s,t)=(1,1,1)+\lambda(p,q,h)$. Write the resulting polynomial as $\lambda L+\lambda^2Q+\lambda^3C$. Directions on the line $L=0$ yield the third point at $\lambda=-Q/C$, given projectively by degree-three forms. At $c_*$ one has $L=3p-2q+4h$, and on that line
$$
 4Q=(5p+4h)^2+12h^2,\qquad 4C=p(3p+4h)^2+4h^3.
$$
The resultant at $h=1$ is 678352. The two simple roots of $Q$ have $h\ne0$ and $h\ne q$. Near either root a moving root gives a local section mapping to $c$, so the two parameter directions cover the slice $X_0/X_4=-1/4$. The curve direction is a nonzero multiple of $(p,q,h)$ there and the log derivative of $t/s$ is $h-q$. This proves dominance and generic finiteness. The argument needs no rationality theorem for cubic surfaces.

## 2. Coordinates that work on the boundary

For $a=\alpha_1$ or $A$ put $X_i=z_i^d$, $M_k=\prod_i z_i^{[ka_i]_d}$ and $h_k=\sum_i[ka_i]_d/d$, taking **least nonnegative** residues. Use all degree-three monomials in $X$ together with
$$
 M_k X_i^{3-h_k}\quad (1\le k<d,\ 0\le i\le4).
$$
Here $1\le h_k\le3$ for these words by the [exhaustive height check](../logs/check_support.log). These forms of degree $3d$ give a projective embedding of the finite quotient. On $X_i\ne0$ divide by $X_i^3$. This recovers all $X_j/X_i$ and $M_k/X_i^{h_k}$. On that affine chart every kernel-invariant monomial in the $z_j/z_i$ has residual character a multiple of $a$ because the quotient group is cyclic of order $d$. Subtract its least nonnegative exponents in the other four slots to leave nonnegative multiples of $d$. Thus the ratios generate the invariant algebra, also modulo the invariant hypersurface equation by averaging. The power charts cover the projective image by properness.

The two sets of inputs for the graph are as follows.

* First family, with $a,b,c,y$ evaluated at $t^{19}$ as in (1) of [the source](SOURCE.md), using $a$ here for a polynomial,
$$
 X=(a^3c,abc^5,a^2b^5,y^2,bc\,t^{95}),\qquad
 M_1=ab^3c^2y\,t^{85}.
$$
* Second family with the five cubic terms above,
$$
 M_1=w_c c_4^2 r s^2 t u^2 .
$$

For either family use $M_k=M_1^k/\prod_i X_i^{\lfloor ka_i/d\rfloor}$ on the torus with the corresponding character. The net exponents in the curve factors are nonnegative. Indeed their $d$-fold multiples are weighted by the nonnegative residues. These calculations and the second transverse slice are checked in [check_support.py](lead/check_support.py). Homogenize the complete coordinate lists on the parameter line to degrees $1368=3\cdot24\cdot19$ and $27=3\cdot3\cdot3$. These are bounds before removal of common factors.

## 3. A boundary-only prescription

Work on an irreducible component of the parameter surface $S$ as selected above. Divide the homogeneous list by its common binary factor over $\mathbf C(S)$, including any factor at infinity. Invert the denominators and remove the projection of the common zero scheme on $S\times\mathbf P^1$. This is closed by properness and misses the generic point. Take a smooth affine dense open $S^\circ$ there. The graph now represents a morphism on the entire $S^\circ\times\mathbf P^1$.

We can arrange that a selected section of this line maps into the coordinate boundary.

* For the first family use $t=0$. At the seed $a(0),b(0),c(0),y(0)$ are units modulo 3, so shrink to keep them nonzero. Then $X_4=0$ and $X_0\ne0$ there.
* For the second family, the line map over the generic point is nonconstant and meets the torus. The complement of the coordinate boundary is affine, so some closed point on the parameter line maps into the boundary. If needed pass to the finite extension given by that point, normalize the parameter surface in this extension, and shrink again to a smooth affine open. A projective change on the line over the new function field sends the selected point to infinity and extends after shrinking. This auxiliary step preserves dominance and generic finiteness. It can be omitted if one includes an arbitrary section image in the support.

Write $W=S^\circ\times\mathbf A^1$ after deleting that section. Compactify the parameter surface by projective closure $\bar S$ and take the projective closure $\Gamma$ of the graph in $\bar S\times\mathbf P^1\times Y$. Write $f$ for its projection to $Y$. Use the closed subset
$$
 D=(Y\setminus Y_{\rm tor})\ \cup\
 f\big(\Gamma\cap((\bar S\setminus S^\circ)\times\mathbf P^1\times Y)\big).
$$
For equations take graph minors against the homogeneous list on the chosen open, saturate by the excluded locus **before** imposing the parameter boundary, then take the projective image. The graph closure is irreducible of dimension three, so the indicated boundary has dimension at most two. Consequently $U=Y\setminus D$ is dense and smooth. The inverse image $f^{-1}(U)$ is open in $W$, since the graph is closed over the whole product on the chosen open and the deleted section maps outside $U$.

Now $H^3(W)=0$ by homotopy invariance and [Andreotti–Frankel, Theorem 1.2](https://people.math.harvard.edu/~mpopa/571/chapter1.pdf#page=1) for the smooth affine surface. Thus every class from $H^3(Y)$ pulls back to zero on $f^{-1}(U)$. The restriction of $f$ there is proper of positive generic degree $m$ between smooth threefolds. Pullback on $H^3(U)$ is injective. Indeed for any complementary compactly supported class $\eta$ the pairing of the two pullbacks equals $m$ times the original pairing by topological degree. Properness keeps the pulled-back test class compactly supported and Poincaré duality gives injectivity. This argument includes ramified maps. It follows that $H^3(Y)\to H^3(U)$ vanishes.

Finally $q^*H^3(Y)=H^3(X)^{\ker\chi_a}$. For a finite quotient the higher direct images vanish by proper base change on the finite fibres, and the invariant direct image is the constant sheaf since each fibre is a single orbit. Rational averaging is exact. Pulling back shows that $q^{-1}D$ supports all these classes, including the desired orbit.

## 4. Which surfaces can contribute

For smooth projective $X$, the image in $H_3(X,\mathbf Q)$ from a closed support equals the image from a resolution of its components by Deligne's weight argument, recalled in [Voisin, introduction, equations (1)–(2)](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/gt-v26-n6-p07-s.pdf#page=1). Localization and duality therefore give the supported classes by Gysin from $H^1(-1)$ of the resolved surface components. Smaller components have zero third homology. A component on a coordinate hyperplane has zero projection to the desired character, since the corresponding coordinate rotation fixes it pointwise and the slot is nonzero. Thus it suffices to search the parameter-boundary images that meet the torus. For each quotient at least one such surface must contribute.

For the two threefolds the simultaneous unit translates of the two words have complementary ages 2 and 3. The tensor orbit has type $(3,3)$. Semisimplicity of polarizable rational Hodge structures splits the projected Gysin surjections, so a rational class in this orbit lifts, after removing two Tate twists, to a rational $(1,1)$ class on products of the resolved surfaces. Lefschetz $(1,1)$ gives a rational divisor. Applying the [join pairing](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT114-EXPLICIT-JOIN-PAIRING-20261231.md) gives nonzero projection on the eightfold at the sorted word $(1,25,39,43,57,63,68,80,92,102)$. The [short transfers](../surface/lead/TRANSFER.md) and [inverse join](../audit/transfer/AUDIT.md) then apply. Ordering signs matter for an actual period comparison.

This is a classical existence argument for the indicated packets. An equation-level construction still requires selected support components, a mixed divisor or homomorphism from the first Albanese to the second Picard variety up to isogeny, and a check of its projected pushforward. No such divisor or exceptional fourfold period is supplied here.
