# A polynomial curve search for the first quotient

Use the [first ruled source](../ruled/SOURCE.md), the [quotient coordinates](../ruled/SUPPORT.md), and the [resolution argument](../mixed/RESOLUTION.md). This note gives a different curve parameter space for the **first** quotient. In particular it gives a family with equations and a smooth mark. [CYLINDER.md](CYLINDER.md) tests the Gysin action of this particular family independently. All arguments below are over $\mathbf C$ unless a prime is indicated.

Write $Y$ for the finite quotient associated to $\alpha=(1,25,43,57,102)$, $Y^\circ$ for its torus part. Let $\mathcal P$ consist of tuples of nonzero polynomials $(A,B,C,Y_f)$ in $u$, at least one nonconstant, of respective degrees at most $(7,2,3,12)$ satisfying identically
$$
 F=A^3C+ABC^5+A^2B^5+Y_f^2+BC=0.
$$
There is **no** factor $u^5$ in this equation. Evaluation wherever the four values are nonzero gives points of $Y^\circ$. Denote by $D$ the closure in $Y$ of the union of the evaluated curves.

**Claim under review.** $D$ has dimension at most two, and its surface components suffice for the cylinder maps onto $H^3(Y,\mathbf Q)$. It even suffices to take the **one-dimensional components** of the normalized primitive tuple schemes in §3. This replaces unspecified blowup centres by explicit bounded-degree equations. The argument gives surjectivity on taking all the indicated components, without the scalar identity of the resolution.

## 1. The union is proper

If evaluation dominated, on a smooth parameter chart one could take a two-dimensional slice $S$ so $S\times\mathbf A^1\dashrightarrow Y^\circ$ is dominant and generically finite. Indeed the derivative along $u$ is generically nonzero in characteristic zero. On the torus use the nonvanishing residue three-form
$$
 \Omega=\pm\bigwedge_{j\ne i}d\log x_j\ \frac{\prod_j x_j}{x_i F_{x_i}},
 \qquad x=(A,B,C,Y_f).
$$
Choose any nonzero denominator in the function field. The five expressions $(F,x_i F_{x_i})$ are an invertible constant linear transform of the five monomials, with absolute determinant $114$. Thus the least order of the four logarithmic derivatives $x_i F_{x_i}$ at any place equals the least monomial order, since $F=0$ on the family.

View the pullback along the generic parameter line, with the two base differentials factored out. A wedge of the logarithmic differentials has at most a simple pole at each place. Locally each is an integer multiple of $d\pi/\pi$ plus a regular differential, where $\pi$ is a local parameter. This argument works at finite closed points over $\mathbf C(S)$ by separability, or after a finite extension. At a finite point where all coordinates are units the whole form is regular. If the four nonnegative orders are $(a,b,c,y)$ with positive sum, then
$$
 \min(3a+c,a+b+5c,2a+5b,2y,b+c)<a+b+c+y.
$$
Use $b+c$ if $a+y>0$ and $2y$ otherwise. Choosing the denominator with least order cancels the possible simple pole.

At infinity write $(a,b,c,y)$ instead for the four degrees. The maximum of the five monomial degrees is at least their input sum $a+b+c+y$. Indeed the weighted average of $3a+c,a+b+5c,2a+5b,2y$ with weights $(1,1,1,3)/6$ is exactly the sum. Thus there is at most a simple pole at infinity. The coefficient of the base two-form is a section of $\Omega^1_{\mathbf P^1}(\infty)$ and must vanish. This contradicts dominance.

## 2. Extraction from the original resolution

Take a smooth projective parameter model with field $K=\mathbf C(S_0)$ as in the first ruled source. Resolve its rational map from $S_0\times\mathbf P^1_t$ by smooth blowups. The order-19 action on the parameter line, $t\mapsto\xi t$, gives a rotation $\tau$ on $Y$ acting on the root by $\xi^9$. By the [graph argument](../mixed/RESOLUTION.md#2-why-the-product-part-vanishes), the pullback of $H^3(Y)$ is supported on the exceptional locus. One can take an equivariant resolution with simple normal crossings by [equivariant principalization](https://ems.press/content/serial-article-files/38124?nt=1#page=7). The locus of indeterminacy misses the whole generic parameter line, since a rational map from a smooth proper curve to a proper variety extends.

By the blowup formula or the supported homology argument in [support §4](../ruled/SUPPORT.md), it suffices to push $H_3$ from the exceptional surfaces. The degree formula gives surjectivity after summing, since the product part vanishes. Images below dimension two give zero. Coordinate boundary surfaces contribute zero, as the corresponding coordinate rotation fixes them pointwise and every surviving multiple of $\alpha$ has all entries nonzero. Consider one exceptional prime whose image meets the torus and has dimension two. Its divisorial valuation $\nu$ on $K(t)$ has residue field of transcendence degree two. Its restriction to $K$ is nontrivial by verticality, with residue field $k$ of transcendence degree at most one. Indeed two independent residues and an element of positive valuation would give three algebraically independent elements of $K$. All four torus functions have valuation zero and their residues together have transcendence degree two.

**Ordinary Gauss case.** Write $\nu(K^*)=h\mathbf Z$, choose $\nu(\pi)=h>0$ in $K$, put $r=\nu(t)$ and $g=\gcd(h,r)$. If
$$
 z=\mathop{\mathrm{res}}\nolimits(t^{h/g}\pi^{-r/g})
$$
is transcendental over $k$, then $\nu$ is invariant under $t\mapsto\xi t$ and its residue field is $k(z)$. In fact equal-order terms of a polynomial in $t$ differ in exponent by multiples of $h/g$, and their leading sum after dividing by one term is a nonzero Laurent polynomial in $z$. The same calculation for a quotient proves the residue-field statement. The residual action fixes $k$ and rotates $z$ by a constant. A smooth model of this surface is birational to a curve times a projective line with this action, since $k$ has transcendence degree one and is finitely generated (it is the residue field of a divisorial valuation of $K$, or use that $k(z)$ is finitely generated). The rotation acts trivially on $H^1$, by birational invariance and the product description, hence on $H_3$ by duality. Equivariance of pushforward and the absence of $\tau$-invariants in $H_3(Y)$ eliminate this case.

**Shifted case.** Suppose $z$ is algebraic over $k$. Extend the valuation after an algebraic base extension to $\bar K(t)$, with residue constants $\bar k$. Set $T=t^{19}$. The residues of $t$ and $T$ after dividing by any constants in $\bar K$ of matching valuation belong to $\bar k$, by the equation for $z$. Factor all four source polynomials $a,b,c,y$ over $\bar K$. There must be a root $T_0$ with $\nu(T-T_0)>\nu(T)$. Otherwise every factor $T-\lambda$, divided by a constant of its valuation, has nonzero constant residue and so do all the resulting torus functions, contradicting transcendence degree two.

Choose the closest such root, maximizing $\lambda_0=\nu(T-T_0)$. This value lies in the divisible value group of the constants because the original valuation is discrete and the extension is algebraic. Choose $\epsilon\in\bar K$ with that value. Then $u=\mathop{\mathrm{res}}\nolimits((T-T_0)/\epsilon)$ is transcendental over $\bar k$. Indeed every root factor divided by a suitable constant has residue either a nonzero constant or $u+c$ for $c\in\bar k$, nonzero by maximality. The original functions
$$
 t^{-35}a(T),\quad t^{-10}b(T),\quad t^{-15}c(T),\quad t^{-60}y(T)
$$
have order zero, so their residues are products of those affine factors times nonzero constants. Algebraicity of $u$ would again contradict the image dimension. These products give nonzero polynomials in $u$ of the required degrees. They satisfy $F=0$ and at least one is nonconstant. The generic image therefore lies in $D$ by evaluation after residue-field extension. This proves the support claim. No assertion about where the parameter compactification is smooth at infinity enters the valuation calculation.

## 3. Reducing to equations for curves

For each degree profile impose the 25 coefficient equations of $F=0$, with the indicated leading coefficients nonzero. On the first nonconstant polynomial in the list, set its leading coefficient to 1 and its next coefficient to 0. These two equations choose finitely many representatives under affine change of variable. Impose also
$$
 \gcd_{p=A,B,C,Y_f}\frac{p(v)-p(u)}{v-u}=1
 \quad\text{in }\mathbf C(u)[v]
$$
where zero entries are ignored. This is a constructible test by the Euclidean algorithm. It expresses birationality onto the image, since the number of points in a general fibre is the degree of the common divisor before removing $v-u$, by separability. One may use a finite locally closed stratification, taking irreducible components on each stratum.

This pruning loses no curve images. A nonconstant polynomial tuple gives a map from $\mathbf P^1$ to the normalization of its projective image, again a projective line by Riemann–Hurwitz. The coordinate functions on that normalization have poles collectively at one point, since they pull back to polynomials. Choosing that point at infinity makes the normalized map polynomial of no greater degree. Any two primitive parametrizations differ by an affine automorphism. One can normalize $B$ instead of the first nonconstant entry whenever $B$ is nonconstant.

An irreducible surface component $Z$ of $D$ that can contribute must have positive irregularity on a resolution, since its third homology must receive a nonzero contribution from the resolution. Its rational curves from our family cover it. The Albanese morphism on the resolution is nonconstant by positive irregularity and contracts all rational curves, so has image a curve. After Stein factorization a general fibre is a smooth connected curve and is precisely the rational curve through its general point. Indeed any dominant parametrized family lifts rationally to the resolution, and the individual general rational curve extends there by properness. A family of primitive normalized tuples dominating $Z$ thus has dimension one. For a generic fibre there are only finitely many normalized primitive parametrizations. This proves the reduction to one-dimensional strata. The primitivity test is open at fixed degrees. Homogenize the divided differences in $v$ with their respective fixed degrees, ignoring constants, and test for a common point over the projective line in $v$, over the field of rational functions in $u$. The condition is closed by projective elimination, followed by requiring all coefficients in $u$ of the resulting equations to vanish. No common root occurs at infinity because the nonconstant leading coefficients are fixed nonzero on this stratum.

Complete and normalize each resulting parameter curve $C$. Take the closed graph of the evaluation $C\times\mathbf P^1\dashrightarrow Y$ over its open domain and resolve the map by blowups of points. The source still has $H_3=H_1(C)\otimes H_2(\mathbf P^1)$. Whenever the image is a contributing $Z$, pushforward spans the same image in $H_3(Y)$ as a resolution of $Z$ by generic finiteness, resolving also the rational lift to that resolution. Consequently these explicit cylinders sum onto $H_3(Y)$. The argument applies after taking all components, and does not identify the scalar of an individual cylinder. The pullback to the smooth Fermat cover uses the full torus fibre product as in [resolution §4](../mixed/RESOLUTION.md#4-integral-correspondences-on-the-fermat-threefold).

## 4. A smooth mark and an actual swept surface

Use the chart $B=u^2+\beta$. Specify the following coefficients in ascending powers modulo 5, with $\beta=-1$.

| Polynomial | Coefficients |
|---|---|
| $A$ | `24044032` |
| $B$ | `401` |
| $C$ | `3010` |
| $Y_f$ | `2141022013001` |

The [exact check](check_curves.py) gives 25 zero residuals and determinant 4 modulo 5 for the 25 derivatives in the $A,C,Y_f$ coefficients. Hensel lifting with $B=u^2-1$ produces a characteristic-zero point over a number field, since the square system is étale at the lift. Choose an embedding in $\mathbf C$. Freeing $\beta$ now gives a smooth one-dimensional germ with local parameter $\beta$. The degrees of $A,B$ are 7 and 2, so the parametrization is primitive by coprimality.

At $u=0$ the four coordinates reduce to $(2,4,3,2)$ modulo 5 and the $(A,B)$ minor in $(\beta,u)$ reduces to $-A'(0)=1\bmod5$. Thus this particular family sweeps an actual surface meeting the torus. Moreover the four polynomials $p_i'\prod_{j\ne i}p_j$ have a nonzero minor on coefficients $0,1,2,3$ modulo 5. The logarithmic derivatives on the marked curve are therefore linearly independent over the constant field in characteristic zero. This excludes every constant monomial ratio on the swept surface. These rank checks alone do not prove positive irregularity or nonzero Gysin action. See [the cylinder argument](CYLINDER.md) for those questions. Reduction modulo 5 here tests a coefficient system only.

[Replay output](checks.txt) from `python3 -IB check_curves.py` uses standard-library arithmetic. The support proof is classical. The irreducible decompositions, period measurements, and mixed divisor realizing the fourfold packet are open.
