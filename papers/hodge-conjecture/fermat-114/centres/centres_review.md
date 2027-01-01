# Independent review of the marked cylinder and a 27-row calculation

**Outcome.** The conormal argument in `CYLINDER.md` for the first quotient works on the specified open. The calculation below gives an independent check of injectivity for the single marked family. At its marked point the first **27 ordinary Taylor coefficients** of the 27 normalized restriction functions have determinant **4 modulo 5**. This tests all the holomorphic directions, including those which vanish at the mark. The calculation only uses reduction of an integral coefficient system, while the comparison and Hodge arguments are over the complex numbers.

See [the replay](curve_jets.py) and [its output](curve_jets.txt). Run `python3 -IB curve_jets.py` beside this note. The script is independent of the finite-difference checks in `check_curves.py`.

## 1. Geometric checks

Write $x=(A,B,C,Q,g)$, $w=(7,2,3,12,1)$, and $m$ for the five exponent rows in order in
$$
 F=A^3C+ABC^5+A^2B^5+Q^2+BCg^{19}.
$$
Use the curve family with $B=u^2+\beta$ and $g=1$ on the finite chart. Denote the parameter curve by $C_0$ to distinguish it from the coordinate $C$.

* The ambient weighted space need not be smooth and $F$ does have singular points outside the working open. At finite $u$, pairwise coprimality of $A,B,C$ ensures that if $Q=0$, then all three are nonzero by the equation. Thus $g F_g\ne0$. Otherwise $Q F_Q\ne0$. At infinity $A,B,Q$ have nonzero leading terms and $\gcd(7,2)=1$. Hence there is no orbifold stabilizer or simultaneous vanishing of the five monomials along the complete line. There is no need to assume $C$ has degree exactly three.
* The untwisted Jacobian of the 25 coefficient equations in $A,C,Q$ is invertible at the mark. In the Euler and tangent sequences this implies $H^1(\ell^*T_W)=0$. The immersion follows from the derivative of $B$ away from $u=0$, of $A$ at zero, and of $g$ at infinity. The normal bundle has degree $-1$ with zero $H^1$, hence splitting $\mathcal O\oplus\mathcal O(-1)$. The parameter derivative is nonzero at $u=0$ modulo the line tangent and therefore generates the trivial normal factor everywhere. Consequently the twisted tangent quotient to $\mathcal O(-2)$ induces an isomorphism on $H^1$. The target is the restriction of the **surface** canonical bundle to its fibre.
* For the ambient root cover $x_i=s_i^{114w_i}$, $z_j=\prod_i s_i^{w_i m_{ji}}$, the two pulled-back defining equations coincide and are regular parameters on their common hypersurface. Indeed a logarithmic partial there is $114w_i x_iF_{x_i}\ne0$ for a suitable $i$. The normal lines identify by the local equations. Twisting the exterior cube of the conormal sequence by the normal line now gives commuting connecting maps. This checks the comparison through the boundary, where a torus-only comparison could have left an ambiguity. The two logarithmic volumes differ by $\det(m\,\mathop{\mathrm{diag}}\nolimitsw)/24$ divided by $\det(114\mathop{\mathrm{diag}}\nolimitsw)/114$, hence by $-1/114^3$ with matching orders and Euler contractions. This sign and scale apply to the stated de Rham numerator conventions.
* Compactify and resolve a component of the common-cover family dominating the parametrized surface. Over a general parameter the pullback of $H^1(K_{\mathbf P^1})$ to the corresponding covering fibre is injective by the positive degree on at least one component. Both restricted surface canonical bundles have the same extra base cotangent factor. The trace argument, and the identification of the two maps into the finite quotient on a dense open, apply even if the compactification adds vertical exceptional components. The map from a smooth projective surface to the Fermat threefold yields the ordinary pure Hodge pullback. The common cover and point blowups allow this calculation without computing Hodge groups on the weighted model itself.

## 2. The independent coefficient test

Put $b=\beta+1$. The fixed-$B$ Jacobian is a unit modulo 5, so the Hensel lift and the formal implicit function theorem give integral series over $\mathbf Z_5$ in $b$ on this branch. Their coefficients are algebraic in characteristic zero, since they are obtained from the algebraic mark by solving linear systems with its fixed invertible Jacobian. For each order $r>0$, first set the new $A,C,Q$ coefficients equal to zero, compute the residual at order $r$, and solve against the Jacobian to cancel it. The script checks each residual again. These are ordinary power series coefficients. No factorial division modulo 5 is involved.

On the parameter line consider all 25 twisted gradient columns $u^i F_{x_j}$ with $0\le i<w_j$, in coordinate order, retaining coefficients of $u^0,\ldots,u^{23}$. Let $G$ be the first 23 columns. For $\alpha=(1,25,43,57,102)$ take $k$ with every entry of $\alpha(k)=[k\alpha]_{114}$ positive and sum 228. There are 27. For each use the polynomial
$$
 M_k=\prod_i x_i^{\,(\alpha(k)^{\mathsf T}m)_i/114-1}.
$$
The exponent test and weight 23 follow by integrality, positivity in every column and $mw=24\mathbf1$. These are the pulled-back Fermat numerators under exactly the same calculation as for labels 1 and 3 in `CYLINDER.md`.

The marked matrix $[G,M_1]$ has determinant 2 modulo 5. Define a row vector $\lambda(b)$ by
$$
 \lambda G=0,\qquad \lambda M_1=1 .
$$
The inverse exists formally and over a neighborhood of the complex mark. By the rank calculation the functional kills the whole twisted gradient image, including the two omitted columns. The script separately checks this for all 27 orders. The scalar series $s_k=\lambda M_k$ record the restrictions to the line relative to the generator $M_1$ of the one-dimensional cokernel. The normal quotient map used to pass to the surface contributes a common invertible factor.

With the labels in increasing order the replay gives
$$
 \det\bigl([b^r]s_k\bigr)_{0\le r<27,\ k\text{ as above}}\equiv4\pmod5 .
$$
It follows that the characteristic-zero determinant is nonzero under any chosen complex embedding. A complex linear relation among the 27 pulled-back $(2,1)$ classes on the smooth projective common cover would give the same relation among the restricted classes for every general fibre. By the trace argument in §1 this would force a relation among the 27 functions $s_k$ on the open parameter curve, hence on the 27 displayed Taylor rows. Thus there is no relation. Complex conjugation handles $(1,2)$, and the two summands are disjoint by Hodge decomposition. Finite quotient averaging and the commuting square now give injective pullback on the 54-dimensional invariant space for this **one cylinder**. This second verification needs no criterion about distinct translated ages.

## 3. The separate valuation argument

The extraction in `CURVES.md` is independent of the marked-cylinder proof. I find both valuation cases consistent. For a vertical exceptional prime with surface image meeting the torus the restriction to the coefficient field is nontrivial. Its residue transcendence degree is at most one, whereas the residues of the four coordinate functions together have transcendence degree two. In the ordinary Gauss case the rotation is trivial on the base and a projective scaling on the residual line, so its action on $H^1$ and $H_3$ of a smooth projective model is trivial. The target has no invariants for this order-19 rotation. In the shifted case extension of constants gives algebraic residue extension and the divisible hull of the original nontrivial value group. A nearest root among the finite list, after normalization, leaves all nonconstant factors affine in one residual parameter. A cancellation of one such leading affine factor would give a still closer root. If that parameter were algebraic over the residue constants, the four coordinate residues could not generate a surface. The resulting polynomial tuple has the claimed bounded degrees. The properness argument using the logarithmic three-form and its unique possible simple pole at infinity checks out as well.

The valuation and marked tests do **not** give the mixed divisor for the other quotient, the integral Betti normalization of a fourfold surface, or a proof of universal support.
