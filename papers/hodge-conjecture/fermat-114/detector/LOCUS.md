# One proper locus for the entire third packet

Here is a finite prescription over $\mathbf Q$ for a hypersurface section of the Fermat fourfold containing the mixed correspondence in [ENDPOINTS](ENDPOINTS.md). The first implicit equation is specified by elimination. Only the second has been expanded. Properness follows from two small polynomial tests. The [arithmetic](check_locus.py) can be [replayed](locus.txt) separately from the cohomological comparisons.

## 1. Coordinates and necessary equations

Use the slot table in [ENDPOINTS §1](ENDPOINTS.md#1-correspondences-before-imposing-a-support-condition). On the torus normalize the **114th powers** of the six target coordinates so that the fifth equals one. In the given order they are
$$
 (X_0,x,X_2,I,1,y),\qquad I=-1-X_0-X_2-x-y.
$$
The two threefold blocks then have powers
$$
 (X_0,Y,X_2,Z,1),\qquad (U,V,W,I,R_4).
$$
This normalization is legitimate on the retained correspondence by the [collapsed endpoint argument](ENDPOINTS.md#2-the-endpoint-that-can-defeat-a-raw-elimination). From the Fermat sums and auxiliary equations,
$$
 Z=-1-X_0-X_2-Y,\quad V=x-Y-U,\quad R_4=y-Z-W,\qquad
 U^3=27YVx,\quad R_4^2=-4Wy.
$$
We need polynomial consequences valid even when some hidden coordinates vanish.

## 2. The first swept surface

Use the [marked coefficient equations](../centres/CURVES.md#4-a-smooth-mark-and-an-actual-swept-surface). In a dummy variable $t$ take polynomials $A_f,C_f,Q_f$ of degrees at most $7,3,12$ and $B_f=t^2+\beta$. Impose all 25 coefficients of
$$
 A_f^3 C_f+A_f B_f C_f^5+A_f^2 B_f^5+Q_f^2+B_f C_f=0.
$$
Let $J$ be their Jacobian in the 25 coefficients of $A_f,C_f,Q_f$, in that order, ascending within each polynomial. At another variable $u$ evaluate the five summands and write them as $b_0,\ldots,b_4$. Use coordinates $(X_0,X_2,Y)=(b_0,b_2,b_1)/b_4$.

Retain the open where $\det J$, all $b_i$, $b_1+b_3$ and the Jacobian determinant of $(X_0,X_2)$ in $(u,\beta)$ are nonzero. The last derivatives use implicit differentiation with $J$. All these instructions are polynomial after clearing the indicated denominators and adjoining the inverse of the product of the nonzero factors. Take the closure of the image of **this open**. Define $F(X_0,X_2,Y)$ as the primitive squarefree generator of its vanishing ideal, with positive leading coefficient in lexicographic order. Equivalently take the radical of the elimination ideal for this system. This includes all contributing components, so the recipe needs no choice of a number field.

Here is why the prescription works. At the marked reduction modulo 5 the three coefficient vectors are `24044032`, `3010` and `2141022013001`, with $\beta=-1$. At $u=0$ one has
$$
 \det J=4,\qquad (b_i)=(4,4,1,4,2),\qquad
 \frac{\partial(\log X_0,\log X_2)}{\partial(u,\beta)}
 =\begin{pmatrix}1&4\\4&0\end{pmatrix}\pmod 5.
$$
Here logarithmic differentiation means $dX_i/X_i$. The second determinant is 4 too. Thus on the characteristic-zero Hensel lift the open meets the chosen component. The closure contains the entire marked sweep in this chart, by density, including limits with vanishing hidden coordinates.

Every retained component is smooth of dimension two and dominates the $(X_0,X_2)$ plane by the two Jacobian tests. Each image closure has codimension one. Their finite union therefore has the stated equation, of positive $Y$-degree on every component. In $\mathbf Q(X_0,X_2)[Y]$ it is coprime to both $Y$ and $Y+1+X_0+X_2$ by the open conditions on $b_1,b_3$.

## 3. A degree-eleven equation for the other sweep

Use [the cubic-line parametrization](../pencil/lines/LINES.md#2-recovering-every-line). Set $P=v^3+9v^2+6v+1$, $D=-(2v+1)(v^2-2v-1)$, $z=-P/D$, $x_{\rm pen}=-vD^8/P^9$. With the cubic chart $u_{\rm cub}=1$, use $S=z^3s$, $T=z^4(s+v)$, $R=-x_{\rm pen}z^6(s+3v+1)$. Multiply its five summands by $P/z^4$ to get
$$
 (U,V,W,I,R_4)=
 (P(s+v),-v(s+v)^3,v(s+3v+1)s^2,-v(s+3v+1)^2,-Ds).
$$
Let $H(U,V,W,I)$ be the homogeneous polynomial in [sweep.csv](sweep.csv), each row giving four exponents followed by the coefficient. It vanishes on this sweep and therefore on the closure. It also satisfies
$$
 H(0,-Y,-Z,Y+Z)=-Y^2 Z^3(Y+Z)^6.
$$
Indeed substitution of the parametrization has degree at most 44 in either variable. The checker evaluates on the full $45\times45$ integer grid. The second identity is homogeneous of degree 11 and is checked on 12 integers with $Y=1$. Neither assertion uses a heuristic coefficient bound or a claim of minimal degree.

[SEGFAULT's WASM run](discover.log) was used to find this equation. [discover.cjs](discover.cjs) starts with degree 11 and the coefficient of $V^2 I^9$ set to 1. It reads no coefficient table. For each of the primes 10009 and 10037 it forms 363 sampled equations, eliminates 223 pivots in JavaScript and uses the supplied Layer 1 program emitter and Layer 2 WASM solver for the remaining $140\times140$ system. The block size keeps the input separate from the work area. It checks every residual in the original system, then compares the centered answers. The two runs yield the same 141 nonzero terms.

With the original Lean-to-WASM suite containing the two modules identified by hash in the log, run from this directory

~~~sh
node discover.cjs /path/to/lean_to_wasm_hypergraph_suite > recovered.csv
cmp recovered.csv sweep.csv
python3 -IB check_locus.py
~~~

Only the last command is needed for verification.

## 4. A norm and a resultant

Over $\mathbf Q[Y,Z,x,y]$ take the commutative quotient algebra free of rank six as a module given by
$$
 U^3+27YxU-27Yx(x-Y)=0,\qquad W^2+2(y+Z)W+(y-Z)^2=0 .
$$
The basis is $U^i W^j$ for $0\le i<3$, $0\le j<2$. Let $G$ be the determinant of multiplication by
$$
 H(U,x-Y-U,W,Y+Z-x-y).
$$
It is homogeneous of degree 66 by grading, since the input has degree 11 and basis degrees cancel in each determinant term. At any incidence point in the chart there is an evaluation to the residue field killing that element. It is then a nonunit and $G=0$. At $x=y=0$ the relations become $U^3=0$ and $(W+Z)^2=0$. The matrix in the shifted monomial basis $U^i(W+Z)^j$, ordered by total degree, is triangular, so
$$
 G(Y,Z,0,0)=\big[-Y^2Z^3(Y+Z)^6\big]^6.
$$

Form the polynomial
$$
 E(X_0,X_2,x,y)=\mathop{\mathrm{Res}}\nolimits_Y
 \big(F(X_0,X_2,Y),G(Y,-1-X_0-X_2-Y,x,y)\big).
$$
It vanishes at all common finite roots, including specializations at which leading coefficients vanish, by the polynomial Bézout identity. To see $E\ne0$, work over $\mathbf Q(X_0,X_2)$. The product formula uses the leading coefficient of $F$ raised to the generic degree in $Y$ of the second polynomial, times its values at all roots of $F$. At $x=y=0$ all those values are nonzero by §2 and $Y+Z=-1-X_0-X_2$. The product formula keeps the generic exponent even if the second polynomial drops in degree.

Homogenize $E$ with the fifth power coordinate, substitute the 114th powers of the actual coordinates, and multiply by the product of the six actual coordinates. Let $\mathcal H$ be its zero set on $X$. The power map onto the hyperplane of zero sum is surjective over $\mathbf C$, so the dense torus cannot be contained in this zero set. This proves properness. The coordinate boundary was included deliberately. The locus is defined over $\mathbf Q$ and invariant under all coordinate rotations. This is a containing divisor. No claim about its irreducibility or its reduced structure is needed.

## 5. An explicit uniform bound for the vertices

For a coarse bound put $\delta=31^2\,7^{25}$. The first 25 equations have total degree at most seven in the coefficients. Two general affine linear constraints on the image, after substitution and multiplication by $b_4$, have degree at most 31 in the coefficients and $u$ together. A general line in the image space meets the projective closure of each swept surface away from the omitted curves and the hyperplane at infinity. Each intersection point lifts to an isolated point of the 27 equations in the retained open by generic finiteness. The isolated-point Bézout bound therefore gives $\deg F\le\delta$ also if there are other components in the unreduced system. The Sylvester determinant gives $\deg E\le132\delta$, so the equation cutting out $\mathcal H$ has degree $h\le h_* = 114\cdot132\delta+6$.

The two equations form a regular sequence since the Fermat polynomial is irreducible and the other equation is nonzero on $X$. The Hilbert series of the complete intersection before reduction is
$$
 (1+t+\cdots+t^{113})(1+t+\cdots+t^{h-1})/(1-t)^4 .
$$
Consequently every evaluation matrix in degree $e$ on lifts from this set has rank at most
$$
 114h\binom{e+3}{3}\le 114h_*(e+1)^3.
$$
Repeated vertices and passing to the reduced subset preserve the bound. The [continuous-to-fine argument](../../leaf-92-cycle-samples/geometry/FINE.md) gives the same choice of allowed vertices at every mesh for a class detected here. This verifies the growth estimate on this particular host under the stated comparisons. The universal quantifier is a separate problem.
