# The first cylinder multiplier from eighteen algebraic intersections

Use the [marked cylinder](CYLINDER.md) and the conventions of the [integral mixed construction](../mixed/README.md). Write $d=114$, $\zeta=e^{2\pi i/d}$ and $K=\mathbf Q(\zeta)$ with real subfield $K^+$. Write $Z$ for the integral codimension-two correspondence on $C_0\times X_1$ in the last paragraph of the cylinder argument. Concretely resolve the ruled evaluation, take the full fibre product over the quotient torus, and push its closure along the map to $C_0\times X_1$. Use fundamental multiplicities. Denote its action $H^1(C_0)\to H^3(X_1)$ by $\Psi$ and its ordinary cup transpose by $\Psi^t$. Set $A=(g_0)_*$ on cohomology via Poincaré duality. The pushforward labels have $A$ eigenvalue $\zeta^k$.

**Update.** For this particular marked component [the Frobenius and lattice argument](COUNTS.md) sharpens the following result to a positive integral multiple of $114^3$. The value is still unknown.

## 1. The unknown multiplier

On the invariant space $\Psi^t$ is injective by [§4](CYLINDER.md#4-the-cylinder-and-its-scope). Its image is a sub-Hodge structure up to twist, so is nondegenerate for the curve pairing. Therefore $-\Psi\Psi^t$ is invertible there. It vanishes on the complementary space. It is a rational Hodge endomorphism and hence diagonal by the translated-age calculation. Its eigenvalues at unit labels $k\alpha$ are $\sigma_k(\lambda)$ for some nonzero $\lambda\in K$, where $\sigma_k(\zeta)=\zeta^k$. Self-adjointness for the alternating pairing makes opposite eigenvalues equal, so $\lambda\in K^+$. Integrality of the correspondence makes $\lambda$ an algebraic integer. The sign convention is that the two ordinary cup polarizations in degrees one and three are opposite after twist, hence $-\Psi\Psi^t$ is positive on this invariant part. In particular the sign agrees with the scalar of the older resolution.

## 2. An intersection prescription

Use the full signed cycle
$$
 Z'=Z-(1\times g_0^{38})_*Z,\qquad
 B_j=\deg\big((1\times g_0^j)_*Z'\cdot Z'\big).
$$
Products here are intersection products on the smooth projective fourfold, including excess intersections. The difference kills both even Künneth components since $g_0$ preserves the hyperplane class and $H^2,H^4$ of $X_1$ are generated rationally by its powers. Denote the remaining correspondence by $\Psi'=(1-A^{38})\Psi$. Then
$$
 B_j=-\mathop{\mathrm{Tr}}\nolimits_{H^3(X_1)}(A^j\Psi'\Psi'^t)
     =3\mathop{\mathrm{Tr}}\nolimits_{K/\mathbf Q}(\lambda\zeta^j).
$$
For the first equality expand $[Z']=\sum_i u_i\boxtimes x_i$ in degrees one and three. Moving the first three-form past the second one-form contributes the minus sign. The action sends $c$ to $\sum_i(\int c\,u_i)x_i$ and the transpose sends $v$ to $\sum_i(\int x_i\,v)u_i$. Substitution gives the trace formula. For the second equality the factor $(1-A^{38})(1-A^{76})$ kills all nonunit labels in the invariant space and equals three on the units.

Take $e_0=1$ and $e_h=\zeta^h+\zeta^{-h}$ for $1\le h\le17$. These form a rational basis of $K^+$ by the monic recurrence in $\zeta+\zeta^{-1}$. Write $\lambda=\sum_h v_h e_h$. For $0\le j\le17$ solve
$$
 \sum_h \mathop{\mathrm{Tr}}\nolimits_{K/\mathbf Q}(\zeta^j e_h)v_h=B_j/3.
$$
The rows test against $2,e_1,\ldots,e_{17}$ under the real-subfield trace pairing, hence are independent. The determinant is $215740909043556522851674674$. Additional checks are $3\mid B_j$, $6\mid B_0$, $B_{-j}=B_j$ and $B_{j+57}=-B_j$. The [script](check_scalar.py) checks the matrix and two synthetic calibrations. [Replay](scalar.txt) uses `python3 -IB check_scalar.py`. No geometric $B_j$ has been evaluated here.

## 3. Effect on the mixed divisor

In the [integral cross term](../mixed/README.md#2-an-integral-cross-term) replace the first cylinder by $\Psi$. Keep the second cylinder unchanged. The formula for $\mathcal D_r$, integrality and type $(1,1)$ are unchanged. The class is nonzero by injectivity of both transposes on the coupled input. Since it is orthogonal to both fibres, Hodge index gives $\mathcal D_r^2<0$. In particular its pushforward pairs nontrivially with the input by adjunction.

Let $\lambda(A)$ act by the polynomial $v_0+\sum_{h=1}^{17}v_h(A^h+A^{-h})$ on the first unit packet. With the old marking and the same classical comparison the two output formulas become
$$
 (\Psi\otimes\Psi_2)\mathcal D_r
    =6d^4\lambda(A)(s_r-2s_{r+19}),\qquad
 T(\Psi\otimes\Psi_2)\mathcal D_r
    =6d^5\lambda(A)(t_r-2t_{r+19}).
$$
The sorted join retains the first slot for $A$. The former scalar $md^3$ has been replaced by $\lambda(A)$. Nonvanishing does not require the eighteen numbers. For exact normalization divide by $6d^5$ and apply the inverse of $\lambda(A)$ computed modulo $\Phi_{114}$. The original numerical mixed Gram table cannot be transplanted without this change of multiplier. This argument supplies an intersection prescription, without equations of the mixed divisor or an independent measurement of its action.
