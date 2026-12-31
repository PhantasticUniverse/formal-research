# A scalar curve splitting for the first Fermat quotient

Use the coefficient family of *A two-parameter family of rational curves for the first quotient* ([source](../ruled/SOURCE.md)) and its finite quotient coordinates ([support](../ruled/SUPPORT.md)). The rotation of the curve parameter by a 19th root of unity removes **both** product summands in the resolved pullback. Only the curves blown up in resolving the rational map remain. Their transposed cylinder maps give a right inverse up to one scalar. No polarization matrix on the parameter surface is needed.

## 1. The family and its degree

Put $d=114$, $X=\{\sum_{i=0}^4 z_i^d=0\}$, $\alpha=(1,25,43,57,102)$, $H=\ker\chi_\alpha$ in the projective diagonal group, and $p:X\to Y=X/H$. Write $D=|H|=d^3$. Work over $\mathbf C$ with rational cohomology unless integral coefficients are indicated. The singular projective quotient $Y$ is a rational homology manifold. Indeed stabilizers are complex linear in local coordinates and preserve the sphere orientation, so the links are rational homology spheres by finite-group averaging. One has $p^*H^3(Y)=H^3(X)^H$ by finite proper base change and averaging. In particular the usual rational Poincaré pairings and trace maps apply.

The polynomials $a,b,c,y$ in $T$ have degrees at most $7,2,3,12$ and satisfy the coefficient equations
$$
a^3c+abc^5+a^2b^5+y^2+T^5bc=0.
$$
Use the component through the lifted mark on the slice $c(1)=-1$, or the alternative slice below. Let $S$ be a smooth projective model of this parameter surface, $W=S\times\mathbf P^1$ and $\phi:W\dashrightarrow Y$ the generically finite dominant map. On $T=t^{19}$ the power coordinates and first root are
$$
(X_0,X_1,X_2,X_3,X_4)=(a^3c,abc^5,a^2b^5,y^2,bc\,t^{95}),\qquad M_1=ab^3c^2y\,t^{85}.
$$
The normalized root is $w=M_1/X_4^2$. Let $m=[\mathbf C(W):\mathbf C(Y)]>0$. All scalar formulas below use this degree for the chosen component and slice.

There is a smaller degree calculation that does not require blowing up. On the quotient of the parameter line by $\mu_{19}$ use $T$. With $x_i=X_i/X_4$ for $i<4$ and $v=w^{19}$ one has
$$
 (x_0,x_1,x_2,x_3,v)=
 \left(\frac{a^3}{bT^5},\frac{ac^4}{T^5},\frac{a^2b^4}{cT^5},
 \frac{y^2}{bcT^5},\frac{(aby)^{19}}{T^{105}}\right).
$$
Then $m=[\mathbf C(S)(T):\mathbf C(x_0,x_1,x_2,x_3,v)]$. Both total function fields above these fields have degree 19, the first by $t^{19}=T$ and the second by the faithful rotation on $w$ below. This specifies a generic-fibre computation on a torus. No numerical evaluation of $m$ is claimed.

### Optional slice removing the remaining reparametrization

On the threefold of coefficient solutions before imposing $c(1)=-1$, choose the irreducible component through the lifted mark. It is smooth of dimension three there by the augmented Jacobian. The connected group $\mathbf G_m$ preserves this component and acts on each coefficient $p_j$ by $\eta^{19j-5w_p}$ for $w_a,w_b,w_c,w_y=7,2,3,12$. Indeed the transformed identity is $\eta^{-120}P(\eta^{19}T)=0$. Let $c_j$ be the coefficients of $c$. The function $R=c_0 c_1^4$ has weight $-15+4\cdot4=1$ and is nonzero at the mark. Thus the open $R\ne0$ is isomorphic to the product of $R=1$ with $\mathbf G_m$, by $(s,t)\mapsto t\cdot s$ with inverse $x\mapsto(R(x)^{-1}\cdot x,R(x))$.

Evaluation at $T=1$ on this product is exactly the same rational family on the slice $R=1$, since $p(1)$ after scaling is $t^{-5w_p}p(t^{19})$. The marked Jacobian gives independent evaluations $a(1),c(1),y(1)$ and the affine target has these local coordinates there. Therefore this evaluation is dominant and generically finite. With this slice, $m$ is simply the degree of evaluation at 1 on the indicated threefold component. Changing the slice can change the degree.

### A finite bound for the weight-one slice

Fix a general point of the affine target, hence the four values at $T=1$. In each polynomial use the remaining Taylor coefficients of $(T-1)^j$ for $j>0$ as variables of weight $j$. This leaves 24 variables. The constant equation already holds. Each of the other 24 equations has weight at most its index $i=1,\ldots,24$, since the Taylor expansion of $T^5$ can only lower the weight. The points of the generic fibre on our component are isolated in this system. Indeed the component has generically full Jacobian and its intersections with other components do not dominate the target.

Replace each variable of weight $j$ by the $j$th power of a new variable. This finite flat substitution multiplies the length over an isolated point by the product of the weights, including multiplicities at zero. The resulting ordinary equations have degrees at most $1,\ldots,24$. The affine Bézout bound for isolated intersections gives
$$
 1\le m\le \frac{24!}{7!\,2!\,3!\,12!}=21\,416\,915\,520 .
$$
This is an upper bound for this choice of slice. There may be other components or intersections at infinity.

## 2. Why the product part vanishes

Resolve the rational map by smooth blowups
$$
 W_r=V\xrightarrow{b_r} W_{r-1}\longrightarrow\cdots\xrightarrow{b_1} W_0=W,\qquad
 b:V\to W,\qquad f:V\to Y.
$$
Take $f$ proper, agreeing with $\phi b$ where defined. Let $\xi$ be a primitive 19th root. The action $t\mapsto\xi t$ fixes $S,T$ and all five $X_i$, and sends $M_1$ to $\xi^{85}M_1=\xi^9 M_1$. The quotient rotation $\tau$ thus obtained has order 19. For instance it is induced on $X$ by rotating $z_0$ by $\xi^9$.

Every character in $H^3(X)^H$ is a multiple $j\alpha$ with no zero slot by the Fermat character decomposition. In particular $19\nmid j$ because the last slot 102 has order 19. More precisely the possible labels are the odd $j$ not divisible by 19, giving 54 lines. Hence $H^3(Y)^{\langle\tau\rangle}=0$.

The parameter rotation is homotopic to the identity on $W$. The graph pullback $b_*f^*$ intertwines the two actions, because it is given by the closure of the equivariant graph with multiplicity one. This assertion uses no lifted action on the chosen resolution. Consequently
$$
\boxed{b_*f^*=0:H^3(Y)\longrightarrow H^3(W).}
$$
In particular neither the $H^3(S)$ term nor the $H^1(S)\otimes H^2(\mathbf P^1)$ term contributes. This argument avoids restricting a rational graph to a possibly indeterminate section.

## 3. The scalar and the sign

For each connected smooth curve centre $C_i\subset W_{i-1}$ write $j_i:E_i\hookrightarrow W_i$ for its exceptional divisor, $\pi_i:E_i\to C_i$ for the projective bundle, and $r_i:V\to W_i$ for the remaining blowups. Use the correspondences
$$
 e_i=r_i^*(j_i)_*\pi_i^*:H^1(C_i)(-1)\to H^3(V),\qquad
 e_i^t=(\pi_i)_* j_i^*(r_i)_* .
$$
The use of the full later pullback matters when further centres meet the exceptional divisor. Point centres make no contribution in degree three, and blowup of a Cartier divisor is an isomorphism. Transposes refer to the ordinary cup-product pairings in the displayed order. The degree shifts are even.

The self-intersection formula and the normal bundle $\mathcal O_{E_i}(-1)$ give
$$
 e_i^t e_i=(\pi_i)_*\big(c_1(\mathcal O_{E_i}(-1))\,\pi_i^*(-)\big)=-I .
$$
Here $(r_i)_*r_i^*=I$ by birationality. At the step introducing $E_i$, $ (b_i)_*(j_i)_*\pi_i^*=0$ since $(\pi_i)_*\pi_i^*=0$. This gives orthogonality to all earlier summands. The blowup decomposition therefore reads
$$
 I_{H^3(V)}=b^*b_*-\sum_i e_i e_i^t .
$$
Put $\Phi_i=f_*e_i$. The degree formula $f_*f^*=mI$ and §2 now give
$$
\boxed{\sum_i\Phi_i\Phi_i^t=-mI_{H^3(Y)}.}
$$
The negative sign is the degree of the exceptional normal line on its ruling.

## 4. Integral correspondences on the Fermat threefold

The finite quotient can ramify. To avoid assuming flatness, let $\Gamma\subset V\times X$ be the closure of the **full** fibre product over the coordinate torus of $Y$, with fundamental multiplicities. It defines an integral correspondence of codimension three. Write $G=\Gamma_*$ on $H^3$ and put
$$
 \Psi_i=G e_i:H^1(C_i)(-1)\to H^3(X).
$$
These are compositions of integral algebraic correspondences between smooth projective varieties. For the exceptional maps use the incidence $(\pi_i,j_i)_*[E_i]$ and the transposed graph of $r_i$. No choice of a single sheet of the quotient is made.

The image of $G$ is $H$-invariant. Pushing the cycle forward by $1\times p$ gives $D$ times the graph of $f$, by the degree on the torus and proper closure. Equivalently, pairing with pullbacks of classes from $Y$ gives $p_*G=D f_*$. As $p_*p^*=DI$ and $p^*$ realizes exactly the invariant part, this implies $G=p^*f_*$ over $\mathbf Q$. Its transpose is $G^t=f^*p_*$. Thus
$$
\boxed{\sum_i \Psi_i\Psi_i^t=-m\, p^*p_*=-m\sum_{h\in H}h_*\quad\text{on }H^3(X).}
$$
For the last equality both operators are $D$ times the invariant projector, by averaging and orthogonality. The identity holds on integral cohomology because both outer expressions are integral and $H^3(X,\mathbf Z)$ is torsion free. Indeed $H_2(X,\mathbf Z)=\mathbf Z$ by integral weak Lefschetz, so the universal coefficient theorem gives the assertion. No torsion assertion on $Y$ is required. On $H$-invariants the scalar is $-mD$. In particular a right inverse to the sum of the curve maps there is the tuple $(-\Psi_i^t/(mD))_i$.

One can isolate the 36 unit labels integrally up to a scalar. Let $g_0$ rotate the first Fermat coordinate by $\zeta_d$ and put
$$
 R=I-(g_0^{38})_*,\qquad
 \widehat\Psi_i=R\Psi_i .
$$
The operator $RR^t=2I-(g_0^{38})_*-(g_0^{76})_*$ acts by 3 when $3\nmid j$ and by 0 otherwise on the labels $j\alpha$, for either choice of pullback or pushforward labels. Among the 54 surviving labels this picks exactly the units. Consequently, with $P_{U\alpha}$ the rational orbit projector,
$$
\boxed{\sum_i \widehat\Psi_i\widehat\Psi_i^t=-3mD\,P_{U\alpha}
\quad\text{on }H^3(X).}
$$
The left side is integral. This gives a denominator-cleared projector on cohomology, with no assertion that $3mD$ is minimal.

The construction takes as input a resolution of the stated rational map. It specifies which curves and which multiplicities to use for any such resolution. It does not enumerate those curves, compute their Jacobians, exhibit a mixed divisor, or claim equalities modulo rational equivalence from the cohomological identities.
