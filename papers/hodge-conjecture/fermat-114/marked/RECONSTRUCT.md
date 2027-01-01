# Reconstructing the global divisor from a single marked fibre

Assume the global Jacobian comparison in [THETA](../readout/THETA.md), the matching of the 18 differential constants in [SCALES](./SCALES.md) up to one simultaneous sign, and the upper bound in [BOUND](../readout/BOUND.md). Under these assumptions there is a finite reconstruction by two linear systems. The input is the [Abel system](../readout/ABEL.md) at its specified divisor, with the smooth projective models of the two curves. The output is an effective horizontal divisor, with a separate prescription for any vertical fibres of the theta pullback.

Write $g_1=g(C_1)$ and $g=g(C_2)=334$. For any integer upper bound $E$ on $e=\deg f^*\Theta$, it suffices to know the $g$ local branches modulo $z^N$ for
$$
 \boxed{N=g_1+4E+1},\qquad z=\beta+1.
$$
Here $z$ is the uniformizer at the marked point $x_0$. Precision $N$ includes the constant term and ends with degree $N-1$. The current bound $E=149225040845385611666266849347072$ makes this a theoretical sufficient precision. The procedure has not been run at this scale.

## 1. What is being recovered

Work over $\overline{\mathbf Q}$ with the chosen complex marking. Let $p,r$ be the projections of $S=C_1\times C_2$ onto its first and second factors. Use $F=\{x_0\}\times C_2$ and $G=C_1\times\{y_0\}$ for the fibre classes. Let $W_0$ be the reduced nonspecial divisor of [ABEL](../readout/ABEL.md), $y_0$ off $W_0$, and $t=K_{C_2}-W_0-(g-2)y_0$. For $\epsilon\in\{1,-1\}$ let
$$
 Z_\epsilon=(\epsilon f+j_2+t)^*\Theta.
$$
Take the differential constants with the common sign corresponding to the Abel class $W_0-\epsilon f(x)$. Either choice gives a global construction under the assumptions. Interchanging them reverses the mixed class. Identification with a prescribed signed class requires fixing that sign.

Write $Z_\epsilon=D+p^*V$, with $V$ the full effective vertical part on the base and all components of $D$ dominating $C_1$. Keep any constant points in the moving divisor, since $C_1\times\{y\}$ is horizontal. In cohomology, with $\mathcal D$ as in [THETA §2](../readout/THETA.md#2-the-integral-mixed-class-and-its-square),
$$
 [Z_\epsilon]=eF+gG+\epsilon\mathcal D,\qquad
 [D]=e'F+gG+\epsilon\mathcal D,\qquad
 e'=D\cdot G=e-\deg V,\qquad 0\le e'\le e\le E.
$$
The lower bound follows by intersecting with a fibre over a general point of $C_2$. In particular
$$
 D^2=2ge'-2e
$$
since $\mathcal D^2=-2e$. One must use the **original** $e$ for the mixed square after removing vertical components.

The fibre at $x_0$ is exactly $W_0$, so $x_0$ lies outside $V$. The effective Cartier divisor $D$ has no vertical component, hence is finite flat of degree $g$ over $C_1$. Indeed it is proper with zero-dimensional fibres. Its local rings at closed points are Cohen–Macaulay of dimension one, so a local parameter from the base acts as a nonzerodivisor. Every component meets the initial fibre, which is reduced. Thus $D$ is reduced and is étale over a neighborhood of $x_0$. On the completion, its $g$ disjoint sections are precisely the formal solutions of the Abel equations by local invertibility. This is where the argument uses the **global** comparison. A solution to the differential equations for arbitrary constants need not be algebraic.

## 2. Two auxiliary linear systems

Put $W_1=W_0$. For $W_2$, use $s=6,7,8,9,10$ on the [line curve](../pencil/FORMS.md). At each value choose any root $q_s$ of its equation
$$
 q_s^{114}= -s\,D_{\rm pol}(s)^8/P(s)^9,
 \quad D_{\rm pol}(v)=-(2v+1)(v^2-2v-1),\quad P(v)=v^3+9v^2+6v+1.
$$
Take the points $(s,q_s\zeta^l)$ for $0\le l<n_{s-5}$, with $(n_1,\ldots,n_5)=(113,96,55,55,15)$. These are unramified fibres with all factors nonzero. The same successive Vandermonde eliminations as for $W_0$ apply at these five distinct values. In particular $W_1,W_2$ are disjoint, $h^0(W_i)=1$ and $h^1(W_i)=0$.

Set
$$
 L_i=\mathcal O_{C_2}(W_0+W_i),\qquad H_i=H^0(C_2,L_i),\qquad i=1,2.
$$
Each $L_i$ has degree $2g$ and $\dim H_i=g+1$. Evaluation at $W_0$ is surjective since $L_i(-W_0)=\mathcal O(W_i)$ is nonspecial. Define the kernel on $C_1$
$$
 K_i=\ker\left[H_i\otimes\mathcal O_{C_1}
       \longrightarrow p_*((r^*L_i)|_D)\right].
$$
The target is locally free of rank $g$ by finite flatness. Evaluation has full rank at $x_0$, hence generically. The kernel is a **line subbundle** even at rank jumps since the quotient by the kernel is torsion-free on the smooth base. At such jumps one should not identify its fibre with the whole kernel of the specialized matrix.

**Degree estimate.** For any line bundle $L$ of degree $m$ on $C_2$, the rank-$g$ pushforward of $(r^*L)|_D$ has degree
$$
 m e'-\tfrac12(D^2+D\cdot K_S)-g(1-g_1)
   =(m-2g+1)e'+e.
$$
This follows from the restriction sequence, surface Riemann–Roch and $K_S\equiv(2g_1-2)F+(2g-2)G$. The cokernel of evaluation is torsion, so the image has degree at most the degree of the target. Consequently
$$
 0\le -\deg K_i\le e'+e\le2E. \tag{1}
$$

## 3. Linear reconstruction and its stopping rule

Take $n=g_1+2E$ and any line bundle $A$ of degree $n$, for example $\mathcal O_{C_1}(nx_0)$. The following operations use only known curves, line bundles and the specified branch jets.

1. For each $i$, evaluate a basis of $H_i$ on all $g$ branches modulo $z^N$, using regular local frames of $L_i$ at the starting points. The resulting $g\times(g+1)$ matrix has a unit maximal minor by §2. Its free kernel over $\overline{\mathbf Q}[z]/(z^N)$ is the truncation of $K_i$ there. Choose a generator $k_i(z)$, for instance by signed maximal minors.
2. With a regular local frame of $A$, solve the homogeneous linear system
   $$
    s_i\wedge k_i(z)=0\pmod {z^N},\qquad
    s_i\in H^0(C_1,A)\otimes H_i.
   $$
   Take **any nonzero** solution for each $i$. Equivalently require the section to vanish on all the truncated branches, since the evaluation matrix has split full row rank there.
3. Restrict both sections to $C_2$ over $\overline{\mathbf Q}(C_1)$, forming their effective zero divisors in their respective line bundles. Take the common divisor with the minimum order at each closed point. Its scheme-theoretic closure in $S$ is $D$. In equations this means retaining the generic-fibre gcd, including points at infinity, and discarding vertical components on closure.

**Why the precision suffices.** By (1), $\deg(A\otimes K_i)\ge g_1$. Curve Riemann–Roch gives a nonzero global section of $A\otimes K_i$, so the system has a nonzero solution. Conversely, wedge a candidate $s_i$ with the actual inclusion $K_i\hookrightarrow H_i\otimes\mathcal O_{C_1}$. Each entry is a global section of $A\otimes K_i^\vee$ of degree at most $n+2E$. The congruence makes each entry vanish to order at least $N=n+2E+1$ at $x_0$. Hence they all vanish identically. Thus every nonzero solution generates the correct line over the function field. A solution may vanish at $x_0$ as a section of $A\otimes K_i$, which has no effect on this conclusion.

**Why two systems recover exactly $D$.** Near $x_0$ use local generators of the actual $K_i$. The corresponding sections vanish along $D$, and after dividing by its local equation the residual sections cut out exactly $W_i$ on the initial fibre. Their common zero locus is closed, and its projection to the base is closed by properness. Since $W_1,W_2$ are disjoint, the residual divisors have no common point on the generic fibre. Therefore the common divisor in step 3 is exactly $D$ there, with all multiplicities. Flatness gives the asserted closure. This argument uses primitive local generators near $x_0$ even if the chosen global sections vanish above that point.

## 4. Recovering the vertical fibres if desired

The mixed class is already that of $D$. In particular $e$ can be read from $D$ as $ge'-D^2/2$ even without computing the vertical part. For the full theta divisor there is also an algebraic recipe for $V$, requiring no new period data. Put $\mathcal L=\mathcal O_S(D)$. Then
$$
 V=\sum_{x\in C_1}\mathop{\mathrm{length}}\nolimits_x(R^1p_*\mathcal L)\,[x]. \tag{2}
$$
One can compute this torsion sheaf by evaluating after a sufficiently positive fixed twist on the second curve. The lengths include multiplicities, even over a point where the linear system jumps by more than one.

Here is a verification. The fibre class of $\mathcal L$ in $\mathop{\mathrm{Pic}}\nolimits^g(C_2)$ is $W_0-\epsilon f(x)$ near $x_0$ and hence everywhere by separatedness. The canonical section induces $\mathcal O_{C_1}\simeq p_*\mathcal L$. Indeed the latter is a torsion-free sheaf of rank one by nonspeciality at the start, and the section is never identically zero on a fibre. The sheaf $R^1p_*\mathcal L$ is torsion. Over $S$ with coordinates $(x,y)$ consider the family on a third variable $w\in C_2$ with bundle $\mathcal L(x,w)(-\{w=y\})$. Its degree is $g-1$. Its theta determinant cuts out $Z_\epsilon$, since its class is $W_0-\epsilon f(x)-y$, the canonical residual of the class used for $Z_\epsilon$. The involution $M\mapsto K_{C_2}\otimes M^{-1}$ preserves the reduced theta divisor by Riemann–Roch.

For clarity, the theta determinant in degree $g-1$ comes from twisting by a fixed effective divisor of degree at least $g$ and evaluating on that divisor. This gives a square matrix of vector bundles whose cokernel is the first higher direct image. On the Picard variety its determinant has support the irreducible locus $W_{g-1}$, with multiplicity one. To check the multiplicity, pull back along $y\mapsto W_0-y$. The exact sequence for subtracting $y$ and $h^1(W_0)=0$ give cokernel equal to the cokernel of the canonical section $\mathcal O_{C_2}\to\mathcal O_{C_2}(W_0)$, of length one at each point of $W_0$. The determinant construction commutes with base change because the positive twist kills $H^1$ on every fibre. Tensoring by a line from the parameter base does not affect its divisor.

Now subtract $w=y$ in the family above and push to $S$. Flat base change and the canonical section give the exact sequence
$$
 0\longrightarrow\mathcal O_S\longrightarrow\mathcal L
 \longrightarrow\mathcal T\longrightarrow p^*R^1p_*\mathcal L\longrightarrow0,
$$
where $\mathcal T$ is the first higher direct image of the degree-$(g-1)$ family. The first arrow cuts out $D$. At each generic point of a prime divisor of $S$, the order of the square determinant is the length of $\mathcal T$ over that discrete valuation ring. Additivity of lengths gives $Z_\epsilon=D+p^*V$ with (2). As a numerical check, surface Riemann–Roch gives $\chi(\mathcal L)=1-g_1+e'-e$, so the total length is $e-e'$.

## 5. Optional nonlinear variant

The inclusions $K_i\subset H_i\otimes\mathcal O_{C_1}$ give maps to the projective spaces of lines in $H_i$ of degree at most $2E$. Two such maps with identical jets modulo $z^{4E+1}$ coincide by wedging their tautological inclusions, since the resulting entries have degree at most $4E$. For recovery at this smaller precision, allow an unknown effective divisor $P$ of degree $2E$ on $C_1$ and replace $A$ in step 2 by $\mathcal O(P)$. A solution exists by padding a hyperplane pullback of the true map to degree $2E$. The same wedge argument certifies every nonzero solution. This is a finite algebraic search over a symmetric power. To handle jumps of $h^0$, first twist by a fixed sufficiently positive divisor away from $x_0$, then impose vanishing along the added divisor by evaluation. The fixed-$A$ procedure in §3 has the advantage of requiring only linear solves once the jets and curve spaces are available.

The precision bounds are conditional on the specified global comparisons. They do not verify those comparisons by interpolation, determine the common sign, or give an independent period measurement on a transferred surface.
