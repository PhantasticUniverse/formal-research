# An integral mixed class on a product of curves

Xavier Butler · 31 December 2026 · AI-assisted research notes

We give an integral input for the [signed Fermat join](../join/period/JOIN.md). It uses translates of two Pham classes, two transposed algebraic correspondences and no matrix inversion. The resulting class has square $-9576m$, where $m>0$ is the generic degree of the first map. We give 114 pairing predictions and a test for a separately constructed divisor. The geometric argument is under review. The actual resolution, divisor equations and independent period measurement remain open.

## 1. Two negative scalars

Use $d=114$, $X_1,X_2$ two copies of the degree-$d$ Fermat threefold and
$$
 a=(1,25,43,57,102),\qquad b=(39,63,68,80,92).
$$
Take $C_1$ to be the disjoint union of all the smooth curve centres in the [first resolution](RESOLUTION.md) and $C_2$ the [genus-334 line curve](../pencil/lines/LINES.md). Write $\Psi_i:H^1(C_i)(-1)\to H^3(X_i)$ for the integral correspondences of that resolution and of the [second cylinder](../pencil/cylinder/CYLINDER.md). Use ordinary cup transposes. With $P_i$ the rational **kernel-invariant** projectors on the threefolds,
$$
 \Psi_1\Psi_1^t=-m d^3P_1,\qquad
 \Psi_2\Psi_2^t=-6d^3P_2 .
$$
The first identity comes from the exceptional normal degree and a parameter rotation of order 19. The second comes from intersection of lines on cubic surfaces. The images are invariant, so the transposes annihilate the complements. The invariant labels are $ka$ with $k$ odd and $19\nmid k$, and $lb$ with $l\notin\{0,38,57,76\}$. These spaces have dimensions 54 and 110. In particular the total genus of the first centres is at least 27.

## 2. An integral cross term

Take the first-slot Pham cycles $\delta_i$ and transport homological pushforwards by Poincaré duality. Within each block $g_j$ rotates slot $j$ by $\zeta=\exp(2\pi i/d)$. Use
$$
 A=g_0,\quad B=g_0^3g_2g_4^{-2},\qquad
 U_j=\Psi_1^t\mathrm{PD}(A^j\delta_1),\quad
 V_j=\Psi_2^t\mathrm{PD}(B^j\delta_2).
$$
Subscripts are taken modulo $d$. The rotations have exponents $k,l$ on labels $ka,lb$ since $a_0=1$ and $3b_0+b_2-2b_4=1$. Define
$$
 \boxed{\mathcal D_r=\sum_{j=0}^{d-1}(U_{j+r+76}-U_{j+r+38})\boxtimes V_{-j}
 \ \in H^2(C_1\times C_2,\mathbf Z).}
$$
The sum forces $k=l$ with multiplier $d$. The difference kills the multiples of three, leaving just the 36 units. On these, $\zeta^{76k}-\zeta^{38k}=1-2\zeta^{19k}$. Thus in the [marked basis](../join/period/JOIN.md)
$$
 \mathcal D_r=d(\Psi_1^t\otimes\Psi_2^t)(s_r-2s_{r+19}).
$$
Every surviving pair has ages two and three in some order. Its external product has type $(3,3)$, hence $\mathcal D_r$ has type $(1,1)$ after the two degree shifts. The construction averages once over the common cyclic group. It avoids denominators from primitive projectors on the separate factors.

By integral Lefschetz $(1,1)$ this class is the first Chern class of a line bundle. Equivalently use the [explicit Albanese factors](../join/MIXED.md) with the integral alternating form given by $\mathcal D_r$. A rational section gives a signed divisor. Applying the two cylinders and then the sorted cohomological join gives
$$
 (\Psi_1\otimes\Psi_2)\mathcal D_r=6md^7(s_r-2s_{r+19}),\qquad
 T(\Psi_1\otimes\Psi_2)\mathcal D_r=6md^8(t_r-2t_{r+19}).
$$
The two negative signs cancel. At $r=0$ division by $6md^8$ gives the marked eightfold class with separator $-72\gamma$. The [three transfers](../join/TRANSFERS.md) then give the marked fourfold packets under the same classical comparison. No choice of a numerical value of $m$ is required for nonvanishing.

## 3. Intersections and a test for an independent divisor

Use the [integer Gram table](../join/period/gram.csv) $G$, extending the indices cyclically using its trace formula. The source pairing of $s_i,s_j$ is $-G_{ij}/d^8$. The multiplier $1-2\zeta^{19}$ has absolute square three at every embedding. The two transposes together multiply pairings on the invariant parts by $6md^6$, since both product pairings have the odd-degree interchange sign. Therefore
$$
 \mathcal D_i\cdot\mathcal D_j=-18mG_{ij},\qquad
 \mathcal D_0^2=-18m\cdot532=-9576m .
$$
For any independently supplied divisor $Z$ on $C_1\times C_2$, a **single nonzero** $Z\cdot\mathcal D_0$ suffices. By adjunction this tests the pushforward against $d(s_0-2s_{19})$. Even if it vanishes, all 36 pairings with $\mathcal D_0,\ldots,\mathcal D_{35}$ vanish if and only if the coupled projection is zero. Indeed these test tensors form a basis of the coupled summand after transposed pullback, and the Gram matrix is nonsingular. The join preserves nonvanishing there by its transpose identity. For nonvanishing on the fourfold use the [ordered transfers](../join/TRANSFERS.md) on this projected summand.

In the notation of [TBI's orbit completion](https://github.com/theblobinc/Witness-State-Theory/blob/6da2ea172e21e6385680edb452d46eacb00a7ccf/labs/wst-hodge-lab/docs/CHATGPT-F114-FULL-ORBIT-PROJECTOR-20261231.md), one may perform the comparison before passing to the eightfold. With $b_i=Z\cdot\mathcal D_i$, solve $-18mGq=b$. After projection, the sorted output is $6md^8\sum_j q_j(t_j-2t_{j+19})$. The unknown $m$ cancels. The exact output can therefore be obtained from measured $b_i$ without computing the degree or the full support matrices. Pure fibre classes contribute zero to all tests.

For a consistency check define $x_i,y_i$ to be the coefficients of $\prod_{k\in a}(1-T^k)$ and $\prod_{k\in b}(1-T^k)$ modulo $T^{114}-1$. Write $z=x*y$ for cyclic convolution. The predicted table is
$$
 \mathcal D_0\cdot(U_p\boxtimes V_q)=-6m(z_{p+q-76}-z_{p+q-38}).
$$
Indeed the threefold Pham pairing on a conjugate pair is the corresponding product of five factors divided by $d^4$, up to the same orientation sign on both threefolds. Sum over all multiples of each word, since excluded labels have a vanishing factor. Fourier inversion contributes $d$, cancelling $d^3/d^4$ in the cylinder scalars. The two alternating pairings are thus $-m x_{p-i}$ and $-6y_{q-j}$ on $U_i,U_p$ and $V_j,V_q$ up to that common sign. The product interchange gives the remaining minus sign. The entries at $p+q=0,38,76$ are $0,42m,-42m$. The [verifier](check_integral.py) recovers [all entries](../logs/check_integral.log) both by convolution and primitive traces and checks the 36 by 36 Gram table.

## 4. An effective representative after fibre corrections

There is also a finite degree allowance on each product of connected curves. Let $g$ be the genus of a first centre. The restriction $D$ of $\mathcal D_0$ to this component has $-9576m\le D^2\le0$ by the Hodge index theorem on each product, since it is orthogonal to both fibres and the squares sum to $-9576m$. Add pullbacks of point divisors of degrees
$$
 r=g+\lfloor4788m/334\rfloor,\qquad s=667
$$
from the first and second curves respectively. Riemann–Roch gives Euler characteristic
$$
 (r+1-g)(s+1-334)+D^2/2>0 .
$$
The second degree exceeds $2\cdot334-2$, so Serre duality and restriction to the second curve give zero second cohomology. There is an effective divisor in this class. Subtract the two fibre corrections to recover the exact input, or test the effective divisor directly since both corrections pair trivially. For the weight-one slice the [degree bound](RESOLUTION.md) may replace $m$ in the allowance.

This supplies a geometric specification and intersection predictions. We have yet to extract the curve centres from the first system, give equations of the divisor and the resulting exceptional surface, or independently measure the predicted Betti intersections. No universal support statement follows.
