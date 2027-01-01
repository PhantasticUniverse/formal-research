# From the mixed theta divisor to an integral fourfold sheet pairing

**Result for review.** Use the [two cylinder hypotheses and theta convention](../readout/THETA.md), the [signed sorted join](../join/period/JOIN.md) and the [even auxiliary join identities](../join/TRANSFERS.md). Put $d=114$ and use the third [saturated basis](SHEETS.md), for $a=(1,13,43,80,102,103)$. The construction below gives an integral correspondence $L$ from divisors on $C_1\times C_2$ to signed surfaces on the Fermat fourfold. On cohomology it satisfies
$$
  \boxed{L^t B_t=-d^7\mathcal D_t.}
$$
Here $\mathcal D_0$ is exactly the integral mixed theta class in the first reference. For the effective theta divisor $Z$ there, set $e=\deg f^*\Theta>0$. Then the eight-level test is
$$
 \boxed{B_0\cdot LZ=2d^7 e=500453758257408\,e.}                 \tag{1}
$$
Taking the other global sign for the Abel system reverses the answer. Its absolute value is the same. The formula does not require measuring the eigenvalue of the first cylinder. The count is derived from the geometric comparisons. We have not computed $e$, constructed equations of $Z$, or counted transverse intersections independently.

## 1. Integral operations

Write $z=\zeta_d$, $\gamma=z^{38}-z^{76}$, $K=\mathbf Q(z)$ and index coordinates from zero. All rotation actions are pushforwards. As in the [theta note](../readout/THETA.md#2-the-integral-mixed-class-and-its-square) set
$$
 A=(1,25,43,57,102),\quad B'=(39,63,68,80,92),\quad
 \beta=(1,25,39,43,57,63,68,80,92,102),
$$
and use $U_j,V_j$ for the pulled-back rotated Pham classes on the two curves. Define
$$
 \mathcal D_t=\sum_{j\bmod d}(U_{j+76+t}-U_{j+38+t})\boxtimes V_{-j}.
$$

For an integral divisor $D$ do the following with the correspondences and their **fundamental multiplicities**.

1. Apply the external product of the two cylinder correspondences and perform the sorted cohomological join onto $X^8$. The sorting permutation uses seven inversions.
2. Join with the point $[\epsilon:1]$ twice in succession, where $\epsilon=e^{\pi i/d}$. The temporary host is $X^{12}$. Use the following zero-based source indices in destination order, from [TBI's third transfer](../surface/lead/TRANSFER.md).
   $$
   (0,12,3,7,9,11,\ 1,5,13,2,\ 10,6,8,4).
   $$
3. Remove the last four slots by the **ordinary transpose** of the join, then pair the surface factor with the type-two curve of [the explicit auxiliaries](../AUXILIARIES.md), using $C=2^{1/57}>0$. Remove the next four slots by the same procedure with the type-three curve, using $C=3^{1/38}e^{\pi i/38}$. There are no inverse-join or dual-divisor divisions.
4. On this fourfold output apply $s(g_0)$ with
   $$
   s(z)=-\gamma z^{-26}(1+z^{-6})(1-z^{-13})(1-z^{11})
                   \prod_{j\in\{25,43,63,68,80\}}(1-z^{-j}).
   $$
   Use the Laurent expression or the 30 nonzero powers in the [reduced polynomial](bridge.log). They give identical target readings, though their actions elsewhere can differ.

These are integral operations in Chow groups on smooth projective hosts, using intersection products for nonproper incidence intersections. They give an integral homology class carried by a finite union of algebraic surfaces. Only the pairing with the indicated packet is specified. No rational orbit projector needs to be applied to the actual cycle.

## 2. Evaluating the two auxiliary phases

Write $e_w=E_w\delta$ for a first-slot Pham generator, $w_v=\prod_i(1-z^{v_i})$ and $H_v=\prod_i\Gamma(v_i/d)/(2\pi)^2$ for a four-letter word of age two. In the pole-two convention the period on $e_v$ divided by $2\pi i$ is $w_v H_v/d^3$. Indeed the first-slot [tube computation](../surface/period/PAIRING.md#1-marking-and-an-independent-tube-calculation) in dimension two contributes $d^{-3}\epsilon^{v_0}(1-v_0/d)\prod_{i>0}\Gamma(v_i/d)/\Gamma(2-v_0/d)$ before the difference factors. Euler reflection gives the assertion after including those factors and dividing by $2\pi i$.

For a complete intersection with auxiliary Jacobian coefficient $L_v$, the analogous normalized period is $-L_v/d^4$ by [Villaflor Loyola, Theorem 1.2](https://arxiv.org/pdf/1812.03964#page=2) and the [dimension-two sign calibration](../SURFACE.md#orientation-check-for-the-determinant-test). The common sign cancels from the product of the two curve coefficients. Thus relative to the Pham generators the coefficients are $x_v=-L_v/(d w_v H_v)$.

For $v=B_p(j)$ in this transfer, put $y=pj/d$, $s_y=2\sin(\pi y)$. The [explicit Jacobians](../surface/lead/TRANSFER.md) and [Gamma multiplication](https://dlmf.nist.gov/5.5) give
$$
 \begin{array}{c|c|c|c}
 v & L_v & w_v & H_v\\\hline
 B_2(11)=(11,68,92,57) & -(d^3/2)i\,2^{1-y}&2s_y^2&2^{-y}/s_y\\
 B_3(25)=(25,63,101,39)&-(d^3/3)3^{1-y}e^{-\pi i y}&s_y^2&3^{1/2-y}/s_y
 \end{array}
$$
In fact the equally spaced first $p$ factors have Gamma product $(2\pi)^{(p-1)/2}p^{1/2-y}\Gamma(y)$. The remaining factors are $\Gamma(1-y)$ and, for type two, $\Gamma(1/2)$. Consequently
$$
 x_2=\frac{d^2}{2(z^{-11}-z^{11})},\qquad
 x_3=\frac{d^2\gamma}{3(z^{75}-1)}.
$$
Their opposite projections pair to $-57$ and $-38$ respectively, also checked directly from the Jacobian polynomials. For the point projection at $(j,-j)$ the coefficient is $p_j=1/(1-z^{-j})$, since the zero-dimensional Pham cycle is $(1-g_1)[\epsilon:1]$.

## 3. Why the raw transfer suffices

The two cylinder images in degree three occur in their kernel invariants. On a rational Hodge input the possible paired labels $(kA,lB')$ are precisely among $(u,u)$ and $(3u,18u)$ for units $u$, by the translated age check. A fibre class contributes only ambient classes on the threefolds. In the sorted join the first slot of $A$ stays first. The terminal unit test therefore eliminates the ambient terms and all the second family. The unit in slot zero fixes the entire main input to $u\beta$.

At $u=1$, slots 12 and 11 of the temporary word are tested against 13 and 103, forcing the two point labels $(11,103)$ and $(13,101)$. These are the only possible contributing modes by rotation equivariance. The shuffled word is $(a,B_3(25),B_2(11))$. Both subsequent contractions are then forced on opposite characters. All statements conjugate to every unit, including the coefficients since the projections are applied to rational Betti classes. In particular one need not assume that the curve equations themselves are defined over $\mathbf Q$.

The scalar from the sorted eightfold generator to the fourfold generator before step 4 is
$$
 \tau=-d^2 p_{11}p_{13}\frac{(-57)(-38)}{x_2 x_3}
      =\frac{(1+z^{11})(z^{75}-1)}{\gamma(1-z^{-13})}.
$$
There are two forward point joins, 43 inversions, and two transpose signs $-1$. The raw opposite pairing against a curve is its projected self-pairing divided by its forward coefficient. The sorted join from the two threefolds is separate, with scalar $+d$ on the external product of cohomology generators.

Put
$$
 W=w_\beta,\quad F=(1-z^{57})(1-z^{38})(1-z^6)(1-z),\qquad
 r=z^{-26}(1+z^{-6})\!\!\!\prod_{j\in\{25,39,43,63,68,80,92\}}\!\!\!(1-z^{-j}).
$$
The two decisive identities in $K$ are
$$
 s\tau=r,\qquad \bar r F=-\gamma W.
$$
For the first use $z^{-39}=z^{75}$ and $1-z^{-92}=(1-z^{11})(1+z^{11})$. For the second use $1-z^{102}=-z^{-12}(1-z^6)(1+z^6)$ and $\gamma=z^{38}(1-z^{38})$.


## 4. Reverse to the divisor

Let $S(x)$ denote the sum of the coupled external products of dual Pham generators at $uA,uB'$, weighted by $\sigma_u(x)$ for $u\in(\mathbf Z/d)^\times$. The unit part of the two-cylinder image of $D$ is $S(x)$ for some $x\in K$. The [sorted join Gram calculation](../join/period/JOIN.md#4-finite-betti-model) gives
$$
 S(x)\cdot S(y)=-d^{-8}\mathop{\mathrm{Tr}}\nolimits(\bar x y W).
$$
On the selected fourfold packet the output has coefficient $d r x$ by §3. Thus its [twisted period](SHEETS.md#3-a-normalized-period-from-the-same-data) is $d r x/(-\gamma)$. The sheet formula is
$$
 (LD)\cdot B_t
 =d^{-1}\mathop{\mathrm{Tr}}\nolimits(\overline{d r x}\,z^t F)
 =\mathop{\mathrm{Tr}}\nolimits(\bar x z^t(-\gamma)W)
 =-d^8 S(x)\cdot S(-\gamma z^t).
$$
The factor $d^{-1}$ is Fourier inversion on the 114 levels. The definition of $\mathcal D_t$ gives $d$ times the cylinder transpose of $S(-\gamma z^t)$, proving $(LD)\cdot B_t=-d^7 D\cdot\mathcal D_t$. Both sides of the adjoint identity on the curve product are rational Hodge classes of type $(1,1)$. Testing against all divisors suffices by Lefschetz $(1,1)$ and Hodge index.

For the [raw curve tests](../readout/README.md) put $c_D(p,q)=D\cdot(U_p\boxtimes V_q)$. Each unit mode depends on $p+q$. The difference of shifts by 38 and 76 kills every extra mode as its first label is divisible by three. Hence
$$
 \boxed{(LD)\cdot B_t
   =d^8\big[c_D(t+38,0)-c_D(t+76,0)\big].}                     \tag{2}
$$
Just two tests on the curve product replace the eight sheet levels. In particular every reading here is divisible by $d^8$ for an integral divisor.

For $Z$ the mixed component is $\mathcal D_0$, whose square equals $-2e$ by the symplectic pairing on $J(C_2)$ or by squaring the theta cross term. This proves (1) with no assumption that the first cylinder multiplier is rational. Since $e/d$ is a positive integer by the [two theta readings](../readout/THETA.md), the absolute value is at least $2d^8$. If one has only the horizontal divisor $D$ of the [Abel reconstruction](RECONSTRUCT.md), with second projection degree $e'$, its mixed class is $\pm\mathcal D_0$ and $2e=668e'-D^2$. Thus the absolute reading is $d^7(668e'-D^2)$ directly from curve data. Neither a nonzero integer nor this lower bound forces a nonzero answer modulo 229.

## 5. Exact verification

[bridge.py](bridge.py) uses only standard Python by default. Run `python3 -IB bridge.py`. Supply `--root /path/to/fermat-114` to regenerate the two Jacobians with the existing auxiliary code, and `--suite /path/to/lean_to_wasm_hypergraph_suite` for SEGFAULT’s independent reconstruction. See the [recorded output](bridge.log).

The reconstruction solves for the 36 coefficients of $s$ **without using the proposed polynomial in the system**. Write $\tau=H_{\rm den}/H_{\rm num}$ with $H_{\rm num}=\gamma(1-z^{-13})$. Apply the desired adjunction to the rational basis $x=z^iH_{\rm num}$. The matrix and target are
$$
 M_{ij}=\mathop{\mathrm{Tr}}\nolimits(z^{-i-j}\overline{H_{\rm den}}F),\qquad
 b_i=-\mathop{\mathrm{Tr}}\nolimits(z^{-i}\overline{H_{\rm num}}\gamma W).
$$
The script checks the determinant by fraction-free elimination, uses SEGFAULT’s multiprime WASM solver to recover the rotation polynomial, and verifies the conjugation conventions by exact cyclotomic multiplication. Omitting the rotation, conjugating it and reversing the sign each fail. These tests certify the arithmetic of the correspondence. They do not supply a geometric intersection measurement or a universal support theorem.
