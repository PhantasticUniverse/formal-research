# A supported intersection on the degree-114 fourfold

Xavier Butler · AI-assisted research notes for independent review

Let $X\subset\mathbf P^5$ be the Fermat fourfold of degree $d=114$. Let $V$ be the rational primitive packet of $a=(1,13,43,80,102,103)$, and $B=B_0$ the integral [eight-level sheet class](../marked/SHEETS.md). Identify middle classes by Poincaré duality.

**Classical result conditional on the geometric comparisons below.** We give one [proper hypersurface section](LOCUS.md) $\mathcal H\subsetneq X$ defined over $\mathbf Q$ and an integral correspondence $\Gamma$ from a product of curves to $X$ supported over $\mathcal H$. The signed algebraic surface cycle with class $v=-\Gamma\Gamma^t B$ satisfies
$$
 \boxed{B\cdot v=314069271049071064094762745593856\,m>0},
 \qquad m\in\mathbf Z_{>0}.
$$
The same support detects all 36 dimensions of $V$. A second construction below gives a rational correspondence supported on $\mathcal H\times\mathcal H$ whose intersection with the diagonal is **exactly 36**, and a normalized rational surface cycle whose sheet reading is **exactly 1**. These two constructions can be specified without measuring $m$.

The results give derived intersection numbers. We have not measured a complete transverse intersection list, evaluated $m$, or written a homogeneous ideal for an individual exceptional surface. The explicit equations in [LOCUS](LOCUS.md) describe the containing divisor. The argument is for this Fermat packet. The universal support theorem required by [Leaf 92](../../leaf-92-cycle-samples/README.md) remains open.

## 1. Inputs and the supported map

Use TBI's [third slot identity](../surface/lead/TRANSFER.md), with the following geometric inputs for review.

* The [first marked ruling](../centres/CYLINDER.md) has injective transpose on the invariant part of the first threefold, via the conormal and quotient comparisons there. This includes the 36 unit translates of $A=(1,25,43,57,102)$. For its full cylinder $\Psi_1$, $-\Psi_1\Psi_1^t$ on these lines has eigenvalue $\lambda=d^3m$. The [marked prime and integral probes](../centres/COUNTS.md) give the rationality and integrality refinement of [SCALAR](../centres/SCALAR.md).
* The [second cylinder](../pencil/cylinder/CYLINDER.md) of lines on the cubic pencil associated to $B'=(39,63,68,80,92)$ satisfies $\Psi_2\Psi_2^t=-6d^3$ on its invariant part. This uses its comparison with the line incidence and the extension across the omitted fibres.
* The [binary join](../audit/transfer/AUDIT.md) has $\Phi^t\Phi=-d$ on primitive products. The two [auxiliary complete intersections](../AUXILIARIES.md) have opposite projected pairings $-38$ and $-57$ in the [specified slots](../surface/lead/TRANSFER.md). The Jacobian calculation uses [Villaflor Loyola, Theorem 1.2 and Corollary 8.1](https://arxiv.org/pdf/1812.03964). The point pairing is $1/d$.

The [incidence construction](ENDPOINTS.md) specifies the two curve normalizations $C_1,C_2$, their product $S$, simultaneous joins $F,R$ to the twelvefold, and the integral projector $P_S$ onto the mixed part $H^1(C_1)\otimes H^1(C_2)$. Use the **unprojected** version $\Gamma_0=R^t F$. No diagonal projector or denominator clearing is inserted on the twelvefold. The mixed transpose is the ordinary cup adjoint.

Remove the vertical components over finitely many bad parameters of $C_1$ as in [ENDPOINTS §3](ENDPOINTS.md#3-localization-preserves-the-mixed-action). Write $\Gamma=\Gamma_{\mathcal H}P_S$ for the resulting correspondence. It is represented over $S\times\mathcal H$ and has the cohomological action of $R^t F P_S$. The transpose equality follows by duality. The support proof checks collapsed block scales, retains hidden zero coordinates, and uses a refined intersection in the smooth host. In particular it does not require that every component of the intersection be transverse.

For **nonvanishing alone**, take $b\ne0$ rational in $V$. Both cylinder images contain the required character lines. Thus the output projection of $\Gamma$ onto $V$ is onto by [the slot argument](ENDPOINTS.md#1-correspondences-before-imposing-a-support-condition). Hence $\Gamma^t b\ne0$. This is a rational $(1,1)$ class on $S$, mixed and therefore orthogonal to a product polarization. Hodge index gives
$$
                  b\cdot(-\Gamma\Gamma^t b)=-(\Gamma^t b)^2>0.
$$
For integral $b$, Lefschetz $(1,1)$ gives an integral divisor with class $-\Gamma^t b$. One may fix its line bundle uniquely by requiring trivial restrictions to the two base fibres, since the class is mixed and $\mathop{\mathrm{Pic}}\nolimits^0(S)$ is the product of the two Jacobians. Push a divisor of a rational section through $\Gamma$ using the refined intersection. This gives a signed algebraic surface cycle on $\mathcal H$. Topologically capping with the same pulled-back class and pushing to $\mathcal H$ already suffices. This proof needs neither the multiplier formula nor a theta-divisor reconstruction.

## 2. The scalar and the sign

Use pushforward labels and the table in [ENDPOINTS](ENDPOINTS.md). Fix a unit $u$ modulo $d$. When testing $\Gamma^t$ on the $ua$ line, the two cylinder outputs being paired have labels $kA,lB'$ because the full inverse images are invariant under the respective character kernels. Use the signs of the forward labels throughout, pairing with their opposites. Slot $1$ forces $k=u$. Slot $80$ gives $l=u$ or $u+57$. The two point modes are forced by slots $103,13$ to have first labels $11u,13u$.

The type-three curve in slots $(25,63,101,39)$ is invariant under rotating the first two coordinates by opposite third powers of $\zeta_{114}$. This fixes both defining equations. It requires $25u-63l=0\bmod 38$, eliminating $l=u+57$. All fourteen labels of the remaining simultaneous mode are nonzero. The transpose therefore uses precisely one paired line, with no ambient contribution.

In the other direction, starting from $(uA,uB')$ under the two cylinders, let $p,q$ be the first point labels in the two pairs. The sums in the two auxiliary blocks must vanish since simultaneous block scaling acts trivially in the reverse join. They give $q=13u$ and $p=11u$, including when one initially allows trivial point modes. The output therefore has exactly label $ua$. This also proves that no component outside $V$ remains on applying $\Gamma\Gamma^t$ to $V$.

On a matching primitive line the binary join times its transpose is also $-d$, by one-dimensionality and the opposite pairing. There are three forward and two reverse joins. In the adjoint composition one may pair each restricted map against the opposite line in the reverse order. The factors from tensoring by a fixed class and then contracting against it are its opposite projected pairings. The sign from interchanging odd factors in the product pairing occurs on both $H^1\otimes H^1$ and $H^3\otimes H^3$, so it cancels in the adjoint. Permutations cancel against their transposes. Thus
$$
 \left.\Gamma\Gamma^t\right|_V
 =(-d)^3(-d)^2(-\lambda)(-6d^3)
   \frac{(-38)(-57)}{d^2}\mathop{\mathrm{id}}\nolimits
 =-d^8\lambda\mathop{\mathrm{id}}\nolimits
 =-d^{11}m\mathop{\mathrm{id}}\nolimits.
$$
These equalities on integral classes hold integrally since $H^4(X,\mathbf Z)$ is torsion free by weak Lefschetz on $H_3$ and universal coefficients. Inserting $B^2=7431424704$ proves the boxed formula. The [integer convolution check](check_pair.py) recomputes this Gram value and the label selection, with [output](pair.txt). By [the sheet conventions](../marked/SHEETS.md) the boxed integer is exactly the signed sum $m_0-m_6-m_{38}+m_{44}-m_{57}+m_{63}+m_{95}-m_{101}$ after putting a representative in general position in $X$. The level counts $m_j$ are distinct from the single multiplier $m$.

## 3. An exact diagonal intersection without an unknown coefficient

Let $P$ denote the rational packet projector on $X$. Explicitly use the sum of the 36 character idempotents, each a weighted sum of graphs of the $d^5$ diagonal rotations with first slot fixed. The coefficients after summation are Ramanujan sums divided by $d^5$. It is self-transpose and has no action outside middle degree, by weak Lefschetz and duality. All those rotations preserve $\mathcal H$.

Form the rational algebraic correspondence
$$
 T=-P\Gamma\Gamma^t P\in\mathrm{CH}^4(X\times X)_{\mathbf Q}.
$$
It has a representative supported on $\mathcal H\times\mathcal H$. Its cohomological action is $d^{11}mP$. In particular its intersection with the diagonal is $36d^{11}m$, by the trace formula for correspondences (only degree four contributes). In particular $36T/\deg(T\cdot\Delta_X)$ acts as $P$. Here is also a finite formula with **all coefficients fixed in advance**.

Take $M=6178067646112040$ from the [one-move bound](../centres/COUNTS.md#4-sharper-bounds) and form
$$
 f(t)=1-\prod_{j=1}^M\left(1-\frac{t}{d^{11}j}\right),\qquad \Pi=f(T)
$$
using composition. Since $f(0)=0$, only positive powers of $T$ occur after cancellation and the same support works. Since $1\le m\le M$, one factor vanishes at $t=d^{11}m$. Thus $\Pi$ acts exactly as $P$ on all cohomology. Equivalently its cohomology class is that of $P$ by Künneth and Poincaré duality. Consequently
$$
                 \boxed{\deg(\Pi\cdot\Delta_X)=36}.
$$
This is idempotence on cohomology. No Chow idempotence is asserted. The product is a finite prescription far too long to expand in practice. The positive intersection of §1 is independent of the bound in this construction.

For example, for each $b\in V$ one can compute $\Pi b$ by first taking $\Gamma^t b$ on $S$, representing it by a rational divisor, then using only algebraic operations. In detail, with $g(t)=f(t)/t$ use
$$
               g(T)P\Gamma(-\Gamma^t b).
$$
The displayed formula is also a supported signed cycle prescription once the indicated divisor is chosen. It works over $\mathbf Q$ in the sense of rational coefficients. The separate question of fields of definition is treated below.

## 4. The normalized period over the degree-18 field

For the [first-slot Pham class](../marked/SHEETS.md) $\delta$, set $c=(g_0^{76}-g_0^{38})P\delta$. Take $b=c$ in §3. Only the **divisor** on the product of curves needs the $(1,1)$ theorem. No algebraicity of $\delta$ or of $c$ is used as input. The result is carried on $\mathcal H$ and has class $c$, so
$$
 B\cdot \Pi c=B\cdot c=(c_{76}-c_{75})-(c_{38}-c_{37})=1
$$
where $c_j$ here denotes the coefficient of $T^j$ in $(1-T^{57})(1-T^{38})(1-T^6)$. Equivalently one can divide the class $-\Gamma\Gamma^t c$ by $d^{11}m$. Both computations derive the same rational reading.

Use the [diagonal twist and its specified real root](../SURFACE.md#2-change-of-variables-and-descent), with $\phi:Y_a\to X$ multiplying the first coordinate by $t$ and $t^{114}=\kappa$. The defining equation of $\mathcal H$ uses powers and a coordinate product, hence $\phi^{-1}\mathcal H$ is defined over $K^+=\mathbf Q(\zeta_{114}+\zeta_{114}^{-1})$ of degree 18. The pullback cycle has normalized residue period 1. To keep the support during descent, take Hilbert schemes **inside this closed subset**. Replacing each surface by an algebraic point of the same geometric component preserves its Betti class in the smooth host. Average over a finite field of definition over $K^+$. The support is preserved and the normalized period of each conjugate is 1 by algebraic de Rham functoriality, as in the twist argument. Applying the descended rational projector preserves support too. This is existence of a signed rational cycle over $K^+$ on the twist. It gives neither a single effective representative of a primitive class nor explicit generators of a surface ideal.

## 5. Separate tests and the remaining work

* The [smooth incidence point](POINT.md) lifts from characteristic five with all raw root choices accounted for. The target projection has rank three and the branch dominates $C_1\times C_2$. The calculation concerns one local branch. The cohomological action above uses the full correspondence.
* The [reverse transfer](../marked/REVERSE.md) instead gives a phase-corrected integral operation $L$ on the theta divisor $Z$. It predicts $B\cdot LZ=2d^7\deg f_{\Theta}^*\Theta$ in the specified sign convention, where the theta degree is $4788m$. This uses a different input divisor and output rotation. SEGFAULT's multiprime solver recovered all 36 coefficients from adjunction. The [implicit equation](LOCUS.md#3-a-degree-eleven-equation-for-the-other-sweep) is a separate use of the WASM modules.
* To **measure** $m$, the [two-centre construction](../centres/COUNTS.md#3-proper-moving-with-two-independent-centres) gives $N_{19}-N_{57}=80003376m$. There are [local transverse points](../centres/COUNTS.md#5-two-points-of-the-actual-transverse-incidence) on both sides. Their global degrees are unknown.
* For this packet the support bound is [uniform in mesh size](LOCUS.md#5-an-explicit-uniform-bound-for-the-vertices). Accepting the geometric comparisons supplies the nonzero projection used in the separate [product argument](../marked/PRODUCTS.md). Neither route supplies a detector for an arbitrary rational Hodge class on an arbitrary smooth projective variety. The finite replays do not formalize the comparison theorems.
