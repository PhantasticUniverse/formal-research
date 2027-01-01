# A theta divisor for the single marked cylinder

**Claim for independent review.** Use the single marked curve of [CYLINDER.md](../centres/CYLINDER.md) and the genus-334 line curve. Under the two cylinder comparisons, one translated theta divisor on the second Jacobian gives an effective divisor $Z$ on their product. In the [raw intersection notation](README.md#3-two-raw-intersections-for-the-first-positive-test),
$$
 c(76,0)=-e/114,\qquad c(38,0)=e/114,\qquad e=\deg f^*\Theta>0 .
$$
This establishes a predicted nonzero difference with a fixed sign even without a numerical evaluation of the new cylinder scalar. The sorted signed join has nonzero separator. An algebraic trace construction in §6 gives a normalization to the exact marking. We do not have an independent measurement of either intersection or projective equations for the Jacobian homomorphism.

## 1. Cylinder input and the first scalar

Use [the earlier integral recipe](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/mixed/README.md) with the following change. Here $C_1$ is the **one** normalized marked coefficient curve called $C_0$ in [the cylinder proof](../centres/CYLINDER.md), $C_2$ is the [line curve](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/pencil/lines/LINES.md), and $X_i$ are the two degree-$d=114$ Fermat threefolds. Write $a=(1,25,43,57,102)$, $b=(39,63,68,80,92)$, $U=(\mathbf Z/d)^\times$, $\zeta=\exp(2\pi i/d)$, $K=\mathbf Q(\zeta)$ and $\sigma_u(\zeta)=\zeta^u$. Use ordinary cup transposes, with no extra polarization sign in the definition. We use these hypotheses on the integral correspondences $\Psi_i:H^1(C_i)(-1)\to H^3(X_i)$.

* The first image over $\mathbf Q$ equals the 54-dimensional kernel-invariant subspace of $X_1$ and $\Psi_1^t$ is injective there. This is the conclusion of the single-cylinder calculation using the **full** torus inverse image. In fact injectivity on just the unit packet suffices below if the image is invariant.
* The second image is kernel-invariant and $\Psi_2\Psi_2^t=-6d^3P_2$ for the kernel-invariant projector $P_2$, as in [the line-incidence calculation](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/pencil/cylinder/CYLINDER.md#4-why-the-compactification-does-not-alter-the-scalar). We only need this scalar on the unit packet.

Set $R=-\Psi_1\Psi_1^t$. This is a rational Hodge endomorphism on the first invariant space. A nonzero entry from $ka$ to $la$ forces equality of the ages at every simultaneous translate by $u\in U$. Indeed conjugate the entry formed with the two cyclotomic character projectors while fixing the underlying rational map. Each resulting nonzero entry must respect Hodge type. The 54 translated signatures are distinct by [the check](check_theta.py). Thus $R$ is diagonal, also between the primitive orbit $U$ and the other orbit $3U$. Since the character lines have dimension one over $K$ after scalar extension, rationality gives eigenvalues $\sigma_u(\lambda)$ on $ua$ for one $\lambda\in K$.

The sign is important. Use $Q_C(x,y)=\int_C x\smile y$ and $Q_X(x,y)=\int_X x\smile y$. The first is polarizing in degree one and the negative of the second is polarizing in primitive middle degree three. See [Robles, Hodge Theory, §1.3, Example 1.19](https://sites.math.duke.edu/~robles/21.02-ICERM.pdf#page=3) for the signs. Here $H^3(X)$ is primitive since $H^5(X)=0$ by weak Lefschetz and duality. For a nonzero eigenvector $v$ of type $(p,q)$ in the packet,
$$
 i^{p-q}(-Q_X)(Rv,\bar v)
       = i^{p-q}Q_C(\Psi_1^t v,\overline{\Psi_1^t v})>0.
$$
The exponent does not change when both Hodge indices decrease by one. Dividing by the positive norm of $v$ proves every eigenvalue positive. Thus $\lambda\in K^+$ is totally positive, and $\Psi_1\Psi_1^t$ has **negative** eigenvalues $-\sigma_u(\lambda)$. The value need not be a rational scalar. It is an algebraic integer since $R$ acts integrally on the free cohomology lattice. The earlier $md^3$ is the scalar for a different correspondence.

## 2. The integral mixed class and its square

Use pushforward labels and first-slot Pham cycles $\delta_i$ as in [the signed join](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/join/period/JOIN.md). Let $v_u,w_u$ be the Poincaré duals of the projected generators for $ua,ub$. Use $A=g_0$ on $X_1$, $B=g_0^3g_2g_4^{-2}$ on $X_2$. Their exponents at the chosen words are both one. Put
$$
 U_j=\Psi_1^t\mathrm{PD}(A^j\delta_1),\quad
 V_j=\Psi_2^t\mathrm{PD}(B^j\delta_2),\quad
 \mathcal D=\sum_{j=0}^{113}(U_{j+76}-U_{j+38})\boxtimes V_{-j}.
$$
All indices are cyclic. This integral class has zero restrictions to both fibres. The transposes kill the noninvariant characters by adjunction. Summing over $j$ forces equal labels and the difference removes multiples of three. Hence
$$
 S=\sum_{u\in U}\sigma_u(-\gamma)\,v_u\boxtimes w_u,\quad
 \gamma=\zeta^{38}-\zeta^{76},\qquad
 \mathcal D=d\,(\Psi_1^t\otimes\Psi_2^t)S .
$$
Here $\zeta^{76}-\zeta^{38}=1-2\zeta^{19}=-\gamma$. The paired ages are two and three, hence $\mathcal D$ has type $(1,1)$. Both transposes are injective on these packets, so $\mathcal D\ne0$. The forward mixed image is
$$
 M=(\Psi_1\otimes\Psi_2)\mathcal D
   =6d^4\sum_{u\in U}\sigma_u(-\gamma\lambda)\,v_u\boxtimes w_u .
$$
There is no extra sign in transposing this product of even shifts.

Write $W=\prod_{j\in(a,b)}(1-\zeta^j)$, retaining repeated letters, and $\mathop{\mathrm{Tr}}\nolimits=\mathop{\mathrm{Tr}}\nolimits_{K/\mathbf Q}$. The source pairing on opposite pairs of external products is $-\sigma_u(W)/d^8$, with the minus from the two odd degrees. The unit conjugates of $W$ are positive by the sine product, since the ten nonzero residues sum to $5d$. Thus
$$
              \mathcal D^2=d\, M\cdot S
              =-\frac{18}{d^3}\mathop{\mathrm{Tr}}\nolimits(\lambda W)<0,
$$
using $\gamma\bar\gamma=3$. We next realize the class by a specified effective divisor up to fibre classes.

## 3. Fixing the theta sign and the homomorphism

Choose base points $x_0,y_0$ on the two curves. Let $j_i:C_i\to J_i$ be the Abel maps $x\mapsto [x-x_0]$ and $y\mapsto[y-y_0]$. Write $\Lambda_i=H_1(C_i,\mathbf Z)=H_1(J_i,\mathbf Z)$ via these maps. Set $g=g(C_2)=334$, and let $\Theta=W_{g-1}\subset J_2$ be the image of $C_2^{(g-1)}$ based at $y_0$. We use [Milne, Jacobian Varieties, pp. 7–8](https://www.jmilne.org/math/xnotes/JVs.pdf#page=8) for the analytic identification, [Theorem 5.1(a)](https://www.jmilne.org/math/xnotes/JVs.pdf#page=16) for the symmetric powers and [Summary 6.11](https://www.jmilne.org/math/xnotes/JVs.pdf#page=24) for the canonical principal polarization.

Take a symplectic basis $a_i,b_i$ of $\Lambda_2$ with $a_i\cdot b_j=\delta_{ij}$ and dual classes $\alpha_i,\beta_i$ on $J_2$. Write $\theta=c_1(\mathcal O(\Theta))$. In this convention
$$
 \int_{C_2}j_2^*\alpha_i\smile j_2^*\beta_j=\delta_{ij},
 \qquad \theta=\sum_i\alpha_i\smile\beta_i .
$$
For a direct sign check, integrate a product of $2g-2$ distinct basis classes over $\Theta$ by pulling back to $C_2^{g-1}$ via addition and dividing by $(g-1)!$. Each class pulls back to the sum over factors. A nonzero contribution requires complete $\alpha_i,\beta_i$ pairs and in paired order gives one after division. The same calculation on $C_2^g\to J_2$ gives integral one on the full paired volume. This proves the displayed $\theta$ by duality. In particular $\deg j_2^*\Theta=g$. Write $E_2$ for the unimodular alternating form on $\Lambda_2$ evaluating $\theta$ on the corresponding oriented lattice parallelograms.

Define $T:\Lambda_1\to\Lambda_2$ by
$$
 E_2(Tx,y)=\langle\mathcal D,x\times y\rangle
     =\sum_{j=0}^{113}\langle U_{j+76}-U_{j+38},x\rangle
                         \langle V_{-j},y\rangle .
$$
This specifies every entry integrally. For column coordinates, if the right side is $x^\mathsf t B_0 y$ and $E_2$ has matrix $J=\bigoplus_i\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$, then $T=J B_0^\mathsf t$. The Abel maps identify first cohomology as Hodge structures. Type $(1,1)$ of the mixed term says the right side is unchanged under simultaneous application of the two complex structures on real homology. Since $E_2$ is also of type $(1,1)$ and nondegenerate, $T$ is complex linear there. Thus $T$ induces $F:J_1\to J_2$, algebraic by [Milne, Abelian Varieties, Theorem 2.9](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=20). Set $f=Fj_1$. Since $T\ne0$ and $j_1$ induces the homology identification, $f$ is nonconstant. Ampleness gives $e=\deg f^*\Theta>0$.

## 4. An effective prescription and the deciding intersections

Take a point $t\in J_2$ outside $\Theta$ and take the scheme-theoretic inverse image
$$
 Z=\{(x,y): f(x)+j_2(y)+t\in W_{333}\}.
$$
Equivalently require $h^0(C_2,\mathcal O(333 y_0)\otimes f(x)\otimes\mathcal O(y-y_0)\otimes t)>0$ with the theta divisor scheme structure. At $(x_0,y_0)$ the condition fails, so the theta section pulls back to a nonzero section on the integral surface and gives an effective Cartier divisor. Its restriction degree on a general second fibre is 334. Addition pulls each first-cohomology generator back to a sum. With $u_i=f^*\alpha_i$, $v_i'=f^*\beta_i$, the mixed component is therefore
$$
 \sum_i(u_i\boxtimes j_2^*\beta_i-v_i'\boxtimes j_2^*\alpha_i)=\mathcal D
$$
by the defining pairing of $T$. The **plus** in $f+j_2$ fixes this sign. Translation leaves the class unchanged. Hence
$$
 [Z]=e[x_0\times C_2]+334[C_1\times y_0]+\mathcal D .
$$
To obtain a signed divisor of exactly the desired class one may subtract those two fibres with these multiplicities. Squaring the mixed sum using the interchange sign for two degree-one classes gives
$$
 \mathcal D^2=-2\sum_i\int_{C_1}u_i\smile v_i'=-2e,\qquad
 e=\frac9{d^3}\mathop{\mathrm{Tr}}\nolimits(\lambda W).
$$
The first equality also proves strict negativity without using the Pham Gram formula.

For $c(p,q)=Z\cdot(U_p\boxtimes V_q)$ only the mixed component contributes. Adjunction and §2 give, with $s=p+q$,
$$
 c(p,q)=-\frac6{d^4}\mathop{\mathrm{Tr}}\nolimits((-\gamma)\lambda W\zeta^{-s}).
$$
Since $\lambda W$ is real and $\gamma$ imaginary this function is odd in $s$. Directly $\mathop{\mathrm{Tr}}\nolimits((-\gamma)\lambda W\zeta^{-38})=-\tfrac32\mathop{\mathrm{Tr}}\nolimits(\lambda W)$ by averaging with the conjugate. Thus
$$
 \boxed{ c(76,0)=-e/d,\quad c(38,0)=e/d,\quad
 d\,[c(76,0)-c(38,0)]=-2e=Z\cdot\mathcal D. }
$$
In particular $d\mid e$ and either raw test is nonzero for this particular $Z$. These are consequences of the construction, not independent observations. As a check, substituting $\lambda=md^3$ recovers $e=4788m$ and the values $-42m,42m$ of the earlier resolution model. The separate external products $U_p\boxtimes V_q$ are cohomological probes, with no claim that each is a divisor.

## 5. Signed join and separator

Apply the cylinders to the signed divisor in §4, or use the effective $Z$ and project to the primitive packets. On the sorted packet of the Fermat eightfold the [cohomological join](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/join/period/JOIN.md#3-reading-off-the-scalar) multiplies the marked coefficients by $+d$. Thus with $t_u'$ the individual dual Pham generator on the line $u\beta$ for the sorted word $\beta=(1,25,39,43,57,63,68,80,92,102)$, we get
$$
                    6d^5\sum_{u\in U}\sigma_u(-\gamma\lambda)\,t_u' .
$$
Even before removing $\lambda$ the signed separator is nonzero. Its values on the individual word profiles are $2\chi_3(u)$ and $\sigma_u(\gamma)=\chi_3(u)\gamma$. The value is therefore
$$
                         -12d^5\gamma\,\mathop{\mathrm{Tr}}\nolimits(\lambda)\ne0 .
$$
The [ordered transfers with their specified final rescalings](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/join/TRANSFERS.md) preserve those coefficients on each of the three marked fourfold packets. This uses their auxiliary normalizations. Equality of separators alone would not specify the Betti class.

## 6. An exact correction by algebraic intersections

One option is the [rotation normalizer](README.md#5-certified-normalization-and-an-optional-independent-check) if exact raw data become available. There is also a cycle-only formula requiring **no numerical Betti input** for its definition. Let $P$ be the rational projector onto the 36 unit lines in $X_1$, realized by summing character projectors over their conjugates. Its action is zero in other degrees since the other cohomology of $X_1$ is ambient and the characters are nontrivial.

For $j=1,\ldots,18$ form
$$
  p_j=-\tfrac12\deg\left(\Delta_{X_1}\cdot [R^j\circ P]\right)
      =\tfrac12 \mathop{\mathrm{Tr}}\nolimits(\lambda^j).
$$
The square brackets denote the algebraic correspondence, with compositions in rational Chow groups. Use intersection products even when the loci meet improperly. The diagonal degree is the alternating trace, as follows by expanding the diagonal in a homogeneous basis and its Poincaré dual basis with the graded interchange sign. Only degree three contributes, giving the minus. Counting the identical conjugates at $u$ and $-u$ explains the half.

Set $b_0=1$ and $b_k=-\sum_{j=1}^k b_{k-j}p_j/k$ for $1\le k\le18$. By Newton's identities
$$
 t^{18}+b_1t^{17}+\cdots+b_{18}
  =\prod_{u\in U/\{\pm1\}}(t-\sigma_u\lambda).
$$
In particular $b_{18}=N_{K^+/\mathbf Q}(\lambda)>0$ even if some conjugates repeat. On the unit packet
$$
 J(R)=-\sum_{k=0}^{17} b_k R^{17-k},\qquad J(R)R=b_{18}I.
$$
Apply this correspondence on the first threefold factor of $M$ **before** the sorted join. Its sorted output is the exact marked class multiplied by the positive rational $6d^5 b_{18}$. Dividing by this factor recovers the marked class, including the separator $-72\gamma$. All operations specifying the multiplier are degrees and rational arithmetic on algebraic correspondences. This is an identity of cohomological actions, with no assertion that the polynomial annihilates the Chow motive. It avoids identifying a single unknown eigenvalue with the degree of the old resolution.

## 7. Field, checks and remaining work

Fix the embedding of the algebraic marked point in [CURVES.md §4](../centres/CURVES.md#4-a-smooth-mark-and-an-actual-swept-surface). The component through the smooth germ, its normalization, the line curve, and the correspondence closures can all be taken over $\overline{\mathbf Q}$. Choose algebraic base points. The homomorphism $F$ descends from $\mathbf C$ to $\overline{\mathbf Q}$. For completeness, spread $F$ and the homomorphism identities over a connected smooth finite-type $\overline{\mathbf Q}$ base by shrinking an integral model. The geometric base is connected, and on its complex points the homology map between the two constant tori is locally constant by homotopy. It is therefore constant. A torus homomorphism is determined by its homology map, so specialization at an algebraic point recovers $F$. One can then choose an algebraic point outside $\Theta$ for $t$. The data involve only finitely many coefficients and so have a common number field of definition. Neither descent to the specific degree-18 real field nor an effective description of this common field follows. The real eigenvalue field and the field of definition of the divisor serve different purposes.

Run `python3 -BS check_theta.py` alongside [mixed_probe.py](mixed_probe.py). The [output](theta.log) checks the translated signatures, separator signs, a symplectic matrix calculation and the normalization on two arithmetic inputs including a nonconstant totally positive one. Neither input is an evaluation on the new curve. The construction specifies a divisor by a homology map and a theta pullback. We have not computed the integral matrices on these two Jacobians, obtained elimination equations for the effective divisor and its transferred surface, evaluated the diagonal degrees, or measured the actual periods independently. The cylinder and signed join comparisons remain classical arguments for review. No universal support theorem or formal Leaf 92 discharge is claimed.
