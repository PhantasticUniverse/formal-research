# A formula for the mixed line bundle once the support maps are known

The [ruled families](../ruled/SUPPORT.md) give support by images of graph boundaries. Here is a prescription that uses **all** contributing surfaces and avoids searching over divisors for the correct coefficient. It specifies a line bundle in terms of integral cohomology and the support maps. We have not computed those particular maps or extracted divisor equations. The result is a classical construction under review.

## 1. The matrices needed from each support

For the two Fermat threefolds $X_i$ take the rational orbit summands $V_i\subset H^3(X_i,\mathbf Q)$ of the two characters
$$
 a=(1,25,43,57,102),\qquad b=(39,63,68,80,92).
$$
Write $P_i$ for their rational projectors. Take $f_i:R_i\to X_i$ to be the disjoint union of smooth projective resolutions of the two-dimensional components of the pulled-back support meeting the coordinate torus. One may include extra projective surfaces mapping to $X_i$. As in [the support argument](../ruled/SUPPORT.md), the maps
$$
 G_i=P_i(f_i)_*:H^1(R_i,\mathbf Q)\longrightarrow V_i(1)
$$
are surjective, using the Gysin pushforward and the Tate twist on the right. In particular $V_i(1)$ is of weight one with types $(1,0),(0,1)$.

Choose an integral ample class on each component and let $L_i:H^1(R_i)\to H^3(R_i)$ be cup product with it. Use the alternating forms $\int_{R_i}x\,L_i y$ and $-\int_{X_i}v\,w$ respectively. These polarize the two weight-one spaces by the Hodge–Riemann relations. The threefold middle cohomology is primitive since $H^1(X_i)=0$. The projector is self-adjoint since the orbit contains its inverse. The projection formula gives the adjoint and a specific section
$$
 G_i^\dagger=-L_i^{-1}f_i^*|_{V_i},\qquad
 H_i=G_iG_i^\dagger,\qquad
 S_i=G_i^\dagger H_i^{-1}.
$$
Indeed hard Lefschetz makes $L_i$ invertible over $\mathbf Q$. The maps respect the Hodge structures with the indicated twists. For the associated positive Hermitian metrics the same adjoint works, since the maps commute with the Weil operators. As $G_i$ is onto, $G_i^\dagger$ is injective and $H_i$ is positive definite. Thus $G_iS_i=1$. In particular one only inverts a 36-dimensional matrix on each packet after the surface Lefschetz solves.

In rational bases with columns as inputs, if $Q_R,Q_V$ are the alternating matrices above then $G^\dagger=Q_R^{-1}G^{\mathsf T}Q_V$. This provides an implementation using intersections. One needs the cup form on the surface lattice and the restriction or Gysin pairing against the marked threefold cycles. Inferring these matrices solely from the two quotient monomial lists would skip a geometric step.

## 2. Fix the desired class before lifting it

Take the [rational source basis](period/JOIN.md) in **external products of cohomology classes**. Write $e_{ua},e_{ub}$ for the projected homological Pham generators and abbreviate their separate Poincaré duals by $v_u,w_u$. Put
$$
 D=(S_1\otimes S_2)\frac{s_0-2s_{19}}{114}
   =-\frac1{114}\sum_{u\in U}\sigma_u(\gamma)\, S_1(v_u)\boxtimes S_2(w_u).
$$
The type $(3,3)$ of the original tensor gives $(1,1)$ after removing the two twists. The sum is rational by Galois conjugation in the marked basis. In particular $D$ is a rational cross term in $H^2(R_1\times R_2)$.

### A rational matrix ready for the support computation

Use separate rational bases $v^{(j)}=\sum_u\zeta^{uj}v_u$ and $w^{(j)}=\sum_u\zeta^{uj}w_u$, for $0\le j<36$. The second word need not start with a unit. It has a free orbit, so the embedding matrix $P_{uj}=\zeta^{uj}$ is still invertible. Define
$$
 A_{jk}=\mathrm{Tr}(\zeta^{j+k}),\qquad
 M_{jk}=\mathrm{Tr}((1-2\zeta^{19})\zeta^{j+k}),\qquad
 C=A^{-1}M A^{-1}/114
$$
with traces from $\mathbf Q(\zeta)$ to $\mathbf Q$. Here $A=P^{\mathsf T}P$ and $M=P^{\mathsf T}\mathrm{diag}(-\sigma_u\gamma)P$. Hence $PCP^{\mathsf T}$ has the required diagonal entries $-\sigma_u\gamma/114$ and zero off that diagonal. In particular the source is a rank-36 rational tensor. The two entries in the coupled basis should not be interpreted as tensor rank two.

[tensor.csv](tensor.csv) gives the **integer matrix $2166 C$**, with 235 nonzero entries. Its determinant is 361 and the Smith factors are 34 ones followed by 19 and 19. These factors refer to the chosen rational bases, without any saturation claim in geometric integral homology. When the two sections have columns in integral cohomology bases dual to the free loop bases, the required rational cross matrix is exactly $S_1 C S_2^{\mathsf T}$. The denominator 2166 is for $C$ alone. The [replay](check_section.py) also contracts the separate alternating Pham forms, with the product sign, to obtain source square $-1596/d^{10}$. Both odd-dimensional signs are the same, so their common convention cancels. This is independent of the sorted target Gram computation.

In integral bases of the torsion-free first homologies, compute the cross matrix of $D$ by evaluation on pairs of loops. Take $m$ to be the least common multiple of its denominators and $B=mD$ in these coordinates. Perform the following construction for each pair of connected components. It uses the relevant submatrix of $B$.

## 3. From the matrix to a bundle

On $\mathrm{Alb}(R_1)\times\mathrm{Alb}(R_2)$, using the component pair, identify the lattice with the two free first homologies. Define
$$
 E((x,y),(x',y'))=B(x,y')-B(x',y),\qquad
 \alpha(x,y)=(-1)^{B(x,y)}.
$$
Then $\alpha(\lambda+\mu)=\alpha(\lambda)\alpha(\mu)(-1)^{E(\lambda,\mu)}$. The form $E$ has type $(1,1)$ since the Albanese maps induce isomorphisms on first cohomology. This specifies an [Appell–Humbert bundle](https://www.math.stonybrook.edu/~cschnell/pdf/notes/abelian-varieties.pdf#page=17). To fix the sign convention explicitly, let $I$ be the complex structure and use the Hermitian form linear in the first variable
$$
 H(v,w)=-E(Iv,w)-iE(v,w).
$$
Use the lattice action on the total space
$$
 (z,t)\longmapsto
 (z+\lambda,\alpha(\lambda)\exp(\pi H(z,\lambda)+\pi H(\lambda,\lambda)/2)t).
$$
The semicharacter identity gives the cocycle. The metric $\exp(-\pi H(z,z))|t|^2$ is invariant and its first Chern form is $i\partial\bar\partial H(z,z)/2$, which evaluates on real vectors as $-\mathrm{Im}\,H=E$. Both pure restrictions at the origins are trivial. The bundle is algebraic by projectivity and GAGA. Pull back by the two Albanese maps from chosen base points to get $\mathcal M$ with $c_1(\mathcal M)=mD$ rationally. Different choices of base point leave the cohomology class unchanged.

## 4. Check the coefficient

Use the rational Chow divisor $c_1(\mathcal M)/m$ on the product of resolved supports. Push it forward by $f_1\times f_2$ and apply the rational orbit projectors, which are algebraic correspondences. Both Gysin maps have even shift. The resulting cohomology class is exactly
$$
 (G_1\otimes G_2)D=(s_0-2s_{19})/114 .
$$
By the [signed join formula](period/JOIN.md) its sorted image is $t_0-2t_{19}$. It therefore has the specified nonzero separator, unlike the untwisted target $t_0$. The [three ordered transfers](TRANSFERS.md) predict the full marked fourfold classes.

This formula does not require an unknown choice of a Hodge splitting or a search for an isogeny. It does require the actual resolution and lattice data to write the factors numerically. Neither a numerical matrix $B$ for these supports nor a cycle with independently measured periods has been computed here. The [matrix test](check_section.py) uses a redundant model of the surjections as a control and checks the packet arithmetic. It cannot verify the geometric ranks of the actual supports.
