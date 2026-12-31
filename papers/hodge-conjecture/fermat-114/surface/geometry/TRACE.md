# Degree 114 via two affine planes

The surface search on a diagonal fourfold has a direct formulation using a **single field trace in two variables**. It works for arbitrary surfaces intersecting the indicated open set. The trace also gives lower bounds on the degrees of the two projections. I have not obtained a surface with nonzero trace.

## Equations and test

Use the markings and twisted fourfold of [SURFACE.md](../../SURFACE.md). Put $d=114$, $\kappa_0=\kappa$, $\kappa_1=\kappa_2=1$. The following rows put the slots in the order $(A_0,A_1,A_2,B_0,B_1,B_2)$, starting at zero. In this order the positive residues of $m a$ are $(p,d\mathbf1-q)$ and $\sum p_i=\sum q_i=d/2$. Write $\sigma$ for the sign of the reordering.

| Packet | $m$ | Slots | $\sigma$ | $p$ | $q$ |
|---|---:|---|---:|---|---|
| 0 | 13 | 035124 | $-1$ | 13,1,43 | 23,12,22 |
| 1 | 1 | 012345 | $+1$ | 1,13,43 | 42,11,4 |
| 2 | 1 | 012345 | $+1$ | 1,13,43 | 34,12,11 |

Work off the coordinate divisor and $s=\sum\kappa_i A_i^d=0$. Put
$$
 u_i=\kappa_i A_i^d/s,\qquad v_i=-B_i^d/s,\qquad W=A^p/B^q.
$$
The quotient has equations
$$
 \sum u_i=\sum v_i=1,\qquad W^d=-\kappa^{-p_0}u^p/v^q .
 \tag{1}
$$
Use $D_u=du_1\wedge du_2/(u_0 u_1 u_2)$ and likewise $D_v$.

Take an integral surface $S$ in (1) and let $Z$ be the closure of its **full inverse image** with fundamental multiplicities. If both projections to the two planes are dominant, put
$$
 T=\mathrm{Tr}_{\mathbf C(S)/\mathbf C(v_1,v_2)}
       \left(W\frac{D_u}{D_v}\right).
$$
Otherwise set $T=0$. Then $T$ is constant, and with the normal-circle-first residue convention of the [period audit](../../audit/period/AUDIT.md),
$$
 \boxed{\displaystyle
   (2\pi i)^{-2}\int_Z R'_{m a}=-\frac{\sigma T}{2d}.}
 \tag{2}
$$
For packets 1 and 2 the marked value 1 calls for $T=-228$. For packet 0 the marked value in the original ordering instead calls for
$
 T=228\,\frac{B_{13a}}{B_a t^{12}},\qquad
 B_b=(2\pi i)^{-2}\int_\delta R_b,\qquad t=-\gamma B_a.
$
Indeed $13\equiv1\bmod3$, so the Betti coefficient of the marking on $13a$ is still $-\gamma$, and the twist multiplies that residue by $t^{13}$. The ratio can be read from the radical table in the period audit. In all three rows any nonzero value suffices to detect the packet and to apply normalization as in the surface note. For a base field of characteristic zero one may compute the trace there and extend scalars, summing across geometric components. A parameter surface mapping generically finitely to $S$ multiplies the answer by its generic degree.

For an explicit test write the function field over the $v$ plane as $k(v_1,v_2)[z]/(h)$ with $h$ monic irreducible of degree $n$. Compute all entries modulo $h$ and use
$
 \partial_j z=-h_{v_j}/h_z,\qquad
 T=[z^{n-1}]\left(
 h_z W\frac{v_0v_1v_2}{u_0u_1u_2}
 \det(\partial_j u_i)_{1\le i,j\le 2}
 \bmod h\right).
$
The coefficient rule follows by Lagrange interpolation at the $n$ roots of $h$. Once the equations are certified generically, even one ordinary specialization of $v$ suffices, provided denominators and discriminant stay nonzero. No root extraction is needed.

The search loses no nonzero projections. The map to (1) is the finite étale quotient on this open by the kernel of the character $m a$ of the projective diagonal group. Indeed $W$ has precisely this character and the $d$ values occur on each fibre over $(u,v)$. Taking the full inverse image of the image of an integral surface thus gives a sum of translates with equal periods. A surface contained in a coordinate divisor is killed by scaling that coordinate. In $s=0$ off those divisors, the restriction of the residue character to simultaneous scaling of the $A$ slots is nontrivial. This stratum is a $\mathbf G_m$ bundle over the product of the two plane Fermat curves with their coordinate loci removed. Scaling one block acts by a fibre translation homotopic to the identity. More directly, the projective locus $s=0$ in the fourfold is the join of the two curves. Scaling the $A$ slots extends to a connected group acting on the join, so its action on homology of the join is trivial.

One can even require $W\in\mathbf C(u,v)$, the function field of the projected surface in the two planes. Otherwise the intermediate extension adjoining $W$ is a nontrivial Kummer extension and its trace of $W$ is zero, whereas $D_u/D_v$ already lies downstairs. Thus it is necessary to find a surface in the product of planes on which the right hand side of (1) is a full $114$th power.

## Proof of the trace formula

Put $\epsilon=e^{\pi i/d}$. Compactify the affine surfaces
$$
 P:\ \sum\kappa_i\alpha_i^d=1,\qquad Q:\ \sum\beta_i^d=1
$$
by homogenization. On their affine charts the map $(\alpha,\beta)\mapsto[\alpha:\epsilon\beta]$ in reordered slots covers $s\ne0$ with degree $d$. There $u_i=\kappa_i\alpha_i^d$, $v_i=\beta_i^d$. Denote the closure of the inverse image of $Z$ by $L$.

For a positive triple $e$ of sum $d/2$, $\theta_e=\beta^eD_v$ is a holomorphic two-form on $Q$ by adjunction. On the affine surface let $\psi_e=\beta^{d\mathbf1-e}D_v$. It defines a cohomology class on the compactification in its character. Indeed simultaneous order-$d$ scaling fixes the divisor at infinity pointwise and acts by $-1$ on that character. The Gysin sequence shows the restriction is an isomorphism there. The analogous statement holds on $P$ and the product by Künneth. We write $\theta_p=\alpha^p D_u$ on $P$.

On the product the residue class pulls back to
$$
 -\frac{3i\sigma}{8d^5}\,\theta_p\boxtimes\psi_q.
 \tag{3}
$$
To see this compute on the affine charts, allowing the $\beta$ coordinates to vary freely in the ambient space. The volume form retains only the contraction in the $\alpha$ variables. Its $\alpha$ part with the monomial is $\alpha^pD_u/d^2$ by differentiation of the equation for $P$. Write $r=\sum\beta_i^d$ and use normalized $v_i=\beta_i^d/r$ on nearby fibres. The other part including the denominator is
$$
 \frac{\epsilon^{5d/2}}{d^3}\frac{r^{5/2-1}\,dr}{(1-r)^3}
       \wedge \psi_q
$$
with $\psi_q$ transported by radial scaling from $r=1$. The scalar radial residue is $-3/8$ and $\epsilon^{5d/2}=i$. This gives (3), since moving the normal differential over two slots has positive sign.

For the period comparison resolve the rational map to the fourfold using its graph. The pullback of $R'_{ma}$ agrees with (3) on the affine open. Equivalently, push this pullback back down to $P\times Q$ to obtain (3) by the restriction isomorphism. For the cycle comparison in the reverse direction, pull the cohomology class of $Z$ to the resolved graph and push to $P\times Q$. On the affine open this is the class of $L$. Any difference supported at infinity has zero component in the dual character by the same restriction argument. One must also account for the graph exceptional part in the period pairing. The map is given by multiplying the first block by the homogenizing variable of the second and conversely. Its base is the product of the two divisors at infinity. These two local equations generate the base ideal since neither projective block vanishes there. Blowing up that smooth codimension-two centre resolves the map. The extra cohomology is a twist of the cohomology of the centre, fixed by simultaneous scaling in the first block. Hence (3) already gives the entire pullback on the graph. The projection formula gives the integral of (3) on $L$ divided by $d$.

The correspondence $L$ sends $\theta_p$ to a holomorphic two-form on $Q$. Away from ramification this is the trace of the pulled-back form over $Q$, by summing the branches. This also follows after resolving $L$, since a proper generically finite map traces regular top forms to regular top forms. A nondominant projection gives zero by dimension or by vanishing of the pulled-back two-form. For fixed $\beta$ each branch of $S$ over $v$ gives $d^2$ choices of $\alpha$, since $\gcd(p_0,p_1,p_2,d)=1$. Each gives the ratio
$$
 \frac{\theta_p}{\theta_q}=iW\,\frac{D_u}{D_v}.
$$
Thus the resulting form is $i d^2 T\theta_q$. The character space of $\theta_q$ is one-dimensional by the Fermat eigenspace decomposition. As $T$ depends only on $v$, this proves constancy.

For completeness the pairing used here is
$$
 \int_Q \theta_q\wedge\psi_q=\frac{16\pi^2d^3}{3}.
$$
Indeed take the positive affine simplex and apply the product of the three differences $1-g_j$. Write $w_e=\prod_j(1-\zeta_d^{e_j})$. Its periods for these forms are $w_q\prod_j\Gamma(q_j/d)/\Gamma(1/2)$ and $w_{-q}\prod_j\Gamma(1-q_j/d)/\Gamma(5/2)$. The opposite projected simplex classes pair to $-2w_q/d^3$ by the dimension-two [Pham pairing](https://arxiv.org/pdf/1005.1733#page=4), with last exponent $d/2$. Dividing the product of periods by this pairing and using reflection gives the displayed value, since $w_{-q}=-8\prod_j\sin(\pi q_j/d)$. Combining these constants with (3), the covering degree and the Tate factor gives (2).

An alternative way to determine the entire scalar in (2) works for an untwisted test word $(p,d\mathbf1-p)$. Take $u=v$, $W=\prod_j\lambda_j^{p_j}$ with each $\lambda_j^d=-1$. Since the pairing in (3) after trace depends only on $q$, this case alone determines the coefficient for any $p,\kappa$ with the same $q$. The lift consists of $d^2$ planes $A_j=\lambda'_jB_j$ with the same $W$. In the paired order the Jacobian determinant for each pair contributes $d(\lambda'_j)^{p_j}$ to the desired coefficient. Restoring block order has sign $-1$. The [complete intersection formula](../../SURFACE.md) then gives $-W/(2d^3)$ per plane and $-W/(2d)$ in total, agreeing with (2).

## Lower bounds on multisection degrees

For a geometrically integral $S$ with nonzero trace, the degrees over $(u,v)$ respectively must satisfy

| Packet | Degree over $u$ | Degree over $v$ |
|---|---:|---:|
| 0 | $\ge3$ | $\ge3$ |
| 1 | $\ge2$ | $\ge3$ |
| 2 | $\ge3$ | $\ge3$ |

In particular every full quotient lift $Z$ with nonzero period has projective degree at least $3d^2=38{,}988$. Indeed projection to $v$ is given by three degree-$d$ forms in $B$, and its generic degree on $Z$ is $d^4[\mathbf C(S):\mathbf C(v)]$. Intersecting two general members of the linear system on $Z$ gives at most $d^2\deg Z$ points away from the base locus by Bézout, including the case with fixed components by discarding those components at each step. This lower bound is for the full lift, not an individual component.

Here is a proof of the table using only top forms. For a triple $p$ let $H(p)$ be the odd residues $r$ such that $p_r=[rp]_d$ is everywhere positive and has sum $d/2$. The deck character $rp$ has a holomorphic two-form on $P$ exactly for these odd residues, by the homogeneous adjunction basis. Write $\ell_p(r)=\lfloor rp/d\rfloor$ coordinatewise. If $r\in H(p)\setminus H(q)$, apply $L$ to $\theta_{p_r}$. The output on $Q$ must have character $rq$ by equivariance, so it vanishes. On the open torus the same trace calculation as above, dividing by $\beta^{[rq]_d}D_v$, gives
$$
 \mathrm{Tr}_{S/v} F_r=0,\qquad
 F_r=W^r u^{-\ell_p(r)} v^{\ell_q(r)}\,D_u/D_v .
$$
The omitted constant $\epsilon^{r d/2}\kappa^{\ell_p(r)_0}d^2$ is nonzero. This division is allowed even when the denominator form is only rational. In reverse, for $r\in H(q)\setminus H(p)$,
$$
 \mathrm{Tr}_{S/u} G_r=0,\qquad
 G_r=W^{-r}v^{-\ell_q(r)}u^{\ell_p(r)}\,D_v/D_u.
$$
If $T\ne0$ then $\mathrm{Tr}_{S/u}G_1\ne0$ as well. Indeed the reverse correspondence on holomorphic forms is adjoint for the definite Hermitian pairing obtained by integrating a form against its conjugate. Equivalently, integrate $\theta_p\wedge\overline{\theta_q}$ on $L$ in the two orders. The two degree-one exclusions follow immediately from nonempty difference sets and nonzero $F_r,G_r$.

For every row, $9,19,27\in H(p)\setminus H(q)$ and
$$
 p_9+p_{19}-p_{27}=p,\qquad 9+19-27=1.
$$
Consequently $F_9F_{19}/F_{27}$ is $F_1$ times a nonzero rational function of $v$. In a quadratic extension the three zero-trace functions are anti-invariant, hence so is $F_1$, contradicting $T\ne0$.

For packets 0 and 2 the reverse side has $21,105\in H(q)\setminus H(p)$ and
$$
 q_{21}+2q_{105}=3q,\qquad 21+2\cdot105=3+2d .
$$
Using (1) to reduce $W^{-2d}$ gives $G_{21}G_{105}^2=G_1^3$ times a nonzero rational function of $u$. In a quadratic extension the involution thus sends $G_1$ to $cG_1$ with $c^3=-1$. Over $\mathbf C$ the constant $c$ is fixed, so $c^2=1$ and $c=-1$, again a contradiction.

The standard-library [verifier](verify_trace.py) checks the permutations, all relevant holomorphic eigensets and linear identities, and the separate plane determinant calibration. Run it with `python3 -IB verify_trace.py`. The cohomological argument above is a mathematical proof for review, separate from the finite checks. The lower bounds concern the quotient (1), not the degree of a surface in projective space.
