# One integral multiplier and two ordinary counts

Use the marked first cylinder of [CYLINDER](CYLINDER.md) with **all** torus sheets, the conventions of [SCALAR](SCALAR.md), and the [theta formula](../readout/THETA.md). The calculations here are for this particular component, conditionally on those cylinder comparisons. Write $C$ for the marked first curve, $X$ for the first Fermat threefold, $d=114$, $\Gamma\subset C\times X$ for the sweep and $\Gamma_j=(1\times g_0^j)_*\Gamma$.

**Result for review.** The unknown unit multiplier is
$$
 \lambda=d^3 m,\qquad m\in\mathbf Z_{>0}.
$$
One can measure it by two generically transverse counts **solely on the good affine sweep**, with no compactification terms in those counts.
$$
 N_{19}-N_{57}=54 d^3 m=80003376\,m .
$$
Here $N_j$ uses two auxiliary projection centres specified below. Thus the theta degree is $4788m$ and the raw intersections at 76 and 38 are $-42m,42m$. This $m$ has no asserted equality to the old resolution degree. The new upper bound is $m\le6178067646112040$. The total counts have not been evaluated.

## 1. The marked prime forces a rational scalar

Let $I_j=\deg(\Gamma\cdot\Gamma_j)$ using all excess terms. Write $a=\int_{\Gamma_x}H=24d^2$ for a generic ruling, $b=\int_\Gamma H^2$, $H$ the hyperplane class, and $E=2ab/d$. The even Künneth part is $(a/d)H^2+(b/d)[x]\boxtimes H$, so its square contributes $E$. As in SCALAR the remainder is
$$
 I_j-E=\mathop{\mathrm{Tr}}\nolimits(A^j R),\qquad R=-\Psi\Psi^t,\quad A=(g_0)_* .
$$
Only the 54 labels $s\alpha$ with $\gcd(s,d)=1,3$ occur, with $A$ eigenvalue $\zeta^s$ and $\alpha=(1,25,43,57,102)$. The operator $R$ is diagonal there by the translated ages.

The algebraic Hensel mark with $\beta=-1$ gives a number field $k$ with an embedding into $\mathbf Q_5$ by taking just its coordinates. The unique geometric component through that smooth point is Galois stable over $k$, so its normalization is defined over $k$. The full cylinder cycle also descends to $k$. Indeed the quotient torus formulas, the root coordinate $w$ and the incidence use rational monomials, and taking the whole inverse image needs no root choices. In particular normalizations and closures can be formed over this field. This reasoning needs no smooth compactification at the prime.

An automorphism at the chosen place fixing $k$ acts on $\zeta$ by its fifth power, since 114 is prime to 5. Intersection degrees are unchanged, hence $I_{5j}=I_j$. Also $I_{-j}=I_j$. Now $5$ has order 18 modulo 114 and $-1$ is outside its subgroup. The two elements generate all units. Finite Fourier inversion forces the eigenvalues of $R$ constant on each of the two orbits. In particular
$$
 I_j=E+\lambda c_{114}(j)+\mu c_{38}(j)
$$
with $c_r$ the Ramanujan sum, and both eigenvalues are rational. No assumption of rationality of the entire component over $\mathbf Q$ is needed.

## 2. An integral lattice constraint

Take the integral three-cycle $\delta$ of the [marked join](../join/period/JOIN.md) on $X$. Put
$$
 \prod_i(1-Z^{\alpha_i})=\sum_{t\bmod d} w_t Z^t\pmod{Z^d-1},
 \qquad u_t=w_t+w_{t+38}+w_{t+76}.
$$
By the Pham pairing on the opposite characters, pairing $\mathrm{PD}(\delta)$ against $A^{-t}R\,\mathrm{PD}(\delta)$ gives, up to a common sign,
$$
 \frac1{d^4}\sum_s r_s\,\zeta^{-st}\prod_i(1-\zeta^{s\alpha_i})
  =\frac{\lambda}{d^3}w_t+\frac{\mu-\lambda}{3d^3}u_t .
$$
Here $r_s$ is $\mu$ on multiples of three and $\lambda$ otherwise. Missing characters have zero product. Reversing the character convention changes only the overall sign, since the word length is odd and its sum is zero modulo $d$. Both paired classes are integral by the full cylinder. At $t=12,20$ the pairs $(w_t,u_t)$ are respectively $(1,0),(0,1)$. Thus $\lambda=md^3,\ \mu=nd^3$ with $m,n$ integral and $m\equiv n\bmod3$. Positivity on the two orbits gives $m,n>0$.

For the combined word the trace of the ten-factor product is 532, giving the stated theta predictions by substitution. The sorted join multiplier is $6d^8m$ before the correction of the marked phase, by [THETA §5](../readout/THETA.md#5-signed-join-and-separator).

## 3. Proper moving with two independent centres

For a point $p\in\mathbf P^4\setminus X$, project to $\mathbf P^3$ from $p$. The map $\pi_p$ is finite flat of degree $d$. Write $R_p$ for the effective correspondence $X\times_{\mathbf P^3}X-\Delta_X$. The residual equation on each line through $p$ divides out the known root once. Thus it is finite flat of degree $d-1$ over the first point and its support on the diagonal requires $p\in T_xX$. On cohomology $R_p$ acts as $\pi_p^*\pi_{p*}-1$, hence as $d-1$ on the ambient summands and $-1$ in degree three.

Take general independent centres $p,q$. The count $N_j$, for $j=19,57$, is of tuples
$$
 (c,x,z,y),\qquad (c,x)\in\Gamma,\quad (c,z)\in\Gamma_j,\quad y\in X,
 \qquad p\in\overline{xy},\quad q\in\overline{zy}
$$
with $x,y,z$ distinct. Use the good coefficient chart at $c$, two independent parameters on its ruling, and the complete root choices above each evaluation. In particular one can compute $x$ projectively from the five power terms and the [projective quotient monomial](../ruled/SOURCE.md) $w=ABQ$ (equivalently the homogeneous product $AB^3C^2Q$ for the displayed affine lifts), and $z$ by the same prescription followed by $g_0^j$. All points can be restricted to the torus.

Here are the needed boundary checks. No generic ruling in the quotient is fixed by these rotations or by the shift $3$ used below. On the affine coordinates the rotation scales $(A,B,C,Q)$ with exponents $(32,96,106,101)$ modulo 114, by direct substitution. If it preserved the image, primitivity gives a reparametrization. The unique pole of $B$ forces this to be affine. Since $B=u^2+\beta$ with $\beta\ne0$ generically, coefficient comparison forces $u\mapsto\pm u$ and $96j=0\bmod d$. This excludes 3. For 19 the leading coefficient of $A$ would have to scale by a nontrivial cube root, impossible. For 57 the odd degree of $A$ forces $u\mapsto u$ and $Q$ would have to equal its negative. Thus $\Gamma\cap\Gamma_j$ has dimension at most one, including the finitely many exceptional fibres. Every component of either sweep dominates $C$ and is flat over this smooth curve, with one-dimensional fibres.

The ambient space of pairs of centres has dimension eight. On the distinct locus the variables $(c,x,z)$ cost three dimensions and $y$ costs three. Each centre moves on a line, giving eight in total. A proper bad subset of the three-dimensional fibre product costs at least one dimension. This excludes bad fibres, ramification of the charts, and all boundary choices, since the generic curve parametrization is birational downstairs and the finite torus cover is étale. The same bound excludes bad $y$. If $x=y\ne z$, the first centre instead moves in a tangent hyperplane, giving at most $3+3+1=7$. The case $y=z\ne x$ is symmetric. For $x=z$ the common pair costs at most one, so distinct $y$ gives at most six parameters and $x=y=z$ gives at most seven. Hence a general pair of centres avoids every excluded locus. The ordinary incidence on good distinct points is smooth there by its description as two line choices over a smooth base. Generic smoothness gives reduced finite fibres, allowing empty fibres for nondominant components.

These are precisely the proper intersection degrees of the two moved sweeps $R_p\Gamma$ and $R_q\Gamma_j$. More explicitly, take the two residual incidence spaces over the sweeps, push to $C\times X$ using the second point of each, and pull back the diagonal to compute the product. The fibre count just proved avoids all residual diagonal points and is transverse, so all terms have multiplicity one. Thus
$$
 N_j=(d-1)^2 E+\lambda c_{114}(j)+\mu c_{38}(j).
$$
The two pairs of Ramanujan sums are $(18,-18)$ and $(-36,-18)$, proving the formula with cancellation of the full ambient degree and the nonunit orbit.

## 4. Sharper bounds

One residual move yields an inequality. For $j=3,19$ a general $R_p\Gamma$ meets $\Gamma_j$ properly. Indeed distinct points give at most $3+1=4$ parameters including the centre, and coincidences cost at most $1+3=4$. Isolated intersections of effective complementary cycles in a smooth variety have nonnegative degree. Thus
$$
 (d-1)E\ge2\lambda+\mu,\qquad (d-1)E\ge18(\lambda-\mu).
$$
Adding 18 times the first inequality to the second gives $54\lambda\le19(d-1)E$.

For an explicit coefficient bound translate the 26 affine variables by constants so all are generically nonzero. Replace each translated variable by a power of a new one. Use powers $7,2,3,12$ on the eight $A$ coefficients, the parameter $\beta$, the four $C$ coefficients and the thirteen $Q$ coefficients respectively. This produces an affine finite cover of total generic degree $D=7^8\cdot2\cdot3^4\cdot12^{13}$ over the marked component. The 25 equations have ordinary degree at most 24 on this cover. The lifted curves are generically smooth expected-codimension components. By isolated-component Bézout the sum of their projective degrees is at most $24^{25}$. On each normalization times the ruling the five power terms come from bidegree $(24,24)$ using the coefficient hyperplane class. As in [BOUND](../readout/BOUND.md), removing base divisors on a resolution cannot increase this square. Divide the sum over the cover by $D$ by the projection formula. It gives
$$
 b\le 2\cdot24^2d\,24^{25}/D .
$$
Consequently $m\le6178067646112040$ and $e\le29580587889584447520$.

For completeness the genus has a comparable bound. On each lifted projective curve of degree $l$, the residue adjunction differential gives
$$
 2g-2\le(25\cdot24-27)l .
$$
Indeed homogenize the 25 equations to degree 24, including any extra powers of the homogenizing coordinate. On the generically smooth curve the local form $dx_i/\det(\partial F/\partial x_{\ne i})$ up to sign defines a rational section of $K_{\rm norm}\otimes\mathcal O(27-25\cdot24)$ by adjunction on the smooth complete intersection open. It has no zero anywhere. At a rank-deficient point in any affine chart choose $x_i-x_i(P)$ of least finite branch order $r$. The numerator has order $r-1$ and the vanishing minor has order at least $r$. The minor is generically nonzero by the nonconstant coordinate and generic full rank. At a full-rank point the adjunction generator is a unit. This proves the inequality without requiring a proper complete intersection on the hyperplane at infinity. Sum and apply Riemann–Hurwitz to the finite maps on normalizations to obtain $g(C)\le91780440089763$. The [two-system reconstruction](../marked/RECONSTRUCT.md) therefore permits precision $118322443338777879844$. This is still a theoretical estimate.

See [sweep.py](sweep.py) and its [exact output](sweep.txt). The ordinary counts replace a prescription with improper intersections by one with distinct affine points. Their numerical values, the mixed divisor equations and the universal support statement remain open.

## 5. Two points of the actual transverse incidence

[local_count.py](local_count.py) checks one local solution on **each** side of the count, using the marked coefficient tuple modulo 5. This is separate from the multiplier arithmetic. Use the chart $g=1$, ruling parameters $0,2$, and nonzero affine lifts of $x,z$ over $\mathbf F_{25}$ satisfying
$$
 x_i^{114}=X_i,\qquad \prod_i x_i^{\alpha_i}=AB^3 C^2 Q
$$
on the first ruling and the analogous equations on the second with the last right side multiplied by $\zeta^j$. Both needed roots of unity reduce into this field. Take the place above the marked embedding where $\zeta^{19}$ reduces to the encoded sixth root 13. Frobenius interchanges the two choices. Use $y=(1,1,1,1,1)$ and centres $p=x+y,q=z+y$. The checker verifies that the centres are outside $X$ and that the chords are transverse at both ends. The three projective points are distinct. The 25 by 25 marked Jacobian gives the coefficient derivative, and logarithmic differentiation of the power equations gives the derivatives of the endpoints.

Write $l$ for the differential of the Fermat equation at $y$, and $P_x(v)=v-x l(v)/l(x)$, similarly for $z$. For a fixed first centre, differentiating collinearity gives $dy=-P_x(dx)$ modulo $y$ since $p=x+y$. The second centre gives $dy=-P_z(dz)$ modulo $y$. The four vectors
$$
 y,\ P_x(x_u),\ P_z(z_v),\ P_x(x_\beta)-P_z(z_\beta)
$$
have rank four in $\ker l$ in both checks. Thus the differential of projection to the centres on the smooth parametrized incidence has zero kernel. This requires no smoothness of the compactified image. The marked coefficient tuple lifts by the given Hensel construction, each nonzero power root lifts uniquely, and the extra monomial relation persists since roots of unity of order dividing 114 specialize injectively. Lift $y$ by keeping the first four coordinates and solving for the last. Defining the centres again by addition gives characteristic-zero incidence points with this rank. These witnesses show that each incidence has a dominant component, without reliance on positivity of $\lambda$. They do not compare the two total degrees. The two sample centre pairs differ, and neither is assumed to be a general fibre for counting purposes. See the [output](local_count.txt).
