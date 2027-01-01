# The semistability test before gluing

The [rank-80 factors](MATCHING.md) have positive Bogomolov discriminant. **None of the eight prescribed characters can be represented by a slope-semistable bundle** for the indicated product polarization. Even redistributing the ranks and first Chern classes cannot give eight semistable factors at the same total character with the two opposed phase pairs. This conclusion concerns locally free factors. It is independent of the arrow calculation.

## A fourfold curvature bound, with normalization

On one principally polarized $E_i^4$ write $\theta=Z+W$ for the sum of the two $z$ and two $w$ polarizations, respectively. The unsubscripted $W$ here denotes the second polarization. The subscripted $W_k=\mathrm{Re}(i^k\Omega)$ are the [Weil forms](GLUING.md). Let
$$
 \mathrm{rk}(A)=r,\qquad c_1(A)=a\theta,\qquad
 \mathrm{ch}_2(A)=U=uW_0+vW_1.
$$
A necessary condition for slope semistability is
$$
                       a^2\ \ge\ r\sqrt{u^2+v^2}.
$$

This is the Weil-plane bound in the normalization of [Muñoz, §6.3, equations (14)–(16)](https://arxiv.org/pdf/1302.2846#page=25), where the displayed primitive test class is **twice** our $W_0$. We give a direct Chern–Weil proof, including the passage to semistability. The only analytic input needed is the existence of approximate Hermitian–Einstein metrics on a slope-semistable bundle on a compact Kähler manifold, as in [Jacob, Theorem 2](https://arxiv.org/pdf/1012.1888#page=3) or [Biswas, Jacob and Stemmler, Definition 3 and Theorem 4](https://arxiv.org/pdf/1202.4603#page=2).

Use the volume form $\theta^4/24$. In coordinates $p_j=dz_j,\ q_j=(i/2)d\bar z_j$ (last two coordinates relabelled from $w$), let $\alpha=\sum H_{jk}p_j q_k$ be a real $(1,1)$ form, with Hermitian coefficient matrix
$$
 H=\begin{pmatrix} A&C\\ C^*&B\end{pmatrix}.
$$
In units of the volume form, exterior multiplication gives
$$
 \alpha^2 ZW=2(\mathrm{tr}(A)\mathrm{tr}(B)-\|C\|_F^2),\qquad
 \alpha^2\mathrm{Re}(\zeta\Omega)=8\mathrm{Re}(\zeta\overline{\det C}).
$$
Thus for every unit complex number $\zeta$,
$$
 |\alpha^2\mathrm{Re}(\zeta\Omega)|\le 4\|C\|_F^2
 \le -2\alpha^2 ZW+(\mathrm{tr} H)^2 .
$$
The first inequality is the two-by-two determinant bound. The slack in the second is the square of the difference of the two block traces.

Expand the trace-free part of $iF/(2\pi)$ in a pointwise trace-orthonormal real basis of Hermitian endomorphisms. The sum of the squares of its real form coefficients, divided by two, represents
$$
 T=\mathrm{ch}_2(A)-c_1(A)^2/(2r)=U-\frac{a^2}{2r}\theta^2 .
$$
The sum of the squared traces of the coefficient matrices tends uniformly to zero along the approximate metrics, since it is the squared norm of the trace-free mean curvature up to a fixed constant. Sum the inequality, integrate and take the limit. This needs no bound on the uncontracted curvature. We obtain
$$
 \left|\int T\,\mathrm{Re}(\zeta\Omega)\right|\le -2\int T ZW .
$$
Maximizing on the left gives $8\sqrt{u^2+v^2}$. On the right $\int\theta^2 ZW=8$ and $U ZW=0$, giving $8a^2/r$ as claimed. The four coefficient squares $36,4,1,9$ all fall below 80.

## Even allowing unequal ranks

Keep the total
$$
 25600+640\Theta+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y)
$$
and four positive-rank product corners. Assume that on both factors the nonzero primitive projections form two opposite pairs on the same partition, with the two directions independent. We allow different magnitudes and arbitrary directions in the real Weil planes. Assume all eight factors are slope semistable.

The total character has matrix rank four across $X,Y$. Its polar matrix in the divided powers of $\theta$ has leading block $\left(\begin{smallmatrix}25600&640\\640&0\end{smallmatrix}\right)$ and otherwise vanishes. The real Weil block has rank two. Thus every fourfold character lies in the span of $1,\theta,W_0,W_1$ by the [flattening argument](MATCHING.md). The polar coefficients of degree one are integers because the polarization is primitive. Both Weil coefficients are integers. Indeed $c_1$ is integral, $c_1^2/2$ is integral in the exterior lattice, and the real and imaginary parts of $\Omega$ have disjoint unit monomials on that lattice.

To see how the four phases are normalized, take a primitive integer vector along each of the two directions on each side. The determinant in absolute value of the total Weil block is 4. In these bases it is the product of the absolute basis determinants and the two sums of products of opposite magnitudes. Each sum is at least two, since opposite signs are simultaneous on both sides and the magnitudes are positive integers. Thus every magnitude is one in its primitive basis. In particular each opposite pair sums to zero on both Weil planes. By vanishing of the Weil-times-rank and Weil-times-divisor terms, ranks and first Chern coefficients agree within each pair on each side.

Each factor has rank at least four. Indeed its fourth Chern number is $a^4+4(u^2+v^2)>0$, by expanding the Chern polynomial with $\mathrm{ch}_3=\mathrm{ch}_4=0$ and $\theta U=0$. The curvature bound gives $a^2\ge r$ for each such factor.

Write the two groups once each. Denote their $X$ ranks by $r,s$, the $Y$ ranks by $t,u'$ and their respective integer first Chern coefficients by $a,c$ and $b,d$. Then
$$
 rt+su'=12800,\qquad at+cu'=br+ds=320,\qquad ab+cd=0 .
$$
No coefficient vanishes. Relabel the groups so $ab>0$, hence $cd<0$. The two positive sums imply $a,b>0$, since otherwise $c,d$ would both have to be positive. Exchange the two fourfolds if needed so $c>0>d$. Put $g=\gcd(a,c)$. Orthogonality gives $(b,d)=h(c,-a)/g$ for a positive integer $h$. Solving the two rank equations yields
$$
 r=40a+u'g/h,\qquad s=40c-tg/h .
$$
Since $r\le a^2$ we have $a\ge41$. Since $s\le c^2$ and $g\le c$ we have $c\ge40-t$. Also $4\le t\le7$ from $at<320$. Consequently
$$
 320=at+cu'\ge 41t+4(40-t),
$$
so $t=4$, $c\ge36$ and $u'=4$. Now $a+c=80$, $c<40$ and $g$ divides $2(40-c)$. But $c(40-c)\le4g/h\le8(40-c)$ contradicts $c\ge36$.

[The arithmetic replay](verify_curvature.py) checks the form identities on a Hermitian basis and its pairwise sums, then independently exhausts the integer equations without the divisibility shortcut. It uses only the $X$ curvature bounds in the final enumeration after the sign and rank reductions. This proof does not exclude unstable simple factors, different total polar characters or different decompositions.
