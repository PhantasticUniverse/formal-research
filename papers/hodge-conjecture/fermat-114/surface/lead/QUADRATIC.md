# A quadratic model and a lattice of possible periods

The marked equations over the degree-18 field admit a useful change of coordinates. For **nonzero projection** we can search on a diagonal fourfold over $F=\mathbf Q(\sqrt{57})$. The cost is that the marked period changes. For the full inverse images in the [two-plane description](../geometry/TRACE.md) we obtain a discrete list of possible periods and a bound on both projection degrees together. All the bounds below require a nonzero projected class.

## 1. Coordinate change

Keep the order of the three packets, Pham marking and residues of the [signed period calculation](../period/PAIRING.md). Write $d=114$, $N=d^5$, $\zeta=\exp(2\pi i/d)$, $K=\mathbf Q(\zeta)$, $\gamma=\zeta^{38}-\zeta^{76}$ and $\rho=(\sqrt{57}-3)/2$. Let
$$
 X_\lambda:\quad \lambda x_0^d+\sum_{j=1}^5 x_j^d=0,\qquad
 \lambda=\rho^{57}2^A3^B19^{38}.
$$

| Packet | $a$ | $A$ | $B$ | $b_i$ | $\eta_i$ | $h_i$ |
|---|---|---:|---:|---|---:|---:|
| 0 | $(1,7,78,79,86,91)$ | $-14$ | $-54$ | $(3+\rho)/38$ | $+1$ | 1 |
| 1 | $(1,13,43,72,103,110)$ | $22$ | $-6$ | $(3+\rho)/228$ | $+1$ | 36 |
| 2 | $(1,13,43,80,102,103)$ | $22$ | $-18$ | $1/38$ | $-1$ | 12 |

For the earlier [degree-18 equations](../../SURFACE.md) the coefficient is $\kappa=t^{114}$, $t=-\gamma B_a<0$. Use the row $v$ of `SCALE` in [verify_quadratic.py](verify_quadratic.py). Then
$$
 r=\frac{v_0+\sum_{j=1}^{17}v_j(\zeta^j+\zeta^{-j})}{76N}>0,\qquad
 \kappa=\lambda r^{114}.
$$
The [certificate](../../logs/quadratic.log) clears denominators and checks this identity against [twists.csv](../../twists.csv) in $\mathbf Z[\epsilon]$, $\epsilon^2=\zeta$, using $\Phi_{228}(X)\Phi_6(X^2)=X^{76}-X^{38}+1$. It takes the positive radical $s_{38}\prod_{j=1}^9s_{6j}$ for $\sqrt{57}$, as in the earlier computation. Alternating bounds for Machin's formula and rational Taylor bounds for cosines certify the signs of the three scales.

Multiplying coordinate zero by $r$ sends the old twist to $X_\lambda$. Multiplying it further by $t'=t/r$ gives the ordinary Fermat fourfold. For a rational homology class on $X_\lambda$ put
$$
 q=(2\pi i)^{-2}\int R^\lambda_a,\qquad z=-\gamma q/r,
$$
where $R^\lambda_a$ uses the displayed equation and the integral is over that class. By change of variables $q$ is $r$ times the old twisted period since $a_0=1$. Thus $z$ is the coefficient on $E_a\delta$ after transport to the ordinary fourfold. In particular $q\in K$ and the **exact marked** value on this model is $r$.

A single nonzero $q$ on a cycle over $F$ suffices. The algebraic de Rham cycle pairing places $q$ in $F$. Choose a rational polynomial $f$ with $f(\zeta+\zeta^{-1})=r/q$. Apply $f(g_0+g_0^{-1})$ by pushforward, transport and project as in [the descent argument](../../SURFACE.md). Conversely, conditional on algebraicity, take a cycle for the marked projection over $\overline{\mathbf Q}$ by Hilbert scheme specialization. Transport to $X_\lambda$ and normalize $r$ to 1 by the same rotation construction. Average over embeddings over $F$. Every conjugate still has period 1 by algebraic de Rham functoriality. This yields a **rational cycle** over $F$. The procedure allows signs and denominators.

There is also an explicit degree-228 field for a nonzero projection on the ordinary fourfold. The signs of $\lambda$ at the two embeddings differ, so $F\subset\mathbf Q(t')$. Its degree is at most $2d$. Over $K$, $t'$ has degree $d$ by the [period field calculation](../../audit/period/FIELD_CHECK.md), so the degree over $F$ is at least $d$. This proves equality. Transporting the normalized cycle by $t'$ gives the asserted conditional realization. The original marked projection still requires degree 2,052 on the ordinary fourfold.

**Attribution.** The degree 228 and conditional descent were already obtained by TBI using Jacobi characters. See the [minimal fields](https://github.com/theblobinc/Witness-State-Theory/blob/c26c562ce136278bc50c09f830fafced772e20fe/labs/wst-hodge-lab/docs/FERMAT_114_MINIMAL_REALIZATION_FIELDS.md), [effective fields](https://github.com/theblobinc/Witness-State-Theory/blob/c26c562ce136278bc50c09f830fafced772e20fe/labs/wst-hodge-lab/docs/FERMAT_114_EFFECTIVE_JACOBI_FIELDS.md) and [quadratic character](https://github.com/theblobinc/Witness-State-Theory/blob/c26c562ce136278bc50c09f830fafced772e20fe/labs/wst-hodge-lab/docs/FERMAT_114_QUADRATIC_FIELD.md). The real quartic choice there has square $4\rho$. This motivated the search for the explicit scales matching our signed periods.

## 2. A norm inequality for a full inverse image

Use [the quotient and its two compact Fermat surfaces](../geometry/TRACE.md) with $\lambda$ replacing $\kappa$. Take an effective surface $S$ with integral multiplicities in the open quotient, and its full lift $Z$ with those multiplicities. Write $n_u,n_v$ for the degrees of $S$ over the two planes, adding degrees and counting nondominant components as zero. Assume $q(Z)\ne0$. In particular both degrees are positive.

Set $w=\prod_j(1-\zeta^{a_j})$ and
$$
 C=\frac{w z\bar z}{d^8}
  =722(19-\sqrt{57}) h_i\,q\bar q.
 \tag{1}
$$
The second equality is checked by polynomial arithmetic modulo $\Phi_{114}$ in [check_bound.py](check_bound.py). We claim
$$
 n_u n_v\ \ge\ \max_{\tau:K\hookrightarrow\mathbf C}\tau(C).
 \tag{2}
$$

The full lift is invariant under the kernel of character $a$. Its only possible primitive components are the unit multiples of $a$. Indeed a nonunit multiple either has a zero slot or has a unit conjugate whose residues do not sum to $3d$, as checked directly. A rational algebraic class has type $(2,2)$ and its Betti coefficients on conjugate lines are conjugate. The ambient class does not contribute to the following computation.

Take $m=13,1,1$ respectively and $j=m$ or $11m$ modulo $d$. In either case the same three slots give a positive triple adding to 57, with complementary negative triple also adding in absolute value to 57. Write $\sigma_j(\zeta)=\zeta^j$. The component of $[Z]$ on the $ja$ line has intersection with its conjugate
$$
 \frac{\sigma_j(wz\bar z)}{N}
$$
by the Pham pairing. Pulling to the graph of $P\times Q\dashrightarrow X_\lambda$ multiplies this number by $d$, the generic degree. The blow-up contributes no exceptional part to this character since simultaneous rotation of the first block acts by $-1$ on it and fixes the centre. Restriction to the affine charts determines the component by the Gysin argument in the trace calculation. It coincides there with the component of the lifted correspondence $L$.

On $P\times Q$ the component is a tensor on the two indicated lines, one holomorphic and one antiholomorphic, up to exchanging them by conjugation. This follows from the two triples and adjunction, with last exponent 57 on each compact surface. Both lines have dimension one. For forms of degree two the positive Hermitian norm is given by integrating against the conjugate. Thus the squared absolute matrix entry of $L$ between the corresponding **unit** holomorphic forms is $d\,\sigma_j(w z\bar z)/N$. Equivalently, pair the class of $L$ with the unit tensor of opposite character. The pairing picks out just that coefficient, and the product of the two unit norms is 1.

The projection degrees of $L$ to $P,Q$ are $d^2 n_u,d^2 n_v$ by counting choices of the opposite triple. Both triples are primitive modulo $d$. Pull each unit form to resolutions of the components of $L$. Their squared norms, summed with multiplicities, equal those degrees by change of variables. Cauchy–Schwarz bounds the same squared entry by $d^4 n_u n_v$. Since $N=d^5$, this gives (2) for the two indicated embeddings.

Finally apply this inequality to each conjugate surface under automorphisms of $\mathbf C$ fixing $F$. The degrees are unchanged and the normalized residue period of an **algebraic** cycle is carried to the conjugate of $q$ by [algebraic de Rham comparison](https://link.springer.com/article/10.1007/s12215-020-00562-x). In (1) the coefficient is in $F$ and conjugation on $K$ commutes with every automorphism. Every embedding over $F$ extends to such an automorphism of $\mathbf C$, while $\sigma_m$ and $\sigma_{11m}$ restrict oppositely to $F$. Together these give (2) at all embeddings.

## 3. Integrality over the complex numbers

For every integer $k$,
$$
 \mathrm{Tr}_{K/\mathbf Q}(z w\zeta^k/N)\in\mathbf Z.
 \tag{3}
$$
These are the intersections of the integral class transported to the ordinary fourfold with translates of the integral Pham cycle, with $k$ or $-k$ according to the order of rotation. The ambient part is orthogonal to the primitive cycle, and the full-lift hypothesis removed all other packets.

Since $\mathbf Z[\zeta]$ is the full ring of integers, (3) puts $zw/N$ in the inverse different. Here is the ideal calculation. Use the generator $\xi=\zeta^2$ of order 57. The trace dual of the power basis lattice is the fractional ideal generated by $1/\Phi'_{57}(\xi)$ by Lagrange interpolation. Indeed the trace of $f(\xi)/\Phi'_{57}(\xi)$ is the top coefficient of the reduced polynomial $f$, giving an integral unimodular pairing by reversing one power basis. Differentiating
$$
 \Phi_{57}(X)=\frac{(X^{57}-1)(X-1)}{(X^{19}-1)(X^3-1)}
$$
shows that the different is generated up to a unit by $57/(\gamma(1-\xi^3))$. In $w$ exactly one factor has order-19 root, and the other roots have orders 57 or 114. Their differences from 1 are units by the cyclotomic values at 1. The order-19 factor generates the ideal of $1-\xi^3$. Hence $w$ times the different generates $(19\gamma)$, and
$$
 z=\frac{N}{19\gamma}B,\quad B\in\mathbf Z[\zeta],\qquad
 C=12\,wB\bar B .
$$

Put $U=wB\bar B$. It is a totally positive algebraic integer with a prime divisor over 19. If some conjugate is at least 4, (2) gives $n_u n_v\ge48$. Otherwise every conjugate of a root $\omega$ of $Y^2-(2-U)Y+1$ has modulus one. This algebraic integer is a root of unity, since its powers have bounded degree and bounded coefficients in their minimal polynomials. Now $U=(1-\omega)(1-\omega^{-1})$ forces $\omega$ to reduce to 1 above 19. Its order is therefore a positive power of 19, since prime-to-19 roots of unity reduce injectively. Some conjugate of $U$ is at least $2+2\cos(\pi/19)$. Its product with 12 exceeds 47 by $\cos x\ge1-x^2/2$. The degree product is an integer, proving in either case
$$
 \boxed{n_u n_v\ge48.}
$$

## 4. The quadratic lattice

Suppose now $q\in F$, as holds for a full lift over $F$ by the de Rham pairing. Then (3) is **equivalent** to
$$
 q=b_i(x+s_i y),\qquad s_i=(\sqrt{57}-3\eta_i)/4,\qquad x,y\in\mathbf Z .
$$
Indeed for each row the two displayed basis elements give integers for $k=0,\ldots,35$, which suffice by the power basis. The row pairs $(2,6),(1,4),(2,3)$ respectively have determinant $\pm1$. This proves saturation without an index assumption. The [exact calculation](check_bound.py) reduces in $K$ and takes traces by Ramanujan sums. This is the lattice cut out by these necessary pairings alone. Realization of its elements by surfaces is a separate question.

Substituting in (1) gives
$$
 C=(114+6\eta_i\sqrt{57})(x+s_i y)^2,\qquad
 \frac12\mathrm{Tr}_{F/\mathbf Q}C=114(x^2+3y^2).
$$
For $(x,y)=(\pm1,0)$ the larger conjugate is $114+6\sqrt{57}$, strictly between 159 and 160. Every other nonzero pair has mean at least 342. Hence
$$
 \boxed{n_u n_v\ge160,\qquad n_u n_v<342\ \Longrightarrow\ q=\pm b_i.}
$$
For instance, on packet 1 an actual surface in that range must give the [two-plane trace](../geometry/TRACE.md) $T=-228q=\pm(3+\rho)$. This is a prediction with an undetermined sign. To list the necessary coordinates up to a chosen degree product, run `python3 -IB check_bound.py 341` from this directory. The [output](../../logs/bound.log) is included.

The degree of $Z$ in projective space is at least $d^2\max(n_u,n_v)$ by the two linear systems of degree $d$ on $Z$. The product bounds alone thus give factors of at least 7 and 13 respectively. These estimates are for the **full lift with integral multiplicities**. Neither an individual component nor a rational combination with denominators can be assigned those bounds by this argument.
