# The marked join of two Fermat threefolds

Let $d=114$ and let $A,B$ be degree-$d$ Fermat threefolds with ordered blocks of five coordinates each. Let $X$ be the Fermat eightfold in the ten slots. Use the incidence correspondence of multiplicity one, with its projective line fibres carrying their complex orientation. Write $J$ for its action on homology, taking a product cycle to its union of projective lines with multiplicities, and $T$ for the cohomological action by pullback to the bundle and proper pushforward to $X$. This calculation determines the sign of the map itself, independently of computing its composition with the transpose.

For every factor and for $X$ use the first constant slot, $\epsilon=e^{\pi i/d}$, $\zeta=\epsilon^2$ and
$$
\delta_n=\prod_{j=1}^{n+1}(1-g_j)
\left\{[\epsilon:y_1:\cdots:y_{n+1}]: y_i\ge0,\ \sum y_i^d=1\right\}.
$$
The orientation is $dy_1\wedge\cdots\wedge dy_n$, and $g_j$ rotates by $\zeta$ acting by pushforward. For a word $a$ with nonzero entries and sum divisible by $d$, let $e_a=E_a\delta_n$, where $E_a$ projects onto eigenvalues $\zeta^{a_j}$. The constant slot belongs to the first block in $X$.

**Result in block order.** In these conventions,
$$
\boxed{J(e_a\times e_b)=d\,e_{(a,b)},\qquad
T(\mathrm{PD}(e_a)\boxtimes\mathrm{PD}(e_b))=-d\,\mathrm{PD}(e_{(a,b)}).}
$$
The second sign comes from Poincaré duality on a product of odd cycles. For $a=(1,25,43,57,102)$ and $b=(39,63,68,80,92)$ sorting the slots gives $\beta=(1,25,39,43,57,63,68,80,92,102)$ by seven inversions. It changes both signs. Thus **the sorted cohomological matrix is $114 I$** on the basis below.

## 1. The link over the second block

Use $F_B(z)=\sum_{j=0}^4 z_j^d$ in $\mathbf C^5$. In each coordinate take the oriented ray difference $[0,\infty)-\zeta[0,\infty)$ and call the oriented product $R$. Its link $L$ is oriented boundary first in the sense that outward radial vector followed by $L$ orients $R$. A section $F_B=1$ on these rays, rescaled to the unit sphere, yields the same oriented link. With the Hopf map $\pi:S^9\to\mathbf P^4$ we claim
$$
[\pi_*L]=[\mathrm{tube}(\delta_B)]\quad\text{in }H_4(\mathbf P^4\setminus B).
$$
Here the tube uses a counterclockwise normal circle first.

To verify this let $b$ be any admissible five-slot word, $h=\sum b_i/d$, $w_b=\prod(1-\zeta^{b_i})$, and $\Omega$ the Euler contraction of the ordered coordinate volume. For $\eta_b=z^{b-\mathbf1}\Omega/F_B^h$, direct restriction to $F_B=1$ gives
$$
\int_{\pi_*L}\eta_b=
\frac{w_b}{d^4}\frac{\prod_i\Gamma(b_i/d)}{\Gamma(h)}.
$$
Indeed on the positive branch $\Omega=dz_0\cdots dz_3/z_4^{d-1}$, with positive orientation since the radial coordinate crosses four slots. Substitute $s_i=z_i^d$ and take the Dirichlet integral.

For the tube integral use $z_0=\epsilon$ and $r=\sum_{i>0}z_i^d$ circling 1. The radial differential crosses **three** slots, giving a minus sign. Put $x=b_0/d$. Dividing the tube integral by $2\pi i$ gives
$$
-\frac{\epsilon^{b_0}}{d^4}\prod_{i>0}(1-\zeta^{b_i})
\frac{\prod_{i>0}\Gamma(b_i/d)}{\Gamma(h-x)}
\mathop{\rm Res}_{r=1}\frac{r^{h-x-1}\,dr}{(r-1)^h}.
$$
The residue is $\Gamma(h-x)/(\Gamma(h)\Gamma(1-x))$. Reflection and $\epsilon^{b_0}\sin(\pi x)=(\zeta^{b_0}-1)/(2i)$ give exactly the same integral as above after restoring $2\pi i$.

The tube map $H_3(B)\to H_4(\mathbf P^4\setminus B)$ is an isomorphism over $\mathbf Q$ by the Gysin sequence, since $H_5(\mathbf P^4)=0$ and intersection $H_4(\mathbf P^4)\to H_2(B)$ is an isomorphism over $\mathbf Q$. By the primitive Fermat decomposition the $e_b$ give all the character lines in $H_3(B)$, and each displayed period is nonzero. Thus testing these forms proves the link claim. In particular there is **no extra covering degree** in this comparison.

## 2. The local intersection

Let $v$ be an oriented three-cycle on $B$. In $\mathbf C^5$ let $C(v)$ be its complex-line cone, oriented by $v$ followed by the complex fibre. The local intersection at the origin satisfies
$$
R\cdot C(v)=\delta_B\cdot v.
$$
Here is the orientation check. The links are disjoint since the rays away from 0 have $F_B>0$. Bound $L$ by a five-chain $D$ in $S^9$ and replace the inner portion of $R$ by that cap, leaving a radial annulus. Relative intersection is unchanged since the difference bounds in the ball and the outer boundaries are disjoint. After generic perturbation the cap meets the cone in the sphere. Moving the outward radial direction of the cone past $D$ gives $(-1)^5$. The oriented link of $C(v)$ is **minus** $v$ followed by the positive circle, because the radial vector crosses the three base slots. The sphere orientation is the complex orientation of $\mathbf P^4$ followed by the positive circle. These two minus signs cancel, giving $(\pi_*D)\cdot v$ in $\mathbf P^4$.

By §1 the boundary of $\pi_*D$ can be changed to the tube of $\delta_B$ by a chain in the complement, without affecting intersection with $v$. Replace the resulting chain by the normal disk bundle over $\delta_B$, since their difference is a cycle in $H_5(\mathbf P^4)=0$. The disk is oriented normal first, so its intersection is $\delta_B\cdot v$. The arguments use oriented chains and extend by linearity. Chain intersections may be taken transverse away from boundaries.

For any three-cycle $u$ on $A$ the only intersection of $\delta_X$ with $J(u\times v)$ is at the $A$ end, again because $F_B>0$ on every nonzero second block of the Pham rays. Near this end the local product chart in $X$ is
$$
([\epsilon:y_1:\cdots:y_4],z)\longmapsto
[\epsilon:(1-F_B(z))^{1/d}y_1:\cdots:(1-F_B(z))^{1/d}y_4:z].
$$
It uses the branch near 1. On $F_B(z)=0$ the chart is the ordinary product. On the rays it identifies the marked cycle with $-\delta_A\times R$. Indeed the ordered eight free simplex coordinates consist of the four nonconstant first-block coordinates followed by $z_0,\ldots,z_3$. Replacing the fourth first-block differential by $dz_4$ in the simplex constraint gives a negative coefficient and crosses four slots. By contrast the join is $u\times C(v)$ in its product orientation. Interchanging $R$ and $u$ contributes $(-1)^{5\cdot3}$, and therefore
$$
\boxed{\delta_X\cdot J(u\times v)=(\delta_A\cdot u)(\delta_B\cdot v).}
$$

## 3. Reading off the scalar

For the Pham intersection form, opposite lines in dimension $n$ pair by $w_a/d^{n+1}$ up to the common dimension sign, and other lines pair to zero. This is [Pham's presentation in Looijenga, §2](https://arxiv.org/pdf/1005.1733#page=4). In dimension eight the sign is positive. The two dimension-three signs are identical and cancel, as do the two signs in $w_{-a}=-w_a$, $w_{-b}=-w_b$. Thus the right side of the boxed formula is $w_a w_b/d^8$ for $u=e_a,v=e_b$. Equivariance puts their join on the single concatenated line, whose generator pairs with $\delta_X$ by $w_a w_b/d^9$. Division gives $+d$.

Using the convention $\int\mathrm{PD}(u)\wedge\eta=\int_u\eta$, one has $\mathrm{PD}(u\times v)=-\mathrm{PD}(u)\boxtimes\mathrm{PD}(v)$ for these dimensions. This follows by moving the second dual past a test form of degree three. Complex line integration has even degree. Hence the cohomological action has scalar $-d$. Finally a permutation of the slots induces its sign on the marked homology generators. For the indicated shuffle this also follows directly by orienting the nonconstant simplex coordinates, since the initial slot stays fixed.

## 4. Finite Betti model

Let $u$ run over the 36 units modulo $d$. On the source take the rational basis
$$
s_j=\sum_u\zeta^{uj}\mathrm{PD}(e_{ua})\boxtimes\mathrm{PD}(e_{ub}),
\qquad 0\le j<36,
$$
and on the sorted target take $t_j=\sum_u\zeta^{uj}\mathrm{PD}(e_{u\beta})$. Here labels are pushforward labels. For pullback-character labels simultaneously negate all three words. The bases are rational by Galois permutation and independent by the cyclotomic power basis.

Put $G_{jk}=\mathrm{Tr}_{K/\mathbf Q}(w_\beta\zeta^{j-k})$ with $K=\mathbf Q(\zeta)$. The source product pairing has a minus sign from interchanging degree-three factors. Thus **after multiplying both Gram matrices by $d^9$**, the source matrix is $-dG$ and the target matrix is $G$. In sorted order the join is $d I$, its adjoint is $-I$, and $T^tT=-d I$. The unsorted order gives $-d I$ and $+I$ instead. These matrices verify the pairing multiplier $-114$ on this 36-dimensional diagonal orbit. The local calculation above also applies separately to arbitrary admissible pairs of threefold characters.

[gram.csv](gram.csv) contains $G$. The [verifier](check_join.py) computes it by two trace calculations, tests nonsingularity by exact elimination and checks both matrix identities. It does not assume that a chosen Hodge class already comes from an explicit divisor.

~~~sh
python3 -IB check_join.py
python3 -IB check_join.py --csv | cmp - gram.csv
~~~

## 5. A two-entry source for the signed marking

Put $\gamma=\zeta^{38}-\zeta^{76}$. Since $1-2\zeta^{19}=-\gamma$, the sorted join has the explicit rational input and output
$$
T\left(\frac{s_0-2s_{19}}{114}\right)=t_0-2t_{19}
=\mathrm{PD}\left((g_0^{76}-g_0^{38})P_{U\beta}\delta_X\right).
$$
Here $P_{U\beta}=\sum_u E_{u\beta}$. The source has type $(3,3)$ since the two ages are 2 and 3 in either order for every unit. The target has square $1596/d^9$.

For clarity, give a word $v$ the signed profile $p(v)_j=\#(v_i=j)-\#(v_i=d-j)$ for $1\le j\le56$. The marked profile of a homology class uses its coefficients on $e_{u\beta}$ with these weights. The odd separator has values $4\chi_3(j)/9$ on units, $2\chi_3(j/2)/9$ when $\gcd(j,d)=2$, and zero elsewhere, with $\chi_3$ the nontrivial character modulo 3. It evaluates on $p(u\beta)$ to $2\chi_3(u)$. The displayed target therefore has separator evaluation $-72\gamma$, giving 216 after multiplication by $\gamma$. This is the same evaluation as the three marked sextuples, by the same direct test. In contrast, $t_0$ alone has zero marked profile by pairing $u$ and $-u$. This distinction matters when translating a single-word profile calculation to a rational Betti class.

The formula specifies a Betti input to a geometric correspondence. Obtaining a selected algebraic representative of that input and measuring its periods remain separate tasks.
