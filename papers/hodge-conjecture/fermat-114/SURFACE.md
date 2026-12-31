# Degree 114 · An explicit twist for the surface search

Work with one of the three **ordered** representatives $a$ from [the period calculation](audit/period/AUDIT.md). Write $d=114$, $N=d^5$, $K=\mathbf Q(\zeta_d)$ and $K^+=K\cap\mathbf R$. The first slot is 1. The Pham cycle, orientation, pushforward action on homology and residue convention in that note are part of the statement. Put $\gamma=\zeta_d^{38}-\zeta_d^{76}=i\sqrt3$ and $c=(g_0^{76}-g_0^{38})P_O\delta$. A surface cycle here is a finite rational linear combination of surfaces.

**Result.** The marked class has a specific real normalized period $t$ of degree **2,052** over $\mathbf Q$. Any surface cycle over a number field whose projection is precisely $c$ requires that field to contain $\mathbf Q(t)$. Given algebraicity over $\mathbf C$, this bound is attained for rational cycles. The search can be made on the explicit diagonal fourfold
$$
Y_a:\quad \kappa x_0^{114}+x_1^{114}+\cdots+x_5^{114}=0,\qquad
\kappa=t^{114}\in K^+,
$$
over a field of degree **18**, with a single target period equal to **1**. [twists.csv](twists.csv) gives all three diagonal coefficients exactly. This is a reduction of the search. No polynomial ideal of a surface meeting the test has been found here.

## 1. The real parameter and its degree

With $B_a=D_a/(2\pi i)^2$, $w_a=\prod_j(1-\zeta_d^{a_j})$ and $H_a$ the positive radical from [radicals.csv](audit/period/radicals.csv), put
$$
 t=\frac{1}{(2\pi i)^2}\int_c R_a=-\gamma B_a
 =-\frac{\sqrt3\,w_a H_a}{2N}.
$$
In fact $w_a=\prod_j 2\sin(\pi a_j/d)>0$, using $\sum a_j=3d$. Thus choose the **negative real** root of $\kappa$. By the [period field proof](audit/period/FIELD_CHECK.md), $K(t)=K(B_a)$ has degree 114 over $K$, and $\kappa$ is in $K^+$. The proof uses both 2-adic and 3-adic valuations. For a cycle giving just a **nonzero** projection, it gives the weaker necessary condition $228\mid [L:\mathbf Q]$ on its field of definition $L$.

Read each row of [twists.csv](twists.csv) as an exponent vector. Multiply the indicated powers of $2,3,19$ and $s_j=2\sin(\pi j/114)$ for $1\le j\le56$. The result is $\kappa$. The [exporter](check_twist.py) folds $s_j=s_{114-j}$, uses the duplication and triplication identities in the field proof, and replaces $\sqrt{57}$ by $s_{38}\prod_{k=1}^9s_{6k}$. All exponents are integers. The even-indexed sines have even total exponent.

Here is a small certificate that $\mathbf Q(\kappa)=K^+$. Write $\epsilon=\exp(\pi i/d)$ so that $s_j=(\epsilon^j-\epsilon^{-j})/\epsilon^{57}$. The number
$$
 (2N)^{228}\kappa^2=(3 w_a^2)^{114} H_a^{228}
$$
uses only integral powers of these sines and the three primes. Reduce at $p=2282281$ by $\epsilon\mapsto111191^u$ for each of the 18 integers $1\le u<57$ prime to 114. Each is odd and prime to 228. The program checks primality, exact order 228, and nonvanishing denominators. It obtains [18 distinct residues](logs/twist.log) on each row, both from this expression and from the exported twist. These are reductions, at a fixed prime, of conjugates under the indicated automorphisms of $\mathbf Q(\epsilon)$. Distinct reductions imply distinct conjugates. Since $[K^+:\mathbf Q]=18$, even $\kappa^2$ generates $K^+$.

Now $K^+\subset\mathbf Q(t)\subset\mathbf R$, and adjoining the nonreal quadratic extension $K/K^+$ gives $K(t)$. Hence
$$
 [\mathbf Q(t):\mathbf Q]=[K(t):\mathbf Q]/2=36\cdot114/2=2052.
$$
For a cycle defined over $L$ with $P_O[Z]=c$, the normalized $R_a$ period belongs to $L$ by [algebraic de Rham comparison for cycles](https://link.springer.com/article/10.1007/s12215-020-00562-x). It equals $t$ even if $Z$ has additional components in other character spaces. This proves necessity without assuming algebraicity of the marked packet.

## 2. Change of variables and descent

Let $\phi:Y_a\to X$ multiply the first coordinate by $t$. Define $R'_a$ by the same residue with the displayed equation of $Y_a$ in the denominator. The determinant in the volume form and the monomial give $\phi^*R_a=t^{a_0}R'_a=tR'_a$. Therefore for any rational surface cycle $Z'$ on $Y_a$,
$$
 P_O[\phi_*Z']=c\quad\Longleftrightarrow\quad
 \frac{1}{(2\pi i)^2}\int_{Z'}R'_a=1 .
$$
The reverse implication uses the one-dimensional character lines and the Galois covariance of the Betti **ratios** at all 36 unit multiples. It does not require numerical recognition of a Gamma value.

Suppose the marked class is algebraic over $\mathbf C$, as argued in [the carrier and transfer proof](FERMAT_114.md). Take a representative over $\overline{\mathbf Q}$. To justify this step, each component lies in a flat projective family in a Hilbert scheme over $\overline{\mathbf Q}$. Choose a geometric irreducible component containing its point after base change. A closed algebraic point on that component gives the same Betti class, since fibres over the connected component are algebraically equivalent. Scheme fibres may be replaced by their fundamental cycles. Pull the resulting cycle to $Y_a$. Its normalized period is 1. Enlarge its coefficient field to a finite extension of $K^+$ and average the cycle over the embeddings over $K^+$. The normalized period of every conjugate is still 1 by algebraic de Rham functoriality. The averaged cycle is defined over $K^+$.

Push back via $\phi$, then apply $P_O$. The projector descends to $\mathbf Q$ as a correspondence. Its rational coefficients are Ramanujan sums divided by $N$, invariant under raising every coordinate rotation to the same unit power, which permutes the graphs under Galois. This gives a representative over $\mathbf Q(t)$, proving conditional attainment. A primitive class has degree zero. The nonzero $c$ cannot itself be the class of a single effective surface. A single effective surface with the right **projection** would suffice.

## 3. Eighteen algebraic intersections determine the period up to sign

For a rational surface cycle $Z'$ defined over $K^+$ put $q=(2\pi i)^{-2}\int_{Z'}R'_a\in K^+$. The $a$ coordinate of $P_O\phi_*[Z']$ in the Pham basis is $-\gamma q$. Put $h=\zeta_d+\zeta_d^{-1}$ and $v=P_O[Z']$. The diagonal rotations commute with $\phi$. The [packet pairing](audit/period/AUDIT.md) gives
$$
 m_k=v\cdot (g_0^k)_*v
 =\frac3N\mathrm{Tr}_{K/\mathbf Q}\big(w_a q^2\zeta_d^k\big),\qquad 0\le k<18 .
$$
Either sign in the exponent gives the same trace. If $q^2=\sum_{j=0}^{17}y_jh^j$, this is a rational system in $y$. It is invertible. The relative traces $\zeta_d^k+\zeta_d^{-k}$ have degrees $k$ in $h$ with nonzero leading coefficients, starting with 2. They form a basis, multiplication by $w_a$ is invertible, and the field trace pairing is perfect.

[moments.py](moments.py) expands $w_a$ in 64 terms, uses the Ramanujan sum for the field trace and checks all three inverses over $\mathbf Q$. [Target vectors and synthetic controls](logs/moments.log) are independent of surface discovery. To test data use `python3 -IB moments.py 0` followed by the 18 rational values in order, written as integers or fractions. Supply intersections **after projection**, including any excess intersections. For instance the first entry for the target is $1/42224004$, the same for all three packets. This number alone cannot distinguish the packets or the sign.

For a nonzero actual hit, take either square root of the recovered element in $K^+$ and check the sign once, for example by a signed intersection of $\phi_*Z'$ with $E_{-a}\delta$. The latter is $-\gamma q w_a/N$ with the fixed marking. Write $1/q=f(h)$ for a rational polynomial of degree below 18. Then the explicit signed combination
$$
 \phi_*\, f\big((g_0)_*+(g_0^{-1})_*\big)\,P_O Z'
$$
represents $c$. In particular a single nonzero hit over $K^+$ suffices. The sum of the two graph correspondences is defined over $K^+$, since complex conjugation exchanges the rotations. For this formula, verifying $q$ directly by residues also suffices.

## 4. What to search for

For a proper complete intersection in $\mathbf P^5$ given by $f_1=f_2=f_3=0$ with $F_{Y_a}=\sum f_j g_j$, let $J$ be the determinant of the Jacobian of $(f_1,g_1,f_2,g_2,f_3,g_3)$ in slot order. Let $C_a$ be the coefficient of $x^{d\mathbf 1-a-\mathbf 1}$ in $J$. By [Villaflor Loyola, Theorem 1.2](https://arxiv.org/pdf/1812.03964#page=2),
$$
 q=\frac{C_a}{2\kappa d^6}.
$$
Indeed the Hessian determinant is $\kappa[d(d-1)]^6\prod_j x_j^{d-2}$ and the Jacobian ideal is generated by the $x_j^{d-1}$. Thus a nonzero socle coefficient over $K^+$ is enough. The [binomial obstruction](audit/transfer/EXPLICIT.md) excludes two independent linear or quadratic binomial relations even with extra equations, since diagonal rescaling preserves their form. [Two working auxiliary curves](AUXILIARIES.md) illustrate the socle calculation in lower dimension. Neither gives the required surface by taking a join with points.

### Orientation check for the determinant test

The absolute sign matters for the fourfold criterion. Calibrate the residue convention of the [period audit](audit/period/AUDIT.md) on a quadric of dimension $2m$, for $m=1,2$. In consecutive coordinate pairs put $u_j=x_{2j}-i x_{2j+1}$, $v_j=x_{2j}+i x_{2j+1}$ for $0\le j\le m$. Take the plane $u=0$ in $\sum u_jv_j=0$. In the chart $v_0=1$ take its tube $u_j=\tau\bar v_j/S$, where $S=\sum |v_j|^2$ and $\tau$ goes counterclockwise around zero. This defines the circle fibre intrinsically using the Hermitian metric, with a phase change on chart overlap. The omitted hyperplane in the base has measure zero.

In the order $u_0,v_0,\ldots,u_m,v_m$ the chart volume pulls out $-(2i)^{-m-1}$. Replace $du_0$ by $d\tau$ in the wedge with the remaining pairs. The determinant from the $d\bar v$ terms is $\tau^m/S^{m+1}$ by the rank-one determinant formula. Since $d\bar v\wedge dv=2i\,d\Re v\wedge d\Im v$ and $\int_{\mathbf C^m} S^{-m-1}\,dV=\pi^m/m!$, normal-circle-first integration with the Tate normalization gives
$$
 -\frac{1}{(2i)^{m+1}m!}.
$$
The determinant expression in the printed convention gives $(2i)^{m+1}/(2^{2m+2}m!)$. They agree for $m=2$, giving $-i/16$, and have opposite signs for $m=1$. The calibration applies at degree 114 by pulling back along the coordinatewise 57th power map. Both the degree of the cover over the plane and the pullback factor on the volume form are $57^{2m+1}$, with the pulled-back monomial $\prod x_j^{56}$. The determinant acquires $57^{2m+2}$, cancelled by the change in the degree denominator. The diagonal twist is an invertible change of coordinates. Only the fourfold uses a signed determinant period in this package.

### A general search without complete intersections

There is also a slower exhaustive procedure without the complete intersection assumption. Enumerate homogeneous ideals over $K^+$ by increasing finite descriptions of their generators, using the power basis of $h$. Keep integral surfaces contained in $Y_a$ over $K^+$, allowing geometrically reducible base change. For the first nonzero $m_0$, compute the remaining moments. The test is exact in principle. Since $P_O$ is self-adjoint and idempotent, one projector suffices in $m_k$. For any two surface components $A,B$ the degree of their intersection in the smooth fourfold equals
$$
 \sum_{j=0}^4(-1)^j\chi\big(\mathrm{Tor}^{\mathcal O_{Y_a}}_j(\mathcal O_A,\mathcal O_B)\big).
$$
This is the Euler characteristic of the derived tensor product. Riemann–Roch gives the equality since the Chern characters begin in codimension two with the fundamental classes. Smoothness bounds the local resolution length. Graded syzygies over the homogeneous coordinate ring through the next differential suffice after sheafification, and Euler characteristics are obtained from Hilbert polynomials at zero. This accounts for translates that meet improperly. One can compute over a common splitting field.

The trace construction of §2 guarantees a nonzero summand **if** the geometric argument is accepted. Hodge–Riemann positivity on primitive $(2,2)$ classes detects it by $m_0>0$. This is a conditional termination argument for finding a nonzero projection. The enumeration has no useful runtime bound and has not been carried out. The bounded rational-curve search on the [carrier](audit/geometry/BOUND.md) concerns a different variety. Its degree bound is not a bound on a target surface.

## 5. Integral scale and a single smooth representative up to scale

Put $D=337792032$. For each marking, **$Dc$ is primitive in integral middle homology** and $(Dc)^2=2702336256$. Here primitive in the lattice also means indivisible. This is a Betti statement, with no claim of integral Chow surjectivity.

Indeed for $0\le k<114$,
$$
 N(c,g_0^k\delta)=\mathrm{Tr}_{K/\mathbf Q}
 \left((\zeta_d^{76}-\zeta_d^{38})w_a\zeta_d^{-k}\right).
$$
[check_index.py](check_index.py) computes all the traces by two finite expansions. Their gcd with $N$ is 57. All translates of $\delta$ have the same list of pairings, since their action on this orbit is through the first rotation. By [Pham's generation theorem](https://arxiv.org/pdf/1005.1733#page=5) the translates generate integral primitive homology. A linear plane given by three opposite-phase pairs has degree one and completes this to a generating set of full middle homology, as in [Sertöz, §1.5](https://arxiv.org/pdf/1803.08068#page=6). It pairs to zero since scaling a pair fixes the plane and acts nontrivially on every target character. Thus $N/57=D$ clears all pairings. Poincaré unimodularity proves integrality. The [pairings](logs/index.log) even take the value 1 after scaling. The square follows from $c^2=456/N$.

There is a useful stronger geometric target. **Given algebraicity**, one can ask for a single smooth geometrically integral surface $S\subset X$ over $\mathbf Q(t)$ with
$$
 [S]=m c+nH^2,\qquad
 \deg S=114n,\qquad
 (2\pi i)^{-2}\int_S R_a=m t
$$
for some positive integers $m,n$, where $H$ denotes the hyperplane class. Necessarily $D\mid m$. No assertion that $m=D$ is sufficient is intended. The divisibility concerns this two-term class, not the projection of a surface with other primitive components.

Here is the construction with choices specified up to a vector bundle resolution and general sections. It uses the classical smoothing method of [Kleiman, §5](https://www.numdam.org/item/PMIHES_1969__36__281_0.pdf#page=18).

1. On $Y_a$ use §2 and the rational projector to represent exactly the pullback of $c$ over $K^+$. Clear denominators by $m$ and write the resulting cycle as $\sum n_j[Z_j]$. Form $-\sum n_j[\mathcal O_{Z_j}]$ in the Grothendieck group. It has rank and first Chern class zero and second Chern class $m\phi^*c$ in cohomology by the leading term of the Chern character.
2. Resolve coherently by vector bundles on the smooth projective fourfold and write this difference as $[A]-[B]$. Take a surjection $\mathcal O(-b)^l\to B$ for $b$ sufficiently large with kernel $C$. Then $E=A\oplus C$ has this class plus $l$ copies of $\mathcal O(-b)$. Add trivial summands if needed for rank $r\ge 3$. The first Chern class is a multiple of $H$. Consequently $c_2(E(k))=m\phi^*c+nH^2$ for some integer $n>0$ once $k$ is large.
3. Take $r-1$ general sections of $E(k)$. Their maximal minors define the surface. Global generation makes the universal evaluation onto the matrix space surjective in each fibre. Rank at most $r-3$ has expected codimension six and is avoided. The rank $r-2$ stratum is smooth of codimension two, and generic smoothness gives a smooth locus of the expected dimension for general sections. It is nonempty since $c_2(E(k))$ has positive degree, and its class is this second Chern class by the degeneracy locus formula. The open conditions can be achieved over the infinite field $K^+$.
4. For geometric connectedness use the maximal-minor exact sequence
$$
 0\to\mathcal O^{r-1}\to E(k)\to\mathcal I_S\otimes\det E(k)\to0
$$
on the twist before transport. Locally the map splits off $r-2$ identities and leaves a column of two local equations at a rank drop. Tensor by the inverse determinant. The outer vanishings needed for $H^1(\mathcal I_S)=0$ follow by Serre duality and Serre vanishing, since the other bundles now have twists $-rk$ and $-(r-1)k$ times fixed bundles. Hence the smooth surface is geometrically connected and thus geometrically integral. Transport it by $\phi$.

This gives a determinantal construction **from a Chow lift**. The unknown initial cycle or equivalent bundle remains essential. The recipe does not supply the entries of a matrix for an exceptional surface.
