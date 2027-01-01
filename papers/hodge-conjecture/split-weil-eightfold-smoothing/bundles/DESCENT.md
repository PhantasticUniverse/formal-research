# From Gaussian eigenclasses to one bundle over several branches

**Result.** Applied to [the two Prym families](PRYM.md), the argument below gives one simple rank-eight bundle with trivial determinant and nonzero slice difference, with surjective first-order period map at the crossing. The same descent works on finite unions of curves. For each prescribed $n$ we construct a reduced algebraic germ containing the full order-$n$ Weil neighborhood and one such bundle over it. The data can depend on $n$.

Work over $k=\overline{\mathbb Q}$, choosing the given embedding in $\mathbb C$. The covers, markings, torsion, cycles and moduli charts here are algebraic over this field. All $K$-groups in the descent argument have rational coefficients and use perfect complexes. Write $Y=E_i^8$ with its diagonal Gaussian action. Let
$$
 U=[2+i]^*,\quad u=2+i,\quad v=2-i,\quad M(t)=(t-u^8)(t-v^8)=t^2+1054t+390625.
$$
The 81 numbers $u^av^c$, $0\le a,c\le8$, are distinct by Gaussian factorization. Write $Q$ for the product of the linear factors excluding the two in $M$. Both polynomials are rational.

## 1. The central projection

Choose $e=1\bmod M$, $e=0\bmod Q$ by polynomial interpolation over $\mathbb Q$. On cohomology $e(U)$ projects onto the two determinant lines. This follows by exterior algebra on $H^1$, with eight eigenvectors of each character. The following extra assertion matters for patching.

**On $K_0(Y)$ two classes with equal determinant components in cohomology have the same projection $e(U)$, killed by $M(U)$.**

Indeed choose a rational basis $\alpha_1,\alpha_2$ of the plane given by symmetric divisor products, and use their intersection duals $\beta_j$ in the plane. These exist by [the slot formulas](README.md). The pairing is perfect since the two conjugate top wedges multiply to a nonzero volume class. All other characters are orthogonal to the plane since the top character is $5^8$. The correspondence giving $e(U)$ as a sum of transposed graphs has the same cohomology class as $\sum\beta_j\boxtimes\alpha_j$ by Künneth and duality.

Both correspondences are symmetrically distinguished in the sense of [O'Sullivan, introduction and Corollary 6.2.6](https://arxiv.org/pdf/0908.0626#page=2). The graphs are pushforwards of 1 by homomorphisms. The slot divisors are sums of pullbacks of the origin along homomorphisms to $E_i$. Products, pullbacks and pushforwards here preserve distinguished classes. Homological equality implies numerical equality, so the correspondences agree in rational Chow. The same argument gives $M(U)e(U)=0$. Transport these actions to rational $K_0$ by the Chern character isomorphism on the smooth variety $Y$. This argument needs no assertion of injectivity for arbitrary cycles.

## 2. Infinitesimal comparison

Let $R$ be a local Artin $k$-algebra with residue field $k$ and let $A/R$ deform $Y$ as a polarized abelian scheme with Gaussian action. Then
$$
 \ker(M(U):K_0(A)\to K_0(A))\ \longrightarrow\
 \ker(M(U):K_0(Y)\to K_0(Y))
$$
is bijective. Moreover the restriction kernel on the whole $K_0(A)$ is killed by a polynomial prime to $M$.

Here are details for singular Artin bases. Use [Weibel, Proposition 1.2, proof of Corollary 1.5 and §3](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/hodge%2Bhc.pdf) for Hochschild descent, its André–Quillen description in characteristic zero and the cyclic exact sequence. Absolute forms over $\mathbb Q$ agree with those over $k$ since $k/\mathbb Q$ is algebraic separable.

In Hodge summand $j$ of $HH_n(A)$, a descent term in cohomological degree $q$ uses the sheaf in Hochschild degree $m=q+n\ge j$, given by $\mathcal H^{j-m}(\mathbf L\Lambda^j L_{A/k})$. Cotangent transitivity filters this by terms with $b\le j$ relative forms and $j-b$ factors from the derived exterior powers of $L_{R/k}$. The relative cotangent sheaf is locally free, so the triangle splits locally and the induced homology filtration has the stated pieces. This uses no smoothness of $R$.

On taking cohomology the characters on these pieces occur in
$$
 \bigwedge^b H^0(A,\Omega^1_{A/R})\otimes_R
 \bigwedge^q H^1(A,\mathcal O_A)
$$
tensored with a base module of trivial $U$-action. Indeed the relative forms are invariant forms tensored with $\mathcal O_A$, and the structure-sheaf cohomology of an abelian scheme is the exterior algebra on degree one, free here and compatible with base change. Tensoring with a base module introduces no further cohomology terms, by freeness. Each degree-one module has four copies of each character by the split fibre and the two Gaussian idempotents. A pure eighth power requires $b=q=4$. The inequalities
$$
 b\le j\le q+n
$$
exclude both such powers for $n<0$.

In degree zero they force $j=b=q=4$. Projection to relative forms induces an isomorphism on these primary parts of $HH_0^{(4)}$ onto those of $H^4(A,\Omega^4_{A/R})$. In fact the kernel filtration of the map of exterior complexes uses $b\le3$ in every degree. The latter cohomology group surjects onto its counterpart on $Y$ by base change. Thus $HH_0(A)\to HH_0(Y)$ is surjective on the two primary parts.

The exact sequence $HH_n\to HC_n\to HC_{n-2}$ now excludes both roots on ordinary cyclic homology $HC_n$ for $n<0$ and gives surjectivity at these roots on $HC_0(A)\to HC_0(Y)$. The induction starts below degree $-8$ by descent. All filtrations needed in each degree are finite. The relative exact sequence then excludes the roots on $HC_{-1}(A,Y)$ and $HC_{-2}(A,Y)$.

By [nilpotent comparison and Zariski descent, Cortiñas–Haesemeyer–Weibel, §6](https://arxiv.org/pdf/math/0703133#page=15), these relative groups identify respectively with rational $K_0(A,Y)$ and $K_{-1}(A,Y)$. Equivalently use the affine nilpotent relative comparison and take hypercohomology, with the shift $K_i\mapsto HC_{i-1}$. Thus a power of $Q(U)$ kills each relative group. This also holds on the image of the former in $K_0(A)$. In particular $M(U)$ is invertible on that image and on the obstruction group. A central class killed by $M$ therefore lifts. Correct any lift $x$ by subtracting the unique element of the restriction kernel mapping to $M(U)x$ under $M(U)$. This proves the assertion and the corrected lifts are functorial by uniqueness.

This comparison alone produces virtual classes. It supplies no presentation over the completed smooth disk.

## 3. A class on a reduced base

Let $S$ be the reduced union of finitely many smooth affine pointed branches disjoint away from their common point $s$. Let $X/S$ be the projective abelian family with central fibre $Y$. Write $\widetilde X$ for the pullback to the disjoint union of the branches and $Y_r,E_r$ for the inverse images in $X,\widetilde X$ of the subscheme defined by $\mathfrak m_s^r$.

Suppose each branch has a relative rational cycle with central class $T$. On a smooth branch total space take the corresponding rational sum of structure sheaves. Its degree-four Chern character is the cycle class and the lower terms vanish by the support filtration formula, as in [EIGHT.md](EIGHT.md). This uses restriction of the total character. No flatness of the pushed cycle over the base is needed. Apply $e(U)$ to get branch classes $b$ with common central value $z$ by §1. Fibrewise their full characters are $T$, since the Gaussian cohomological projection works throughout the marked family.

The finite map $\widetilde X\to X$ is proper and an isomorphism away from $Y$. Thus we have an abstract blow-up square of noetherian schemes. By [Kerz–Strunk–Tamme, Theorem A and (1.6)](https://arxiv.org/pdf/1611.08466#page=3), the row
$$
 K_0(X)\longrightarrow K_0(\widetilde X)\oplus\{K_0(Y_r)\}_r
 \longrightarrow \{K_0(E_r)\}_r
$$
is exact in pro-abelian groups, with the second arrow the difference of restrictions. Levelwise rationalization is exact. For this level diagram the ordinary middle homology groups $H_r$ represent the pro-homology, since kernels and cokernels are computed levelwise. Hence **some $r$ has zero transition $H_r\to H_1$**.

Fix such an $r$. Let $c$ be the unique $M$-killed lift of $z$ on $Y_r$ from §2. The difference of $b$ and $c$ on $E_r$ vanishes on all the reduced fibres. By §2 it is killed by a rational polynomial prime to $M$. Choose a multiple $F$ of that polynomial congruent to 1 modulo $M$. Then $(F(U)b,c)$ matches at level $r$. Its transition to level one is the image of an actual $K_0(X)$ class. The normalization component is unchanged by transition, so this class restricts to $F(U)b$ on all branches, with full fibrewise character $T$. No exactness of inverse limits, uniform bound on $r$, or direct gluing of arbitrary bundle representatives was used.

## 4. One simple bundle

The total space is quasi-projective with an ample line. Its perfect classes can be represented by differences of vector bundles, including over the singular base. Clear denominators and write the resulting class as $[P]-[Q']$. For a relative polarization line $L$ of class $H=2\Theta$, relative generation over an affine base gives
$$
 (L^{-b})^s\twoheadrightarrow Q',\qquad (L^{-b})^s\hookrightarrow\mathcal O^t
$$
with locally free kernel and cokernel respectively, the second map by dualizing a generating map. Adding the kernel and cokernel to $P$ and padding with trivial lines gives a bundle $U_0$ of rank $D>8$ with $\mathrm{ch}(U_0)=D+mT$ fibrewise.

Put $V=k^{D-8}$. For sufficiently large $N$ divisible by eight choose a map
$$
 S_0:L^{-N}\otimes V\longrightarrow U_0
$$
on the central fibre with two properties.

* It is a subbundle inclusion. Global generation makes the pointwise rank-drop condition have codimension nine, greater than eight. The incidence bound gives a nonempty open set.
* The equation $aS_0=S_0b$ for global endomorphisms $a$ of $U_0$ and $b$ of $V$ has only simultaneous scalar solutions. To see nonemptiness, at a point all possible rectangular matrices would force $a$ there and $b$ to be the same scalar, by matrix units. Any nonscalar pair thus fails some test at a fresh point. Cut down the finite-dimensional solution space using one such matrix at a time at distinct points. After fixing these finitely many tests, high twisting interpolates the prescribed values by Serre vanishing. This witnesses the open condition of minimal kernel dimension. The interpolating test map itself need not have full rank.

The two opens meet. The map extends after shrinking by relative Serre vanishing applied also to the central ideal. Properness keeps the cokernel $G$ locally free. By duality and vanishing $\operatorname{Ext}^{0,1}(U_0,L^{-N}\otimes V)=0$ on the central fibre. Each endomorphism of $G$ thus lifts to one of $U_0$ preserving the image, hence is scalar. Simplicity persists on shrinking. Twist by $L^{-(D-8)N/8}$ and then a flat eighth root of the inverse residual determinant locally, rigidifying along zero. Such a root exists étale locally by the dual abelian scheme. This gives the claimed rank-eight bundle with fibrewise character
$$
 \big(D-(D-8)e^{-NH}\big)e^{-(D-8)NH/8}+mT
$$
since $\Theta T=0$. Its [diagonal slice difference](README.md) is $768m\ne0$. No minimal multiplier or slope stability is asserted.

For the two abstract branches of [PRYM.md](PRYM.md) this produces the **same** bundle on the common fibre. All sixteen first-order directions therefore lift. The existence proof uses a singular parameter space and gives no simultaneous smooth lifting theorem.

## 5. Reduced germs containing any prescribed finite neighborhood

**For each fixed $n\ge1$** one can take a reduced union of at most $\binom{n+15}{15}$ smooth algebraic curve germs in a common pointed étale chart of the Weil space. Their union contains the full order-$n$ neighborhood of the point representing $Y$, and one simple bundle as in §4 extends over that union. For this corollary even the following elementary families suffice.

Vary one elliptic curve with level through $E_i$, repeating it eight times in the rotation model. Each of the four [rotation slot forms](README.md) is a combination of projection and addition divisors throughout. Their product gives the two rational determinant classes after taking real and imaginary coefficients. For $D\in U_4(\mathbb Q(i))$ take at the centre
$$
 H_D=m\,\operatorname{diag}(D,1_4)
 \begin{pmatrix}1_4&i1_4\\1_4&-i1_4\end{pmatrix}
$$
from rotation to diagonal coordinates, with $m$ clearing denominators. It intertwines the Gaussian actions and scales the product polarization by $e=2m^2$. Transport its kernel inside the $e$-torsion and quotient the varying source by it, étale locally. The action descends. To check polarization descent, write the quotient as $q$ and source polarization as $\lambda$. Factor $e\lambda=gq$. Then $g^\vee$ kills the kernel of $q$ by finite étale transport from the centre, so $g^\vee=\mu q$ and $q^\vee\mu q=e\lambda$. This is symmetric, positive and principal by pullback and degree. Pushforward of the two determinant classes still spans the required plane by isogeny. Choose rational coefficients on each curve giving $T$ at the centre.

Use antiholomorphic graph coordinates for tangent vectors. The repeated elliptic direction is the identity, so the transported direction is $H_D\overline{H_D}^{-1}$ with off-diagonal blocks $D,D^t$. These directions are Zariski dense in the sixteen-dimensional matrix space. Indeed a rational basis of skew-Hermitian matrices is also a complex basis of the matrix space, and the Cayley map $Z\mapsto(1+Z)(1-Z)^{-1}$ is birational. More explicitly, a homogeneous polynomial of degree $n$ vanishing on the Cayley images of all tuples in $\{0,\ldots,4n\}^{16}$ is zero. Clearing $\det(1-Z)^n$ gives degree at most $4n$ in each coordinate, so grid interpolation applies. The grid consists of actual skew-Hermitian matrices, with invertible $1-Z$.

Choose a basis of evaluation functionals in degree $n$ from these directions. They are projectively distinct and also detect every lower homogeneous degree by multiplication up to degree $n$. The curves can be simultaneously embedded as closed germs in one étale chart. For a pointed immersion at the tangent level $f:C\to W$ and étale coordinates $u:W\to\mathbb A^{16}$, choose a complementary linear inclusion $J:k^{15}\to k^{16}$. Then $(c,z)\mapsto u(f(c))+Jz$ is étale at the origin. Its base change by $u$ contains the curve as the graph $(f(c),c,0)$. Take the pointed fibre product of these finitely many étale neighborhoods over $W$ and shrink. Distinct tangent lines make the pairwise intersections reduced at the centre by Nakayama, with no other intersections after shrinking.

Let $\mathfrak m$ be the maximal ideal in this regular local chart. Any equation of the union with order $d\le n$ would have a nonzero homogeneous initial form vanishing on all selected directions by substitution of curve parameters. Thus the ideal of the reduced union lies in $\mathfrak m^{n+1}$. This is an **embedded union**. Its possibly complicated conductor at the origin is allowed in §3. Apply §§3–4 to obtain the bundle. Pointed étale coordinates preserve all these infinitesimal neighborhoods.

For example, $n=2$ uses at most 136 curves, and $n=3$ at most 816. The order of the quantifiers is essential. The branch set, isogenies, cycle multiplier, twist, and central bundle can change with $n$. Fixed rank alone does not bound Hilbert polynomials. No single compatible formal bundle or bound on the complexity of a presentation follows.

**Scope.** The rational character projector selects a specific rational plane with algebraic branch cycles. Arbitrary real Hodge tensors need not lie in that plane or come with such cycles. Projectivity supplies the cycles, polarization and generating sections. Rational Chow, isogenies and denominator clearance control multiples, without integral saturation or torsion information. The argument neither constructs new classes on arbitrary compact Kähler tori nor settles the rational Hodge conjecture.
