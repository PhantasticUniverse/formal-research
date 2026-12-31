# A split cylinder for the second Fermat threefold character

Take $d=114$, $X=\{\sum_{i=0}^4 z_i^d=0\}$, $h=(-9,3,-4,2,8)$ and $\alpha_2=(39,63,68,80,92)=-17h\bmod d$. Write $Y=X/\ker\chi_h$ and $p:X\to Y$. Use rational cohomology, extended to a splitting field for individual characters. We use pullback characters. The cubic comes from [TBI's second source](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-EXPLICIT-ALPHA2-SOURCE-20261231.md), here with its second coefficient varying.

Let $C$ be the smooth projective normalization of the relative 27-line cover below, which is connected by the [explicit parametrization](../lines/LINES.md). Let $\Phi:H^1(C)(-1)\to H^3(Y)$ be its incidence cylinder and $\Psi:H^1(C)(-1)\to H^3(X)$ the cylinder pulled up to $X$. Superscript $t$ means algebraic transpose with the usual Poincaré pairings. Then
$$
\boxed{\Phi\Phi^t=-6\,\mathrm{id}_{H^3(Y)},\qquad
\Psi\Psi^t=-6d^3\,\mathrm{id}_{H^3(X)^{\ker\chi_h}}.}
$$
In particular $-\Psi^t/(6d^3)$ is a specified right inverse on the invariant part. The unit-character summand of its image is exactly the $-5$ eigenspace of line adjacency in the unit-character part of $H^1(C)$. It has dimension 36, one per unit. Neither an arbitrary splitting of Hodge structures nor a choice of supporting divisors enters these maps.

## 1. A torus isomorphism

Use $A=7h=13\alpha_2\bmod d=(51,21,86,14,56)$. In the chart $z_4\ne0$ write $x_i=(z_i/z_4)^d$ and $w=\prod_{i<4}(z_i/z_4)^{A_i}$. On the coordinate torus $Y$ has equations $1+\sum_{i<4}x_i=0$, $w^d=\prod_{i<4}x_i^{A_i}$. For $q\in\mathbf G_m$ put $c=q^{38}$ and consider
$$
M_q:\quad t u^2+c t^3+r s^2+r^2u+s u^2=0
\qquad\text{in }[r:s:t:u].
$$
On $u=1$ the map to $Y$ is
$$
(x_0,x_1,x_2,x_3,w)=(t/s,c t^3/s,rs,r^2/s,q^7rt).
$$
It has degree one on the tori. Indeed $q^{114}=x^h$ with $x_4=1$ and $q^7=w/(x_0x_2)$. Hence
$$
q=(w/(x_0x_2))^{49}/(x^h)^3,\quad
s=x_2^2q^{38}x_0^3/(x_3x_1),\quad r=x_2/s,\quad t=x_0s.
$$
The first four exponent rows have determinant $-114$ and the Kummer relation is primitive. On $X$ the parameter is simply $q=\prod_i z_i^{h_i}$. With $\zeta=e^{2\pi i/d}$ and $\nu=\zeta^{38}$, deck rotation $q\mapsto\zeta q$ acts by
$$
(r,s,t,u)\longmapsto(\nu^{-1}r,\nu s,\nu t,u),
$$
fixing the $x_i$ and multiplying $w$ by $\zeta^7$.

Let $B$ be the $q$ line with $0,\infty$ and $q^{114}=-2^{18}/3^{15}$ deleted. These are precisely the exclusions needed for a smooth family over the coefficient torus. At $u=0$ the gradient cannot vanish. At $u=1$ the three affine partials give $r=-s^2/2$, $s^3=1$, $3ct^2=-1$. The equation then gives $t=-9s/8$ and $c=-64s/243$. Each bad nonzero parameter has one singular point and the affine Hessian there has determinant $-32s/3\ne0$. The deformation is transverse since $\partial F/\partial q=38q^{37}t^3\ne0$ there. These cubics are irreducible, since different components would meet in a curve of singular points. Projection from the node is birational to a plane, as a general line through the node has one residual intersection.

## 2. The curve and the correspondence

Write $M\to B$ for the smooth projective cubic family, projective relative to $B$. Its line scheme $C^\circ\to B$ is finite étale of degree 27, by the classical description of a smooth cubic surface and the normal bundle $\mathcal O_{\mathbf P^1}(-1)$ of each line. There is a single affine chart for the lines. The section at $u=0$ is the irreducible cuspidal cubic $ct^3+rs^2=0$. Its cusp has tangent plane $u=0$ on the surface, so no line passes through that cusp. Consequently $(s,u)$ are independent coordinates on any line. Substitution gives
$$
t=a s+b u,\qquad r=-ca^3 s+e u,
$$
$$
e=-3ca^2 b-c^2a^6,\qquad a+1+3cab^2-2ca^3e=0,\qquad b+cb^3+e^2=0.
$$
These equations, with $c=q^{38}$, define $C^\circ$. Compactify by normalizing the parameter line in these function fields. Adjacency $\mathcal A$ means **distinct** intersecting lines in the same fibre, with reduced multiplicity. Take the closure of this relation on $C\times C$.

The five power coordinates of the map to $Y$ are the five terms of the cubic. The missing normalized root is supplied by the homogeneous monomial $M_1=q^7rs^2tu^2$ of weight two in the power coordinates. As in the projective quotient construction, the other invariant coordinates are $M_k=M_1^k/\prod_i X_i^{\lfloor kA_i/d\rfloor}$, where $X_i$ denote these five terms. Their exponents in $r,s,t,u$ are nonnegative, by replacing $kA_i$ by its least residues. Therefore the rational map is regular wherever the five terms do not vanish simultaneously. Its only possible base points are the three coordinate points with $t=0$. The cusp is excluded above. The point on the $s$ axis would require $a=0$, and the point on the $u$ axis would require $b=e=0$. Both contradict the line equations. Every line consequently maps regularly into $Y$ and meets the coordinate torus.

Define the cycle in $C\times Y$ as the closure of the torus incidence with its generic multiplicity one. Equivalently, over $B$ map the universal line to $C^\circ\times Y$. The two give the same cycle there by properness over $C^\circ$ and the torus isomorphism. For $C\times X$ take the closure of the full inverse image over the torus, also with its fundamental multiplicities. These prescriptions can be implemented by saturating the chart equations before taking projective closure. Over $C^\circ$ the cycle pushed to $C^\circ\times Y$ has degree $|\ker\chi_h|=d^3$ over the incidence. This factor concerns the entire inverse image.

## 3. The fibre scalar and the transpose

Let $\mathcal L$ be the rank-27 permutation system of the lines, $\mathcal H=R^2(M/B)_*\mathbf Q$ the rank-seven cohomology system (second direct image under the family map), and $H$ the hyperplane class. Sending each basis element to its line class gives $L:\mathcal L\to\mathcal H$ with the Tate twist understood. Its transpose $L^*$ pairs with the lines by the intersection form. One has
$$
L^*L=\mathcal A-I,\qquad LL^*=-6I+5H(H\cdot -).
$$
For example, in the description as the blowup of six points of the plane use $D,E_1,\ldots,E_6$ with form $\mathrm{diag}(1,-1,\ldots,-1)$ and $H=3D-\sum E_i$. The lines are $E_i$, $D-E_i-E_j$ for $i<j$, and $H-D+E_i$. Summing the 27 outer products with the intersection form gives the second identity. The first follows from the self-intersection $-1$ and ordinary incidence between distinct lines. Thus $LL^*$ acts by $9$ on $H$ and by $-6$ on $\mathcal V=H^\perp$. In particular $L^*\mathcal V$ equals the $-5$ eigensystem of adjacency. This computation requires no full-monodromy hypothesis.

Over the affine curve $B$ the Leray identifications are
$$
H^3(M)=H^1(B,\mathcal H),\qquad H^1(C^\circ)=H^1(B,\mathcal L).
$$
Indeed $H^3$ of a smooth cubic surface vanishes and the base has cohomological dimension one for local systems. On these groups the universal-line correspondence $I$ and its transpose act by $L$ and $L^*$, by proper pull-push over $B$ and naturality of Leray. The fibre shift is even. In particular the transpose sign is the ordinary intersection sign on the cubic, with no additional reversal on $H^1$ of the base.

## 4. Why the compactification does not alter the scalar

The finite quotient $Y$ is an oriented rational homology manifold. Locally a finite complex linear stabilizer preserves the orientation of the sphere, whose quotient is a rational homology sphere by averaging. Rational Poincaré duality therefore permits cohomological pushforwards and transposes. Also $H^3(Y)=H^3(X)^{\ker\chi_h}$ via $p^*$ by the finite quotient theorem. It is pure of weight three.

Write $U\subset Y$ for the coordinate torus restricted to $q\in B$. Restriction $H^3(Y)\to H^3(U)$ is injective. To see this, the deleted coordinate surfaces are finite images of smooth Fermat surfaces, which have $H^1=0$. A resolution of each image still has $H^1=0$, by resolving the dominant rational map from the Fermat surface and using the degree trace. The other deleted surfaces are closures of the nodal cubic charts, hence rational by §1. All these resolutions have zero third homology. Localization and duality reduce the kernel to the image of $H_3(Y\setminus U)\to H_3(Y)$. By the weight filtration for a proper variety, its weight $-3$ part is supplied by the resolutions of its components, and lower-dimensional components have no third homology. Strictness and purity of $H_3(Y)$ give zero image. This use of the weight argument is the same as in [Voisin, introduction, equations (1)–(2)](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/gt-v26-n6-p07-s.pdf#page=1).

For $v\in H^3(Y)$ pull back by the rational map from $M$ using a resolved graph, then push down to $M$, obtaining $v_M$. Equivalently use a projective compactification and restrict to $M$. It agrees with ordinary pullback wherever the map is regular. It has no hyperplane summand. Indeed it is the restriction of a pure weight-three class from a smooth projective model via a projective graph correspondence, while $H^1(B)H$ has weight four since $B$ is punctured genus zero. The projection to this summand is algebraic, given by intersecting with $H$, integrating on fibres, and multiplying back by $H/3$. Hence $II^t v_M=-6v_M$.

On $C^\circ$ one has $(\Phi^t v)|_{C^\circ}=I^t v_M$ since every line avoids the base points. In the forward direction, over $U$ the incidence is exactly the universal line restricted via the torus isomorphism. No new point from a parameter outside $B$ can map into $U$, since $q$ there is a regular function into $B$ determined by the target. Proper restriction and the projection formula now give
$$
(\Phi\Phi^t v)|_U=(II^t v_M)|_U=-6v|_U.
$$
Injectivity proves the first boxed identity. Similarly $\Psi^t p^*v=d^3\Phi^t v$ by the degree of the incidence over $C^\circ$ and injectivity of $H^1(C)\to H^1(C^\circ)$. The image of $\Psi$ is invariant by construction and agrees with $p^*\Phi$ on $p^{-1}U$. Restriction is injective there on invariants, since $p^{-1}U\to U$ is finite étale and restriction from $Y$ is injective. This proves the second identity.

## 5. Which eigenspaces of the line curve are selected?

On $C^\circ$ the image of $\Phi^t$ is in adjacency eigenvalue $-5$ by §3. Adjacency on $C$ is defined by closure over the parameter line, so restriction commutes with it. Injectivity on first cohomology gives the same assertion on $C$.

Here is an independent dimension count for the primitive deck characters. The action $q\mapsto\zeta q$ in §1 descends the family and the local systems to the three-punctured line with parameter $\lambda=q^{114}$, punctures $0,\infty,-2^{18}/3^{15}$. For the deck character $j$ with $\gcd(j,114)=1$, let $\mathcal V_j$ be the descended primitive rank-six system tensored with the corresponding Kummer summand of the direct image for $q\mapsto q^{114}$. Its monodromies at zero and infinity are twisted by primitive 114th roots, and the twist at the third puncture is trivial.

Writing $j_0$ for the inclusion of the punctured line, the compact $-5$ part of $H^1(C)$ at this deck character is
$$
H^1(\mathbf P^1,(j_0)_*\mathcal V_j).
$$
Indeed the pushforward of the constant sheaf for a finite map of smooth compact curves is obtained by taking inertia invariants at missing points, as seen on disks. Finite pushforward has no higher direct images. Passing to deck and adjacency summands commutes with these invariants. Over the open base the $-5$ local system is exactly the primitive system by $L^*$.

At zero and infinity the twisted system has no invariant vector. The untwisted monodromy is rational of rank six and cannot have an eigenvalue with minimal polynomial of degree 36. At the remaining puncture the local parameter change is étale and the cubic has one transverse ordinary node. Picard–Lefschetz gives a reflection on $\mathcal V$, with invariant dimension five. Its vanishing sphere is nonzero by self-intersection $-2$ and orthogonal to the hyperplane class. Thus the Euler characteristic is $-6+5=-1$ by adding the invariant stalks to compactly supported Euler characteristic on the open line. Degree zero and degree two vanish, the latter by compact-support duality for the dual system and the point-stalk exact sequence. The dimension in degree one is exactly one.

The invariant third cohomology of $X$ has one line for every character $kh$ with no zero slot, by the Fermat primitive decomposition. Only $k=0,38,57,76$ are missing. In particular every unit occurs once. The correspondences are deck equivariant, so injectivity of $\Phi^t$ identifies the entire unit-character $-5$ summand with the corresponding 36-dimensional packet. On that summand $\Phi^t\Phi=-6I=\mathcal A-I$ and $\Psi^t\Psi=-6d^3 I$. A pullback character $kh$ of age two gives type $(2,1)$ on $X$, hence type $(1,0)$ on the curve. A convention writing an eigenform as $q^{-j}$ times an invariant differential uses $k=-j$.

Run `python3 -IB check_cylinder.py` with SymPy. The verifier checks the torus inverse, the parameter and line substitutions, character exclusions and both incidence matrices. The geometric proof uses the classical cubic surface description, Picard–Lefschetz, finite quotient cohomology and the weight argument. The cylinder supplies a curve and a split map for the second character. A correspondence with a source for the first character is a separate construction.
