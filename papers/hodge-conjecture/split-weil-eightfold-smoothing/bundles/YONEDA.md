# The mixed obstruction survives shared-factor gluing

Use the [four corners, eight bridges and hub](GLUING.md). We give a quadratic test and two independent results at the glued bundle. The first allows nonzero Hom between different factors but requires pure shared-factor arrows and projectively flat hub factors. The second allows arbitrary iterated extensions, including higher corrections and repeated factors, under a Hom hypothesis. Neither assumes that an eventual lift preserves a filtration.

## The detector on a corner

Use the normalized Atiyah class $T(E)$, so $\mathrm{tr}(T^2)/2=\mathrm{ch}_2$. Set $T^0=T-a\theta\,1$ for a factor of slope class $a\theta$. Then
$$
 \mathrm{tr}(T^0)=0,\qquad \tfrac12\mathrm{tr}((T^0)^2)=W_k.
$$
Here traces are cohomological. The second identity uses the **normalized** primitive character. An arbitrary component of an unnormalized character would not suffice. Contracting with a holomorphic translation vector gives
$$
 \mathrm{tr}\big(T^0\,\iota_v T^0\big)=\iota_v W_k
$$
with compatible exterior conventions. The four contractions of $W_k$ are independent. In particular the four translation directions survive in $\mathrm{Ext}^1(E,E)_0$, separate from the four scalar directions.

For an ambient deformation $\xi$, the [Atiyah–Kodaira–Spencer obstruction](https://arxiv.org/abs/0805.3527) is represented, up to a fixed nonzero normalization and sign, by $\iota_\xi T$. In the polarized disk the two scalar parts of a product cancel. Write $\xi_{X\leftarrow Y}$ for the map from antiholomorphic $Y$ vectors to holomorphic $X$ vectors. In a corner the term with trace-free first factor is
$$
 (\iota_{\xi_{X\leftarrow Y}}T^0(A_k))\boxtimes 1
 \ \in\
 \mathrm{Ext}^1(A_k,A_k)_0\otimes H^1(Y,\mathcal O_Y).
$$
Taking the trace against $T^0(A_k)$ recovers the contraction of $W_k^X$ times the opposite rank. It is injective on the eight off-block entries. Indeed the two $2\times2$ blocks supply the eight permitted entries of $\xi_{X\leftarrow Y}$, and the reverse map is determined by polarization. The differentials have separated $X,Y$ supports. [The exterior check](verify_gluing.py) also tests the kernel against all sixteen basis directions.

A direct sum retains this obstruction on each diagonal. Vanishing of the sum of the characters' Hodge derivatives only says that a particular trace has lost the information.

## What the quadratic bracket can reach

With simple, mutually Hom-orthogonal lists on each side, Künneth makes a degree-one arrow horizontal or vertical. A horizontal arrow changes only the first factor and uses the identity on the second. Vertical arrows have the opposite shape. A loop is a sum of these two types. The same calculation applies if one deliberately uses only these arrows.

A mixed two-step path that changes a label cannot return to its starting pair. Products changing only one side have bidegree $(2,0)$ or $(0,2)$ in the two Dolbeault degrees. On a single vertex the cross terms of horizontal and vertical loops cancel by the odd Koszul sign. With repeated copies they give matrix commutators of trace zero on the multiplicity space. Thus the diagonal $(1,1)$ component, traced over multiplicities, of the Yoneda square vanishes. The same holds after polarization of that square. [Enumeration](verify_yoneda.py) allows all 56 directed off-vertex edges of the thirteen-vertex example. None of its 104 ordered mixed turns returns to its starting vertex.

Consequently even a proposed square-root gluing, with a first bundle variation at order one and an ambient period variation at order two, cannot cancel the mixed obstruction. This calculation by itself would not rule out first gluing at the central period and then deforming the resulting bundle. We give two ways to address that issue.

## A necessary test even for arrows with additional Hom components

At the split sum one can relax the Hom hypothesis for the **quadratic** question. Assume the hub factors have zero shifted Atiyah class, as for projectively flat factors at the specified slope. Allow arbitrary degree-one classes between vertices, including loops. Ask for a first bundle change $e$ whose square cancels the obstruction to a nonzero mixed period change at order two.

On $X$ draw an undirected graph on the four phases, omitting the hub. Join $k,l$ only if the allowed entries can use a map $A_k\to A_l$ of degree zero and a reverse class of degree one, or vice versa, in two opposite arrows between the same two product vertices. One can use the larger graph allowing every such pair if the support of $e$ is unknown. Make the analogous graph on $Y$.

**Necessary condition.** Each graph must connect every phase to its opposite, possibly by a path. In particular arbitrary Hom components on the sixteen original edges cannot produce the cancellation.

To prove this, fix a connected component $U$ on $X$. Use the diagonal detector $K$ equal to $T^0(A_k)$ tensored with the opposite identity at every vertex of first label $k\in U$, zero elsewhere. The mixed part of $\mathrm{tr}(K e^2)$ vanishes. Indeed each contributing two-step return must have one $X$-degree-zero map $f$ and one $X$-degree-one class in the opposite direction. For endpoints in $U$, moving $K$ across the degree-zero map uses
$$
 T^0(A_l) f=f T^0(A_k)
$$
by functoriality of the Atiyah class. More concretely, the difference of the two curvatures composed with $f$ is the Dolbeault differential of its covariant derivative. The two orders of the product then cancel by graded cyclicity, since the degree-one arrows are odd and $K$ has even total form degree. This also handles loops. At an endpoint in the hub label the same calculation gives zero because the shifted class there is zero. A return through another non-hub component is excluded by the graph definition.

In contrast, the mixed period obstruction paired with $K$ gives
$$
 (r+v)\,\iota_{\xi_{X\leftarrow Y}}\sum_{k\in U} W_k^X .
$$
The opposite-factor curvature drops out by the trace-zero normalization. Whenever the sum is nonzero it is a nonzero real combination of $\mathrm{Re}\,\Omega_X$ and $\mathrm{Im}\,\Omega_X$, with nonzero coefficients on both conjugate monomials. Its mixed detector is still injective. Thus every component sum must vanish, equivalent to containing complete opposite pairs. Exchanging factors proves the second condition. Of the 64 possible undirected four-phase graphs only the 38 connected graphs and the single disjoint opposite matching pass this necessary test. Even those graphs still need actual maps, nonzero products and the full obstruction equation.

This criterion concerns the square at the split point. The next two arguments concern deformations **after** gluing.


**[Opposite-pair test with positive discriminants](MATCHING.md).** Changing the polar terms changes the detector. The minimal matching can hit both primitive targets, yet a separate obstruction rules out every disconnected support under the hypotheses there.

## I. A closed partial Atiyah class on the actual thirteen-vertex diagram

**Hypotheses.** Label the hub by $(0,0)$ and the four arms by $j=1,\ldots,4$ (phase $j-1$). On the smooth direct sum put an integrable Dolbeault operator $D$ with the original diagonal operators. Its off-diagonal forms are on the sixteen undirected square edges
$$
 (j,j)\longleftrightarrow(j,0)\longleftrightarrow(0,0)
 \longleftrightarrow(0,j)\longleftrightarrow(j,j).
$$
Allow either direction, both or neither. Every entry is pulled back from the changed factor times the identity of the other. Use one copy of each vertex. Assume that on each hub factor a compatible $(1,0)$ connection can be chosen with normalized mixed curvature $a\theta\,1$, as for the trivial hub at slope zero. No mutual Hom vanishing is used.

**Claim.** If this bundle lifts to first order over a polarized Weil period then both off-block matrices vanish.

Choose diagonal $(1,0)$ connections pulled from the factors, using the same connection wherever a factor repeats. Let $T_X$ be the normalized commutator of $D$ with the first connection minus $a\theta_X\,1$. It is $D$-closed by integrability. The vertical arrows commute in the graded sense with that connection. Hence $T_X$ has solely $X$-form entries, zero diagonal where the first label is 0, and off-diagonal support only on horizontal arrows. Decompose it as $\sum_j K_j$ by assigning the diagonal entries with first label $j$ and all horizontal entries changing $0\leftrightarrow j$ to $K_j$. There is an analogous decomposition on $Y$.

**At least one such part on one side is closed.** If the spoke $(j,0)\leftrightarrow(0,0)$ is absent in both directions, use $K_j$ on $X$. In $[D,K_j]$, each term uses either an entry of $K_j$ alone or one more diagram edge. No such ordered pair of endpoints occurs for any other $X$ part. Equivalently, the only possible overlap between two parts would use two horizontal spokes at the hub. Thus $[D,T_X]=0$ implies $[D,K_j]=0$. A missing vertical spoke works on $Y$.

Otherwise every spoke is present. A path $(j,0)\to(0,0)\to(0,l)$ with $j\ne l$ is impossible. It is the only contribution to that entry of $D^2$ and is a tensor product of two nonzero forms on separate factors. The same holds with the roles reversed. With four spokes of each type these restrictions force all spokes to point into the hub or all out. For example, one incoming horizontal spoke forces the other three vertical spokes to be incoming only, which forces every horizontal spoke to be incoming only, and then every vertical one. Again no two parts can contribute to the same differential entry. The [finite support check](verify_yoneda.py) enumerates all $4^8$ spoke states and keeps both orientations on every outer edge when checking disjointness. Exactly 1225 states pass the cross-arm necessary test. This count is not a claim of integrability.

**Trace computation.** Suppose $K_j$ is the selected part on $X$. Distinct parts have no reversed matrix entries, so $\mathrm{tr}(K_j T_X)=\mathrm{tr}(K_j^2)$. The comparison with $Y$ involves diagonal entries only and has zero class, since the trace of the normalized first-factor curvature vanishes in cohomology. Likewise $\mathrm{tr}(K_j)=0$ in cohomology. These facts also remove the scalar polarization terms.

For clarity, in the column of second label $j$ the two horizontal vertices give a holomorphic bundle on $X$ with smooth underlying sum $A_{j-1}\oplus A_*$. Indeed the $(0,2)$ part along $X$ in $D^2$ is zero independently of vertical entries. Its shifted curvature, tensored with the identity on $B_{j-1}$, gives this column of $K_j$. Chern–Weil invariance therefore gives $r W_{j-1}^X$ for the half-trace of its square, even for bidirectional arrows. In column zero the chosen spoke is absent or one-way. Its off-diagonal term cannot enter the trace of a square. The contribution is $v W_{j-1}^X$. Thus
$$
  \tfrac12[\mathrm{tr}(K_j^2)]=(r+v)W_{j-1}^X .
$$
Pair the obstruction of the **glued bundle** with the closed $K_j$ and take trace. Its component with two antiholomorphic $X$ legs and one antiholomorphic $Y$ leg, with remaining holomorphic leg on $X$, is
$$
 (r+v)\,\iota_{\xi_{X\leftarrow Y}} W_{j-1}^X .
$$
Here the off-diagonal $Y$ curvature has no reversed entries against $K_j$, and the diagonal $Y$ term gives zero by the preceding trace calculation. Contraction of the two equal $K_j$ factors gives the factor of two by cyclicity. Exact obstructions pair to zero. Injectivity proves the claim, with $X,Y$ exchanged if necessary.

## II. All filtered gluings of Hom-orthogonal factors

**Hypotheses.** Take finite lists of holomorphic bundles on $X$ and $Y$, simple and Hom-orthogonal between distinct members on each side. Include a corner with the normalized character above. Let $F$ be any iterated extension of their external products containing that corner. Multiplicities are allowed. No support assumption on the higher entries of its Dolbeault operator is needed.

**Claim.** Over every local Artin base with residue field $\mathbb C$, any lift of $F$ in the polarized Weil disk has block-diagonal period. The lift may discard the filtration entirely. In particular this restriction holds at every order of a ramified arc.

**Contraction of the product complex.** Split the filtration smoothly and write $D=d+q$ with $d$ the split Dolbeault operator, $q$ strictly filtration increasing. Use one Hodge contraction $(P_X,h_X)$ on each ordered pair of first factors and similarly on the second, repeating the choices on repeated factors. Here $P$ is harmonic projection and $h=\bar\partial^*G$ on a single factor. On the product take
$$
 P=P_X\otimes P_Y,\qquad h=h_X\otimes 1+P_X\otimes h_Y
$$
with graded tensor signs. These operators act on the separate variables of smooth forms. They satisfy $dh+hd=1-P$, $h^2=hP=Ph=0$. The identity endomorphisms are harmonic in degree zero.

A degree-one entry is called horizontal here when it is a first-factor form tensored with the opposite identity, and vertical in the other case. Say a sum of these is in the slice if each factor form is killed by its own homotopy. Every harmonic degree-one entry is in the slice by Künneth and the Hom hypothesis. If $a,b$ are in the slice, $h(ab)$ is again in it. Indeed products in one direction return there by $h_X^2=h_Y^2=0$, while on mixed terms the homotopy is zero **before projection**, since both factor forms are killed by their respective homotopies.

**Block motion and gauge.** Work over a local Artin $\mathbb C$-algebra with maximal ideal $\mathfrak m$. If any off-block entry of the period graph is nonzero, pass to a quotient by $\mathfrak m^{n+1}$ in which all such entries lie in $\mathfrak m^n$ and at least one survives, for $n\ge 1$. Write this mixed coefficient as $\xi$. Keep *all* earlier block-diagonal period changes.

Trivialize the lift smoothly on the fixed real torus. This is possible by lifting local smooth splittings successively, since smooth endomorphism sheaves are fine. In graph coordinates the new antiholomorphic fields are the old ones plus constant combinations of holomorphic translations. They commute, so one uses the fixed exterior generators dual to the graph frame. The lifted operator has the form
$$
 d+b+L+M,\qquad b\bmod\mathfrak m=q .
$$
Here $L=L_X+L_Y$ is obtained by contracting the block-diagonal period change with split $(1,0)$ connections, always using the same connection for a repeated factor. Likewise $M$ represents the off-block change $\xi$. These operators have coefficients in $\mathfrak m$ and $\mathfrak m^n$, respectively. They supply the entire change of symbol, so $b$ is a matrix of forms. Products involving $M$ and any positive-order coefficient vanish.

There are two useful consequences of this choice.

* $C=[d,L]+L^2$ is a sum of pure curvature terms of degrees $(2,0)$ and $(0,2)$ in the two Dolbeault factors. The $X$ and $Y$ operators graded commute. On a horizontal entry $s$ of the slice, $[L_Y,s]=0$ because it sees an identity and coefficients independent of $Y$. The other commutator $[L_X,s]$ is a first-factor two-form. The converse holds on vertical entries. Thus $hC$ and $h[L,s]$ are in the slice, and neither $C$ nor $[L,s]$ has a mixed two-form component.
* $\rho=[d+q,M]$ is an endomorphism-valued form, filtration nondecreasing, with diagonal the ordinary mixed Atiyah obstructions of the split vertices. The term from $q$ is strictly increasing. All assertions about matrix shifts refer to the chosen smooth filtration splitting.

Put $hb=0$ by gauge transformations. First gauge the central bundle in increasing positive filtration shifts, then write the lifted operator in that splitting with the indicated connections. At each positive $\mathfrak m$-adic order process the shifts from smallest to largest, including negative shifts. For the coefficient $b'$ at the step being treated, a gauge with leading change $-hb'$ in the convention $D\mapsto g^{-1}Dg$ changes that coefficient by $-dhb'$. This kills its homotopy since $hdh=h$. Products with $q$ have higher shift, and products with $L,M$ have higher order. Gauge parameters have positive order or, at order zero, strictly positive shift. The inductions are finite.

**Projection.** The square-zero equation gives
$$
 db+b^2+C+[L,b]+\rho=0,\qquad
 b=Pb-h(b^2)-hC-h[L,b]-h\rho .
$$
Strictly below order $n$ every coefficient of $b$ lies in the slice. Indeed $Pb$ is harmonic, the operations on slice terms on the right preserve the slice after applying $h$, and the only products using another coefficient at the current positive order multiply it by $q$, strictly increasing the shift. At order zero both inputs to a product have strictly positive shift. This proves the assertion by the same two inductions.

At order $n$ the coefficients are sums of slice terms and a filtration **nondecreasing** correction. The new term $-h\rho$ is nondecreasing and its further contributions via multiplication by $q$ strictly increase the shift. There is no bound needed on the shifts of the positive-order slice terms.

Project the first equation at order $n$ to harmonic bidegree $(1,1)$ on the chosen diagonal corner, summing the diagonal copies of that corner. The $d$ term projects to zero. $C$ and $[L,b]$ have no mixed component since only coefficients below order $n$ of $b$ enter that commutator. A nonslice correction could enter $b^2$ only paired with $q$ and hence never on the diagonal. For the slice terms the mixed two-step argument applies to the full coefficient of the square, including both orders of each pair. The sum of multiplicity commutators is zero. What remains is the positive multiplicity times the original mixed corner obstruction, with coefficients in $\mathfrak m^n$. The detector forces $\xi=0$, a contradiction.

Thus even an arc that starts along the product locus cannot bend out of it later. This proof does not assume formality of the endomorphism algebra. It leaves open gluings involving nontrivial Hom between distinct factors outside the first diagram, and objects without such a product filtration.
