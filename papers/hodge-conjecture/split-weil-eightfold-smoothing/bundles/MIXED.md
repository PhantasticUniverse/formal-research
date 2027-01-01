# Both mixed obstruction values on one central bundle

**Conclusion at $Y=E_i^8$.** There is a choice of the [simple rank-eight quotient](DESCENT.md) whose lifts from the two marked Prym branches extend jointly to the entire second neighborhood of the sixteen-dimensional period space. There is also a change of the prescribed branch lifts, with the **same central bundle, central quotient map and branch K-classes**, for which a mixed obstruction is nonzero. It is invisible to the ordinary Atiyah-power traces. The earlier existence proof does not specify a unique presentation or a unique first-order lift.

Write $W_j$ for the neighborhood modulo $\mathfrak m^{j+1}$ at the marked point of a smooth affine Weil chart $W$. Here a mixed obstruction refers to extending prescribed first-order data from $W_1$ to $W_2$. It includes the variation of the ambient abelian scheme. A bracket computed on the fixed fibre alone need not be that obstruction.

## The resolution computes exactly what can depend on choices

Before twisting, write $C=[K\to U]$ in degrees $-1,0$ for a resolution of the quotient $G$. Here $D=\mathrm{rk}(U)$ and $K=(L^{-N})^{D-8}$ with $c_1(L)=2\Theta$. Take $N$ large for all required vanishings. The endomorphism complex contains the nonnegative subcomplex
$$
 F=[\mathcal End(K)\oplus\mathcal End(U)\longrightarrow\mathcal Hom(K,U)].
$$
The quotient has $\mathcal Hom(U,K)$ in degree $-1$. Its hypercohomology vanishes in degrees below seven by Serre duality and vanishing. Thus $\mathbb H^i(F)\simeq\mathrm{Ext}^i(G,G)$ for $i\le6$. Higher $\mathrm{Ext}^{>0}(K,U)$ also vanishes. Diagonal projection gives
$$
\begin{aligned}
\mathrm{Ext}^2(G,G)&\simeq\mathrm{Ext}^2(K,K)\oplus\mathrm{Ext}^2(U,U),\\
0\longrightarrow \mathrm{coker}(\mathrm{End}(K)\oplus\mathrm{End}(U)\to\mathrm{Hom}(K,U))
&\longrightarrow\mathrm{Ext}^1(G,G)
\longrightarrow\mathrm{Ext}^1(K,K)\oplus\mathrm{Ext}^1(U,U)\longrightarrow0 .
\end{aligned}
$$
In particular $h^j(K,K)=\binom8j(D-8)^2$ and
$$
 h^1(G,G)=1+h^0(K,U)-h^0(K,K)-h^0(U,U)+h^1(K,K)+h^1(U,U).
$$
The 1 uses simplicity. The choice of $U$ and twist remains free, so no single pair of numerical Ext dimensions is determined. Even on the smooth rank-twelve part of the Prym map these Ext formulas apply and the large $\mathrm{Ext}^2(K,K)$ summand remains. Motion in twelve directions gives no vanishing theorem for a thirteenth.

For a prescribed sequence over the first neighborhood, lift transitions and the map locally over a small extension. The errors of the two transition laws and of compatibility with the map form a total degree-two cocycle of $F$ by associativity. In local frames adapted to the inclusion one can keep the inclusion fixed and lift upper triangular transitions. The triple errors preserve the inclusion, and on the quotient are exactly the transition errors of $G$. Thus in the displayed splitting the obstruction is the pair of bundle obstructions. The prescribed $K$ extends by the polarization. The determinant-normalizing twists extend too, by the polarization and smoothness of the relative dual abelian scheme, with eighth roots taken étale locally.

## Vanishing for a chosen descent

Use [the two marked branches](PRYM.md#5-an-integral-second-marking) and a third obtained from the first by interchanging rows 2 and 3 and columns 0 and 3, indexed from zero. The two odd permutations together have Gaussian determinant one and fix $T$. Let $N_j$ be the five-dimensional conormal of the period tangent image of branch $j$. The first two span the ten slots of
$$
 (01,20),\quad (03,22),\quad (11,30),\quad (13,32),\quad (02,31).
$$
The third has respectively the fresh coordinates $33,00,23,10,21$. Hence the three conormals form a direct sum. In adapted coordinates the intersection of the three linear-space ideals is the product $(N_1)(N_2)(N_3)$ because their variables are disjoint. No nonzero form of degree at most two vanishes on all three tangent images. Taking the lowest nonzero term proves injectivity of $R=\mathcal O(W_2)\to C_2$, the product of the three branch second-jet rings.

Let $B$ be the product of the coordinate rings of the smooth affine branches and set $A=B\times_{C_2}R$. Then $A\subset B$ is reduced and contains $I=\ker(B\to C_2)$ with $A/I=R$. Since $B/A$ is finite-dimensional, $B$ is module-finite over $A$ and Artin–Tate gives finite type. Its normalization separates the branches and is an isomorphism off the origin since $IB=I$. The map to $W$ contains the prescribed $W_2$ as a section over that neighborhood. The branch maps agree with it on their second jets.

Apply [descent §§1–4](DESCENT.md). The inverse images of the central thickenings in the normalization are finite unions of local Artin schemes, possibly nonreduced already at level one. The infinitesimal comparison includes that case. We get a simple rank-eight family over this reduced pinching. Pull back also to the original abstract two-branch crossing via the first two projections. Any linear tangent section from $W_1$ into that crossing kills the image of $I$, since its functions vanish to third order on each branch. Its composite therefore factors through the prescribed $W_2$ and equals the standard restriction there over $W$. This gives simultaneous vanishing of all mixed quadratic obstructions for these data.

## A nonzero mixed term that ordinary semiregularity misses

In that construction include an extra trivial summand $\mathcal O^3$ in $U$ **before** choosing the simple quotient. Keep it trivial on $W_2$. On the two-branch crossing make a second choice by changing its transitions to
$$
 1+ f a_{ij}E_{12}+g b_{ij}E_{23}.
$$
Here $a,b$ are additive Čech cocycles lifting independent $\alpha,\beta\in H^1(Y,\mathcal O)$, available by affine base change for the locally free relative cohomology. Choose $f$ supported on branch one with derivative the restriction of a nonzero form in $N_2$, and $g$ on branch two from $N_1$. Both vanish at the origin. On the crossing $fg=0$, so these are transitions. A flag with trivial graded pieces preserves the K-class, including on both branches. Fix one central quotient map for both constructions, choosing $N$ sufficiently large to extend it for both by relative Serre vanishing. The determinants of the padded summands are identical.

Under any linear tangent section over $W_1$, the two derivatives pull back to the chosen independent ambient forms. Lift the additive cocycles to $W_2$ using the same base-change property. Multiplying the transitions gives the quadratic error, up to the choice of Čech sign,
$$
 E_{13}(\alpha\smile\beta)\otimes df\,dg
 \quad\in\quad\mathrm{Ext}^2(U,U)\otimes\mathrm{Sym}^2 T_0^*W .
$$
Indeed $E_{12}E_{23}=E_{13}$ and the reverse product is zero. The cup is nonzero by exterior cohomology, and the parameter product is symmetric and nonzero. The error survives on the quotient by the splitting above. On the central resolution the Atiyah class can be represented using local connections respecting the decomposition in each degree. Its diagonal blocks are the individual Atiyah classes and the differential contributes only a forward arrow. The obstruction has only a trace-zero padding block on the diagonal, and the padding has trivial Atiyah class. Thus every supertrace against an Atiyah power vanishes. In particular these traces cannot certify unobstructedness for prescribed lifts.

The [finite checks](verify_prym.py) cover the supports and the matrix product. This proof gives no obstruction to changing the lifts again. It gives neither a fixed all-orders representative nor a smooth sixteen-parameter family. For the distinction between a compatible K-class and a compatible bundle see [uniformity](UNIFORM.md).
