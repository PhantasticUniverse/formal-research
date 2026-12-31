# A bivector test on the K3 product

This proof follows the campaign's hyperholomorphic and correspondence calculations. [mixed.py](mixed.py) rederives the needed matrix tests in the coordinates of this package. The bounds concern a calibrated mixed tensor. They do not apply by substitution to an uncorrected tensor.

Let $X$ be a K3 surface with a marked real subspace $V$ of signature $(3,7)$ in $H^2(X)$ containing its period plane. The ten-dimensional space of two-forms in [SEEDS.md](SEEDS.md) has positive triple and negative Clifford directions in the coevaluation convention. Pair the three positive directions with the period plane and a unit class $h$ of type $(1,1)$. Take $D=V^\perp$, of dimension twelve. Pair the other seven orthonormal directions $e_j$ of negative square with the Clifford forms. Write $p_X$ for the point class and $\sigma\bar\sigma=2p_X$. Up to phase choose $P$ of type $(2,0)$ as the combination of $J,K$ corresponding to $\sigma$, and $R=\bar P$. These are symplectic on the respective summands. Use

$$
 f=(\bar\sigma P+\sigma R)/2-\sum_{j=1}^7 e_j M_j+h I.
$$

Changing the sign of $h$ gives the other calibration. Throughout this note $F=\sum M_j^2-\Omega$, the negative of the quadratic expression in coevaluation signs.

Normalize a real Hodge character by $v=e^{-c_1/r}\mathrm{ch}(E)\sqrt{\mathrm{td}}$ with $r\ne0$. Write $v_2=u p_X+\lambda f+G$ with $\lambda\ne0$ and $G$ purely on $A$. Use the cap-action factorization in [RESPONSE.md](RESPONSE.md). After the scalar trace columns are removed, ordinary columns are $L_\xi v$ and bivector columns are

$$
B_\pi=\iota_\pi v-r^{-1}(\iota_\pi v_2)v .
$$

In particular the dimension of their span bounds $\dim\mathrm{Ext}^2_0$ from below. The kernel of the first positive component on this space detects failure of injectivity of that component, irrespective of injectivity of the total map.

## Ordinary directions

There are $20+256$ ordinary directions. The mixed projection $L_\xi f$ has an eight-dimensional kernel. Indeed the eight period lowerings for the ten-dimensional orthogonal action kill coevaluation. These act on the torus by the spin representation, obtained from the Clifford commutators in [pencil.py](pencil.py) and the extra nine generators. On $H^2(X)$ extend the orthogonal action by zero on $D$.

For the opposite bound, look at the component in $D\otimes H^{0,2}(A)$. It forces the K3 tangent to lie in the eight middle directions of $V$ because $R\ne0$. Subtract the corresponding diagonal lowering. A remaining torus tangent killing the eight middle components is zero. Indeed the simultaneous equations for the skew parts of the transformed mixed matrices $1_{16},m_j\otimes1_2$ have rank 256 modulo 1009. This also shows that no nonzero $\bar\sigma\otimes b$ occurs alone in the mixed derivative image. Projection of the eight-dimensional kernel to the torus tangent is injective since the eight middle forms are independent.

Write $m$ for the rank of all ordinary columns. Thus $m\ge268$. If equality holds, every component of $v$ is annihilated by the eight diagonal lowerings. Reality gives the opposite directions and brackets give the middle rotations and grading operator. Hence $v$ is invariant for the diagonal $\mathfrak{so}_{10}$. The claim concerns the action on cohomology. There is no assumption of a geometric group action on the varieties.

## Enlarged symmetry

On $H^1(A)$ there are two copies of the same complex half-spin representation. The real Clifford model has quaternionic commutant, so the two copies are equivalent. Alternatively the product of the nine Clifford generators is scalar. The alternating Weyl sum for type $D_5$ in [mixed.py](mixed.py) gives multiplicities $(1,0,1,0,1)$ of the trivial representation and $(0,1,0,1,0)$ of the vector in degrees $0,2,4,6,8$. Thus, with $D_0\in D$,

$$
G=tF,\qquad v_3=D_0 F,\qquad v_4=b p_X F+c f F+dF^2 .
$$

The displayed invariant generators are nonzero, as also follows by exterior multiplication or the contractions below. With $\iota_{\pi_X}\sigma=1$, the K3 bivector gives

$$
(B_{\pi_X})^{1,3}=0,\qquad [\sigma]\,(B_{\pi_X})^{2,4}
=-\frac{\lambda^2}{4r}R^2\ne0 .
$$

Indeed $\iota_{\pi_X}v_2=(u\bar\sigma+\lambda R)/2$, and contraction on $X$ cannot output a holomorphic two-form there. This column is independent of the ordinary ones by the mixed projection. This already refutes the proposed 268 equality.

For $t\ne0$ project torus bivectors to the pure torus component of bidegree $(2,4)$. No ordinary column contributes there. The resulting map is

$$
d\,\iota_\pi(F^2)-(t^2/r)(\iota_\pi F)F .
$$

On each of the inequivalent product-group summands $A,B,C,Z$ in [RESPONSE.md](RESPONSE.md) it suffices to test one vector. On $A,B$ the two images are independent. On $C$ only the first is nonzero. On $Z$ the second is nonzero. Thus the rank is 85 for $d=0$ and at least 119 otherwise. This yields **353**, or **387** when $d\ne0$.

For $t=0$, if $D_0\ne0$ the first torus bivector components $D_0\iota_\pi F$ contribute at least 84 dimensions modulo ordinary columns. The latter have only the line $R$ on the torus side in that projection. If $D_0=0$, all bivectors have zero first component. In the coefficient of $p_X$ the torus columns give

$$
b\iota_\pi F-\lambda^2 P(\pi)R/(2r).
$$

For $b\ne0$ this has rank at least 84. Otherwise it has rank one. If $c\ne0$, their $\sigma$ coefficient has rank 85 by injectivity of wedging with $R$ on barred pairs. If $c=0$ that coefficient vanishes, giving independence from the K3 column above. Thus the rank is at least 270. The formal character $r+u p_X+\lambda f$ attains 270 since its torus bivector columns have rank one and the K3 column adds one.

## The remaining possibility

Suppose $m=269$ and every bivector column belongs to the ordinary span. Write $[p_X]v_3=B$. The first mixed component for $\pi_X$ is $\bar\sigma B/2$, forcing $B=0$ by the middle test. The ordinary columns then have zero $p_X$ component in bidegree $(2,4)$. Comparing torus bivectors there forces

$$
\iota_\pi\big([p_X]v_4-(u/r)G\big)=\lambda^2 P(\pi) R/(2r)
$$

for every $\pi$. Thus the expression in parentheses equals $\lambda^2 PR/(2r)$. The seven-dimensional ordinary kernel must kill it by Künneth degrees. For the torus part $Z'$ of such a tangent this gives $(L_{Z'}P)R=0$. Symplectic Lefschetz injectivity on barred one-forms and nondegeneracy of $P$ imply $Z'=0$, contradicting injectivity of the kernel projection. The 270 lower bound follows in all cases.

These arguments neither construct a semiregular object nor use a preprint to infer spreading.
