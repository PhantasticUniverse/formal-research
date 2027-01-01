# An a priori degree bound for the theta search

This is a classical estimate for review. Assume the [marked cylinder argument](../centres/CYLINDER.md) and the [theta comparison](THETA.md), including their signs. There is a divisor satisfying the [trace equation](../centres/TRACE.md) with degrees $334$ over $C_1$ and
$$
 0< e\le 149225040845385611666266849347072,\qquad 114\mid e
$$
over $C_2$. The very large bound gives a finite range. It gives little practical guidance on how far a search should run. The smaller degree, 334, is the degree of the moving divisor on $C_2$ before dropping any constant points.

## Degrees of the cylinder

Use the full first cylinder $\Gamma$ of [the multiplier calculation](../centres/SCALAR.md) on $C_1\times X_1$, $d=114$. Let $a$ be the degree of its generic curve in $X_1$ for the hyperplane class $h$, and $b=\int_\Gamma h^2$. Use positive fundamental multiplicities throughout. The projective closure of the affine coefficient curve has degree $\delta\le 7^{25}$ in ordinary coefficient coordinates. Indeed the 25 equations have total degrees at most seven and the marked irreducible curve is a component of their expected codimension by the Jacobian. This is the isolated-component Bézout bound, allowing other components at infinity.

On $C_1\times\mathbf P^1$ the five terms of the equation give the map to the $d$-power coordinates $[z_i^d]$ by sections of bidegree $(7,24)$, where the first degree counts powers of the hyperplane bundle from the coefficient embedding pulled back to the normalization. Homogenize in coefficient variables to common degree seven. There is no base point on the generic ruling by the boundary check. On a resolution of this map its moving divisor $M$ satisfies $M^2\le 2\cdot7\cdot24\delta$. Indeed the pullback of the original divisor and $M$ are both nef and their difference is effective. The full torus inverse image has degree $d^3$ over the parametrizing surface and $d h$ pulls back there from $M$ on the resolved graph. Thus, by projection and counting the sheets even when the map onto its image has degree greater than one,
$$
 a=24d^2,\qquad b\le 2\cdot7\cdot24\,d\,\delta.
$$

## Bounding excess intersections

For a first-coordinate rotation $A$ set $I_j=\Gamma\cdot(1\times A^j)_*\Gamma$. Form the fibre product of the two correspondences over $C_1$, with the map to $X_1\times X_1$. Its three-cycle gives this intersection by pulling back the diagonal. Each reduced surface component dominates the smooth curve and is flat over it, so the fibre product computes the refined product over the curve, with fundamental multiplicities. Each general fibre is a product of two curves. No three-dimensional component maps wholly into the diagonal.

Write $H=h_1+h_2$. The total $\int H^3$ is $6ab$, by pushing to the base the two terms $3h_1^2 h_2$ and $3h_1 h_2^2$. On each component resolve the pullback of the diagonal ideal to an invertible ideal $\mathcal O(-E)$ on a smooth projective model, and keep the same notation for pullbacks. The line bundle $B=H-E$ is globally generated since the diagonal ideal is generated after twisting by $(1,1)$ by the two-by-two minors in projective coordinates. Both $H$ and $B$ are nef.

By the [excess intersection formula](https://www.math.stonybrook.edu/~fgreer/IntersectionTheoryNotes.pdf#page=29) the contribution is
$$
 \int_E \left[\frac{c(T_{X_1})}{1+E}\right]_2
 =\int_E\left(\frac{6329}{2}H^2-\frac{113}{2}HB+B^2\right).
$$
Here the tangent bundle is pulled back along the map from $E$ to the diagonal. Its normal subline from the Cartier inverse image is $\mathcal O_E(E)$. The two hyperplane classes coincide on $E$, so each is $H/2$ there. The first two Chern coefficients of $X_1$ are $5-d$ and $10-5d+d^2$ by adjunction. Substitution of $E=H-B$ gives the displayed expression. Passing to a birational model does not alter the original degree by projection.

For $i=0,1,2$ each $\int_E H^{2-i} B^i$ is between zero and $\int H^3$ on its component. Indeed it is the difference of two consecutive nonnegative mixed degrees of $H,B$, which decrease since $H-B=E$ is effective. Their sum is $\int E(H^2+HB+B^2)=\int(H^3-B^3)\le\int H^3$, so it suffices to use the largest and smallest of the three coefficients. Hence
$$
 -\frac{113}{2}\,6ab\le I_j\le\frac{6329}{2}\,6ab .
$$
In particular $B_0=2(I_0-I_{38})\le 6442\cdot6ab$, using $B_0$ in the notation of the multiplier calculation.

## From the cylinder to the two curves

There $B_0=3\mathop{\mathrm{Tr}}\nolimits(\lambda)$, and [the theta calculation](THETA.md#4-an-effective-prescription-and-the-deciding-intersections) gives $e=9\mathop{\mathrm{Tr}}\nolimits(\lambda W)/d^3$. Both factors are totally positive. Each conjugate occurs at least twice. Expanding the fourth power in the cyclic group ring and applying the Ramanujan sums gives $\mathop{\mathrm{Tr}}\nolimits(W^4)/2=199544080<119^4$. Thus every conjugate of $W$ is below 119 and $e\le 357B_0/d^3$. The [arithmetic replay](bound.py) gives the [stated bound](bound.txt) using these upper estimates alone.

This also bounds a projective search over $\overline{\mathbf Q}$. Fix projective embeddings of the two smooth curves of hyperplane degrees $l_1,l_2$. For each candidate $e$ the theta prescription has Segre degree $334l_1+e l_2$ and self-intersection $2(334-1)e$ by its mixed square. Adjunction on the product determines its arithmetic genus, hence a Hilbert polynomial. One can restrict to the effective Cartier locus in these finitely many Hilbert schemes and test the induced map on holomorphic differentials. This bounds possible **parameters**, with no assertion of finitely many divisors or of a computationally small Hilbert scheme. No value of $I_j$ or $e$ has been measured here.
