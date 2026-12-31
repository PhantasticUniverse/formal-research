# A curve and a split correspondence for the second character

Xavier Butler · 31 December 2026 · AI-assisted research notes

The second factor of the [mixed tensor](../join/MIXED.md) now has a curve, an incidence cycle and a specified section. Starting from [TBI's cubic](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-EXPLICIT-ALPHA2-SOURCE-20261231.md), vary its parameter over a line. Its 27 lines sweep a surface on the quotient. On the Fermat threefold $X$ take the full inverse image over the open torus and close it. We give a classical argument under review and separate finite calculations.

* [Line equations and monodromy](lines/LINES.md) give the genus-334 normalization $C$ of $q^{114}=-vD^8/P^9$.
* [Incidence and compactification](cylinder/CYLINDER.md) give the cylinder $\Psi:H^1(C)(-1)\to H^3(X)$ and compute $\Psi\Psi^t$ on the quotient summand.
* [Explicit differentials](FORMS.md) and the [matrix table](forms.csv) recover the holomorphic parts using line incidence on the curve.
* For the first character, [monomial pencils](first/PENCILS.md) cannot give rational generic surface components. A [support test](first/SUPPORT_FILTER.md) excludes constant monomial ratios on any contributing surface of either threefold, including components in special fibres.

## A projector supported on the swept surface

Put $d=114$, $h=(-9,3,-4,2,8)$ and $b=-17h\bmod d$. Write $\rho$ for pullback by deck rotation $q\mapsto\zeta q$ on $C$. The rational projector for the primitive deck characters is
$$
 e=\frac1d\sum_{a=0}^{d-1}\left(\sum_{u\in(\mathbf Z/d)^\times}\zeta^{-au}\right)\rho^a .
$$
The inner sums are rational integers by Galois invariance. For the Fermat threefold, the rational projector onto the orbit $V_b$ in third cohomology is
$$
 P_b=-\frac{\Psi e\Psi^t}{6d^3}, \qquad 6d^3=8\,889\,264.
$$
Indeed $\Psi^t$ kills the complement of the kernel-invariant summand by averaging. Within that summand the deck action selects precisely the orbit of $b$. Equivariance and the cylinder scalar give the identity on that orbit and zero on every other character. Since $e$ kills $H^0(C)$ and $H^2(C)$, this composition acts by zero in all other cohomological degrees of $X$. The incidence and its transpose put the correspondence on the product of the swept support with itself. This is an equality of cohomological actions. It gives neither a Chow idempotence assertion nor a decomposition of the full diagonal.

## Use in the signed join

In the [mixed divisor prescription](../join/MIXED.md) retain the first support $R_1$ and section $S_1$. Replace the second support by $C$, use $G_2=P_b\Psi$, and set $S_2=-\Psi^t|_{V_b}/(6d^3)$ with the same twists as there. Then
$$
 D_{\rm mix}=(S_1\otimes S_2)((s_0-2s_{19})/114)
$$
is the required rational class of type $(1,1)$ on $R_1\times C$. Use the Albanese construction there and apply the incidence on the second factor in place of a surface pushforward. The cylinder has the same even degree shift and $G_2S_2=I$, so the sorted target stays $t_0-2t_{19}$.

What remains is to compute the first support map, realize the mixed divisor in geometric coordinates and evaluate an independent period on the resulting fourfold cycle. The curve alone gives no universal proper-support theorem.
