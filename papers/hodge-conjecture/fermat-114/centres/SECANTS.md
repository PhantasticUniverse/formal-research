# Necessary tests on moving points

Use the [trace identity](TRACE.md), [line forms](../pencil/FORMS.md) and the cylinder identifications of [the theta construction](../readout/THETA.md). These classical results depend on those identifications.

* Every trace solution needs at least **three distinct values of $q^2$** among its moving points. In particular a double cover cannot suffice.
* **One projected coordinate $v$ never suffices**, even with arbitrary root choices and no degree restriction on the function of the first curve.
* The stronger [full Abel system](../readout/ABEL.md) with all 18 scalars nonzero requires at least **26 distinct moving points**.

Count geometric points after splitting over $\bar L$, discarding constant points and combining multiplicities. Distinctness refers to functions. These tests do not construct the functions.

## 1. One trace implies 18 identities

Write $\omega_j$ for the primitive polynomial generator in [the projector table](../pencil/forms.csv) for each selected unit $j$, and $k(j)=(-17)^{-1}j\bmod114$. If the correspondence acts by $T$ from the second curve to the first and satisfies the trace test, then
$$
 T\omega_j=h_j\xi_{k(j)},\qquad h_j\in\mathbf C^\times
$$
for every selected $j$. This alone imposes no stated condition on the other 316 holomorphic directions.

Indeed the closed graphs with pushforward multiplicities act rationally on Betti cohomology. Trace on regular differentials gives the same action by pullback and pushforward. The equality of nonzero lines at $j=97$ is an equality after complexification of lines defined over $K=\mathbf Q(\zeta_{114})$ in Betti cohomology. The source line is cut out by deck and adjacency, and the target by applying the rational first cylinder transpose to a Fermat character line. Thus equality descends to $K$ by linear algebra. Apply $\sigma_u$ to these Betti subspaces keeping the rational correspondence fixed. The labels become $97u$ and $ua$ for the first word $a$. For the 18 holomorphic pairs these are exactly the displayed lines. No Galois action on a period or de Rham scalar is used.

## 2. Rank three

Take rows $a=29,65,107$ and columns $s=0,2,6$. Within each row $\omega_{a+s}=q^{-s}\omega_a$ by the common polynomial and powers of $D,P$. The matrix $T\omega_{a+s}/d\beta$ is a sum of outer products with right vector $(1,q^{-2},q^{-6})$ per moving point. Its rank is at most the number of distinct $q^2$.

The determinant is a linear combination with all six coefficients nonzero of the products $\prod_a(\xi_{k(a+s_a)}/d\beta)$ for permutations of the three offsets. These products are independent over constants. Divide all entries by the common first generator and use [the normalized Taylor series](centres_review.md). The first six ordinary coefficients of these products have determinant 1 modulo 5. Integrality at the mark gives the characteristic-zero result for arbitrary complex coefficients. Thus the rank is three.

If all points have a common $v$, their $q$ values differ by constant roots of unity. For each $j$ the trace is a constant times evaluation at one fixed branch, necessarily a nonzero constant by §1. Dividing each entry by its own constant gives rank one. The same six-product independence forbids this after any nonzero entrywise rescaling.

## 3. Full Abel equations

Write $z=D/P$ and let
$$
 S_{b,j}=\sum_\ell m_\ell\frac{z(v_\ell)^b}{P(v_\ell)}
 q_\ell^{-j}\,\partial_\beta v_\ell
$$
with nonzero multiplicities $m_\ell$. The table gives intervals where $z^b P^{-1}q^{-j}dv$ is regular and the full Abel equations prescribe the stated support.

| $b$ | interval of $j$ | nonzero entries |
|---|---|---|
|2|26–42|29,31,35,37,41|
|3|39–56|none|
|4|51–71|none|
|5|64–85|none|
|6|77–99|none|
|7|89–113|none|

Divide the numerator by $B_j$. The result $D^{b-\lfloor8j/114\rfloor}P^{-b-1-\lfloor-9j/114\rfloor}$ has nonnegative exponents and degree below $r_j$. For selected units the tabulated projector on this polynomial vanishes exactly when the prescribed right side does. Other slots vanish by the full equations.

Let $r$ count distinct $q$. Then $s_n=S_{2,26+n}$ is a sum of $r$ exponentials with bases $q^{-1}$ in $\bar L$. In fact $r\ge5$. The first three zeros and $s_3\ne0$ force $r\ge4$ by Vandermonde. If $r=4$ write
$$
 s_n=c_1s_{n-1}+c_2s_{n-2}+c_3s_{n-3}+c_4s_{n-4}.
$$
At $n=4,5,6$ this yields $c_1=c_3=0$ and $c_2=s_5/s_3$. At $n=11$ it gives $s_3s_{11}=s_5s_9$ since $s_7=0$. This would make the normalized products with first labels $(5,85)$ and $(25,65)$ proportional over constants. Their first two Taylor rows are $(1,3)$ and $(4,4)$ modulo 5 with determinant 2, a contradiction.

For each completely zero interval of length at least $r$, Vandermonde forces cancellation within each fixed $q$ group for that $b$. In each group the $z(v_\ell)$ are distinct. Equal $q,z$ imply equal $v/P$ and thus equal $P/v,D/v$. Since $(D-P)/v=-3v^2-6v-2$, two different arguments would be $v$ and $-2-v$. The function $P/v$ is not invariant under this involution, impossible for moving arguments.

For $5\le r\le18$ five consecutive powers $b=3,\ldots,7$ cancel within each group. Another Vandermonde test requires at least six points per group since $m_\ell\partial_\beta v_\ell/P(v_\ell)$ is nonzero. For $19\le r\le25$ at least $b=7$ cancels, so each group has at least two points. Finally $r\ge26$ already suffices.

[secants.py](secants.py) checks the common factors, both Taylor minors, regularity and all support assertions. Run `python3 -IB secants.py` beside the other centre scripts or provide the fermat-114 directory as argument. See [output](secants.txt).
