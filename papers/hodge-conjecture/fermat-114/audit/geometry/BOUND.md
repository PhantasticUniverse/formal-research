# A degree bound for a covering family of rational curves

**Result.** The total degree of the projected rational curves can be bounded by **1,040** using [Jovinelly, Lehmann and Riedl, Theorem 1.1](https://doi.org/10.1017/fmp.2026.10033). Slicing gives a dominant **generically finite** rational map. Finiteness everywhere would require a separate argument.

Use the notation of the [carrier review](AUDIT.md), with $H=h^*\mathcal O_P(1,1,1,1)$ nef. Through each point $x$ in the covered open above $P\setminus B_P$ passes an irreducible image $C$ of a normalized lift. Its mapping degree divides out of the ratio
$$
\frac{H\cdot C}{-K_{\widetilde Y}\cdot C}
\le \frac{114\cdot208}{114}=208.
$$
[Theorem 1.1 in the authors’ preprint](https://arxiv.org/pdf/2509.08065#page=1) applies on the smooth projective fourfold to this $C$ and the nef $H$. It gives a rational curve $R$ through $x$ with $H\cdot R\le 5\cdot208=1040$. As $h$ is finite near $x$, this integer is positive. Alternatively [Debarre, Theorem 7.7](https://www.math.ens.psl.eu/~debarre/M2.pdf#page=74) with $mH+A$ for ample integral $A$ gives $H\cdot R_m\le 1664+8(A\cdot C)/(m(-K_{\widetilde Y}\cdot C))$. Take the error below one for this $C$ and use integrality. The curves may vary with $m$.

On the normalization $\mathbf P^1$ of $R$, represent each projected coordinate by a basepoint-free pair $[U_i:V_i]$ of binary forms of degree $d_i\ge0$. Require $1\le\sum d_i\le1040$, and exclude identically marked coordinates. For $k=(1,1,2,2)$ write $c_i=114k_i-a_i-b_i$ and $L=\sum k_i d_i$. Introduce a binary form $W$ of degree $L\le2080$ and impose
$$
W^{114}=\prod_i U_i^{a_i}(U_i-V_i)^{b_i}V_i^{c_i},\qquad
w=W/\prod_i V_i^{k_i}.
$$
Indeed $w\prod_i V_i^{k_i}$ is a rational section of $\mathcal O(L)$ whose 114th power is regular everywhere, hence is regular itself. This includes the point at infinity. Conversely any such tuple evaluates away from the marked fibres into the étale cover, giving a rational map to $\widetilde Y$.

Optionally change the cyclic coordinate to $w'=\prod_i t_i(t_i-1)/w$ on the unmarked open. This replaces every exponent by its complement modulo 114 and $k_i$ by $3-k_i$. Choosing the smaller of the two root degrees gives $L\le 3\sum_i d_i/2\le1560$, since their sum is $3\sum_i d_i$. With this choice there are at most $2\sum_i d_i+L+9\le3649$ scalar coefficients before normalization.

There are finitely many multidegrees. For each, coefficient comparison and the stated open conditions give a finite-type parameter space without needing to quotient by rescaling or reparametrization. The evaluations from its product with $\mathbf P^1$ collectively cover the chosen open, so some reduced irreducible component $S$ gives dominant evaluation. At a general smooth pair $(s,t)$ the differential has rank four and the parameter-line derivative is nonzero by characteristic zero and nonconstancy. Choose three tangent directions on $S$ whose images supplement that derivative. Linear sections in the coefficient space cut out a local smooth threefold with this tangent space. Its irreducible component $T$ gives dominant evaluation from $T\times\mathbf P^1$, generically finite by dimension. After smooth projective compactification and resolving the map, the resulting proper morphism is finite over a dense open of the target.

This bounds the degrees of a finite list of polynomial systems. It supplies neither a solved component nor an explicit cycle. The degree bound concerns the projection composed with normalization, allowing multiple covers of its image in $P$.
