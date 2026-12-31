# Coordinate divisors sharpen the projective degree bounds

Use the full quotient lift $Z$ and the two dominant projections of [the trace calculation](../geometry/TRACE.md). Assume nonzero period and use the [product bounds](../lead/QUADRATIC.md) $n_u n_v\ge48$ over $\mathbf C$ and $n_u n_v\ge160$ for the quadratic-field case. Then

$$
\deg Z\ \ge\ 9\cdot114^2=116964\quad\text{over }\mathbf C,
\qquad
\deg Z\ \ge\ 14\cdot114^2=181944\quad\text{in the quadratic-field case}.
$$

These bounds concern the entire inverse image of a geometrically integral surface in the quotient. The argument uses coordinate divisors and leaves the product bounds unchanged. A [further refinement](../lead/DIVISORS.md) also uses the single-binomial exclusion.

## Linear projections

Let $H$ be the projective image under the coordinate powers $[a:b]=[\kappa_i A_i^d:-B_i^d]$, so $\sum a_i=\sum b_i$ in $\mathbf P^4$. Here $\kappa_0$ is the chosen diagonal coefficient. Nonzero trace forces $W$ to belong to the function field of $H$, by the Kummer trace argument. Thus the generic degree $Z\to H$ is $d^4$. Writing $e=\deg H$, the projection formula gives $\deg Z=d^2 e$.

On a smooth projective resolution of $H$ resolving both plane projections, let $L$ denote the hyperplane pullback. Let $U,V$ denote the two moving hyperplane classes, with $L=U+F=V+G$ for the fixed effective divisors of the block systems. Then $L,U,V$ are nef and have squares $e,n_u,n_v$. In particular $e\ge n_u,n_v$. Equality $e=n_v$ forces $G=0$, since $(L+V)G=0$ gives $LG=G^2=0$ and the Hodge index theorem rules out a nonzero effective numerically trivial divisor. The $b$ projection then has no base point on $H$ and is finite because it pulls back a line to the ample hyperplane bundle. The same holds for $a$.

For each prime divisor $D$ with $L D>0$ in the coordinate divisors, record the six vanishing orders $x_i,y_j$ of the sections $a_i,b_j$. Include this row $L D$ times. Each column sums to $e$. At most three entries in a row are positive, since four coordinate equations cut out at most a point. The equation for $W^d$ gives

$$
p\cdot x-q\cdot y\equiv0\pmod{114}.
$$

There are also six pairwise budgets

$$
\sum_{\rm rows}\min(x_i,x_j)\le e-n_u,\qquad
\sum_{\rm rows}\min(y_i,y_j)\le e-n_v\quad(i<j).
$$

Indeed remove the common divisor of $a_i,a_j$ from their pencil. A general member of the remaining system has $L$-degree at least $n_u$. To see this, intersect it with a general member of the full $a$ system. The corresponding lines in the plane meet at a general point, giving $n_u$ points off the base and exceptional loci. There is no common curve for general choices, since the residual pencil has no fixed curves. Subtracting from $e$ proves the first budget, and the second follows identically.

The [finite check](check_extra.py) enumerates all allowed rows, then fills the six columns recursively while consuming the six budgets. It permutes the first block to $p=(1,13,43)$. At $e=7$ with product at least 48 and $e=13$ with product at least 160 no choices survive. At $e=8$ and product at least 48 only packet 1 with $(n_u,n_v)=(6,8)$ survives.

## Eliminating the last case at degree eight

Here $q=(42,11,4)$ and the $b$ projection is finite on $H$. For each index $i$ with $p_i=13$ or $43$, consider the moving divisor $U_i=\mathrm{div}(a_i)-F$. Each component $D$ with $UD>0$ maps onto the corresponding coordinate line. Thus its $a$ orders are $f$ in the other slots and $f+k$ in slot $i$, where $f=\mathrm{ord}_D F$ and $k=\mathrm{ord}_D U_i>0$.

If $f=0$, then $LD>0$ because the $a$ projection is defined at the generic image and is nonconstant on $D$. At most one $b$ slot vanishes by finiteness. The congruence requires $p_i k\equiv q_j y\pmod{114}$ for $1\le k\le8$ and $0\le y\le8$. There are no such pairs. Hence every such component has $f\ge1$.

Both moving divisors need a positive-$U$-degree component since $U U_i=6$. These components are distinct since their image lines differ. But $UF=UL-6\le2$. Thus there is exactly one such component for each of the two indices, with $UD=f=1$ and $k=6$. At its generic point all $a$ slots vanish. The sum of the $b$ slots is then zero, so at most one $b$ slot vanishes. Its order $y$ is at most $UL\le8$ by intersection with $U$, even if $LD=0$. Now the congruence would give

$$
57+6p_i\equiv q_j y\pmod{114},\qquad 0\le y\le8,
$$

again impossible. This proves the two stated bounds. Run the finite check with `python3 -IB check_extra.py`.
