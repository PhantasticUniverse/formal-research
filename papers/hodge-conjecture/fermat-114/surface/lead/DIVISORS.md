# How small can the full inverse image be?

Let $S$ be a geometrically integral surface in the [two-plane quotient](../geometry/TRACE.md) and $Z$ its full lift with nonzero normalized period $q(Z)$. On the quadratic model, consider also the stronger case $q(Z)\in\mathbf Q(\sqrt{57})$, which holds in particular for cycles defined over that field. Under the [single-binomial result](../sparse/ONE_BINOMIAL.md) and [period bounds](QUADRATIC.md), the following are necessary.

| Hypothesis | $n_un_v$ | Degree of the coordinate-power image $H$ | Projective degree of $Z$ |
|---|---:|---:|---:|
| Complex | $\ge48$ | $\ge10$ | $\ge129{,}960$ |
| Quadratic period | $\ge160$ | $\ge15$ | $\ge194{,}940$ |

The second row applies also when the cycle on the original degree-18 model has period in $r^{-1}\mathbf Q(\sqrt{57})$. The bounds concern the full lift. Individual components can have much smaller degree. Neither a signed combination nor a class with denominators is covered here.

## The divisor rows

Use the notation and [pairwise bounds](../period/EXTRA.md) for the resolved image $H$ with coordinates $[a:b]$, $\sum a_i=\sum b_i$. In this note $p,q$ without an argument denote the two exponent triples. Put $e=L^2=\deg H$ and $d=114$. We have $\deg Z=d^2e$ since the Kummer trace forces $W$ into the function field of $H$. Projecting to the two triples gives nef divisors $U=L-F,V=L-G$ of squares $n_u,n_v$ with $F,G$ effective. A row records the orders $(x,y)$ of the six sections on a prime divisor $D$ and appears $LD$ times. In particular no row for $LD=0$ is recorded.

The six column sums equal $e$, each row has support of size at most three, and $p\cdot x-q\cdot y$ is divisible by 114. The sum of the row minima for any two columns in the first block is at most $e-n_u$ and likewise for the second. We also need **rank six**. Indeed a nonzero integral vector in the right kernel has coordinate sum zero. Its monomial has zero divisor on the normalization of $H$, since the normalization is finite over $H$ and each of its prime divisors has positive hyperplane degree. It is therefore constant by normality and projectivity. Pullback to any component of $Z$ gives a constant monomial ratio, excluded on a component with nonzero projection.

## Accounting for base points and moving divisors

Describe the first projection. Exchange the triples for the second. Set $n=n_u$. Then
$$
 \ell=LU=e-\sum_{\rm rows}\min(x_0,x_1,x_2),\qquad
 \ell^2\ge en,\qquad UF=\ell-n\ge0 .
$$
These follow from the multiplicities of the fixed part, the Hodge index theorem and nefness. In the base line $a=0$ in the ambient $\mathbf P^4$, let $P_j$ be the point with $b_j=0$. These three points are distinct.

When $\ell=e$ there is no base curve on $H$ since $LF=0$. The number of distinct base points is at most $e-n$. Indeed two general members of the projection system meet properly on the projective image in degree $e$, with $n$ points over a general point of the plane and a positive local intersection multiplicity at each base point. This argument works on a singular image as well, by successive hyperplane sections. We enumerate the possible subsets $J$ of indices for which $P_j\in H$. A row with two positive $x$ entries and $y_j>0$ forces $j\in J$. The three indicated coordinate hyperplanes cut out a projective line, which must equal the image of that divisor, and it contains $P_j$. For $\ell<e$ we simply allow all three indices.

Let $U_i$ be the moving divisor of $a_i$. For $D$ in $U_i$ with $UD>0$ its image in the first plane is the coordinate line. Thus $x=f\mathbf1+k e_i$ with $f=\mathrm{ord}_D F$, $k=\mathrm{ord}_D U_i>0$. We have to make the sum of $k(UD)$ equal to $n$ for each $i$.

* If $f=0$, then $0<UD\le LD$ because $D$ is outside the support of $F$. The rows with only $x_i$ positive in the first block can each contribute $x_i$ or zero. All copies must contribute when two $y$ entries are positive, or when $y_j>0$ for some $j\notin J$. In both cases the image avoids the entire base locus, so $FD=0$. Allowing the remaining copies to contribute separately is a relaxation.
* If $f>0$, all $a$ coordinates vanish on the image, so at most one $b_j$ vanishes there. If one does, $j\in J$ and its order $y$ is at most $UL=\ell$, by intersecting its divisor with $U$. Otherwise use $y=0$. The congruence requires
$$
 57f+p_i k\equiv q_j y\pmod{114}.
$$
This contribution costs $f$ against $UF$ per copy of $k$, counting $UD$ copies. This rule includes divisors with $LD=0$. The positive-$U$-degree components of different $U_i$ are disjoint as sets of components, because their image lines differ. We may therefore sum these costs over the three tests. The congruence only depends on the parity of $f$, so allowing costs 1 and 2 suffices.

[divisors.py](divisors.py) enumerates the rows by exhausting a positive residual column at a time, in nondecreasing row index within that column. It prunes whenever the six pairwise bounds make the product bound impossible. For each completed rank-six array, it tests every remaining pair of projection degrees. The subset sums for $f=0$ initialize a table of least costs. For $f>0$ it tries each permissible increment $k$ with repetition and keeps the least cost to reach $n$. The three costs together must fit in $\ell-n$ on each side.

[Replay](../../logs/divisors.log) excludes $e=7,8,9$ under the complex bound and $e=13,14$ under the quadratic bound. Smaller values fail $e^2\ge n_un_v$. The first arithmetic examples at 10 and 15 are included as controls. They are arrays of orders only. To continue, one must realize compatible coordinate divisors on a projective surface, check the Kummer equation in its function field, and evaluate the trace. A congruence of orders alone does not guarantee a power in that field.
