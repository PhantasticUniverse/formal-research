# Test of plane parametrizations through degree eight

We tried to construct the [two-plane quotient surface](../geometry/TRACE.md) by a rational map from $\mathbf P^2$. Work over $\mathbf C$ and put $y_i=c_i x_i^{114}$ in the original slot order, with $c_0$ the diagonal coefficient and the others 1. The $y_i$ map the quotient to the hyperplane $\sum y_i=0$ in $\mathbf P^5$. We measure the common degree $e$ of these six forms **on the parameter plane**, after clearing denominators and removing their common factor. It is independent of the projective degree of a full lift in the sense that the two degrees measure different maps.

**Result under review.** A parametrization giving nonzero projection must have $e\ge9$, assuming the [single-binomial obstruction](../sparse/ONE_BINOMIAL.md). In particular the search through eight fails even when the parametrization may have base points or map several-to-one. This leaves higher degrees and nonrational parameter spaces open.

## Enumerating the factors

All six forms are nonzero for a candidate meeting the torus. On the quotient the monomial $\prod_i x_i^{a_i}$, made homogeneous of degree zero by dividing by $x_0^{3d}$, is invariant under the kernel of $a$. Thus $\prod_i y_i^{a_i}$ must be a $d$th power up to constants in the homogeneous factorization on the plane, where $d=114$. The divisibility of the denominator exponent uses $\sum a_i=3d$. For each irreducible homogeneous factor $H$ let $v_i$ be its multiplicity in $y_i$. Its row $v$ must satisfy
$$
 0\le v_i\le e,\qquad 1\le|\mathrm{supp}(v)|\le4,\qquad a\cdot v=0\bmod d.
$$
The upper support bound follows since divisibility of five forms forces divisibility of the sixth by their sum relation.

Repeat each row $\deg H$ times. The column sums are $e$. The matrix must have rank six. Otherwise an integral vector $b\ne0$ in the right kernel has $\sum b_i=0$ by the column sums. Unique factorization makes $\prod y_i^{b_i}$ constant. Hence on every irreducible lifted component $\prod x_i^{b_i}$ is constant, contradicting nonzero projection by the single-binomial result.

[plane_maps.py](plane_maps.py) orders the allowed rows by weight $\sum v_i$ and then lexicographically. It subtracts nondecreasing rows from the six residual column totals, allowing repeats. When $\ell$ rows have been selected, any next row must leave room for at least $\max(1,6-\ell)$ rows including itself, each of at least its weight. This prunes only impossible branches. Exact integer elimination checks rank.

| Degree | Packet 0 | Packet 1 | Packet 2 | Patterns permitting a conic across all three |
|---|---:|---:|---:|---:|
| 1–6 | 0 | 0 | 0 | 0 |
| 7 | 534 | 883 | 253 | 0 |
| 8 | 18,676 | 22,640 | 11,100 | 4,177 |

The [replay](../../logs/plane_maps.log) checks that every repetition in these tables consists of one double row with five single rows. Consequently the factors are either distinct lines, possibly two with the same row, or five lines and one irreducible conic. Over $\mathbf C$ such a conic is smooth. We test both interpretations of a double row.

## Necessary local cancellations

For each putative intersection point, choose a subset $I$ of at least two components through it. In the conic case one may also choose a single incident line tangent to the conic. All other pairs are transverse. The all-line case with every line concurrent gives a map through a pencil, hence a one-dimensional image at most. The quotient map to the $y$ hyperplane is finite over the torus, so this case cannot give a surface.

1. At the point, the order of each of the six forms is its column sum over the incident **components**, counting a conic once. The minimum must occur at least twice. The corresponding lowest homogeneous parts are nonzero multiples of products of tangent linear forms.
2. For each distinct tangent direction, its least exponent among those products must be attained twice or more. Otherwise dividing out the common power and restricting to that direction contradicts cancellation of the lowest parts. When there are exactly two directions, the products are monomials in two independent linear forms. Every exponent occurring must therefore occur at least twice.
3. Restrict the original identity to each incident component separately. Discard columns divisible by this component. In each remaining column sum the exponents of the other incident components weighted by local intersection multiplicity, two for a tangent pair and one otherwise. The minimum must again be attained at least twice.

Finally assign such allowed points to unordered pairs of components, with total multiplicity one for line pairs and two for line–conic pairs. The recursion takes a pair still needing intersections and tries every allowed point containing it without overspending any pair's remaining multiplicity. Bézout requires a complete assignment. This test allows abstract assignments even if the corresponding arrangement cannot be drawn. **No assignment survives** for any row of the table.

The finite test uses only the Python standard library. Run `python3 -IB plane_maps.py` in this directory, optionally appending one packet index to restrict the run. The code checks the enumeration and the local constraints. The reduction to those constraints and the geometric obstruction are mathematical arguments.
