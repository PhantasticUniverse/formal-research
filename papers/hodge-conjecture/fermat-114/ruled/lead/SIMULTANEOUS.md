# Simultaneous restrictions on the six coordinate divisors

Let $H$ be the coordinate-power image of an irreducible surface with nonzero projection to any of the three packets. Let $Z$ be its reduced full lift from the character quotient, the union of distinct translates by the kernel. Put $e=\deg H$. Under the [single-binomial exclusion](../../surface/sparse/ONE_BINOMIAL.md), [bounds for all triples](../sparse/TRIPLES.md) and [Fourier bound](../period/FOURIER.md), the following hold.

| Period of the full lift on the quadratic model | Each $n_I n_{I^c}$ | $e$ | $\deg Z=114^2 e$ |
|---|---:|---:|---:|
| Nonzero | at least 83 | at least 15 | at least 194,940 |
| Nonzero and in $\mathbf Q(\sqrt{57})$ | at least 160 | at least 18 | at least 233,928 |

The full lift may have many components. The last column gives no such bound for one component. These tests also do not constrain degrees of signed combinations with cancellations. The quadratic condition is imposed after [changing coordinates](../../surface/lead/QUADRATIC.md).

## One divisor array for all projections

Write $a$ for the original six-entry packet word and $y_i=c_i x_i^{114}$ in the hyperplane $\sum y_i=0$. As in the [one-split calculation](../../surface/lead/DIVISORS.md), record the vector $r$ of the six orders at each prime divisor on a resolution of $H$, repeating it $L D$ times where $L$ is the pulled-back hyperplane and $D$ the divisor. Omit zero rows. The columns sum to $e$, each row has at most three positive entries, and $a\cdot r=0\bmod114$. For the last condition the kernel quotient over $H$ splits at the generic point by [the stabilizer argument](../sparse/TRIPLES.md). Thus the monomial of character $a$ gives a Kummer root in the function field after normalization by a single coordinate, which changes the sum of orders only by a multiple of 114. The array has rank six since a nonzero integral kernel vector would give a constant homogeneous monomial ratio.

For each pair set $b_{ij}=\sum_r\min(r_i,r_j)$. For each triple $I$ put
$$
 N_I=e-\max_{\{i,j\}\subset I} b_{ij}.
$$
By the [pencil argument](../../surface/period/EXTRA.md) $n_I\le N_I$. All ten complementary pairs must satisfy $N_I N_{I^c}\ge B$ for $B=83$ or $160$. In particular $b_{ij}\le e-\lceil B/e\rceil$ for every pair. These tests can be applied to partial arrays as the budgets only increase. The common array exists because the orders counted with positive $LD$ are the divisorial orders on the normalization, independent of the resolutions of the projections.

## The moving parts

For each of the twenty triples in turn, apply the moving-divisor tests of [the one-split calculation](../../surface/lead/DIVISORS.md). Here are the changes and the precise relaxation used.

* Write the columns as $I,J=I^c$, set $p=a|_I$, $q=-a|_J$. For a trial degree $n\le N_I$ take $\ell=e-\sum_r\min_{i\in I}r_i$. Require $\ell^2\ge en$ and $\ell\ge n$. On the resolution these are $\ell=LU$, $n=U^2$ for the moving class $U$, with $U(L-U)=\ell-n$.
* As before, when $\ell=e$ at most $\ell-n$ of the three points on the base line cut out by one opposite coordinate can belong to $H$. Require each point forced by a row with two positive $I$ entries and the corresponding positive $J$ entry. When $\ell<e$ allow any subset, including all three. For a single positive entry in $I$ use the previous rule for mandatory and optional contributions to the moving coordinate line.
* At a divisor with positive moving degree and common fixed multiplicity $f>0$, an increment $k$ in the $i$th moving coordinate line costs $f$ per copy. The other block has at most one positive entry $y$, with $y\le\ell$ and index $j$ in the allowed point set. Allow $y=0$ independently. Require
$$
 f\sum_{s\in I}p_s + k p_i - y q_j\equiv0\pmod {114}.
$$
  This time the sum in front of $f$ need not be 57. Enumerate **every** $1\le f\le\ell-n$, taking the least possible cost for each increment. A subset sum for the zero-cost entries followed by unbounded minimum-cost addition tests whether each line can reach $n$. The sum of the three costs is at most $\ell-n$ because positive-moving-degree components mapping onto different lines are distinct.
* For each complementary pair, start with the two upper bounds $N$. Replace the first by the largest admissible degree still allowing the product, then test the second with that updated bound. No possible actual pair is lost by maximizing each side separately. Different pairs may use different base-point choices. This relaxation can retain extra arrays.

## Replay

[simultaneous.py](simultaneous.py) chooses a positive residual column with fewest fitting rows and exhausts it in nondecreasing row order, permitting repetition. A bit mask intersects all six remaining capacities. Complementary triples in lexicographic order have indices $j,19-j$. The [output](../../logs/simultaneous.log) gives packet index, $e$, $B$ and the number of completed rank-six arrays passing the pair budgets **before** moving-part tests.

| $B$ | $e$ | Packet 0 | Packet 1 | Packet 2 | Survivors |
|---:|---:|---:|---:|---:|---:|
| 83 | 10–11 | 0 | 0 | 0 | 0 |
| 83 | 12 | 0 | 2 | 0 | 0 |
| 83 | 13 | 375 | 255 | 103 | 0 |
| 83 | 14 | 43,272 | 22,247 | 13,202 | 0 |
| 160 | 13–15 | 0 | 0 | 0 | 0 |
| 160 | 16 | 56 | 63 | 3 | 0 |
| 160 | 17 | 22,251 | 14,336 | 3,684 | 0 |

Smaller values already fail $e^2\ge B$. No attainability is claimed at either lower bound. These conclusions use the geometric arguments cited above in addition to finite arithmetic.
