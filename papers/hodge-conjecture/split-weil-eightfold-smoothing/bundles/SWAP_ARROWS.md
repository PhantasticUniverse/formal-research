# Actual one-swap products on signed lines

Use the [one-swap notation](OVERLAP.md) and the [signed two-slot construction](PAIR_CENSUS.md). Group $J_0$ consists of the four coordinates with subscript zero and $J_1$ of those with subscript one. Between $S_1$ and $S_2$ the two pairs in $J_0$ stay fixed and those in $J_1$ change partners. Between $S_2$ and $S_3$ the roles reverse.

There are two different tests.

* With the phase compensation in the question, every cross-return trace vanishes. For the matched adjacent families the only period parameters are the two shared matched entries, even after iterated extensions of the lines.
* Dropping the phase compensation and changing multiplicities keeps the **same total primitive term**. Then actual degree-one arrows can simultaneously hit all eight primitive targets, with zero grouped determinant residual and zero off-diagonal squares. A smaller selection of lines still obstructs the quadratic equation. In this test the lines move along four parameters per matching. They do not satisfy the eight-parameter premise of the [moving-corner test](OVERLAP.md).

## 1. The sign filter

A line in one slot has class $\epsilon D_\lambda$, $\epsilon=\pm1,\ \lambda\in\mu_4$, from the quotient $z+\lambda w$. The phase constraint for a whole line of four slots is $\prod\epsilon\lambda=i^{-\tau}$ on $S_1$. On $S_2$ the compensated value is its negative. A relative polar shift adds the same integer to every diagonal entry of a divisor difference.

An opposing pair of degree-one classes on two lines requires Hermitian difference rank at most two. A Hom with a reverse degree-one class requires rank at most one. Indeed the minimum cohomological degrees in the two directions sum to at least the rank, by diagonalization and elliptic Künneth. On $J_1$ alone the rank is at least two for all shifts, by the zero $z$–$z$ entry and the nonzero incident entries at both $z$ coordinates, as in the [pair census](PAIR_CENSUS.md).

For a quadratic return the entire unchanged part must therefore vanish. Equal unchanged slot matrices up to a scalar shift have equal signed phases, by the off-diagonal entries. The only possible shifts are $0,\pm2$. The changed matrix must have index $(1,1)$. [Exact enumeration](verify_swap_arrows.py) over $4^4\cdot2^4$ ordered phase and sign choices gives

| Relative shift | Equal signed phase products on $J_1$ | Unequal products |
|---|---:|---:|
| $-2$ | 64 | 0 |
| 0 | 384 | 0 |
| 2 | 64 | 0 |

These are counts for the changed group alone. Thus the compensated sign excludes every return on a pair of lines. This conclusion allows arbitrary flat twists. A trace on any corner is a sum of returns to individual lines.

At shift zero there is also a direct explanation. The four graph covectors on the changed group have rank four or three. In rank four the difference is nondegenerate. In rank three the single relation has coefficients of equal absolute value by the cycle of unit slopes. Restricting the diagonal sign form to the image of the covectors drops the rank to two exactly when its normal is isotropic. This requires equal sums of signs on the two sides. The relation itself requires equal products of the two phases without signs. Both together imply equal signed phase products.

## 2. All orders for matched signs

For two compensated families choose the all-positive lines of the higher polar shift and the all-negative lines of the lower one, breaking ties by family. A higher all-positive line has zero outgoing Hom and degree one to any different first class in its own matching, by the [extreme-line argument](PAIR_CENSUS.md). The same holds to the other matching, as follows.

First ignore the shift. On the changed group the positive source has rank two. Its restriction to the kernel of the target quotient maps has rank at least one since the two graph planes are distinct. This supplies one negative eigenvalue of target minus source. If either unchanged slot differs it supplies a second. Otherwise, when both changed target signs are positive, compensation makes the product of the two phases different, giving independent covectors and two negatives. If at most one changed target sign is positive, the full difference on the changed group has positive index at most one. In rank at least three this forces two negatives. Rank two with index $(1,1)$ was excluded by the sign filter and rank two with two negatives suffices. Subtracting the relative positive polarization cannot reduce the negative index. Duality treats the lower all-negative lines.

Consequently all these divisor conditions persist, also for any iterated extension by the given lines. Collect equal first classes by the adjacent filtration swaps and lift the resulting subbundle or quotient as in [PAIR_CENSUS.md](PAIR_CENSUS.md). The two individual rank-twelve tests have kernels the four entries of the respective slot matchings. Exactly two entries are common. They are attained together for the split sum by extending all lines there. For the three compensated lists at a common polar shift use all-positive lines in each. The two endpoints are complementary and the adjacent estimates just proved apply. This forces the period to be fixed to all orders. An arbitrary filtered bundle has the same upper bounds. No lower bound for arbitrary extensions is needed.

## 3. Weighted opposite signs give a positive primitive control

Take ten signed copies of $S_1$ and eight of $S_2$ with phase sum $\tau$ in **both** lists, at zero relative polar shift. The odd permutation reverses the primitive sign on the second side. The total character is
$$
 18432+128(10-8)T_\tau=18432+256 T_\tau .
$$
The primitive term equals that of the one-plus-one compensated test. The rank has changed. Take $\xi$ supported on $(z_1^X,w_1^X)$ and $(z_1^X,w_1^Y)$, with both entries one. This matrix has rank one.

### From row spaces to actual extensions

For each selected pair of lines the difference $H$ has rank two and index $(1,1)$. The line ratio can be made the pullback of a line on the quotient abelian surface by the connected kernel. Indeed its integral alternating form descends to the quotient lattice and the remaining flat ratio may be chosen freely. On the surface take Serre-dual classes of degree one with nonzero product. Pullback puts the product on the top exterior power of the antiholomorphic row space of $H$, a one-dimensional space. We may scale it to any specified nonzero vector there. The reverse trace has opposite sign.

The flat choices may be made separately for each occupied pair because we allocate distinct occurrences of the lines. This is the signed-line model with twists at the eightfold line level. If one wants an alternative with untwisted product lines, pull the entire diagram back by multiplication by two. The restrictions of the original symmetric line ratios to their connected kernels are flat and symmetric, hence two-torsion. The pullback kills them and permits descent. Cohomological degrees then scale by pullback, including the primitive coefficient. No such scaling is used for the displayed rank and character.

### Reconstructing the certificate

The [weights](swap_weights.json) are two lists, for $\tau=0,1$. A row $[k,h,a,b,f,x,y,n]$ multiplies a packet by $(x+iy)/n$. Here $k,h$ are the first phases at the two endpoints, $a,b$ are sign bits on the changed group, and $f$ indicates a simultaneous flip. Use $f=0$ when $a=b$. There are 96 candidate packets. The exact elimination uses 36 per phase choice.

Write a slot as $(j,\epsilon)$ for the quotient of phase $i^j$ and power $\epsilon$. For $p,q\in\mathbb Z/4$ and $r,l\in\{0,1\}$ put
$$
 U=(-k-p+2(r+a),(-1)^r),\quad V=(k-\tau-q+2(l+b),(-1)^l).
$$
In slot order $X_0,X_1,Y_0,Y_1$ the two words are
$$
 (U,(p,(-1)^a),V,(q,(-1)^b)),\qquad
 (U,(p+k-h+2f,(-1)^{a+f}),V,(q+h-k+2f,(-1)^{b+f})).
$$
The second word uses the swapped matching. Check both phase constraints. Normalize the row-space cup $R$ by its coefficient one at $v_{z_1^X}v_{w_1^X}$. For first divisors $d,d'$ the identity $(d'-d)R=0$ gives the same exponential return at both ends up to sign.

Each packet sums $(1+d)R$ over the 64 choices and inserts the result with opposite signs at vertices $k$ and $4+h$. The matrix has exact Gaussian rank 39. The verifier solves for the negative period derivative of the eight grouped second characters, with zero determinant component, checks the stored coefficients and multiplies back. In each corner the second character before weighting is $128(W_X+W_Y)$ in its own coordinates. Thus both terms of every requested primitive trace are realized simultaneously.

The 2304 incidences use at most the available number of copies of each word, checked before claiming disjointness. Pairing fresh occurrences makes every length-two path with distinct endpoints zero. The eight equations here are traced **over multiplicities**. They are not equations on the individual diagonal summands.

### Full exponential residual

For each word replace $1+d$ by the product of the four exponentials $1+\epsilon D_\lambda$. The program averages over the two independent signs on unchanged slots. Flipping either sign flips its quotient phase, preserving the off-diagonal divisor entries and canceling the diagonal entries. This leaves the labels and normalized cup unchanged. Adding the period derivative of the complete character gives the following nonzero-coefficient counts **per grouped corner** for this certificate.

| Bidegree | $(0,2)$ | $(1,3)$ | $(2,4)$ | $(3,5)$ | higher |
|---|---:|---:|---:|---:|---:|
| Residual support size | 0 | 0 | 4 | 4 | 0 |

This rejects these weights as a full solution. The next test rules out arbitrary replacements on this model.

## 4. The smaller diagonal trace

Restrict to the changed fourfold $J_1$ and select all line summands with both signs there positive, across both families. Trace the diagonal equations on this selection against the first Atiyah class and restrict the forms to $J_1$. Internal returns cancel. For a return through an outside line to survive restriction, the difference must have no part on the unchanged group. Indeed the two cohomology classes are of degree one. If the rank on the unchanged group is positive, at least one class has positive degree there by Künneth and the index bound. The degree there cannot be discarded by tracing.

Within one matching a changed slot with a negative target sign contributes at least one negative eigenvalue. If a second slot differs it contributes another. If only one slot differs with unchanged first divisors elsewhere, the phase constraint forces the opposite quotient phase and gives two negatives. Across the matchings, rank two and index $(1,1)$ require equal sign sums on $J_1$, as proved above. Thus a contributing path cannot leave the selection.

For fixed unchanged slots the possible two positive phases on $J_1$ have fixed product. Summing their four second characters gives $4\theta_1\theta_2$ plus invariant fourfold determinant terms, with $\theta_1,\theta_2$ the two slot polarizations. The two matchings give different products. Their period derivatives have rank two each and disjoint images. In particular the weighted sum has rank four for any positive weights. [The verifier](verify_swap_arrows.py) expands all four possible phase products and checks this test. Thus **all four entries within the changed group must vanish**, including the proposed rank-one period.

For completeness, the entries joining the two groups are excluded by tracing on the all-positive lines, grouping equal first classes together. Within a matching they have no outward degree one to a different first class. Across the matchings a nonzero return uses rank two entirely in $J_1$ and has both anti-legs there. Projection to one leg on each group therefore kills every return. The all-positive conditions on that projection exclude every between-group entry, since the divisor matrices are block diagonal by group and the full all-positive kernel consists just of the four matched entries. On $J_0$ alone cross returns again disappear on restriction. The two common matched entries remain. As before these really lift for the split sum.

For three unshifted lists with fixed phase convention within each list the same selection works separately on each group. Through a matching differing only on the other group the return restricts to zero. Through the complementary matching its rank is already too large. Through a matching differing on the tested group the sign-sum argument applies. The two positive-selection ranks and the between-group projections exclude every nonzero quadratic period. The rank-one positive control above concerns just the adjacent pair.

A sufficiently negative one-line simple quotient has the same allowable Artin periods by [EIGHT.md](EIGHT.md). This transfers the nonexistence of a full lift. It does not identify the individual Ext groups with those of the quotient.
