# One exceptional line suffices for products at degree 114

**Conditional result for review.** Write $X_d^r$ for the complex Fermat hypersurface of degree $d$ and dimension $r$. Put $d=114$, $K=\mathbf Q(\zeta_d)$. Assume a cycle class with $K$ coefficients on $X_d^8$ has nonzero projection to the line
$$
 \beta=(1,25,39,43,57,63,68,80,92,102).
$$
Then rational Hodge classes on any finite product of Fermat hypersurfaces of degrees dividing 114 are algebraic. It is equivalent to assume a nonzero algebraic projection on any one exceptional fourfold line of the [census](CENSUS.md). There are [abelian consequences](CM_TYPES.md).

This scope already appears in a broader claim in [Deep Bhattacharjee's preprint](https://zenodo.org/records/23401546). See [the companion repository](https://github.com/anaxia-research/e84hc/tree/4907d6d2061e440c9b93a8528f4a3b7d457150d3), [TBI's join work](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT-114-JOIN-REALIZATION-20261231.md) and the [signed profiles](../join/profile/PROFILE.md). No priority claim is intended.

The [theta argument, §§2–5](../readout/THETA.md) predicts this projection under its geometric comparisons. The [four-curve argument](../FERMAT_114.md) offers a route via the fourfold. Both remain classical arguments under review. The profile of a formal word alone cannot supply this hypothesis. The [integral eight-level test](SHEETS.md) gives a target for independent verification.

## 1. Reduction to one even word

Use the [Fermat character decomposition and incidence calculation](../audit/transfer/AUDIT.md). Each factor has an ambient part spanned by powers of its hyperplane class, and primitive middle cohomology with one-dimensional character lines over $K$, indexed by words of length $r+2$ in nonzero residues with sum zero modulo $d$. In dimension zero use reduced $H^0$. All projections are algebraic with $K$ coefficients using graphs of diagonal rotations and hyperplane correspondences.

Take a rational Hodge class. Remove ambient factors in its Künneth decomposition, retaining their Tate shifts. With no primitive factors the claim is immediate. Otherwise project independently on each factor. Concatenate the words of a nonzero primitive tensor component, obtaining a word $w$ of even length $n$ since the sum of the primitive degrees is even. Every simultaneous unit conjugate is also nonzero by rationality of the original Betti vector. Each projection preserves Hodge type. The age formula on each factor subtracts one from each complementary age to give the Hodge bidegree up to order. Consequently
$$
 \sum_{\ell=1}^n [u w_\ell]_d=dn/2\qquad (u\in(\mathbf Z/d)^\times).
$$
We call this balance. It applies to the concatenation even when individual factors have odd dimension. A balanced word labels a primitive line on $X_d^{n-2}$.

## 2. Integral reduction in all lengths

For $1\le j\le56$ write $p(w)_j=\#j-\#(d-j)$. Use the 18 units $u<57$ to form $S_{uj}=2[uj]_d-d$. Balance is $Sp(w)=0$. Residue 57 contributes zero. Let $R$ have columns the profiles of the following blocks, reducing modulo 114.
$$
 (j,j+57,-2j,57)\quad(1\le j\le28),\qquad
 (j,j+38,j+76,-3j)\quad(1\le j\le9),\qquad\beta.
$$
Project onto coordinates $2,\dots,37,39,40$ by $P$ and include the other 18 coordinates by $J$. The [exact calculation](transfer.py) verifies
$$
 SR=0,\quad\det(PR)=-1,\quad T=(PR)^{-1}P,\quad
 2052 I=2052 RT+A S,\quad A=2052 J(SJ)^{-1}
$$
with $A,T$ integral. Hence $p(w)=RTp(w)$ with unique integral coefficients. For each coefficient use its absolute value in copies of the block, negating every letter for negative coefficients.

Let $W$ be the resulting multiset. Multiplicity deficits relative to $w$ coincide at $j$ and $-j$. At 57 the deficit is even because the lengths are even. Add missing opposite pairs to $W$, then permute to remove excess pairs, including $(57,57)$. If $W$ is empty use only pairs. The column sums $\sum_i |T_{ij}|\ell_i$ weighted by block lengths $\ell_i$ are at most 160, so $W$ has length at most $160n$ and allowing $2n$ more letters for padding suffices. [The six-letter calculation](CENSUS.md) uses at most 138 letters.

## 3. Geometric operations

Each balanced four-letter block is algebraic by Lefschetz $(1,1)$ on its rational orbit followed by scalar extension. Pairs use reduced point classes. For $\beta$ use the hypothesis and the algebraic projector. Opposite blocks are obtained by conjugating coefficients of the cycles in the rational Betti space.

* Concatenate blocks by the incidence join $\Phi$. Its transpose satisfies $\Phi^t\Phi=-114 I$ on the primitive tensor by [the blowup calculation](../audit/transfer/AUDIT.md#normalization-and-nonvanishing). Both relevant lines are one-dimensional and the action is equivariant. This works also for repeated eightfold blocks and reduced point classes.
* Permute by coordinate automorphisms. Split off an opposite pair using $\Phi^t$ and contract its reduced degree-zero factor with a dual character class of pairing one. The pairing at 57 is perfect on the self-opposite line. One never deletes the last two letters.
* Undo the original block concatenation by repeated transposes with spectator diagonals. These are nonzero on the corresponding lines by the same formula. Their even degree preserves the order of odd factors. The resulting tensor line is algebraic as a whole. No separate algebraicity of an odd-degree class is required.

Restore the ambient factors. The rational class lies in the rational span of cycle classes because it does after extending scalars to $K$ and extension of scalars detects zero in the quotient. For $m\mid114$ the coordinate power map $X_{114}^r\to X_m^r$ is finite of degree $(114/m)^{r+1}$. Pull back along the product of these maps and push forward, dividing by the degree.

Conversely if a balanced six-word has coefficient $\pm1$ on $\beta$, its profile together with the 37 four-letter profiles gives another integral basis. Apply exactly the same construction to $\beta$ using that six-word, its opposite and the four-letter blocks. Thus any one exceptional projection suffices. The conclusion concerns rational algebraicity.

## 4. A gap in the possible algebraic ranks

The [census](CENSUS.md) counts all balanced six-words, including those of smaller order. Exactly 28,649,291 have coefficient zero, so the proof above gives their algebraicity without the exceptional hypothesis. The other 77,760 have coefficient $+1$ or $-1$. A nonzero algebraic projection to any one of them gives them all. Adding the hyperplane square, the rational algebraic rank on the fourfold is therefore either **28,649,292 or 28,727,052**. The rational Hodge rank is the latter, since balanced lines occur with their entire Galois orbit.

Using the [nodal image argument, §5](../../leaf-92-cycle-samples/geometry/UNIFORM.md#5-a-numerical-criterion-using-only-the-map-on-rational-homology), even **28,649,293** independent images in $H_4(X,\mathbf Q)$ from a single nodal section would suffice. This concerns the map into the host. A high node count is insufficient. The explicit cubic control there has image rank three.

Run `python3 -IB transfer.py` with SymPy for [identity and generator controls](transfer.txt). Append a space-separated balanced word for its recipe. Run `python3 -IB census.py` and `python3 -IB cm_types.py` for the two censuses. The geometric steps are not machine-checked.
