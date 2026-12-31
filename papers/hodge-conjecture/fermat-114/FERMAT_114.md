# Fermat degree 114 · From the four-curve tensor to three exceptional packets

31 December 2026 · Research argument for independent review

**Claim under review.** On the complex Fermat fourfold of degree 114, the three rational packets specified below are spanned by algebraic classes. The argument uses the four-curve tensor and uniruledness strategy of lelong_ridge, [rStation 184, §3](https://rstation.ai/problems/hodge_conjecture/papers/184) and [117, §§2–4](https://rstation.ai/problems/hodge_conjecture/papers/117). Paper 184 credits an earlier conclusion of Bhattacharjee by another method. We supply replacement point data and short explicit character transfers. No priority claim is made. This is a mathematical argument with finite checks, pending external review. It gives existence via classical geometry. It does not output equations for a surface on the target, a machine-checked proof or a solution for arbitrary fourfolds.

## 1. Carrier and geometric input

Write $X^n$ for the degree-114 Fermat hypersurface of dimension $n$. A word of $n+2$ nonzero residues summing to zero mod 114 labels a one-dimensional primitive eigenspace, over $K=\mathbf Q(\zeta_{114})$. For $n=0$ use the reduced cohomology of the 114 points. Use [Shioda, Theorems I and II](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0245/PPN235181684_0245.pdf#page=182). A rational packet is the rational space whose scalar extension is the sum over unit translates of the ordered word. Permutations are geometric coordinate changes.

The four character triples in order are
$$
(5,1,108),\ (25,57,32),\ (39,109,80),\ (43,82,103).
$$
Let $\beta$ be their concatenation. [The map certificate](carrier_review/README.md) realizes all nine prescribed groups on the same projective line. A second implementation [check_maps.py](check_maps.py) uses the geometric-series inverse of $t^{16}+3$ modulo $t^{19}+4$ with denominator $3^{19}+4^{16}$. It reconstructs each divisor and the actual orders of the cyclic covering function. These are
$$
(152,-228,114,57,0,0,114,-456,-6)
$$
with group sizes $(21,20,24,92,57,16,19,19,19)$. Their weighted sum is zero. The degree-287 product remains squarefree at 1009, 1013, 1021 and 1033. Two reductions, 1019 and 1031, each have a degree-one common divisor with the derivative. One degree-preserving squarefree reduction suffices in characteristic zero.

[The geometry audit, §§1–3](carrier_review/geometry.md) details the following steps.

1. The four scalars varying in dependency order $3,1,4,2$ give a dominant family, since evaluation at infinity records those scalars. All roots needed to propagate the labels are simple. The cyclic lift is irreducible by the gcd of its valuations with 114.
2. On a smooth projective toroidal model of the cyclic quotient, the canonical degree on the normalized lift is at most $114\cdot208-23826=-114$. The local valuation at a pole uses $-a_i-b_i$. Replacing it by the positive residue preserves the gcd. The lifted curves cover a dense open, ruling out pseudo-effectivity of the canonical divisor. [BDPP](https://arxiv.org/abs/math/0405285) gives uniruledness.
3. A smooth projective uniruled fourfold has algebraic rational Hodge classes in degree four. Resolve a dominant generically finite rational map from a smooth projective threefold times a line $\mathbf P^1$. Hard Lefschetz on the threefold, the divisor theorem and the blow-up decomposition suffice. Use the inverse image on a smooth graph and push forward for the quotient comparison.
4. For each triple $(a,b,c)$ the cyclic curve is the smooth model of $y^{114}=t^a(t-1)^b$. It is dominated by $X^1$ via the ratios whose 114th powers give $t$ and $t-1$ after scaling. For example take $t=-(x_0/x_2)^{114}$ so $t-1=(x_1/x_2)^{114}$, and take $y$ proportional to $(x_0/x_2)^a(x_1/x_2)^b$. The kernel of the character on the curve's diagonal group has this cyclic curve as quotient, by the degree and $\gcd(a,b,114)=1$. Thus the designated line descends by averaging. The tensor of the four lines is invariant under the kernel of multiplication of the four cyclic groups. All its unit translates have total residue sum $6\cdot114$, giving type $(2,2)$ on the curve product. The quotient argument therefore makes that packet algebraic on $(X^1)^4$.

Join the first two curve factors and the last two separately by the correspondence below, then join the two outputs. This maps the coupled tensor nontrivially into the $\beta$ line on $X^{10}$. An external product decomposition of the original cycle is unnecessary.

## 2. Why one can insert and remove a block

Here is the precise operation on words. Adjoin an opposite pair or a four-letter word $b$ for which
$$
\sum_i [u b_i]_{114}=228\quad\text{for all }u\in(\mathbf Z/114)^\times .
$$
The first is a reduced class of points. The second has a rational packet of type $(1,1)$ on the smooth surface $X^2$ and is algebraic by Lefschetz. Both the line and its opposite have algebraic generators over $K$. The change may be performed in either direction, and slots may be permuted.

For clarity, consider the join of $X^r$ and $X^s$ in $Z=X^{r+s+2}$. Blow up the two disjoint ends with map $b:\widetilde Z\to Z$. The strict join is
$$
j:J=\mathbf P(\mathcal O(-1,0)\oplus\mathcal O(0,-1))\hookrightarrow\widetilde Z,
\qquad p:J\to X^r\times X^s .
$$
Indeed off the ends both coordinate blocks determine projective points. At either end the blow-up records the missing direction. The join is the divisor defined by the Fermat equation in the first block. It has multiplicity 114 at both ends, by using the other block equation on $Z$. Thus $c_1(N_{J/\widetilde Z})$ has degree $114-114-114=-114$ on a ruling. Define $\Phi=b_*j_*p^*$ using the incidence correspondence with multiplicity one. Shioda (2.7) uses a different scaling. The [independent calculation](audit/transfer/AUDIT.md) specifies the normalization.

For a tensor $v=x\boxtimes y$ of primitive middle classes, $b^*\Phi(v)=j_*p^*v$. To verify this, restrict the right side to either exceptional divisor. At the first, $X^r\times\mathbf P^{s+1}$, transverse restriction gives $x\boxtimes i_*y$ for $i:X^s\hookrightarrow\mathbf P^{s+1}$. This vanishes by primitivity, also for degree zero where the coefficient sum is zero. The other restriction vanishes likewise. In the blow-up decomposition all exceptional coefficients are consequently zero. Indeed, the pullback term restricts with relative degree zero and the exceptional terms contribute distinct positive powers of the relative hyperplane class, independent by the projective bundle formula.

It follows by self-intersection that
$$
p_*j^*b^*\Phi(v)=p_*(c_1(N_{J/\widetilde Z})p^*v)=-114v .
$$
This also holds for sums of such tensors. Equivariance identifies the nonzero image of a pair of character lines with the concatenated line. These calculations survive exterior product with the diagonal on any spectator factors.

For deletion apply the transpose correspondence to a nonzero algebraic class in the concatenated line. Contract the auxiliary component with an algebraic generator of its **opposite** character, using Poincaré duality. This is nonzero by perfect pairing of inverse eigenspaces. Pairing a non-self-inverse character with itself would give zero. This avoids the division by a self-intersection in the displayed converse of [MMRV, Proposition 3.5, p. 24](https://arxiv.org/pdf/2609.27301#page=24).

## 3. Three explicit transfers

Remove $(5,109)$ and $(32,82)$ from $\beta$. The remaining word is
$$
W=(1,108,25,57,39,80,43,103).
$$
Write $D=(3,57,60,108)$ and $E=(25,39,63,101)$. Perform each row independently from $W$, left to right. Plus inserts a block. Minus removes a block actually present, counting multiplicity.

| Target | Operations |
|---|---|
| $103\,a_0$ | $+(3,37,75,113)$, $-(1,113)$, $-(39,75)$, $+(54,60)$, $-D$ |
| $a_1$ | $+(13,101)$, $+(51,63)$, $-E$, $+(12,34,72,110)$, $-(34,80)$, $-(12,51,57,108)$ |
| $a_2$ | $+(3,60,63,102)$, $-D$, $+(13,101)$, $-E$ |

Here
$$
a_0=(1,7,78,79,86,91),\quad
a_1=(1,13,43,72,103,110),\quad
a_2=(1,13,43,80,102,103).
$$
All words are compared up to permutation, and 103 is a unit. The standard-library [verifier](check_lifts.py) checks every intermediate multiplicity, each auxiliary Hodge type for all 36 units and the three results. The largest word has 12 entries. The three orbits give 108 distinct multisets. The optional [search](search_lifts.py) used integer programming to find identities. Only the independently checked identities enter the proof.

Thus, given the carrier argument of §1, all three full packets lie in the span of cycle classes after extending scalars. Because the algebraic subspace is the scalar extension of the rational cycle span, faithful scalar extension gives the rational assertion. There is no passage from equality in a signed tuple quotient to equality of geometric cycle classes.

## 4. Consequence for TBI and limits of the result

Under the [Pham convention](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/FERMAT-114-PHAM-SEED-TEST-20261231.md), $c_O=(g_0^{76}-g_0^{38})P_O\delta$ is rational and belongs to the corresponding packet, using Poincaré duality in the middle degree. Inverting a character leaves its packet unchanged. The existence argument would therefore apply **to that class itself**, with the [profile calculation](TBI_NOTE.md) giving $-72\gamma$ in the specified normalization. This does not identify an explicit Chow representative with evaluated periods. The [three audits](README.md) cover the geometry, transfers and marked period. The [surface reduction](SURFACE.md) gives a single normalized period test and a field of definition. The existence argument remains subject to external mathematical review. The universal quantifiers of [Leaf 92](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/R3-LEAF92-GEOMETRIC-OBLIGATION-20261230.md) go beyond this one Fermat host. There is no LTS discharge or general Hodge claim here.
