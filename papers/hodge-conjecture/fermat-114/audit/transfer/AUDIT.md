# Degree 114 | Transfer audit and a formula for a representative

**Finding.** The incidence correspondences in [the argument](../../FERMAT_114.md) give invertible maps of the specified rational Betti packets, realized by algebraic correspondences in both directions. I found no gap in the implication from the four-curve packet to the three ordered fourfold packets. The formula below specifies a Chow preimage once geometric choices are supplied. It proves existence over $\mathbf C$ with rational coefficients. It gives neither defining equations for an effective surface nor an identity of Chow motives.

## Normalization and nonvanishing

Set $d=114$, $K=\mathbf Q(\zeta_d)$ and use pullback characters. For $X^r,X^s$ in $Z=X^{r+s+2}$ let $b$ blow up the two ends. Let $j$ include the strict join and $p$ project it to $X^r\times X^s$. The correspondence of the incidence cycle with multiplicity one is
$$
\Phi=b_*j_*p^*,\qquad \Phi^t=p_*j^*b^*.
$$
[Shioda, Theorems I–II, (2.14)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0245/PPN235181684_0245.pdf#page=182) gives the character lines, ages and concatenation. Equation (2.7) prints a factor $m$ for his $f$ on joins. The multiplier below is computed directly for $\Phi$.

Near the first end write the missing coordinates $y=\lambda v$ on a blow-up chart. The equation becomes $F(x)+\lambda^dF(v)=0$. The strict join $F(v)=0$ is transverse to $\lambda=0$, and the total join divisor has multiplicity $d$ along the exceptional divisor. Interchanging the blocks proves the same assertion at the other end. Thus the normal line has degree $d-d-d=-d$ on every ruling.

For $v=x\boxtimes y$ primitive in the two middle degrees, $j_*p^*v$ restricts on the first exceptional divisor to $x\boxtimes i_*y=0$ for $i:X^s\hookrightarrow\mathbf P^{s+1}$. This includes reduced $H^0$ by the degree map. The second restriction vanishes symmetrically. For a centre of codimension $c$, restricting the exceptional summands of the blow-up decomposition gives minus the powers $1,\dots,c-1$ of the relative hyperplane, independent of the pullback summand of power zero. Hence $b^*b_*j_*p^*v=j_*p^*v$. Self-intersection gives
$$
\Phi^t\Phi(v)=p_*(c_1(N_j)p^*v)=-d\,v .
$$
This computation uses the product as a whole. It does not exchange odd factors. The maps have even degree, so exterior products with spectator diagonals preserve the identity. Equivariance for the diagonal group of $Z$ acting on the base by forgetting relative block scaling gives precisely the concatenated character. The source and target character spaces both have dimension one. Each join raises both Hodge indices by one. The three initial joins take $(2,2)$ to $(5,5)$.

For an auxiliary word $b$ of length $s+2=2$ or $4$, choose cycle classes $z_b,z_b^\vee$ with characters $b,-b$ on $X^s$ and $\int z_b z_b^\vee=1$. They exist with coefficients in $K$ by reduced point cohomology or Lefschetz $(1,1)$ on the rational orbit, character projection and perfect duality. Define
$$
L_b(x)=\Phi(x\boxtimes z_b),\qquad
D_b(w)=-d^{-1}(\mathrm{pr}_1)_*
  \big(\Phi^t(w)\cdot\mathrm{pr}_2^*z_b^\vee\big).
$$
Then $D_bL_b=1$ on the primitive source and $L_bD_b=1$ on the indicated concatenated line in cohomology. The shifts in codimension are $\pm(s/2+1)$. The displayed self-pairing denominator of [Miranda–Movasati–Rufino–Villaflor, Proposition 3.5, p. 24](https://arxiv.org/pdf/2609.27301#page=24) vanishes on a pure character of order greater than two by invariance. Dual contraction avoids that division.

## Exact labels and descent

Let $\beta$ concatenate $(5,1,108),(25,57,32),(39,109,80),(43,82,103)$. At every unit translate the four ages are $1,1,2,2$ in some order. Thus on the product of curves the tensor has type $(2,2)$ throughout its orbit. The targets are
$$
a_0=(1,7,78,79,86,91),\quad a_1=(1,13,43,72,103,110),\quad a_2=(1,13,43,80,102,103).
$$

[The independent check](verify_transfer.py) uses fixed one-based slot indices for deletions. Run `python3 -IB verify_transfer.py`. It verifies the 36 unit ages, literal subwords and the following terminal relabellings. Read slots from the remaining word in its original order after appending insertions.

| Target | Remaining word | Read slots to obtain $u a_i$ | $u$ | $u^{-1}$ |
|---|---|---|---:|---:|
| $a_0$ | 25 80 43 103 37 54 | 4 5 6 3 2 1 | 103 | 31 |
| $a_1$ | 1 43 103 13 72 110 | 1 4 2 5 3 6 | 1 | 1 |
| $a_2$ | 1 80 43 103 102 13 | 1 6 3 2 5 4 | 1 | 1 |

Separately $71a_0$ sorts to $(23,41,64,66,71,77)$ as in [Table 4](https://arxiv.org/pdf/2609.27301#page=37), with inverse $53$. Both $71$ and $103$ are units, of opposite signs under $\chi_3$. The three fixed packets have rational dimension $36$ each. Their 108 ordered labels also give 108 different multisets. Closing under coordinate permutations gives $108\cdot720=77\,760$ ordered characters, or $2160$ rational packets. This count concerns only the specified orbits.

Put $S=(X^1)^4$ and let $e_\beta,e_{u a_i}$ be the individual $K$-projectors on $S,X^4$ respectively. Use $e_\alpha=|G|^{-1}\sum_g\alpha(g)^{-1} g^*$ for the relevant diagonal group. Let $T_i$ be the initial three joins followed by the prescribed permutations, insertions $L_b$ and deletions $D_b$, ending with the indicated slot order. Reverse the operations to define $R_i$, exchanging $L_b,D_b$, inverting permutations and undoing each initial join by $-\Phi^t/d$. Define rational correspondences
$$
A_i=\mathrm{Tr}_{K/\mathbf Q}(T_i e_\beta),\qquad
B_i=\mathrm{Tr}_{K/\mathbf Q}(R_i e_{u a_i}).
$$
Trace acts on coefficients alone. Each of the source and target orbits has trivial stabilizer because a unit occurs among the entries, so exactly one summand acts on each selected line. No division by 36 occurs. Hence $A_i B_i$ and $B_i A_i$ are identities on the respective packets. A scalar multiplier on words here denotes a Galois label. There is no presumed map on cycles induced by an equality in a signed residue quotient.

## A Chow formula for a specified rational class

Use the cyclic quotient $Y$ and smooth model $\widetilde Y$ of [lelong_ridge, 184 §3](https://rstation.ai/problems/hodge_conjecture/papers/184) and [117 §§2–4](https://rstation.ai/problems/hodge_conjecture/papers/117). The supplied map replay reproduces the squarefree reduction modulo 1009 and all nine orders. The four variable leading ratios give the evaluation at infinity on the étale labelling family. The joint valuation gcd is one. The boundary count $23\,826$ gives $114\cdot208-23\,826=-114$ on a regular toroidal model, counting even points of order zero over the marked boundary. All sheets over the ordinary locus occur, so the negative curves cover a dense open. The countable-support argument in [the geometry note](../../carrier_review/geometry.md) and [BDPP](https://arxiv.org/abs/math/0405285) then give uniruledness.

Resolve the graph of $S\dashrightarrow\widetilde Y$ with maps $h:P\to S$, $g:P\to\widetilde Y$. Here $h$ is birational and $\deg g=d^7$ since the four Fermat-to-cyclic maps have degree $d$ each and the remaining quotient has order $d^3$. The packet on $S$ is invariant under the kernel of the product of the four triple characters, the group of the composite quotient. Rational cohomology of $Y$ pulls back onto the invariants by finite proper base change and averaging. For $x=B_i c$ with $c$ in the target packet, write $x=q^*y$ for $q:S\to Y$. Then $h^*x=g^*\pi^*y$ for $\pi:\widetilde Y\to Y$. In particular $g_*h^*x=d^7\pi^*y$ is Hodge by smooth push-pull alone.

Choose a resolution by smooth blow-ups of a dominant generically finite rational map $T\times\mathbf P^1\dashrightarrow\widetilde Y$, giving $f:V\to\widetilde Y$ of degree $N$ (local notation for this section) with $T$ a smooth projective threefold. Let $\mathcal L_V$ lift rational degree-four Hodge classes on $V$ to Chow classes by the following choices. On the product, lift the $H^4(T)$ part as an ample divisor times a divisor representing its hard Lefschetz inverse. Lift the other part by a divisor times a point. At each blow-up lift the new $H^2$ and $H^0$ pieces by divisors and component classes on the centre, applying the exceptional projective bundle formula. These choices use only Lefschetz $(1,1)$ and the blow-up decomposition.

A rational surface cycle class with Betti realization $c$ is
$$
Z_i(c)=\frac{1}{Nd^7}\,
 A_i\,h_*g^*f_*\,\mathcal L_V
 \big(f^*g_*h^*B_i c\big)\ \in CH^2(X^4)_{\mathbf Q}.
$$
Indeed $f_*f^*=N$, $g^*g_*h^*x=d^7h^*x$ on this packet, and $h_*h^*=1$. This applies also to a rational marked class in the packet. The explicit dominant map, divisor choices, equations and a period evaluation remain outside this construction.
