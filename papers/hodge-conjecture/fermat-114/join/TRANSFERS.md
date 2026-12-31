# From the marked eightfold packet to the three marked fourfold packets

Use the [first-slot marking](period/JOIN.md), all-plus equations, pushforward on homology and multiplicity-one incidence. Use **homology products** throughout this note. Let $d=114$ and $e_v=E_v\delta$ in the appropriate dimension. The target is the exact Betti marking, including its phase. The [original slot identities](../surface/lead/TRANSFER.md) are due to TBI.

## Why the same scalar works for the auxiliary joins

We need the sign rule for the homological join $J$ in dimensions $n,s$ with $n$ even and $s=0,2$. In concatenated order it is again
$$
 J(e_v\times e_w)=d\,e_{(v,w)},\qquad
 J^t e_{(v,w)}=-e_v\times e_w .
$$
Here all slots are nonzero modulo $d$ and each block separately sums to zero modulo $d$. Use reduced classes for points.

For details repeat the [translated cone calculation](topology/JOIN.md). The positive simplex in the target splits near the first endpoint with sign $(-1)^{s+2}$, from the negative last derivative and passing $s+1$ slots. The ray product has dimension $s+2$ and crosses the first test cycle with sign $(-1)^{n(s+2)}$. In the cone test, moving the radial parameter to the front passes $s$ directions. The two-complex-coordinate shear contributes minus the angle sign, hence a total factor $(-1)^{s+1}$ times the signed angle sum. The ray difference and angle sum still give $-\sum_{k=1}^{d-1}g_0^k$ on the second simplex, equal to the identity after pairing against the specified nontrivial first-slot character. For $s=0$ the simplex is a point and the moving-parameter sign is positive. Multiplying the three signs gives $-(-1)^{ns}$. The product intersection itself has sign $(-1)^{ns}$, so the adjoint scalar is $-1$. The [geometric self-intersection](../audit/transfer/AUDIT.md) gives $J^tJ=-d$ on the primitive tensor, proving the forward formula. All permutations below fix slot zero, so their sign is exactly the orientation sign on the remaining simplex.

## Fixing the inputs and inverses

For an even auxiliary word $w$ of length two or four use coefficient **one** on $e_w$ at the specified embedding. For the rational version take the sum over the distinct conjugate lines, once each. These are algebraic Betti classes. For points this is immediate, and for a balanced four-word it follows by Lefschetz $(1,1)$ on the Fermat surface. The [two explicit curves](../AUXILIARIES.md) and the [coefficient check](../surface/lead/TRANSFER.md) give nonzero projections on all the four-words used here. Using those equations directly requires dividing by their actual coefficients relative to $e_w$. One possible readout of that coefficient for a curve $C$ is
$$
 \frac{[C]\cdot e_{-w}}{e_w\cdot e_{-w}}.
$$
The denominator is nonzero by perfect pairing. No assumption that an unnormalized curve already has coefficient one is made.

After every append retain the orbit of the concatenated word with the **same unit** on every block. This orbit projector is a rational sum of translations. Since the first slot is 1, each unit occurs only once on the main packet, including when an auxiliary has stabilizers. For deletion apply $-J^t/d$ and contract the auxiliary slot with $e_{-w}/(e_w\cdot e_{-w})$. All the auxiliary dimensions are even. This has coefficient $1/d$ from the concatenated to the shorter marked basis. Conjugating the operation on all unit lines gives a rational operation, equivalently a sum of its conjugate correspondences.

## The three scalars

Start with $c_\beta=(g_0^{76}-g_0^{38})P_{U\beta}\delta_8$. Append the right list of [TBI's transfers](../surface/lead/tbi_transfer.py), perform the indicated permutation, and delete the left list in reverse. For lists of sizes $R,L$ and permutation $\pi$, the coefficient ratio is $\mathrm{sgn}(\pi)d^{R-L}$.

| Packet | Length | $R$ | $L$ | Inversions | Ratio | Final rescaling |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 26 | 6 | 5 | 147 | $-114$ | $-1/114$ |
| 1 | 18 | 3 | 4 | 89 | $-1/114$ | $-114$ |
| 2 | 14 | 2 | 2 | 43 | $-1$ | $-1$ |

Thus the output after final rescaling has coefficient $-\sigma_u\gamma$ at **every** $ua_i$. This recovers the ordered fourfold Betti targets and hence the [108 marked periods](../surface/period/PAIRING.md) by linearity. This predicts what the indicated operations do to the input class. It does not evaluate an independently supplied algebraic surface. The [finite check](check_transfers.py) recomputes the lists, permutations and coefficients for each unit. See its [output](../logs/marked_transfers.log).

## One auxiliary corrects the entire signed profile

In the [profile notation](profile/PROFILE.md), let $w=B_2(1)=(1,58,112,57)$. Its twist is $2A-4B$ by direct folding. Therefore
$$
 V_{(\beta,w)}=V_\beta+V_w=(6A+6B)+(2A-4B)=8A+2B=V_{a_i}.
$$
Multiplication by $-\gamma$ now gives **the exact same 56 signed coordinates**. One can implement this on the twelve-dimensional Fermat variety by joining $c_\beta$ with the coefficient-one auxiliary, projecting to the simultaneous orbit and dividing by $114$. Here the dimension is $8+2+2=12$, the word length is 14, and the coefficient-one auxiliary has no twist applied to it. The [profile obstruction](profile/PROFILE.md) excludes solving this full vector comparison using only translates of $\beta$ without auxiliaries. Equality of signed coordinates across dimensions carries less information than the ordered maps above.
