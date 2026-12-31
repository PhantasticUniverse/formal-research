# Four free residues in the mod-5 Abel test

**Result for review.** Every integral algebraic correspondence giving the [specified Abel pullback](../readout/ABEL.md) on all 334 differentials must pass 14 independent residue constraints at the marked 5-adic germ. All 14 ratios agree with the proposed signed Gamma factors. This checks relative signs within each connected chain, without deciding the common sign or relative signs across chains. It does not exhibit a correspondence.

## Why this is a necessary test

Choose an embedding extending the marked 5-adic lift of the first curve and enlarge the local field to contain the data. Work geometrically on the residue field. At the first mark the Jacobian determinant is a unit. We have a smooth relative curve chart there, with parameter $z=\beta+1$. No good reduction of its whole compactification is required.

The second curve has good reduction. The factors $v,D,P$ are squarefree and pairwise coprime modulo 5. Indeed $P$ is cubic without a root, while $D$ has a linear factor and a separable quadratic coprime to it. All finite branch points are separated from infinity. Normalizing the projective line in $q^{114}=-vD^8/P^9$ gives a smooth model. Locally after étale localization, remove the unit by a 114th root and invert $q$ if needed. At a branch parameter $x$ of order $m>0$, the normalization consists locally of $\gcd(114,m)$ smooth branches with $x=t^{114/\gcd(114,m)}$ up to units. This also gives the [same regular basis](../pencil/FORMS.md) integrally by the order calculation there.

Pass to the map from the first curve to the second Jacobian defined by the correspondence, with additive translation irrelevant. Its pullbacks of invariant forms give the Abel equations. The Jacobian is an abelian scheme over the valuation ring. By the [Néron mapping property for abelian schemes](https://math.stanford.edu/~conrad/mordellsem/Notes/L11.pdf#page=3) the map extends over a smooth chart at the mark. Equivalently properness already gives extension near the generic point of this special fibre. We never reduce the five starting fibres of the inverse Abel problem. Some of those positions are bad modulo 5.

Write $\eta_j=\sum_i(w_j)_i\omega_{ji}$ for the primitive generator in the second basis. Its pullback is $h_k\xi_k$ when $j=[-17k]$. The first 27 Taylor rows of the 27 first differentials have full rank modulo 5 by the direct calculation below. In particular each $\xi_k$ is primitive at this germ. Consequently the $h_k$ are integral there for an actual map. For rational combinations of correspondences one must clear denominators first.

The [Cartier isomorphism](https://www.imo.universite-paris-saclay.fr/~luc.illusie/Illusie-Jussieu-colloquium.pdf#page=6) is natural for pullbacks, as is seen on the inverse formula $df\mapsto[f^4df]$. Invariant one-forms on the Jacobian are closed and restrict isomorphically to regular forms of the curve under the Abel embedding. Hence the Cartier operation on both sides commutes with the prescribed pullback. We use the inverse-Frobenius semilinear convention.

## Two exact calculations

On the second curve put $t=[j/5]$ modulo 114 and $e=(5t-j)/114$. Divide the coefficient of $\omega_{ji}$ by $(B_t q^{-t})^5$. The polynomial remaining is
$$
 v^i(-v)^e\prod_{(m,F)=(8,D),(-9,P)}
 F^{\lfloor mj/114\rfloor+me-5\lfloor mt/114\rfloor}.
$$
Its coefficients at degrees $5u+4$ give the Cartier output coefficients at indices $u$ in block $t$. Denote this matrix on columns by $M_j$. For selected $j,t$ the script verifies $a_t M_j=c\,a_j$ with $c\ne0$. For unselected $j$ leading into a selected $t$ the row vanishes.

On the first curve solve the 25 coefficient equations recursively modulo $z^{135}$ over $\mathbf F_5$. At each order solve the transpose of the [local differential system](../centres/TRACE.md) once for the functional
$$
 (2Q(0))EJ=C'(0)e_0^T-A'(0)e_8^T,\qquad
 \xi_k/dz=E[u M_k].
$$
The primes in this display differentiate with respect to the line parameter, and the slots start at zero. Cartier takes coefficients in degrees $5u+4$ for $0\le u<27$. Whenever $l=[k/5]$ is selected, these 27 coefficients for $\xi_k$ equal $b$ times the first 27 of $\xi_l$, with $b\ne0$. Otherwise they vanish through that precision only. In the log, “killed” means this truncated vanishing. At least one coefficient of each target is nonzero, so comparison already **forces**
$$
 b\bar h_k^{1/5}=c\bar h_l,\qquad
 \bar h_k=(c/b)\bar h_l^5 .
$$
The bar here means reduction. The equations are necessary regardless of higher coefficients. The [five leading columns](cartier.log) give $k,l,b,c,c/b$. For example $\bar h_1=2\bar h_{23}^5$.

The paths in order of these arrows are
$$
 (61,35,7,47,55,11,25,5,1,23,73,83,85,17),\quad
 (101,43),\quad (37),\quad (65).
$$
If $k$ has zero-based depth $s$, put $u_k=\bar h_k^{5^s}$. Then $u_k=(c/b)u_l$. Frobenius is bijective on the algebraic closure. The truncated system therefore has four free terminal residues. The nonzero support must be a union of whole chains. In particular, a unit in slot 1 forces **all 14 slots of its chain** to be units. Of 9,018 tested rows, 775 are nonzero and give 14 distinct normalized equations. In particular the isolated nonzero $k=1$ input used as a linear control in the Abel note fails this geometric test when its residue is nonzero. SEGFAULT's modular WASM solver and a separate finite-field elimination agree on all four basis vectors after anchoring the terminals.

## An independent check of the proposed factors

Write $H_k$ for the product of the ten Gamma factors divided by $(2\pi)^5$ for the combined word, and $r_k$ for the second-pencil scale. The proposal $h_k=\pm6\chi_3(k)\sqrt3/(H_k r_k)$ with a common sign predicts
$$
 \frac{h_k}{h_l^5}
 =
 \frac{\chi_3(k)}{6^4\,9\,\chi_3(l)}
 \frac{H_l^5}{H_k}\frac{r_l^5}{r_k}.
$$
[gamma5.py](gamma5.py) independently checks each supplied expansion using exact elimination of the [reflection, multiplication and sine identities](../surface/period/PAIRING.md). For every edge the Gamma ratio reduces to **integral** powers of the positive sines. It therefore suffices to substitute $s_j=X^{-57}(X^j-X^{-j})$ modulo $(5,\Phi_{228}(X))$. The sine factors are units since 228 is prime to 5 and $X$ retains order 228 in each field factor. Comparing numerator to denominator times each possible residue works simultaneously for every prime above 5. No choice of separate radical roots or numerical evaluation enters the check. The [14 predictions](gamma5.log) agree with the two-curve computation. Changing the sign of the scale and associated prefactor in row 1 preserves its individual Gamma expansion and fails the edge check. For the proposed unit factors precisely 16 of the $2^{18}$ possible sign assignments survive, one independent sign per chain. Agreement is necessary and gives no characteristic-zero sufficiency.

## Replay

Run `python3 -IB cartier.py --root /path/to/fermat-114 > local.log`, adding `--suite /path/to/lean_to_wasm_hypergraph_suite` before redirection for the modular VM. Run `python3 -IB gamma5.py /path/to/h.csv local.log`. Both scripts use standard Python and the first also imports the existing centre utilities. The VM run uses the linear algebra layer directly at 5.
