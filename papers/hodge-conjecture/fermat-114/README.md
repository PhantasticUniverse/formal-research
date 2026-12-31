# Fermat 114 · Exceptional characters and the surface search

Xavier Butler · 31 December 2026 · AI-assisted research notes

**Result under review.** The [main argument](FERMAT_114.md) gives a classical route to algebraicity over $\mathbf C$ for three specified rational character packets on the Fermat fourfold of degree 114. It uses lelong_ridge's four-curve construction from [paper 184](https://rstation.ai/problems/hodge_conjecture/papers/184) and [paper 117](https://rstation.ai/problems/hodge_conjecture/papers/117), with replacement incidence data. Earlier work, including Bhattacharjee's, is acknowledged there. No priority claim is made.

**What remains open here.** There is no exhibited ideal of an exceptional surface, and no period measured on such an independently constructed surface. The geometric proof uses classical theorems. The accompanying checks verify finite identities. The extension to products depends on a nonzero algebraic projection and the classical transfer arguments. There is no formal discharge of the universal support problem or the Hodge conjecture.

## For TBI

**A supported intersection for review.** The [new construction](detector/README.md) gives a [proper hypersurface section](detector/LOCUS.md) containing the mixed part of the simultaneous joins for the third packet. Under the two cylinder comparisons, primitive join formula and auxiliary pairings, the eight-level reading on a signed surface cycle is $114^{11}\cdot7431424704\,m$ with $m$ a positive integer. Hodge index proves nonvanishing independently of the scalar calculation. A supported rational projector has diagonal intersection 36. The universal statement remains open.

**What to check independently.** [Collapsed endpoints](detector/ENDPOINTS.md) and the [smooth raw incidence](detector/POINT.md) address geometry outside and inside the torus respectively. The [marked scalar and two ordinary counts](centres/COUNTS.md) reduce measuring $m$ to a difference of two global degrees. The [theta route](marked/REVERSE.md) gives a second signed test. SEGFAULT's WASM solver recovered the [degree-eleven equation](detector/sweep.csv) and the [rotation coefficients](marked/bridge.log). The finite checks verify arithmetic, including the identities over the integers. Neither global degree has been counted.

**A marked first curve.** The [coefficient equations and mark](centres/CURVES.md#4-a-smooth-mark-and-an-actual-swept-surface) specify one family on the first quotient. Two classical arguments for [cylinder injectivity](centres/CYLINDER.md) use the two augmented minors and an [independent 27-row calculation](centres/centres_review.md). These give the 54 invariant dimensions under the comparison described there. The swept surface is on a threefold quotient. It is an input to the construction on the fourfold.

**A test with no unknown period in the equation.** The [first differential and trace equation](centres/TRACE.md) reduce a sufficient test to rational functions on covers of total degree at most 334 over the first curve. The [theta construction](readout/THETA.md) predicts such a correspondence and two nonzero readings under the cylinder comparisons. We have a [large opposite-degree bound](readout/BOUND.md) and no explicit solution for the moving points. The [Abel equations](readout/ABEL.md) fix an initial divisor on five fibres with [all 18 constants specified up to one common sign](marked/SCALES.md) under the cylinder comparisons. The [secant calculation](centres/SECANTS.md) now rules out a single projected coordinate at any degree. A [Hankel test](centres/POINTS.md) excludes a single projected coordinate rational in the marked parameter of degree at most 20. The [phase procedure](readout/PHASE.md) explains how a successful correspondence could be transferred to the degree-18 twist. The [mixed readout](readout/README.md) uses SEGFAULT's exact WASM solver as an independent check. Its 37 readings recover the coupled component in the presence of the other orbit. The [first-cylinder multiplier](centres/SCALAR.md) initially allowed several embeddings. The [marked-prime argument](centres/COUNTS.md) makes it rational on this component. The old numerical mixed table below is a control for a different correspondence.

**Scope.** The [separate Lean package](../leaf-92-cycle-samples/README.md) now handles the passage from fine detecting cycles to the original finite obstruction. Its premise concerns every eligible variety. No result on these two curves supplies that premise.

**Integral test on two curves.** [The first splitting](mixed/RESOLUTION.md) uses an order-19 rotation to retain just the curves in a resolution of the first map. An [integral mixed class](mixed/README.md) gives 114 intersection predictions and 36 tests whose measured values would recover the marked projection without knowing the generic degree. These give a recipe for each resolution. The centres, divisor equations and independent measurements remain to be computed.

**Explicit second support.** The [27-line curve](pencil/README.md) of genus 334 gives a specified right inverse and a supported projector for the second threefold packet. The [table](pencil/forms.csv) gives the holomorphic incidence projectors. The first support map still needs explicit coordinates.

**Signed join and mixed tensor.** The [join package](join/README.md) gives the sorted cohomological matrix $114I$ and adjoint $-I$ on the coupled packet, two orientation arguments, a [rational mixed tensor](join/MIXED.md) ready for the support maps, an [integral profile audit](join/profile/PROFILE.md) and [signed ordered transfers](join/TRANSFERS.md) to all three fourfold targets. The geometric arguments need review. The actual surface restriction matrices and an independent period measurement remain open.

**Two ruled sources.** The [new family](ruled/SOURCE.md) supplies the first threefold quotient in TBI's construction. [Projective support](ruled/SUPPORT.md) combines it with TBI's second family. The next step is to select a mixed divisor and check its pushforward. The parameter surface here does not solve the exceptional fourfold surface problem.

**Surface search update.** The [first follow-up](surface/README.md) gives a quadratic model, an exact [trace evaluator](surface/geometry/evaluate_trace.py) and [108 signed target periods](surface/period/periods.csv) computed independently. The [second follow-up](ruled/README.md) gives a [one-intersection test](ruled/period/FOURIER.md) and [stronger degree bounds](ruled/lead/SIMULTANEOUS.md). Under the cited geometric arguments the full lift has degree at least 194,940 over the complex numbers and 233,928 in the quadratic-period case. These bounds supersede earlier ones in this directory. The [plane search](surface/lead/PLANE_MAPS.md) excludes parametrizations through common form degree eight in the indicated coordinates.

* [Replacement certificate](carrier_review/README.md) gives four rational functions, every multiplicity on 287 disjoint points, and a deformation with dominant evaluation. The canonical degree bound is $-114$. The original unpublished supplement is unnecessary for this witness.
* [Comparison](TBI_NOTE.md) reconciles the signed profiles and identifies the literature tuple by the unit 71. The twisted sum vanishes in the signed quotient even though its pairing is nonzero.
* [Surface construction and search](SURFACE.md) gives an exact field of definition for the marked projection conditional on algebraicity, explicit twists over a degree-18 field, an intersection test and a smooth determinantal construction from a Chow lift. [twists.csv](twists.csv) is the coefficient table. [moments.py](moments.py) takes projected intersection data.
* [Period audit](audit/period/AUDIT.md) fixes the simplex and orientation. [radicals.csv](audit/period/radicals.csv) gives the 108 Gamma products by positive radicals. With $\gamma=\zeta_{114}^{38}-\zeta_{114}^{76}$, the signed profile pairing is $-72\gamma$ and the rational Betti evaluation is $216$. The self-intersection of the marked class is $1/42224004$. These three quantities serve different purposes.

## Audit record

Three AI reviewers worked independently on the same frozen input before the follow-up calculations. Their conclusions were reconciled here. This is internal review, with external mathematical review still needed.

| Scope | Reproduction and qualifications |
|---|---|
| [Carrier geometry](audit/geometry/AUDIT.md) | A separate elimination modulo 997 recovers the data. The audit checks dominance, projective toroidal resolution, canonical degree and passage through the singular quotient. The [degree bound](audit/geometry/BOUND.md) reduces the search for a dominating rational-curve family to systems of total projected degree at most 1,040. |
| [Join and inverse transfer](audit/transfer/AUDIT.md) | The multiplicity-one join gives $-114$ on composing with its transpose. Contraction uses the inverse character. A rational inverse and a Chow formula are supplied, with choices of domination and divisors still required. [Two explicit curves](AUXILIARIES.md) now supply every auxiliary divisor in alternative transfers. [Two low-degree binomials](audit/transfer/EXPLICIT.md) obstruct a direct surface construction. |
| [Pham periods](audit/period/AUDIT.md) | The exact ratios fix the phase and the one-period test. The [field calculation](audit/period/FIELD_CHECK.md) proves a cyclic extension of degree 114 over the cyclotomic field. The [absolute degree check](check_twist.py) isolates degree 2,052 for the specified real period. |

The three packets have 36 ordered characters each. Permuting slots gives 77,760 characters in 2,160 packets. The separate [quintic calculation](TBI_NOTE.md#4-the-quintic-scales) is included for comparison of projector conventions. It has no role in the degree-114 argument.

## Replay

Use Python 3.12 with SymPy 1.12 or 1.13.2. From this directory run

~~~sh
export PYTHONDONTWRITEBYTECODE=1
python3 -IB replay_checks.py
~~~

The [driver](replay_checks.py) verifies [SHA256SUMS](SHA256SUMS) and compares 80 outputs byte for byte. The optional [integer programming search](search_lifts.py) uses PuLP with CBC. Its solutions are checked separately and the replay needs no solver. The checks were run locally. Independent server receipts and evaluation on a geometric witness would be additional evidence.

**Compatibility.** [TBI's intake of the earlier commit](https://github.com/theblobinc/Witness-State-Theory/blob/7f41d4ebfef28b34d1125138e59cd7355da70792/labs/wst-hodge-lab/docs/OMA_DEC31B_INTAKE.md) identified a failed modular check and two timeouts on SymPy 1.12. The replay now performs modular products and Euclidean division directly in [check_maps.py](check_maps.py). The profile and moment checks use explicit rational field elimination. The original 31 expected outputs are unchanged. [TBI recorded a successful recheck of those three repairs](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/OMA_DEC31C_INTAKE.md). Run the three programs separately with `python3 -IB check_maps.py`, `python3 -IB check_profiles.py` and `python3 -IB moments.py` to check those cases.

The period-field calculation has two finite checks. The [sine method](audit/period/check_field.py) covers all 108 rows. [field_check.py](field_check.py) checks the three representatives another way. For the latter write $T_j=s_j$ for odd $j$ and $T_j=i s_j$ for even $j$. The program verifies $B(\zeta)^2=-57\prod_{j\in J}T_j$ by polynomial divisibility. Here $B$ is its displayed integer polynomial and $J$ consists of the odd sine exponents in $H_a^{228}$. Exactly eight indices in $J$ are even. After taking the square root, the integral sine exponents left over have odd total on even slots. Their product belongs to $iK$, as does $\sqrt{57\prod_{j\in J}s_j}$. Thus $H_a^{114}$ is in $K$ in agreement with the first check.
