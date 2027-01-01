# A conditional Lean implication for Leaf 92

Xavier Butler · 31 December 2026 · AI-assisted extension of the credited upstream work

The [extended theorem](Witness.lean) is
~~~lean
LeafBridge.finite_obstruction_of_fine :
  LeafBridge.FineWitness → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H1
~~~

**The antecedent is open.** It quantifies over the full geometric input of William7743's [original reduction](https://github.com/lefttosolve2/open-math-agents/blob/152b95b9506ec0e0765c7728cd88c4e9d2250955/reductions/wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.lean). This is a local conditional check. It does not supply the geometric hypothesis, a proof of the step, or a submission. The [degree-114 construction](../fermat-114/detector/README.md) gives a proper detector under its geometric comparisons for one 36-dimensional packet, with an [explicit evaluation-rank bound](../fermat-114/detector/LOCUS.md#5-an-explicit-uniform-bound-for-the-vertices).

The [classical nodal image argument](geometry/UNIFORM.md) describes the part of middle homology detected by one sufficiently ample section through prescribed centers. The Fermat cubic-section control detects two primitive directions and misses the exceptional packets. A separate [integral count](../fermat-114/marked/SHEETS.md) identifies the required test in those packets. No new Lean result is claimed for these two arguments.

## From fine cycles to the sample statement

[FineWitness](Witness.lean) asks for one set of allowed vertices $Z$ with a uniform bound $C(e+1)^s$ for the ranks of degree-$e$ evaluations on **every finite list** of unit lifts from $Z$. At each positive mesh it asks for a smooth rational cycle in $X$ with simplex diameters below that mesh, vertices in $Z$, and nonzero real period. This condition does not require the whole cycle to lie in $Z$. Neither $Z$ nor these cycles depend on a cover, retraction or interpolation rule.

[Transport](Transport.lean) proves that assigning labels to vertices respects the boundary equation and that collecting coefficients by ordered tuples preserves the period sum. [Variation](Variation.lean) proves continuity of the integral using uniqueness of derivatives on the closed simplex and compactness of the integration domain. [Path](Path.lean) interpolates from the original simplex to the affine combination of its labelled centres and applies the supplied retraction. The family respects faces, remains in $X$ on the unit interval and consists of smooth cycles.

The key use of the original hypotheses is in `period_move`. The real period varies continuously and takes rational values throughout the interval. If the endpoints differed an irrational value between them would occur. This proves constancy without importing a Stokes theorem. [Witness](Witness.lean) chooses a cycle fine for both the cover radius and the requested mesh, chooses one unit lift and label per distinct vertex and proves `samples_of_fine`. The old implication `finite_obstruction_of_cycle` then applies unchanged.

## From samples to the finite obstruction

[CycleSamples](Bridge.lean) asks for one growth constant $C$ for the given data. At each positive mesh there must be a nonempty finite list of unit lifts in $X$, labels in the supplied cover and a rational weighted cycle on ordered tuples. The conditions are as follows.

* On every degree-$e$ family of homogeneous polynomials, evaluation on the sample has rank at most $C(e+1)^s$. The same sample works for every degree and family.
* The nonzero weights use only tuples closer than the mesh. They annihilate every alternating coboundary.
* Their real period on the supplied interpolated simplices is a nonzero rational. The witness is chosen before the rational retraction $L$.

[Finite.lean](Finite.lean) shows that above the rank bound every ordered top minor vanishes, including repetitions. The mean absolute determinant is then below every positive tolerance. For a fixed list of size $l$, take $\rho=1/(l+1)$. This is legal because the deletion allowance may depend on the mesh, and our list no longer depends on the volume tolerance. The number discarded is an integer strictly less than one. This use of the quantifiers does not apply to an arbitrary family of approximate witnesses whose sizes diverge with the tolerance.

[Bridge.lean](Bridge.lean) transfers any putative coboundary to the whole list and tests it against the weights. The value must vanish, whereas rational linearity and $L(1)=1$ preserve the nonzero rational period. This proves the second hypothesis in [#420348](https://github.com/lefttosolve2/open-math-agents/pull/420348). [Assemble.lean](Assemble.lean) combines it with Zihanbubu's pruning and interpolation proofs and the two upstream reductions.

## How a geometric witness would enter

The following is a classical explanation of a sufficient input. It is outside the checked Lean implication. Suppose for each instance there is a **smooth singular rational cycle** on $X$ carried by a projective algebraic subset $Z$ of complex dimension at most $s$, on which the indicated real period is nonzero. The cycle is smooth simplex by simplex as a chain in $X$. An arbitrary topological cycle on a singular space would need a separate comparison.

Classically the Hilbert function of $Z$ gives the required bound including finitely many low degrees, and repeated barycentric subdivision gives the fine cycles. Neither that application of the Hilbert polynomial nor subdivision is part of the Lean proof. All steps from `FineWitness` through the retracted interpolation to the finite obstruction are checked.

A [separate classical argument](geometry/GEOMETRIC.md) relates `CycleSamples` to detection by a proper algebraic subset and reduces the universal issue to primitive middle classes. The [fine witness argument](geometry/FINE.md) proves the corresponding classical equivalence for `FineWitness` and explains why the codimension-two case already encodes the rational Hodge conjecture in that codimension. For a concrete control, a linear plane on the degree-114 Fermat fourfold detects a primitive class with period $113^3$. It misses all three exceptional packets. Run `python3 -IB geometry/plane_control.py` to reproduce the [finite checks](geometry/plane_control.txt). This example is separate from the [marked cylinder](../fermat-114/centres/CYLINDER.md).

## Source boundaries and replay

The [pinned upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/152b95b9506ec0e0765c7728cd88c4e9d2250955) contains all seven inputs. [Upstream hashes](upstream.sha256) refer to the unmodified originals. Source credits and the [Apache license](LICENSE) are retained in [NOTICE](NOTICE). This directory uses an extracted build to avoid importing unrelated problems and to keep both proofs' names distinct.

| Local file | Source and change |
|---|---|
| [Definitions](OMAStatements/S_wp_hodge_conjecture.lean) | Hennyrick's statement definitions up to the conjecture. The open root theorem is omitted. |
| [Reductions](Reductions.lean) | The original H1 definition and both reduction bodies from [#419971](https://github.com/lefttosolve2/open-math-agents/pull/419971) and [#420348](https://github.com/lefttosolve2/open-math-agents/pull/420348) by Zihanbubu. Imports narrowed. |
| [Grid](Grid.lean) | [#420075](https://github.com/lefttosolve2/open-math-agents/pull/420075) with three required geometry lemmas from William7743's R3.H2.R3, explicit imports and the solution renamed. |
| [Pruning](Prune.lean) | [#420544](https://github.com/lefttosolve2/open-math-agents/pull/420544), imports adjusted and solution renamed. |
| Finite, Bridge, Assemble, Transport, Variation, Path and Witness | New work. The input portions of CycleSamples and FineWitness follow the common hypotheses of #420348. |

[RoyceKB0](https://github.com/RoyceKB0) contributed the [pinned Lake configuration, module replay and CI checks](https://github.com/RoyceKB0/hodge-for-programmers/tree/2a0f89d76e0de83e98658529931250fb11b08f53/tasks/04b-r2-l92-ci). With Elan installed, run the following from this directory. The workflow also checks all eleven modules with `leanchecker`, audits ten axiom reports and compares both finite geometry controls.

~~~sh
lake exe cache get
lake build Leaf92CycleSamples
lake env python3 -IB verify.py
~~~

Alternatively use an existing Lean and Mathlib v4.33.1 project with the imports built and supply the path to this directory's [verifier](verify.py).

~~~sh
lake env python3 -IB /path/to/leaf-92-cycle-samples/verify.py
~~~

The verifier compiles all eleven modules in a new temporary directory and compares the exact axiom reports against the three standard axioms. The [local replay](replay.txt) checked the extracted sources. It is independent of the Fermat arithmetic replay. No desk qualification is implied.
