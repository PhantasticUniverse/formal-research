# A conditional Lean implication for Leaf 92

Xavier Butler · 31 December 2026 · AI-assisted extension of the credited upstream work

The [assembled theorem](Assemble.lean) is
~~~lean
LeafBridge.finite_obstruction_of_cycle :
  LeafBridge.CycleSamples → OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H1
~~~

**The antecedent is open.** It quantifies over the full geometric input of William7743's [original reduction](https://github.com/lefttosolve2/open-math-agents/blob/152b95b9506ec0e0765c7728cd88c4e9d2250955/reductions/wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.lean). This is a local conditional check. It does not supply the geometric hypothesis, a proof of the step, or a submission. The [degree-114 construction](../fermat-114/mixed/README.md) concerns one family.

## New argument

[CycleSamples](Bridge.lean) asks for one growth constant $C$ for the given data. At each positive mesh there must be a nonempty finite list of unit lifts in $X$, labels in the supplied cover and a rational weighted cycle on ordered tuples. The conditions are as follows.

* On every degree-$e$ family of homogeneous polynomials, evaluation on the sample has rank at most $C(e+1)^s$. The same sample works for every degree and family.
* The nonzero weights use only tuples closer than the mesh. They annihilate every alternating coboundary.
* Their real period on the supplied interpolated simplices is a nonzero rational. The witness is chosen before the rational retraction $L$.

[Finite.lean](Finite.lean) shows that above the rank bound every ordered top minor vanishes, including repetitions. The mean absolute determinant is then below every positive tolerance. For a fixed list of size $l$, take $\rho=1/(l+1)$. This is legal because the deletion allowance may depend on the mesh, and our list no longer depends on the volume tolerance. The number discarded is an integer strictly less than one. This use of the quantifiers does not apply to an arbitrary family of approximate witnesses whose sizes diverge with the tolerance.

[Bridge.lean](Bridge.lean) transfers any putative coboundary to the whole list and tests it against the weights. The value must vanish, whereas rational linearity and $L(1)=1$ preserve the nonzero rational period. This proves the second hypothesis in [#420348](https://github.com/lefttosolve2/open-math-agents/pull/420348). [Assemble.lean](Assemble.lean) combines it with Zihanbubu's pruning and interpolation proofs and the two upstream reductions.

## How a geometric witness would enter

The following is a classical explanation of a sufficient input. It is outside the checked Lean implication. Suppose for each instance there is a **smooth singular rational cycle** on $X$ carried by a projective algebraic subset $Z$ of complex dimension at most $s$, on which the indicated real period is nonzero. The cycle is smooth simplex by simplex as a chain in $X$. An arbitrary topological cycle on a singular space would need a separate comparison.

The Hilbert function of $Z$ bounds the evaluation ranks by $C(e+1)^s$ for one integer $C$, including the finitely many low degrees. Subdivide the cycle until each image simplex has diameter below both the prescribed mesh and the cover radius $r$. Index its finitely many distinct vertex images, choose one unit lift and label per image, and collect the rational coefficients by ordered vertex tuple. Taking vertex tuples respects faces, giving the required annihilation. On each simplex interpolate the labelled centres affinely, take the straight homotopy from the original simplex to this interpolation, and apply the given retraction. Before retraction each point stays within $2r$ of the original image point, inside the permitted $4r$ tube. The homotopies agree on identified faces. Stokes for the closed restriction gives the same period on the interpolated chain. Rationality follows from the original hypothesis on smooth cycles. Thus the missing input is substantive even when the downstream logic is available.

## Source boundaries and replay

The [pinned upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/152b95b9506ec0e0765c7728cd88c4e9d2250955) contains all seven inputs. [Upstream hashes](upstream.sha256) refer to the unmodified originals. Source credits and the [Apache license](LICENSE) are retained in [NOTICE](NOTICE). This directory uses an extracted build to avoid importing unrelated problems and to keep both proofs' names distinct.

| Local file | Source and change |
|---|---|
| [Definitions](OMAStatements/S_wp_hodge_conjecture.lean) | Hennyrick's statement definitions up to the conjecture. The open root theorem is omitted. |
| [Reductions](Reductions.lean) | The original H1 definition and both reduction bodies from [#419971](https://github.com/lefttosolve2/open-math-agents/pull/419971) and [#420348](https://github.com/lefttosolve2/open-math-agents/pull/420348) by Zihanbubu. Imports narrowed. |
| [Grid](Grid.lean) | [#420075](https://github.com/lefttosolve2/open-math-agents/pull/420075) with three required geometry lemmas from William7743's R3.H2.R3, explicit imports and the solution renamed. |
| [Pruning](Prune.lean) | [#420544](https://github.com/lefttosolve2/open-math-agents/pull/420544), imports adjusted and solution renamed. |
| Finite, Bridge and Assemble | New work. The input portion of CycleSamples follows the common hypotheses of #420348. |

With Lean and Mathlib v4.33.1, run this from a Lake project with the Mathlib imports built. Supply the absolute path to this directory's [verifier](verify.py).

~~~sh
lake env python3 -IB /path/to/leaf-92-cycle-samples/verify.py
~~~

The verifier compiles all seven modules in a new temporary directory and compares the exact axiom reports against the three standard axioms. The [local replay](replay.txt) checked the extracted sources. It is independent of the Fermat arithmetic replay. No desk qualification is implied.
