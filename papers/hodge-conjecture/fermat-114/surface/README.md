# Fermat 114 · Equations, exact pairing and degree tests

**Status for TBI.** We have an explicit equation to search on, a way to evaluate a proposed surface and restrictions on its degrees. We still lack an explicit exceptional surface with a measured nonzero period. This package supplies partial results for [TBI's construction criteria](https://github.com/theblobinc/Witness-State-Theory/blob/5a23121c394226ba6c0f77227283d4222ee476f3/labs/wst-hodge-lab/docs/LEAF92-ACCEPTANCE-HARNESS-20261231.md). It makes no step-2 claim. The replay is local. The geometric arguments have received internal review and remain open to external review.

## What to try

On the [quadratic model](lead/QUADRATIC.md) for packet 1 put $\rho=(\sqrt{57}-3)/2$, $\lambda=\rho^{57}2^{22}3^{-6}19^{38}$. Seek a surface in
$$
 u_0+u_1+u_2=v_0+v_1+v_2=1,\qquad
 W^{114}=-\frac{u_0u_1^{13}u_2^{43}}{\lambda v_0^{42}v_1^{11}v_2^4}.
$$
Both plane projections must be dominant. A proposed parametrization over the $v$ plane can be tested by [evaluate_trace.py](geometry/evaluate_trace.py). The inputs are a monic squarefree polynomial in $z$ and three rational expressions $u_1,u_2,W$ modulo it. The code checks the equation and the Jacobian, then computes the exact [field trace](geometry/TRACE.md) $T$. This includes the parametrization degree. For a birational presentation of this packet's quotient surface, the full lift's normalized period is $-T/228$.

If the period lies in $\mathbf Q(\sqrt{57})$ and the product of projection degrees is below 342, a nonzero answer on this packet must have $T=\pm(3+\rho)$. The [table of projection and projective degree bounds](lead/DIVISORS.md) and [arithmetic examples](../logs/divisors.log) constrain where to look. In particular a geometrically integral quotient surface giving nonzero period in the quadratic field needs coordinate-power image degree at least 15. The arithmetic examples at 15 do not establish existence.

To get back to the exact marking, divide the measured period by the [coordinate scale](lead/QUADRATIC.md) and use the [degree-18 normalization](../SURFACE.md). This step uses rational combinations and the diagonal projector. The [signed period table](period/periods.csv) is for the marked classes on the **degree-18 models**.

## Collaborator comparison

The [ten-entry transfer check](lead/TRANSFER.md) matches the three shorter transfers in TBI's 31 December note at all 36 units. It supplies slot permutations and Jacobian coefficients for all 223 admissible type-two and type-three parameters. The exceptional input still needs a geometric construction.

## Checks and limitations

| Result | Scope |
|---|---|
| [Independent period calculation](period/PAIRING.md) | All 108 signed target values, complementary pairs and a direct plane calibration. The profile pairing is $-72\gamma$, the rational evaluation is 216 and the self-intersection is $1/42224004$. The planes only calibrate the computation. |
| [Two-plane geometry](geometry/TRACE.md) | Character quotient, reconstruction, trace formula and one-sided degree bounds. [Evaluator controls](../logs/evaluate.log) include a two-sheet example with cancellation. |
| [Product bounds](lead/QUADRATIC.md) | For an effective integral full lift, the product is at least 48 over $\mathbf C$ and 160 with quadratic period. The sharper [projective estimates](lead/DIVISORS.md) also use [coordinate divisors](period/EXTRA.md). |
| [Single homogeneous binomial](sparse/ONE_BINOMIAL.md) | Proposed obstruction in the original slots over $\mathbf C$, using links of singularities and period valuations. An independent [two-binomial argument](sparse/TWO_BINOMIALS.md) avoids the arithmetic obstruction. See also TBI's [mixed-binomial analysis](https://github.com/theblobinc/Witness-State-Theory/blob/c26c562ce136278bc50c09f830fafced772e20fe/labs/wst-hodge-lab/docs/FERMAT_114_MIXED_BINOMIAL_OBSTRUCTION.md). |
| [Plane parametrizations](lead/PLANE_MAPS.md) | Under the single-binomial obstruction, no parametrization through common form degree eight survives the necessary local cancellations. The parameter degree differs from the projective degree. |

The [parent replay](../replay_checks.py) checks the hashes, regenerates the finite records and compares them byte for byte. Run `python3 -IB replay_checks.py` from the parent directory with SymPy 1.13.2. The programs do not formalize the topology, Hodge-theoretic arguments or algebraic cycle comparisons.
