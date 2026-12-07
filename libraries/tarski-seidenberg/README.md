# Tarski–Seidenberg Quantifier Elimination in Lean 4

A standalone, self-contained **Lean 4.33.1 / Mathlib** formalization of **semantic Tarski–Seidenberg quantifier elimination** over $\mathbb{R}$ via the Cohen–Hörmander sign-table method, together with full Boolean algebra closure of semialgebraic sets and 1D o-minimality (interval dichotomy).

## Scope: Semantic QE vs. Executable Decision Procedure

This library formalizes **semantic quantifier elimination** for semialgebraic subsets of $\mathbb{R}^k$:

> A subset $S \subseteq \mathbb{R}^k$ is semialgebraic (`Semialgebraic k S`) if there exists a finite list of multivariate polynomials $L \subset \mathbb{R}[x_1, \dots, x_k]$ whose sign vector $(\mathrm{sgn}(p(a)))_{p \in L}$ determines membership in $S$:
> $$\forall a, b \in \mathbb{R}^k,\quad \left(\forall p \in L,\; \mathrm{sgn}(p(a)) = \mathrm{sgn}(p(b))\right) \implies (a \in S \iff b \in S).$$

Under this semantic formulation, quantifier elimination (`Semialgebraic.exists_proj`, `Semialgebraic.forall_proj`, and their multi-variable counterparts) proves the **existence** of a finite sign-determining polynomial family for any existential or universal projection over $\mathbb{R}$, without constructing an executable syntactic decision procedure (e.g., cylindrical algebraic decomposition or Sturm-query evaluator) over computable reals. This design keeps the proof compact (~2,800 lines), completely avoids syntactic formula AST boilerplate, and directly supplies the geometric closure theorems (projection, complement, and 1D o-minimality) needed in real algebraic geometry and analysis.

## Public API (`namespace TarskiSeidenberg`)

| Declaration | Statement / Role |
| :--- | :--- |
| `sgn : ℝ → ℤ` | Real sign function taking values in $\{-1, 0, 1\}$. |
| `Semialgebraic (k : ℕ) (S : Set (Fin k → ℝ)) : Prop` | Finite-polynomial sign-determined subsets of $\mathbb{R}^k$. |
| `Semialgebraic.empty`, `Semialgebraic.univ` | Empty set $\emptyset$ and full space $\mathbb{R}^k$ are semialgebraic. |
| `Semialgebraic.eq_zero`, `Semialgebraic.pos` | Polynomial zero loci $\{a \mid p(a) = 0\}$ and positivity loci $\{a \mid p(a) > 0\}$. |
| `Semialgebraic.inter`, `Semialgebraic.sInter_finset` | Binary and finite (`Finset`) intersections. |
| `Semialgebraic.union`, `Semialgebraic.biUnion` | Binary and finite (`Finset`) unions. |
| `Semialgebraic.compl`, `Semialgebraic.sdiff` | Complements $S^c$ and set differences $S \setminus T$. |
| `Semialgebraic.exists_proj` | 1-variable existential projection: $\{a \in \mathbb{R}^k \mid \exists t \in \mathbb{R},\; (a, t) \in S\}$ is semialgebraic. |
| `Semialgebraic.exists_proj_many` | $m$-variable existential projection: $\{a \in \mathbb{R}^k \mid \exists v \in \mathbb{R}^m,\; (a, v) \in S\}$ is semialgebraic. |
| `Semialgebraic.forall_proj` | 1-variable universal projection: $\{a \in \mathbb{R}^k \mid \forall t \in \mathbb{R},\; (a, t) \in S\}$ is semialgebraic. |
| `Semialgebraic.forall_proj_many` | $m$-variable universal projection: $\{a \in \mathbb{R}^k \mid \forall v \in \mathbb{R}^m,\; (a, v) \in S\}$ is semialgebraic. |
| `semialgebraic_1d_interval_of_infinite` | 1D o-minimality: every infinite semialgebraic subset $S \subseteq \mathbb{R}$ contains a nonempty open interval $(l, r) \subseteq S$. |

## Proof Architecture & Mathlib-Compatibility Design

1. **Mathlib-native types:** All public statements are formulated directly over Mathlib's `MvPolynomial (Fin k) ℝ`, `Set (Fin k → ℝ)`, `Fin.snoc`, and `Fin.append`, making the library drop-in compatible with downstream Mathlib developments.
2. **Univariate Sign Tables:** For any finite list $P \subset \mathbb{R}[X]$, the real roots are sorted and interleaved with sample points to form `signTable P`. All real-analytic reasoning (Intermediate Value Theorem and Rolle's theorem) is isolated in two combinatorial operators—`restrictSignTable` and `extendSignTable` (`signTable_cons_eq_extend`).
3. **Pseudo-Remainder & Static-Profile Hörmander Induction:** Viewing $\mathbb{R}[x_1, \dots, x_k, t]$ as $(\mathbb{R}[x_1, \dots, x_k])[t]$ via `splitLastVar`, pseudo-remainders (`pseudoRem`) eliminate division by leading coefficients. Fixing the finite degree profile of a polynomial list and inducting well-foundedly on $(\max \deg L, \mathrm{count}(\max \deg L))$ yields `hormander_profile`, `hormander_signTable`, and hence `Semialgebraic.exists_proj`. Universal projection follows immediately by De Morgan duality (`compl` + `exists_proj` + `compl`).

## Build & Verification

Pinned to `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
lake exe cache get
lake build TarskiSeidenberg
lake env leanchecker TarskiSeidenberg
```

All 15 public declarations depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## References

- **Bochnak, J., Coste, M., & Roy, M.-F. (1998).** *Real Algebraic Geometry.* Ergebnisse der Mathematik und ihrer Grenzgebiete, 3. Folge, Vol. 36, Springer-Verlag, Berlin.
- **Cohen, P. J. (1969).** *Decision procedures for real and $p$-adic fields.* Communications on Pure and Applied Mathematics, 22(2), 131–151.
- **Hörmander, L. (1983).** *The Analysis of Linear Partial Differential Operators II: Differential Operators with Constant Coefficients.* Grundlehren der mathematischen Wissenschaften, Vol. 257, Springer-Verlag, Berlin (Appendix A.2).
- **Seidenberg, A. (1954).** *A new decision method for elementary algebra.* Annals of Mathematics (Second Series), 60(2), 365–374.
- **Tarski, A. (1951).** *A Decision Method for Elementary Algebra and Geometry* (2nd rev. ed., prepared for publication with the assistance of J. C. C. McKinsey). University of California Press, Berkeley and Los Angeles.

## AI-Assistance Disclosure

This Lean 4 formalization and documentation were developed with AI assistance and mechanically verified by the Lean 4 kernel (`v4.33.1`) and `leanchecker` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
