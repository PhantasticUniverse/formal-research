# Tarski–Seidenberg Quantifier Elimination in Lean 4

A standalone, self-contained **Lean 4.33.1 / Mathlib** formalization of **semantic Tarski–Seidenberg quantifier elimination** over $\mathbb{R}$ via the Cohen–Hörmander sign-table construction, together with full Boolean algebra closure of semialgebraic sets and the 1D interval dichotomy (a consequence of o-minimality).

## Scope: Semantic QE vs. Executable Decision Procedure

This library formalizes **semantic quantifier elimination** for semialgebraic subsets of $\mathbb{R}^k$:

> A subset $S \subseteq \mathbb{R}^k$ is semialgebraic (`Semialgebraic k S`) if there exists a finite list of multivariate polynomials $L \subset \mathbb{R}[x_1, \dots, x_k]$ whose sign vector $(\mathrm{sgn}(p(a)))_{p \in L}$ determines membership in $S$:
> $$\forall a, b \in \mathbb{R}^k,\quad \left(\forall p \in L,\; \mathrm{sgn}(p(a)) = \mathrm{sgn}(p(b))\right) \implies (a \in S \iff b \in S).$$

Under this semantic formulation, quantifier elimination (`Semialgebraic.exists_proj`, `Semialgebraic.forall_proj`, and their iterated multi-variable counterparts) proves the **existence** of a finite sign-determining polynomial family for any existential or universal projection over $\mathbb{R}$ (note: this is semantic QE over $\mathbb{R}$, not yet a uniform QE theorem over arbitrary real closed fields or an executable syntactic decision procedure). This design keeps the proof compact (~2,800 lines), completely avoids syntactic formula AST boilerplate, and directly supplies the geometric closure theorems (projection, complement, and the 1D interval dichotomy) needed in real algebraic geometry and analysis.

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
| `Semialgebraic.exists_proj_many` | Eliminating finitely many variables by iterated existential projection: $\{a \in \mathbb{R}^k \mid \exists v \in \mathbb{R}^m,\; (a, v) \in S\}$ is semialgebraic. |
| `Semialgebraic.forall_proj` | 1-variable universal projection: $\{a \in \mathbb{R}^k \mid \forall t \in \mathbb{R},\; (a, t) \in S\}$ is semialgebraic. |
| `Semialgebraic.forall_proj_many` | Eliminating finitely many variables by iterated universal projection: $\{a \in \mathbb{R}^k \mid \forall v \in \mathbb{R}^m,\; (a, v) \in S\}$ is semialgebraic. |
| `semialgebraic_1d_interval_of_infinite` | 1D interval dichotomy (a consequence of o-minimality): every infinite semialgebraic subset $S \subseteq \mathbb{R}$ contains a nonempty open interval $(l, r) \subseteq S$. |

## Proof Architecture & Mathlib-Compatibility Design

1. **Mathlib-native types:** All public statements use Mathlib-native polynomial and set types (`MvPolynomial (Fin k) ℝ`, `Set (Fin k → ℝ)`, `Fin.snoc`, and `Fin.append`).
2. **Univariate Sign Tables:** For any finite list $P \subset \mathbb{R}[X]$, the real roots are sorted and interleaved with sample points to form `signTable P`. All real-analytic reasoning (Intermediate Value Theorem and Rolle's theorem) is isolated in two combinatorial operators—`restrictSignTable` and `extendSignTable` (`signTable_cons_eq_extend`).
3. **Degree-Profile-Dependent Pseudo-Remainder & Hörmander Induction:** Viewing $\mathbb{R}[x_1, \dots, x_k, t]$ as $(\mathbb{R}[x_1, \dots, x_k])[t]$ via `splitLastVar`, a degree-profile-dependent pseudo-remainder construction (`pseudoRem`) eliminates division by leading coefficients under specialization. Fixing the finite degree profile of a polynomial list and inducting well-foundedly on $(\max \deg L, \mathrm{count}(\max \deg L))$ yields `hormander_profile`, `hormander_signTable`, and hence `Semialgebraic.exists_proj`. Universal projection follows immediately by De Morgan duality (`compl` + `exists_proj` + `compl`).

## Build & Verification

Pinned to `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
lake exe cache get
lake build TarskiSeidenberg
lake env leanchecker TarskiSeidenberg
```

All 15 principal audited theorems depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## References

- **Basu, S., Pollack, R., & Roy, M.-F. (2006).** *Algorithms in Real Algebraic Geometry* (2nd ed.). Algorithms and Computation in Mathematics, Vol. 10, Springer-Verlag, Berlin. DOI: `10.1007/3-540-33099-2`.
- **Bochnak, J., Coste, M., & Roy, M.-F. (1998).** *Real Algebraic Geometry.* Ergebnisse der Mathematik und ihrer Grenzgebiete, 3. Folge, Vol. 36, Springer-Verlag, Berlin.
- **Cohen, C., & Mahboubi, A. (2012).** *Formal proofs in real algebraic geometry: from ordered fields to quantifier elimination.* Logical Methods in Computer Science, 8(1), article 2. DOI: `10.2168/LMCS-8(1:2)2012`.
- **Cohen, P. J. (1969).** *Decision procedures for real and $p$-adic fields.* Communications on Pure and Applied Mathematics, 22(2), 131–151.
- **Hörmander, L. (1983).** *The Analysis of Linear Partial Differential Operators II: Differential Operators with Constant Coefficients.* Grundlehren der mathematischen Wissenschaften, Vol. 257, Springer-Verlag, Berlin (Appendix A).
- **Seidenberg, A. (1954).** *A new decision method for elementary algebra.* Annals of Mathematics (Second Series), 60(2), 365–374.
- **Tarski, A. (1951).** *A Decision Method for Elementary Algebra and Geometry* (2nd rev. ed., prepared for publication with the assistance of J. C. C. McKinsey). University of California Press, Berkeley and Los Angeles.

## AI-Assistance Disclosure

This Lean 4 formalization and documentation were developed with AI assistance and mechanically verified by the Lean 4 kernel (`v4.33.1`) and `leanchecker` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
