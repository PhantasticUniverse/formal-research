# Reusable Lean 4 Libraries

Welcome to the standalone Lean 4 library archive of [`PhantasticUniverse/formal-research`](../README.md).

Each directory below is a **self-contained, general-purpose Lean 4 + Mathlib library** extracted from our formalization work, with zero upstream benchmark dependencies, zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and full `lake build` + per-module `lake env leanchecker` verification on every commit via [GitHub Actions CI](../.github/workflows/verify.yml).

---

## Libraries (3 Audited Entries)

| Directory | Topic & Highlights | Size & Verification | Toolchain |
| :--- | :--- | :--- | :--- |
| [**`congruent-number/`**](congruent-number/) | Congruent-number arithmetic geometry: general $j = 1728$ DVR local-polynomial invariance, square-stripping $L$-function & Mordell–Weil invariance, Fermat–Genocchi infinite descent, and combined square-class rank-zero corollary | `1,866` lines, 6 modules, 7 theorems + 1 definition pinned, `leanchecker` clean | `leanprover/lean4:v4.33.1` |
| [**`stepanov-elliptic/`**](stepanov-elliptic/) | Stepanov (1969) auxiliary-polynomial point-counting library for elliptic curves over finite prime fields: characteristic-$\ell$ differential operators, degree-residue nonvanishing, parameterized character bounds, and the square-root-order bound $\|\ell + 1 - \#E(\mathbb{F}_\ell)\| \le 13\sqrt{\ell}$ | `1,261` lines, 7 modules, 9 principal public theorems, `leanchecker` clean | `leanprover/lean4:v4.33.1` |
| [**`tarski-seidenberg/`**](tarski-seidenberg/) | Semantic Tarski–Seidenberg real quantifier elimination & semialgebraic sets over $\mathbb{R}$ via the Cohen–Hörmander sign-table construction (Boolean closure, iterated projection, 1D interval dichotomy) | `2,795` lines, 15 principal audited theorems, `leanchecker` clean | `leanprover/lean4:v4.33.1` |

*(See also [`physics/pythagorean-three-body-problem-escape-proof/lean/`](../physics/pythagorean-three-body-problem-escape-proof/lean/) for our standalone 2,477-line Lean 4.33.1 mechanization `PythagoreanEscape` of the infinite-time three-body escape & non-collision bootstrap, including Picard–Lindelöf global ODE continuation and asymptotic velocity convergence.)*

---

## Reproduce Locally

Every library builds and verifies independently:

```bash
cd libraries/stepanov-elliptic   # or congruent-number, or tarski-seidenberg
lake exe cache get
lake build
```

For machine-checked papers, certified computational physics proofs, and formalization writeups, see the [repository root](../README.md) and [CONTENTS.md](../CONTENTS.md).
