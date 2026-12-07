# Machine-Checked Research Papers

Welcome to the machine-checked papers archive of [`PhantasticUniverse/formal-research`](../README.md).

Each directory below contains a complete, self-contained **research paper paired with a standalone Lean 4 + Mathlib formalization** — zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and verified from scratch by `lake build` and `lake env leanchecker` on every commit via [GitHub Actions CI](../.github/workflows/verify.yml).

---

## Papers (1 Audited Entry)

| Directory | Title | Proof System | Toolchain |
| :--- | :--- | :--- | :--- |
| [**`broadcast-cardinality/`**](broadcast-cardinality/) | *The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory* (v2.0 + typeset 22-page PDF preprint; simultaneous common-observable subspace bounds, sharp channel-rank & noisy BSC sharpness, factor-2 surrogate sharpness, Marton inner-bound sum-rate TV continuity & non-additivity) | Lean 4 + Mathlib (`12,754` lines, 35 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |

---

## Directory Structure

Each paper folder `papers/<slug>/` is self-contained and includes:

- **`README.md`** — Executive overview, theorem-to-Lean traceability map, and reproduction commands.
- **`lakefile.toml` & `lean-toolchain`** — Pinned Lean 4 + Mathlib build configuration.
- **`*.lean` / module tree** — Machine-checked proofs with zero upstream benchmark dependencies.
- **`paper/`** — Publication-ready LaTeX source (`.tex`) and compiled PDF preprint (`.pdf`).

---

## Reproduce Locally

```bash
cd papers/broadcast-cardinality
lake exe cache get
lake build
```

For reusable standalone Lean 4 libraries, certified computational physics proofs, and formalization writeups, see the [repository root](../README.md) and [CONTENTS.md](../CONTENTS.md).
