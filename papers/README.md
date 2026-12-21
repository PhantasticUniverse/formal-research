# Machine-Checked Research Papers

Welcome to the machine-checked papers archive of [`PhantasticUniverse/formal-research`](../README.md).

Each entry pairs a research paper with a standalone Lean 4 + Mathlib project. The individual READMEs describe the scope of the formalization and give reproduction commands. The [GitHub Actions workflow](../.github/workflows/verify.yml) lists the checks run in CI.

---

## Papers (4 Audited Entries)

| Directory | Title | Proof System | Toolchain |
| :--- | :--- | :--- | :--- |
| [**`broadcast-cardinality/`**](broadcast-cardinality/) | *The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory* (v2.0 + typeset 22-page PDF preprint; simultaneous common-observable subspace bounds, sharp channel-rank & noisy BSC sharpness, factor-2 surrogate sharpness, Marton inner-bound sum-rate TV continuity & non-additivity) | Lean 4 + Mathlib (`12,754` lines, 35 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |
| [**`c19-choi-spectrum-inference/`**](c19-choi-spectrum-inference/) | *Sharp Dimensional Threshold for Inferring an Error Channel's Choi Spectrum from Scrambled Conditional States* (Open Quantum Problem C19; 12-page PDF preprint; $D \ge 3$ universal identifiability & purity formula, sharp $N_{\min} = R - 1$ bounded-expectation theorem with Brouwer optimality, $D = 2$ rank threshold $r \le 3$ & arbitrary-rank $r \ge 4$ obstruction, rank-6 tensor-product joint-error obstruction) | Analytic proof + exact SymPy verifier (`verify_c19.py`) + partial Lean 4 + Mathlib (`601` lines, 12 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |
| [**`a56-eight-copy-ccz/`**](a56-eight-copy-ccz/) | *Optimal Eight-Copy Universal Concentration into a CCZ State* (Open Quantum Problem A56) | Exact C++/Python replay and partial Lean 4 + Mathlib | `leanprover/lean4:v4.33.1` |
| [**`sun-legendre-determinants/`**](sun-legendre-determinants/) | *A correction and a divisibility theorem for Sun’s Legendre determinants* (4-page PDF preprint; odd-parity correction to Sun’s Conjecture 3.9, with Eq. (2) conditional on Chen–Sun’s class-number sign for $\det B$, complementary principal minors for arbitrary deletions in both parities, Sun’s Conjecture 3.7(ii) with unconditional $\det D = (-p)^{(p-1)/4}$, $p = 7$ counterexample, and kernel-verified $x_{41} = 8$) | Lean 4 + Mathlib (`2,429` lines across 2 modules, 38 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) + exact Python replay (`replay_sun_determinants.py`) | `leanprover/lean4:v4.33.1` |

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
