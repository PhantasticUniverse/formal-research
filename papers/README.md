# Machine-Checked Research Papers

Welcome to the machine-checked papers archive of [`PhantasticUniverse/formal-research`](../README.md).

Each entry pairs a research paper with a standalone Lean 4 + Mathlib project. The individual READMEs describe the scope of the formalization and give reproduction commands. The [GitHub Actions workflow](../.github/workflows/verify.yml) lists the checks run in CI.

---

## Papers (8 Audited Entries)

| Directory | Title | Proof System | Toolchain |
| :--- | :--- | :--- | :--- |
| [**`broadcast-cardinality/`**](broadcast-cardinality/) | *The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory* (v2.0 + typeset 22-page PDF preprint; simultaneous common-observable subspace bounds, sharp channel-rank & noisy BSC sharpness, factor-2 surrogate sharpness, Marton inner-bound sum-rate TV continuity & non-additivity) | Lean 4 + Mathlib (`12,754` lines, 35 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |
| [**`c19-choi-spectrum-inference/`**](c19-choi-spectrum-inference/) | *Sharp Dimensional Threshold for Inferring an Error Channel's Choi Spectrum from Scrambled Conditional States* (Open Quantum Problem C19; 12-page PDF preprint; $D \ge 3$ universal identifiability & purity formula, sharp $N_{\min} = R - 1$ bounded-expectation theorem with Brouwer optimality, $D = 2$ rank threshold $r \le 3$ & arbitrary-rank $r \ge 4$ obstruction, rank-6 tensor-product joint-error obstruction) | Analytic proof + exact SymPy verifier (`verify_c19.py`) + partial Lean 4 + Mathlib (`601` lines, 12 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |
| [**`a56-eight-copy-ccz/`**](a56-eight-copy-ccz/) | *Optimal Eight-Copy Universal Concentration into a CCZ State* (Open Quantum Problem A56) | Exact C++/Python replay and partial Lean 4 + Mathlib | `leanprover/lean4:v4.33.1` |
| [**`sun-legendre-determinants/`**](sun-legendre-determinants/) | *A correction and a divisibility theorem for Sun’s Legendre determinants* (4-page PDF preprint; odd-parity correction to Sun’s Conjecture 3.9, with Eq. (2) conditional on Chen–Sun’s class-number sign for $\det B$, complementary principal minors for arbitrary deletions in both parities, Sun’s Conjecture 3.7(ii) with unconditional $\det D = (-p)^{(p-1)/4}$, $p = 7$ counterexample, and kernel-verified $x_{41} = 8$) | Lean 4 + Mathlib (`2,429` lines across 2 modules, 38 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) + exact Python replay (`replay_sun_determinants.py`) | `leanprover/lean4:v4.33.1` |
| [**`synthetic-riemann-roch-all-graphs/`**](synthetic-riemann-roch-all-graphs/) | *Universal Synthetic Riemann–Roch and Real Stability for All Graphs* (all-graphs cycle-defect theorem, exact triangle defect sweeping $[-2E^{3/2}, +2E^{3/2}]$, universal real stability & real-rootedness via Fröhlich–Queyrut & symplectic Pfaffians, and converse $w^3 - \frac{3}{2}w - 1$; 100% standalone & unconditional) | Standalone Lean 4 (`UniversalSRR.lean`, zero `sorry`, zero external deps) + 5-suite Python verifier + typeset PDF preprint | `leanprover/lean4:v4.37.1` |
| [**`kato-main-conjecture-prime-two/`**](kato-main-conjecture-prime-two/) | *Kato's Cyclotomic Main Conjecture at the Vertical Prime Containing Two and the Parity Gluing Dichotomy* (perfect $\Lambda$-model, universal $2$-adic index cancellation at $\mathfrak{p}_2$, full Kato CMC at all height-one primes including $\mathfrak{p}_2$ for split-real lattices $\Delta > 0$ with $\mu_2 = 0$, and parity gluing dichotomy for $\Delta < 0$; conditional on OpenAI SAC V & VII) | Standalone Lean 4 (`KatoPrimeTwo.lean`, zero `sorry`, zero external deps) + 3-suite $\mathcal{O}_K = \mathbb{Z}_2[\omega]$ Python verifier + typeset PDF preprint | `leanprover/lean4:v4.37.1` |
| [**`quartic-sextic-bsd-phases/`**](quartic-sextic-bsd-phases/) | *Individual Leading Coefficients and Arithmetic Phases for Quartic and Sextic Dirichlet Twists of Elliptic Curves and Modular Abelian Varieties* (universal complex-period factorization, Gaussian & $\Phi_6$-Eisenstein regulators, Kodaira stability $c_{p^4} = c_{p^2}$, non-coprime transfer, quantized phases $\frac{\pi}{4}\mathbb{Z}$ and $\frac{\pi}{6}\mathbb{Z}$, completing $m \in \{3, 4, 6\}$; conditional on OpenAI SAC VI & VII) | Standalone Lean 4 (`QuarticSexticBSD.lean`, zero `sorry`, zero external deps) + 4-suite Python verifier + typeset PDF preprint | `leanprover/lean4:v4.37.1` |
| [**`two-copy-quantum-cloning-partial/`**](two-copy-quantum-cloning-partial/) | *Certified Partial Results on the Unrestricted Two-Copy Quantum Cloning Game $\mathrm{QCG}_2^{\times 2}$* (`PC-90170`, open globally; 23-square zero-SDP bound $\omega^* \le 571/992$ closing 95.83% of the gap, Bell–Schur collapse, 128D open ball & 46D rigidity, exact $\tau_*/16$ closures, Clifford dual-unitary obstruction, and unitarity-coupled global bound) | 13 standalone zero-float stdlib Python verifiers + `PROOF.md` & `AUDIT.md` | Python 3 stdlib (zero-float) |
| [**`hodge-conjecture/`**](hodge-conjecture/) | *Hodge Conjecture Research & Machine-Checked Formalizations* (unified Hodge hub: 15-page PDF preprint *The Markman–Weil Frontier for Abelian Varieties of Dimension $n \ge 4$*, exact verifier `verify_all_phases.py`, and 8 CI-green Lean 4 `wp-hodge-conjecture` closes) | Analytic proofs + exact Python 3 stdlib verifier + 8 CI-green Lean 4 closes (upstream PRs) + typeset 15-page PDF preprint | Python 3 stdlib & Lean 4 |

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
