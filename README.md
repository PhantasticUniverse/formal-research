# Formal Research

An open, independently operated archive of machine-checked mathematics in **Lean 4** and certified computational physics results with standalone, reproducible verification scripts. Items are admitted only after passing automated verification and independent review.

## Epistemic & Verification Standards

- **CI-verified in this repository vs. upstream-hosted formalizations:** GitHub Actions CI (`.github/workflows/verify.yml`) directly compiles, runs `leanchecker` on, and axiom-audits `papers/broadcast-cardinality/` (all 35 source theorems), `libraries/tarski-seidenberg/` (all 15 principal audited theorems), `libraries/congruent-number/` (8 pinned public declarations — 7 theorems + 1 definition; `leanchecker` verified on all 5 submodules), `libraries/stepanov-elliptic/` (all 9 pinned public theorems; `leanchecker` verified on all 7 modules), `physics/pythagorean-three-body-problem-escape-proof/lean/` (all 20 pinned public theorems of the complete infinite-time escape, global ODE continuation, asymptotic velocity, and non-collision bootstrap; `leanchecker` verified per module across all 6 modules), `physics/monostable-homogeneous-simplex-dimension-nine/lean/` (both `main` and `exists_two_stable_facets`, certifying all 719 unlabeled rooted trees via exact-integer Bareiss SPD; `leanchecker` verified on `Monostable9Simplex.Proof`), and `physics/sharp-quantum-bell-setting-bound/lean/` (quantum sharpness of the Bell locality setting bound $K = A^X - X(A - 1)$ for all $X, A, B \ge 2$, including tie-uniqueness proved in Lean; `leanchecker` verified on `SharpQuantumBellSettingBound.Proof`), and executes `python3 -I run.py` against `claim.json` for all 18 Python-verified entries under `physics/` (including the certified full-target solve `width = 6.870e-9 < 1e-8` for `deep-water-stokes-wave-limiting-steepness/`, the upgraded `p* >= 0.1332` BB84 lower bound, the pure-integer `lambda_u(Z^2) >= 2.71` hard-core uniqueness bound, the pure-integer `0.523685 <= p_c^bond(K) <= 0.525484` kagome bond percolation enclosure, and the exact-rational `29/50 <= Z_c <= 45551413/50000000` (`0.58 <= Z_c <= 0.91102826`) two-electron critical nuclear charge certificate). Technical reports under `formalizations/` document Lean 4 proofs and reductions hosted in upstream pull requests (`lefttosolve2/open-math-agents`) and are **not** compiled by this repository's CI; each report links directly to its exact upstream PR, commit hash, and verification status.
- **Kernel correctness vs. statement fidelity:** A green Lean 4 build with standard axioms (`[propext, Classical.choice, Quot.sound]`) certifies logical validity of the formalized theorem statement, which is distinct from verifying that the formal statement faithfully captures the intended mathematical problem. Both are audited separately.
- **Priority, credit, and revision history:** Manuscripts and technical notes are shared as open research data with full Git revision history. Claims of priority and credit are deferred to the mathematical community and to formal peer review.

## Repository Layout

```text
formal-research/
├── papers/
│   ├── broadcast-cardinality/    # Standalone Lean 4.33.1 / Mathlib Lake project + manuscript (v2.0, 35 theorems)
│   ├── c19-choi-spectrum-inference/
│   ├── a56-eight-copy-ccz/       # Manuscript, exact verifier, and partial Lean certificate
│   ├── sun-legendre-determinants/ # Standalone Lean 4.33.1 proof (38 theorems, 2,429 lines) + 4-page PDF + exact replay
│   ├── synthetic-riemann-roch-all-graphs/ # Universal Synthetic Riemann–Roch & Real Stability for all graphs (Lean 4.37.1 + PDF + verifier)
│   ├── kato-main-conjecture-prime-two/    # Kato's cyclotomic main conjecture at p_2 = (2, [-1]-1) & parity gluing dichotomy (Lean 4.37.1 + PDF + verifier)
│   ├── quartic-sextic-bsd-phases/         # Quartic & sextic individual twisted BSD coefficients & arithmetic phases (Lean 4.37.1 + PDF + verifier)
│   ├── two-copy-quantum-cloning-partial/  # Certified partial results & 13 zero-float verifiers for QCG_2^{\times 2} (PC-90170)
│   └── hodge-conjecture/                    # Unified Hodge Conjecture hub (Markman–Weil n >= 4 preprint + verifier + 8 Lean 4 closes)
├── libraries/
│   ├── congruent-number/         # Standalone Lean 4.33.1 congruent-number descent & j=1728 local-polynomial library
│   ├── stepanov-elliptic/        # Standalone Lean 4.33.1 Stepanov 1969 polynomial-method point-counting library (13√ℓ)
│   └── tarski-seidenberg/        # Standalone Lean 4.33.1 Cohen–Hörmander real QE & semialgebraic library
├── physics/
│   ├── bb84-one-way-error-threshold/
│   ├── classical-henon-map-attracting-periodic-orbit/
│   ├── couette-2d-global-stability-reynolds/
│   ├── cubic-lattice-saw-connective-constant/
│   ├── deep-water-stokes-wave-limiting-steepness/  # Certified full-target solve (width 6.870e-9 < 1e-8)
│   ├── ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/
│   ├── ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/
│   ├── growth-constant-polyhexes-triangular-lattice-site-animals/
│   ├── growth-constant-polyiamonds-honeycomb-site-animals/
│   ├── hausdorff-dimension-classical-lorenz-attractor/
│   ├── henon-map-topological-entropy/
│   ├── honeycomb-lattice-monomer-dimer-entropy/
│   ├── kagome-lattice-bond-percolation-threshold/      # Pure-integer substitution (0.523685 <= p_c <= 0.525484)
│   ├── monostable-homogeneous-simplex-dimension-nine/  # Standalone Lean 4.33.1 proof (719 rooted-tree Bareiss SPD certificates)
│   ├── oriented-bond-percolation-threshold-square-lattice/
│   ├── pythagorean-three-body-problem-escape-proof/
│   ├── sharp-quantum-bell-setting-bound/               # Standalone Lean 4.33.1 proof (quantum Bell setting bound K = A^X - X(A-1))
│   ├── square-lattice-hard-core-uniqueness-threshold/  # Pure-integer Weitz SAW contraction (lambda_u >= 2.71)
│   ├── standard-map-no-invariant-circles-above-greene-threshold/
│   ├── two-electron-atom-critical-nuclear-charge/      # Exact-rational two-sided enclosure (0.58 <= Z_c <= 0.91102826)
│   └── README.md                 # Certified physics overview & quickstart
├── formalizations/
│   ├── itp-broadcast-channel.md
│   ├── aist-border-rank-3x3-matrix-multiplication.md
│   ├── aist-real-grothendieck-constant.md
│   ├── burdzy-percolation-dimension-planar-brownian-trace.md
│   ├── wpc-k-server-conjecture.md
│   └── wpc-smale-6-central-configurations.md
├── CONTENTS.md                   # Complete annotated index of all 38 audited items
└── .github/workflows/verify.yml  # CI: hygiene, Lean 4 build & axiom audit, physics verification
```

See [CONTENTS.md](CONTENTS.md) for the complete index and provenance of each item.

## Verification

### 1. Lean 4 Machine-Checked Paper (`papers/broadcast-cardinality`)

The broadcast-channel cardinality reduction paper is packaged as a standalone Lean 4 project pinned to `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```bash
cd papers/broadcast-cardinality
lake exe cache get
lake build
```

All 35 source theorems print strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, or custom axioms, and both project modules pass `lake env leanchecker`.

### 2. Certified Computational Physics (`physics/`)

Each directory under `physics/<slug>/` contains:
- `README.md`: Mathematical proof sketch, certificate structure, and literature references.
- `run.py`: Standalone hardened Python verifier emitting the certified interval as JSON to `stdout`.
- `claim.json`: Certified rational/decimal interval matching `run.py`.

To verify all eighteen certified physics verifiers (Python 3 with `numpy` and `mpmath`):

```bash
(cd physics/bb84-one-way-error-threshold && python3 -I run.py)
(cd physics/classical-henon-map-attracting-periodic-orbit && python3 -I run.py)
(cd physics/couette-2d-global-stability-reynolds && python3 -I run.py)
(cd physics/cubic-lattice-saw-connective-constant && python3 -I run.py)
(cd physics/deep-water-stokes-wave-limiting-steepness && python3 -I run.py)
(cd physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet && python3 -I run.py)
(cd physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet && python3 -I run.py)
(cd physics/growth-constant-polyhexes-triangular-lattice-site-animals && python3 -I run.py)
(cd physics/growth-constant-polyiamonds-honeycomb-site-animals && python3 -I run.py)
(cd physics/hausdorff-dimension-classical-lorenz-attractor && python3 -I run.py)
(cd physics/henon-map-topological-entropy && python3 -I run.py)
(cd physics/honeycomb-lattice-monomer-dimer-entropy && python3 -I run.py)
(cd physics/kagome-lattice-bond-percolation-threshold && python3 -I run.py)
(cd physics/oriented-bond-percolation-threshold-square-lattice && python3 -I run.py)
(cd physics/pythagorean-three-body-problem-escape-proof && python3 -I run.py)
(cd physics/square-lattice-hard-core-uniqueness-threshold && python3 -I run.py)
(cd physics/standard-map-no-invariant-circles-above-greene-threshold && python3 -I run.py)
(cd physics/two-electron-atom-critical-nuclear-charge && python3 -I run.py)
```

## AI-Assistance Disclosure

Research artifacts, Lean 4 formalizations, certified numerical/symbolic verifiers, and accompanying technical writeups in this repository were developed with AI assistance and independently verified by the Lean 4 kernel (`v4.33.1`) or standalone deterministic Python verifiers (`run.py`).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
