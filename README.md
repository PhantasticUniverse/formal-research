# Formal Research

Machine-checked mathematics in **Lean 4** and certified computational physics results with standalone, reproducible verification scripts. Every item in this repository has undergone independent external review and verification.

## Repository Layout

```text
formal-research/
├── papers/
│   └── broadcast-cardinality/    # Standalone Lean 4.33.1 / Mathlib Lake project + manuscript (v1.2)
├── physics/
│   ├── cubic-lattice-saw-connective-constant/
│   └── standard-map-no-invariant-circles-above-greene-threshold/
├── formalizations/
│   ├── itp-broadcast-channel.md
│   ├── aist-border-rank-3x3-matrix-multiplication.md
│   └── aist-real-grothendieck-constant.md
├── CONTENTS.md                   # Complete annotated index of all 6 audited items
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

All 30 top-level theorems print strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, `admit`, `native_decide`, or custom axioms.

### 2. Certified Computational Physics (`physics/`)

Each directory under `physics/<slug>/` contains:
- `README.md`: Mathematical proof sketch, certificate structure, and literature references.
- `run.py`: Standalone hardened Python verifier emitting the certified interval as JSON to `stdout`.
- `claim.json`: Certified rational/decimal interval matching `run.py`.

To verify both certified physics enclosures (Python 3 with `numpy` and `mpmath`):

```bash
(cd physics/cubic-lattice-saw-connective-constant && python3 -I run.py)
(cd physics/standard-map-no-invariant-circles-above-greene-threshold && python3 -I run.py)
```

## AI-Assistance Disclosure

Research artifacts, Lean 4 formalizations, certified numerical/symbolic verifiers, and accompanying technical writeups in this repository were developed with AI assistance and independently verified by the Lean 4 kernel (`v4.33.1`) or standalone deterministic Python verifiers (`run.py`).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
