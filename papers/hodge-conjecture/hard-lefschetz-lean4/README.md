# Standalone Lean 4 Formalization: Hodge Decomposition & Hard Lefschetz Injectivity

**Author:** Xavier Butler (with AI research assistance)  
**Date:** December 30, 2026  
**Target Statement:** `OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1.H1` (Hard Lefschetz injectivity on smooth projective varieties over $\mathbb{C}$, `wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1`)

> **Provenance & Attribution Note:** This standalone formalization was developed independently as a self-contained Lean 4 / Mathlib library for Kähler geometry, elliptic regularity, Hodge decomposition, and Hard Lefschetz. Just before final single-file assembly completed, upstream OMA PR `#410829` closed the corresponding leaf on `lefttosolve2/open-math-agents`, so this formalization is published here directly as an open, independently verified reference artifact rather than submitted as a duplicate PR.

---

## File

- [`wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean`](wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean) (`1,890,943` bytes / `1,846.6 KiB`)

---

## Architecture (Six Self-Contained Layers)

1. **Exterior Algebra & Global Kähler Identities (`HL_Part0A` + `HL_Part0`):**
   Intrinsic differential forms on smooth projective submanifolds of $\mathbb{C}\mathbb{P}^n$, partition-of-unity Stokes' theorem, $L^2$ formal adjoints, and the global Kähler identities (`toGlobalKahlerPackage`).
2. **Cohomology of $\mathbb{C}\mathbb{P}^n$, Tubular Retraction & Bott–Tu de Rham Separation (`HL_Part1`):**
   Exact computation $H^2(\mathbb{C}\mathbb{P}^n; \mathbb{R}) = \mathbb{R}\cdot[\omega_{\mathrm{FS}}]$, smooth tubular neighborhoods, cap–cup–wedge compatibility, and recursive Bott–Tu Čech–de Rham comparison (`H1_of_hard_lefschetz_deRham`).
3. **Holomorphic Normal Coordinates, Flat Kähler Identities & $\mathfrak{sl}_2$-Bijectivity (`HL_Part2`):**
   Pointwise Kähler identities in holomorphic normal coordinates and finite-dimensional $\mathfrak{sl}_2$-representation Lefschetz bijectivity.
4. **Torus Fourier/Sobolev Analysis & Elliptic Regularity (`HL_Part3`):**
   Fourier–Sobolev spaces on $\mathbb{T}^N$, Rellich–Kondrachov compactness, Gårding's inequality, and elliptic regularity for the Hodge Laplacian.
5. **Hodge Theorem & Decomposition (`HL_Part4`):**
   Finite-dimensionality of harmonic forms (`harmonic_finiteDimensional`), global Hodge decomposition (`hodge_decomposition_XForm`), and Hard Lefschetz surjectivity/injectivity on smooth forms (`hard_lefschetz_XForm_surjective_succ`).
6. **Top-Level Assembly (`HL_Part5`):**
   Unconditional `OMA.solution` proving `OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1.H1`.

---

## Independent Verification Receipts

Verified against Lean `4.33.1` with the `lefttosolve2/open-math-agents` Mathlib environment:

| Check | Result |
| :--- | :--- |
| Compiler (`-DmaxHeartbeats=100000 -DsynthInstance.maxHeartbeats=20000`) | Exit `0`, `0` errors, `0` warnings (`96s`) |
| Kernel Replay (`leanchecker -v`) | Exit `0` |
| Axioms (`Lean.collectAxioms \`OMA.solution`) | Strictly `[propext, Classical.choice, Quot.sound]` |
| Universe parameters (`info.levelParams`) | `[]` |
| Exact target type check (`isDefEq`) | `true` |
| Upstream OMA linter | `{"ok": true, "errors": []}` |
| Banned tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`) | `0` |

---

## AI Assistance Disclosure

This formalization was developed with AI research assistance and independently machine-checked by the Lean 4.33.1 compiler and `leanchecker` kernel verifier.
