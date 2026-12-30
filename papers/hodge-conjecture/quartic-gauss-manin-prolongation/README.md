# Higher-Order Gauss–Manin Prolongation, Universal Apolarity Vector-Bundle Obstructions, and Second-Order Kuranishi Cones on Hypersurface Fourfolds

**Author:** Xavier Butler  
**Date:** December 30, 2026

## Contents

- `quartic_gauss_manin_prolongation.tex` — arXiv-ready LaTeX source of the manuscript *"Higher-Order Gauss–Manin Prolongation, Universal Apolarity Vector-Bundle Obstructions, and Second-Order Kuranishi Cones on Hypersurface Fourfolds"*.
- `quartic_gauss_manin_prolongation.pdf` — Compiled PDF (verified with zero LaTeX warnings, zero overfull boxes, and 100% embedded Type 1 fonts).
- `track4_verify_all.py` — Standalone, deterministic, zero-external-dependency Python 3 verification script (standard library `fractions` only) reproducing every all-degree Macaulay duality threshold ($d = 3 \dots 7$), $\mathrm{PGL}_6$ calibration of the second-order Gauss–Manin obstruction $\mathrm{Ob}_2$, the Fermat K3 $P_1 \equiv 0$ counterexample, the naive rigid-cycle over-constraint on a plane, and the exact second-order obstructed-locus separation for $a[\Pi_1] + b[\Pi_2]$ in Sections 2–4.

## Reproducibility

### 1. Run Exact Symbolic / Rational Verification
```bash
PYTHONDONTWRITEBYTECODE=1 python3 track4_verify_all.py
```
Expected output: three `[OK] Section ...` lines followed by `ALL TRACK 4 VERIFICATIONS PASSED (EXIT 0).` with exit code `0`.

### 2. Rebuild the PDF from LaTeX Source
```bash
pdflatex -interaction=nonstopmode quartic_gauss_manin_prolongation.tex
pdflatex -interaction=nonstopmode quartic_gauss_manin_prolongation.tex
```
Requires a standard TeX Live installation (`lmodern`, `microtype`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `enumitem`, `xcolor`, `hyperref`).

## AI Assistance Disclosure

This manuscript and its accompanying verification script were prepared with AI-assisted mathematical exploration, symbolic verification, and manuscript drafting. All theorems, proofs, and exact rational computations were audited and independently verified by `track4_verify_all.py`.
