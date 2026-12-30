# Kuznetsov Components, Fractional Calabi–Yau Obstructions, and the SO(N) Determinant Line on Hypersurface Fourfolds

**Author:** Xavier Butler  
**Date:** December 30, 2026

## Contents

- `kuznetsov_son_fourfolds.tex` — arXiv-ready LaTeX source of the manuscript *"Kuznetsov Components, Fractional Calabi–Yau Obstructions, and the $\mathrm{SO}(N)$ Determinant Line on Hypersurface Fourfolds"*.
- `kuznetsov_son_fourfolds.pdf` — Compiled PDF (verified with zero LaTeX warnings, zero overfull boxes, and 100% embedded Type 1 fonts).
- `track2_verify_all.py` — Standalone, deterministic, zero-external-dependency Python 3 verification script (standard library `fractions` and `math` only) reproducing every exact Hodge number, Hochschild homology dimension, fractional Calabi–Yau Serre matrix, Euler-form inertia, explicit surface projection, cyclotomic Serre identity, and special-orthogonal determinant bound in Sections 2–5.

## Reproducibility

### 1. Run Exact Symbolic / Rational Verification
```bash
PYTHONDONTWRITEBYTECODE=1 python3 track2_verify_all.py
```
Expected output: five `[OK] Section ...` lines followed by `ALL TRACK 2 VERIFICATIONS PASSED (EXIT 0).` with exit code `0`.

### 2. Rebuild the PDF from LaTeX Source
```bash
pdflatex -interaction=nonstopmode kuznetsov_son_fourfolds.tex
pdflatex -interaction=nonstopmode kuznetsov_son_fourfolds.tex
```
Requires a standard TeX Live installation (`lmodern`, `microtype`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `enumitem`, `xcolor`, `hyperref`).

## AI Assistance Disclosure

This manuscript and its accompanying verification script were prepared with AI-assisted mathematical exploration, symbolic verification, and manuscript drafting. All theorems, proofs, and exact rational computations were audited and independently verified by `track2_verify_all.py`.
