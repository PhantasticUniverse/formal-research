# Ambient Euler-Form Inertia on Fano Fourfolds and Dual-Divisor Obstructions to Rank-2 Secant Bundles on Abelian Fivefolds

**Author:** Xavier Butler  
**Date:** December 30, 2026

## Contents

- `fano_inertia_and_n5_jump_divisors.tex` — arXiv-ready LaTeX source of the manuscript *"Ambient Euler-Form Inertia on Fano Fourfolds and Dual-Divisor Obstructions to Rank-2 Secant Bundles on Abelian Fivefolds"*.
- `fano_inertia_and_n5_jump_divisors.pdf` — Compiled PDF (verified with zero LaTeX warnings, zero overfull boxes, and 100% embedded Type 1 fonts).
- `track3_verify_all.py` — Standalone, deterministic, zero-external-dependency Python 3 verification script (standard library `fractions` and `math` only) reproducing every Schubert number on the Gushel–Mukai fourfold, Hirzebruch $\chi_y$-genus Hodge triple, Kuznetsov ambient Euler-form inertia, Serre operator identity, dual-divisor closed-form $c_4(G_0)$ formula, and higher-rank integrality check in Sections 2–4.

## Reproducibility

### 1. Run Exact Symbolic / Rational Verification
```bash
PYTHONDONTWRITEBYTECODE=1 python3 track3_verify_all.py
```
Expected output: three `[OK] Section ...` lines followed by `ALL TRACK 3 VERIFICATIONS PASSED (EXIT 0).` with exit code `0`.

### 2. Rebuild the PDF from LaTeX Source
```bash
pdflatex -interaction=nonstopmode fano_inertia_and_n5_jump_divisors.tex
pdflatex -interaction=nonstopmode fano_inertia_and_n5_jump_divisors.tex
```
Requires a standard TeX Live installation (`lmodern`, `microtype`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `enumitem`, `xcolor`, `hyperref`).

## AI Assistance Disclosure

This manuscript and its accompanying verification script were prepared with AI-assisted mathematical exploration, symbolic verification, and manuscript drafting. All theorems, proofs, and exact rational computations were audited and independently verified by `track3_verify_all.py`.
