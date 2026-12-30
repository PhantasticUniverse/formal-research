# The Markman–Weil Frontier for Abelian Varieties of Dimension $n \ge 4$

**Author:** Xavier Butler  
**Date:** December 30, 2026  
**MSC 2020:** `14C30, 14K22, 14F08, 14H40, 14J60`

Part of the unified [Hodge Conjecture Hub](../README.md).

## Contents

- [`paper/markman_weil_n45_frontier.pdf`](paper/markman_weil_n45_frontier.pdf) — Compiled 15-page PDF preprint (zero LaTeX warnings, zero overfull boxes, 100% embedded Type 1 fonts).
- [`paper/markman_weil_n45_frontier.tex`](paper/markman_weil_n45_frontier.tex) — arXiv-ready LaTeX source (27 primary-source verified references).
- [`verify_all_phases.py`](verify_all_phases.py) — Deterministic, zero-external-dependency Python 3 stdlib verifier independently replaying and asserting every exact algebraic, cohomological, Chern-character, Hirzebruch–Riemann–Roch, and Fourier–Mukai identity in Sections 2–6.

## Reproducibility

```bash
PYTHONDONTWRITEBYTECODE=1 python3 verify_all_phases.py
```

To rebuild the PDF from LaTeX source:

```bash
cd paper
pdflatex -interaction=nonstopmode markman_weil_n45_frontier.tex
pdflatex -interaction=nonstopmode markman_weil_n45_frontier.tex
```

## AI Assistance Disclosure

This manuscript and its accompanying verification script were prepared with AI-assisted mathematical exploration, symbolic verification, and manuscript drafting. All proofs and exact rational identities were audited and independently verified by `verify_all_phases.py`.
