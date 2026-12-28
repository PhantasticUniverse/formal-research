# Universal Synthetic Riemann–Roch and Real Stability for All Graphs

**Date:** 2026-12-28T04:40Z  
**Status:** Complete proof + zero-sorry Lean 4.37.1 formalization of core pillars + 5-suite computational verification  
**Target Resolved:** Open problem in OpenAI's *Synthetic arithmetic cohomology I. Construction and Riemann–Roch* (`sec:deletions-cycles`, Dec 25, 2026), generalized from triangles and simple cycles to **all graphs** $\Gamma_D$ on any finite set of $n$ axes, plus universal **real stability / real-rootedness** of the synthetic Euler polynomial.

## Main Results

1. **Universal Synthetic Riemann–Roch for All Graphs (`Theorem 1.2`):** For any $n$-axis frame $R$ with additive real length $\ell$ and rectangle normalization $\lambda \ge 0$, and **every** divisor $D$ (arbitrary nonnull-seam graph $\Gamma_D$, no forest restriction),
   $$\chi(D) = \lambda \sum_{\pi \in S_n} \mathrm{sgn}(\pi) \prod_{c \in \mathrm{Cycles}(\pi)} \tau_D(c),$$
   where $\tau_D(i) = w_i(D)$ for $1$-cycles and $\tau_D(i_1\cdots i_k) = (-1)^k \frac{1}{2}\sum_{\rho,\gamma}\mathrm{tr}(T_{i_1 i_2}(\rho,\gamma)\cdots T_{i_k i_1}(\rho,\gamma))$ for $k$-cycles ($k \ge 2$). On a triangle with zero widths and equal edge energies $E > 0$, $\lambda^{-1}\chi(D) = -\sum_{\rho,\gamma}\mathrm{Re}\mathrm{tr}(T_{12}T_{23}T_{31})$ sweeps $[-2E^{3/2}, +2E^{3/2}]$ continuously under time shifts and forces $H^2_{\mathrm{arith}}(D) \ne 0$ at the origin whenever positive.
2. **Multiaffine Spectral Determinant & Universal Real Stability (`Theorem 1.4`):** $\mathfrak{s}_n(w_1,\dots,w_n; p)$ is the multiaffine projection in $z_i = w_i^{-1}$ of $\prod_{\rho,\gamma}\det(I_{nd_\rho} - (Z\otimes I_{d_\rho})\mathbf{M}_{\rho,\gamma})^{1/2}$ and is **real-stable** on $\mathcal{H}^n$ (hence $t \mapsto \chi(D + tH)$ has only real roots for every positive rate vector $H$). The proof combines conjugate-zero pairing, Fröhlich–Queyrut's theorem ($W(\rho) = +1$ for orthogonal $\rho$), a symplectic Pfaffian square-root identity for central zeros of symplectic $\rho$, and an elementary 4-line proof that multiaffine truncation preserves real stability.

## Contents

- `paper.tex`, `paper.pdf` — Complete self-contained mathematical manuscript.
- `lean/UniversalSRR.lean` — Standalone Lean 4.37.1 formalization (`0` sorries, `0` external dependencies).
- `verify_universal_srr.py` — Independent 5-suite numerical & algebraic verification script.
- `CHECKSUMS.sha256` — SHA-256 verification manifest.

## Reproducibility

```bash
lean lean/UniversalSRR.lean
PYTHONDONTWRITEBYTECODE=1 python3 verify_universal_srr.py
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```

## AI-Assistance & Upstream Status Disclosure

Developed with AI research assistance (Antigravity). Theorem 1.2 deduces its formula strictly from the frame axioms and positive-interpolation results of OpenAI's December 25, 2026 preprints (which have not yet been refereed or formally verified as of December 28, 2026); Theorem 1.4 is unconditional given Artin holomorphy/GRH and Fröhlich–Queyrut (1973).
