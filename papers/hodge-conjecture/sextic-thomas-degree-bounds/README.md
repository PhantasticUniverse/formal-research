# The Calabi–Yau Sextic Fourfold Frontier: Polar–Euler Bounds, Linear-in-Degree Thomas Obstructions, and Rigid Hodge Loci

**Author:** Xavier Butler (with AI research assistance)  
**Date:** December 30, 2026

**31 December correction.** [Theorem 3.1(1) and its downstream use](ERRATUM.md) distinguish residue coordinates from rational Betti classes.

## Overview

Smooth Fano hypersurface fourfolds $X_3, X_4, X_5 \subset \mathbb{P}^5$ are uniruled by conics (conic fiber dimension $10 - 2d = 4, 2, 0$) and satisfy the rational Hodge conjecture by the Conte–Murre theorem (1978), leaving the Calabi–Yau sextic fourfold $X_6 \subset \mathbb{P}^5$ ($10 - 2d = -2$, $h^{4,0} = 1$, $h^{3,1} = 426$, $h^{2,2}_{\mathrm{prim}} = 1751$) as the first genuinely open hypersurface fourfold. This companion research package establishes:

1. **Exact Polar–Euler Identity for All $(m, d, e)$ (Theorem 2.1):** For every divisor $D = X_d \cap V(G_e)$ ($e \ge 1$) with arbitrary isolated singularities on a smooth even-dimensional hypersurface $X_d \subset \mathbb{P}^{2m+1}$ ($m \ge 2$), a Lefschetz-pencil Euler-characteristic calculation and residue evaluation prove
   $$\sum_{x \in \mathrm{Sing}(D)} (\mu_x + \mu'_x) + N_{\mathrm{crit}} = \Phi_{2m}(d, e) := d e \sum_{j=0}^{2m-1} (d - 1)^j (e - 1)^{2m - 1 - j},$$
   yielding $|\mathrm{Sing}(D)| \le \frac{1}{2}\Phi_{2m}(d, e)$ for nodal $D$ and $\tau(D) + |\mathrm{Sing}(D)| \le \Phi_{2m}(d, e)$ for arbitrary isolated singularities.
2. **Triple Phase Transition & Rigid Algebraic Hodge Locus on $X_6$ (Theorem 3.1):** At $d = 6$, conic uniruledness turns negative ($10 - 2d = -2$), moduli-vs.-obstruction excess $\dim R_G(d) - h^{3,1}(X_d)$ hits exact zero ($426 - 426 = 0$), and the elementary polar–Euler nodal bound crosses maximal catalecticant rank for the first time ($426 > 375 = \frac{1}{2}\Phi_4(6,1)$). The Stanley polynomial has multiplication rank 426 over $\mathbb Q$. Its unscaled residue fails Betti reality. Rational density provides an algebraic class of the same rank, to which the rigidity and support bounds apply.
3. **Unconditional Linear-in-Degree Lower Bounds $e_{\min}(d) = \Omega(d)$ (Theorem 4.1 & Corollary 4.2):** Minimal supporting divisor degrees grow linearly in $d$ for both nodal and arbitrary isolated-singularity divisors ($e_{\min}^{\mathrm{nodal}}(d) \ge \alpha_{2m}^{\mathrm{nodal}} d - O(1)$ with $\alpha_4^{\mathrm{nodal}} \approx 0.10989$, $\alpha_4^{\mathrm{iso}} \approx 0.05813$), forcing $e \ge 3$ at $d = 16$ (nodal) / $d = 32$ (isolated) and $e \ge 6$ at $d = 44$ / $d = 84$, and yielding quadratic-in-$d$ spanning degrees in residual-projection moving-line constructions.

## Files

- `sextic_thomas_degree_bounds.tex` — LaTeX source (clean zero-warning build)
- `sextic_thomas_degree_bounds.pdf` — Typeset preprint
- `track6_verify_all.py` — Standalone Python 3 stdlib-only exact verification script
- `README.md` — This file

## Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 track6_verify_all.py
```

Exits with code `0` after verifying the closed-form polar–Euler identity across $216$ triples $(m, d, e)$, the triple phase transition table, exact $\mathbb{Q}$-invertibility of the $426 \times 426$ Stanley matrix on Fermat $X_6$, the cubed ratio after gamma duplication, certified rational brackets for $\alpha_{2m}^{\mathrm{nodal}}$ and $\alpha_{2m}^{\mathrm{iso}}$, and all first-forcing degrees $e \ge 2, \dots, 6$.
