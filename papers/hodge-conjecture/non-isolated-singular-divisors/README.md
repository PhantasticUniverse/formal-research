# Non-Isolated Singular Divisors on Even-Dimensional Hypersurfaces: Universal Apolar Containment, Symbolic-Square Obstructions, and Curve-Singular No-Go Theorems

**Author:** Xavier Butler (with AI research assistance)  
**Date:** December 30, 2026

**Correction, 31 December 2026.** The [Track 6 erratum](../sextic-thomas-degree-bounds/ERRATUM.md) also qualifies the references to a rational Stanley class in this earlier PDF and source. For the Fermat sextic use a rational class in the full-rank open set. In other degrees require a rational class with the stated injectivity. The polynomial calculation alone gives no rationality result.

## Overview

Track 6 proved linear-in-degree lower bounds $e_{\min}(d) = \Omega(d)$ for isolated-singularity supporting divisors $D = X_d \cap V(G_e)$ on smooth even-dimensional hypersurfaces $X_d = V(F_d) \subset \mathbb{P}^{2m+1}$ ($m \ge 2$, $d \ge 3$), leaving divisors with **non-isolated singularities** ($\dim \mathrm{Sing}(D) \ge 1$) as the sole remaining low-degree escape hatch. This companion research package closes that escape hatch across all singularity regimes:

1. **Universal Apolar Containment — Zero Singularity Hypotheses (Theorem 2.1 & Corollary 2.2):** Using $\mathcal{O}_{X_d}$-naturality of the iterated Griffiths–Bott connecting homomorphisms and Deligne's mixed Hodge theory on a resolution $\widetilde{D} \to |D|_{\mathrm{red}}$, *every* supporting divisor $D = X_d \cap V(G_e)$ ($1 \le e \le s_m$) — isolated or non-isolated, reducible or non-reduced — satisfies $G_e \in I_{\mathrm{ap}}(\Sigma_\alpha)_e$. Combined with Stanley's strong Lefschetz theorem, this boosts the unconditional degree floor for full-catalecticant-rank classes to **$e_{\min}^{\mathrm{ALL}}(\alpha) \ge d - 1$** (slope $1.0$, forcing **$e \ge 5$** on the Calabi–Yau sextic $X_6$) and confines $G_e$ to the Jacobian ideal $J_{F_d}(e)$ throughout $d - 1 \le e \le \lfloor (m+1)(d-2)/2 \rfloor$.
2. **Ambient Symbolic-Square Rigidity & Waldschmidt Contrast (Theorem 3.1):** For $1 \le e < d$, negative normal twist $e - d < 0$ forces every positive-dimensional component $W \subseteq \mathrm{Sing}(D)$ into the ambient singular locus ($G_e \in I_W^{(2)}(e)$). Even though non-complete-intersection surfaces such as the Veronese $V = \nu_2(\mathbb{P}^2) \subset \mathbb{P}^5$ exhibit a strict Waldschmidt symbolic-square drop ($\det M \in I_V^{(2)}(3)$, ratio $3/2 < 2$), Zariski–Nagata differentiation pushes the surface-singular floor to **$e_{\mathrm{surf}}^{\mathrm{sing}}(\alpha_{\mathrm{SL}}) \ge d$** ($e \ge 6$ on $X_6$) for arbitrarily reducible supports, and mixed-partial rigidity on Fermat $X_d$ rules out $e = d$ for every ambient symbolic square $G_d \in I_Z^{(2)}(d)$ (forcing **$e \ge d + 1$**, i.e., **$e \ge 7$** on Fermat $X_6$).
3. **Curve-Singular No-Go & Exact Sharpness (Theorem 4.1 & Proposition 4.2):** Any divisor whose Tjurina scheme $W = \mathrm{Sing}(D)$ satisfies $\dim \mathrm{Bs}(H^0(X_d, I_W(\lfloor e/2 \rfloor))) < m$ supports zero primitive $(m,m)$-classes ($S(|D|) = \mathbb{Q} h^m$). Verified over exact $\mathbb{Q}$ on lines $L \subset \mathbb{P}^5$ (no-go for all $e \ge 2$) and plane conics $C \subset \Pi_C \subset \mathbb{P}^5$ ($\mathrm{Bs} = \Pi_C$ of dim $2$ at $e = 2, 3$, dropping sharply to $\mathrm{Bs} = C$ of dim $1$ at $e = 4$).

## Files

- `non_isolated_singular_divisors.tex` — LaTeX source (clean zero-warning build)
- `non_isolated_singular_divisors.pdf` — Typeset preprint
- `track7_verify_all.py` — Standalone Python 3 stdlib-only exact verification script
- `README.md` — This file

## Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 track7_verify_all.py
```

Exits with code `0` after verifying full-rank Stanley apolarity on Fermat $X_3, X_4, X_5, X_6$, the $e = 5$ polar-divisor Tjurina count on $X_6$, the Veronese symbolic-square Hilbert functions, mixed-partial rigidity for $d = 3..6$, and exact line/conic base-locus thresholds over $\mathbb{Q}$.
