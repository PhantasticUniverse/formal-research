# Nodal Discriminant Degenerations, Sernesi Self-Duality, and Catalecticant Obstructions to Generalized Thomas Hyperplane Sections

**Author:** Xavier Butler (with AI research assistance)  
**Date:** December 30, 2026

## Overview

This companion research package establishes two complementary obstructions for nodal and isolated-singularity approaches to the rational Hodge conjecture on smooth even-dimensional projective hypersurfaces $X_d = V(F_d) \subset \mathbb{P}^{2m+1}$ ($m \ge 2$, $d \ge 3$):

1. **Wall A — Nodal Discriminant Anti-Prolongation (Theorem 2.1 & Proposition 2.2):** Using Sernesi's self-duality of the Jacobian deficiency module $N_{G_0} = I_\Sigma / J_{G_0} = H^0_{\mathfrak{m}}(R_{G_0})$, degenerating $X_t$ to any $\delta$-nodal hypersurface $X_0 \in \Delta$ strictly *weakens* the apolar multiplication map $M_p$ for every monodromy-invariant Hodge class at $p \ge p_{\mathrm{vb}}(\Sigma_0)$ (dropping rank by $h_\Sigma(s_m - p)$ for $p \le s_m$ and collapsing $M_p(0) \equiv 0$ identically for all $p \ge s_m$). Explicitly verified over exact $\mathbb{Q}$ on a $1$-nodal quartic fourfold and its smoothing both carrying a smooth degree-$8$ K3 surface $\mathrm{CI}(2,2,2)$ missing the node (`rank M_5`: `6 -> 5`, `rank M_6`: `1 -> 0`, flat limit dimension stays constant at `120`).
2. **Wall B — Universal Catalecticant Bound & Active-Node Cayley–Bacharach (Theorem 3.1):** Any supporting divisor $D = X_d \cap V(G_e)$ ($e \ge 1$) with arbitrary isolated singularities (Tjurina scheme $Z$, total Tjurina length $\tau(D)$) satisfies $I_Z(k) \subseteq I_{\mathrm{ap}}(\Sigma_\alpha)_k$ and $\tau(D) \ge h_Z(k) \ge \mathrm{rank}\,M_k(\Sigma_\alpha)$ for all $0 \le k \le s_m$, together with active-node Cayley–Bacharach conditions in degree $\max(d + me, md + e) - 2m - 2$ when $D$ is nodal.
3. **Unconditional Impossibility of $e = 1$ Generalized Thomas Hyperplane Sections (Theorem 4.1):**
   - On Fermat $X_4 \subset \mathbb{P}^5$, the explicit $\mathbb{Q}$-defined effective algebraic $2$-cycle $Z_*$ (weighted sum of $7$ Galois orbits of $4$ planes, degree $168$) achieves exact $\mathbb{Q}$-rank $\mathrm{rank}\,M_3(\Sigma_{Z_*}) = 50 > 45 = \mathrm{Ar}_4(4)$, unconditionally ruling out support on any nodal hyperplane section $X_4 \cap H$.
   - On Fermat $X_6$ (`426 > 320`) and $X_7$ (`756 > 651`), Shioda-algebraic rational Hodge classes attain full middle catalecticant rank strictly exceeding $\mathrm{Ar}_4(d)$.
   - By Stanley's strong Lefschetz theorem, maximal catalecticant rank grows as $c_{2m} d^{2m+1}$ ($c_4 = 79/1280$, $c_6 = 1/42$, $c_8 = 87817/9289728$), overtaking Varchenko's nodal bound $\mathrm{Ar}_{2m}(d) = O(d^{2m})$ at $d = 4$ ($2m=4$), $d = 12$ ($2m=6$), $d = 34$ ($2m=8$), and overtaking Bézout's arbitrary isolated-singularity bound $(d-1)^{2m}$ at $d = 12$ ($2m=4$: `14748 > 14641`) and $d = 37$ ($2m=6$: `2224952820 > 2176782336`).

## Files

- `nodal_discriminant_catalecticant.tex` — LaTeX source (clean zero-warning build)
- `nodal_discriminant_catalecticant.pdf` — Typeset preprint
- `track5_verify_all.py` — Standalone Python 3 stdlib-only exact verification script
- `README.md` — This file

## Verification

```bash
PYTHONDONTWRITEBYTECODE=1 python3 track5_verify_all.py
```

Exits with code `0` after verifying all exact rational identities, Jacobian-ring ranks, Galois-orbit factorizations over $\mathbb{Q}[z]/(z^4+1)$, Irwin–Hall constants, and all-dimension crossover tables.
