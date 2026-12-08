# Formal Proof of Universal Measurability of the Rational-Time Small-Arc Event (`burdzy-percolation-dimension-planar-brownian-trace.R1.H1`)

**Date:** 2026-12-07
**Target:** `burdzy-percolation-dimension-planar-brownian-trace.R1.H1` (difficulty `85/100`; **measurability sub-lemma only — does not resolve Burdzy's Problem 3, as `R1.H2` remains open**)
**PR:** `#220439` (merged Dec. 8, 2026 AEST / Dec. 7 UTC)
**Status:** Verified single-file Lean 4 proof (`43.22 KiB`, `794 lines`, `6.00 s`, `0` errors, `0` warnings, `0` `sorry`, `tools/lint.py` `"ok": true`, axioms `[propext, Classical.choice, Quot.sound]`)

---

## 1. Problem Statement

Burdzy's percolation-dimension problem (Burdzy, Problem 3) asks whether the trace $X([0, 1])$ of planar Brownian motion almost surely contains Jordan arcs of Hausdorff dimension arbitrarily close to $1$. The reduction `burdzy-percolation-dimension-planar-brownian-trace.R1` reduces the almost-sure statement via dyadic independent increments to two subgoals, the first of which (`H1`) is a descriptive-set-theory measurability problem: for every probability measure $\mu$ on the rational-time path space $\mathrm{RationalTimes} \to \mathbb{R}^2$ and every $n \in \mathbb{N}$, the event
$$\mathrm{arcEvent}\!\left(1 + 2^{-n}\right) = \left\{ w : \mathrm{RationalTimes} \to \mathbb{R}^2 \;\middle|\; \exists \gamma \in C([0, 1], \mathbb{R}^2),\; \gamma \text{ injective},\; \mathrm{range}(\gamma) \subseteq \overline{\mathrm{range}(w)},\; \dim_{\mathrm{H}}(\mathrm{range}(\gamma)) \le 1 + 2^{-n} \right\}$$
is $\mu$-null-measurable (`NullMeasurableSet`).

---

## 2. Proof Architecture

We work in the product Polish space $X = (\mathrm{RationalTimes} \to \mathbb{R}^2) \times C([0, 1], \mathbb{R}^2)$, prove that the relation cutting out valid Jordan arcs of dimension $\le d$ is Borel (`MeasurableSet`) in $X$, project onto the first coordinate to obtain an analytic set (`AnalyticSet`), and establish Lusin–Choquet universal measurability (`ArcBorel.analyticSet_nullMeasurableSet`).

### 2.1 Borel Complexity of Hausdorff Dimension (`DimHBorel`)

For any $d \in [0, \infty]$ (`measurableSet_dimH_le`), we show that $\{\gamma \in C([0, 1], \mathbb{R}^2) \mid \dim_{\mathrm{H}}(\mathrm{range}(\gamma)) \le d\}$ is Borel:

1. **Rational exponent reduction:** For $d < \infty$, $\dim_{\mathrm{H}}(\mathrm{range}(\gamma)) \le d$ holds if and only if $\mu_{\mathrm{H}}^r(\mathrm{range}(\gamma)) = 0$ for every rational $r > d$.
2. **Compact rational-ball cover characterization (`hausdorffMeasure_eq_zero_iff_finset_qBall`):** Since $\mathrm{range}(\gamma)$ is compact, for any $r > 0$, $\mu_{\mathrm{H}}^r(\mathrm{range}(\gamma)) = 0$ holds if and only if for every $m \in \mathbb{N}$ there exists a finite set $F$ of open rational balls $B((c_x, c_y), \rho)$ ($c_x, c_y, \rho \in \mathbb{Q}$) with $0 < \rho < (m + 1)^{-1}$, $\sum_{b \in F} (2\rho)^r < (m + 1)^{-1}$, and $\mathrm{range}(\gamma) \subseteq \bigcup_{b \in F} B(b)$.
3. **Openness in $C([0, 1], \mathbb{R}^2)$ (`isOpen_range_subset`):** For any open $U \subseteq \mathbb{R}^2$, compactness of $\mathrm{range}(\gamma)$ yields a positive thickening inside $U$, so $\{\gamma \mid \mathrm{range}(\gamma) \subseteq U\}$ is open in the uniform topology. Taking countable intersections over $r \in \mathbb{Q}$, $m \in \mathbb{N}$ and countable unions over finite sets $F$ of rational balls shows $\{\gamma \mid \dim_{\mathrm{H}}(\mathrm{range}(\gamma)) \le d\}$ is a $G_\delta$ (hence Borel) set.

### 2.2 Borel Complexity of Injectivity, Closure Containment & Suslin Universal Measurability (`ArcBorel`)

1. **Injectivity (`measurableSet_injective`):** On compact $[0, 1]$, a continuous map $\gamma$ is injective if and only if for every $m \in \mathbb{N}$ there exists $k \in \mathbb{N}$ such that $\mathrm{dist}(\gamma(q_1), \gamma(q_2)) \ge (k + 1)^{-1}$ for all rational $q_1, q_2 \in [0, 1]$ with $|q_1 - q_2| \ge (m + 1)^{-1}$ (in fact, injectivity is a $G_\delta$ condition in $C([0, 1], \mathbb{R}^2)$, since $\{\gamma : \inf_{|s-t|\ge (m+1)^{-1}} \mathrm{dist}(\gamma(s), \gamma(t)) > 0\}$ is open for each $m$; the formal proof writes this explicitly as a countable intersection of countable unions of closed sets, which directly establishes Borel measurability).
2. **Closure containment (`measurableSet_range_subset_closure`):** By density of $\mathbb{Q} \cap [0, 1]$ and continuity of $\gamma$, $\mathrm{range}(\gamma) \subseteq \overline{\mathrm{range}(w)}$ holds if and only if for every $q \in \mathbb{Q} \cap [0, 1]$ and $m \in \mathbb{N}$ there exists $t \in \mathrm{RationalTimes}$ with $\mathrm{dist}(\gamma(q), w(t)) < (m + 1)^{-1}$, a $G_\delta$ (hence Borel) subset of $X$.
3. **Lusin–Choquet universal measurability (`nullMeasurableSet_arcEvent_of_dimH_measurable`):** Projecting the Borel intersection $B \subseteq X$ along the continuous map $\mathrm{Prod.fst}$ shows `arcEvent d` is an analytic set (`AnalyticSet`; Souslin, 1917). Formalizing the Lusin–Choquet capacity / inner-regularity argument for analytic images of $\mathbb{N}^{\mathbb{N}}$ (Lusin, 1917; Choquet, 1954; Kechris, 1995) yields `NullMeasurableSet (arcEvent d) μ` for every probability measure $\mu$. *(Prior Lean formalizations: Lean proofs that analytic sets are universally null-measurable already exist outside Mathlib in `LeanPool` (D. Gupta, May 2026) and `TauCeti`/`Econlib` (D. Lyng, Aug. 2026); ours is an independent single-file re-derivation required by the benchmark's single-file rule.)*

---

## 3. Verification Summary

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **File size:** `43.22 KiB` (`794 lines`)
- **Single-file compile:** `6.00 s`, `0` errors, `0` warnings, `0` `sorry`
- **Linter:** `tools/lint.py` returned `{"ok": true, "errors": []}`
- **Axioms:** `#print axioms OMA.solution` = `[propext, Classical.choice, Quot.sound]`

---

## References

- **Burdzy, K. (1990).** *Percolation dimension of fractals.* Journal of Mathematical Analysis and Applications, 145, 282–288; and *My favorite open problems*, Problem 3, `https://sites.math.washington.edu/~burdzy/open_mathjax.php`.
- **Choquet, G. (1954).** *Theory of capacities.* Annales de l'Institut Fourier, Tome 5, 131–295.
- **Kechris, A. S. (1995).** *Classical Descriptive Set Theory.* Graduate Texts in Mathematics, Vol. 156, Springer-Verlag, New York.
- **Lusin, N. (1917).** *Sur la classification de M. Baire.* Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences (Paris), 164, 91–94.
- **Souslin, M. (1917).** *Sur une définition des ensembles mesurables B sans nombres transfinis.* Comptes Rendus Hebdomadaires des Séances de l'Académie des Sciences (Paris), 164, 88–91.

---

*AI-Assistance Disclosure: This technical note and the accompanying Lean 4 formalization were developed with AI assistance and verified mechanically by the Lean 4 kernel (`v4.33.1`) using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).*
