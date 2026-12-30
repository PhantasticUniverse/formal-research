# Hodge Conjecture Research & Machine-Checked Formalizations

**Author:** Xavier Butler  
**Last Updated:** December 30, 2026

This directory collects our Hodge Conjecture work in one place for collaborators: our open-research preprints and exact symbolic verifiers on the algebraic-cycle frontier alongside direct links to our machine-checked Lean 4 closes on `lefttosolve2/open-math-agents` (`wp-hodge-conjecture`).

---

## 1. Research Preprints & Exact Verifiers

### [`markman-weil-n45-frontier/`](markman-weil-n45-frontier/) — *The Markman–Weil Frontier for Abelian Varieties of Dimension $n \ge 4$*
- **PDF Preprint (15 pages):** [`markman-weil-n45-frontier/paper/markman_weil_n45_frontier.pdf`](markman-weil-n45-frontier/paper/markman_weil_n45_frontier.pdf)
- **LaTeX Source:** [`markman-weil-n45-frontier/paper/markman_weil_n45_frontier.tex`](markman-weil-n45-frontier/paper/markman_weil_n45_frontier.tex)
- **Exact Python 3 Stdlib Verifier:** [`markman-weil-n45-frontier/verify_all_phases.py`](markman-weil-n45-frontier/verify_all_phases.py) (`PYTHONDONTWRITEBYTECODE=1 python3 markman-weil-n45-frontier/verify_all_phases.py` — exits `0`, zero external dependencies)
- **Summary of Main Results:**
  1. **Index-2 reflection barrier:** Realizes the density-$1/2$ reflection obstruction on $Q_4$ and on Weil abelian $2n$-folds ($S^\pm U(2n)$) surviving all partial diagonals.
  2. **Universal $n = 4$ Hochschild–semiregularity no-go & $n = 5$ parity escape hatch:** Proves $\dim \mathrm{Ext}^2(F, F)^G \ge 15 > 12$ universally for $K$-secant objects at $n = 4$ (blocking Markman `arXiv:2502.03415` Lemma 8.3.4), and shows skipping to split-discriminant ($-1$) Weil tenfolds ($n = 5$) gives $\chi(F, F) = 0$ identically while degenerating via Schoen to **both** all general-discriminant Weil sixfolds and all Weil eightfolds.
  3. **Classical bundle atlas & ideal-sheaf obstructions:** Proves the Orbit-Ratio Obstruction for ideal sheaves at $n = 5$, the universal rank-2 vector bundle secant identity $\mathrm{ch}(F) = 2\cos(\sqrt{d}\,\Theta)$ in every dimension $n \ge 2$, and a universal no-go across semihomogeneous, Verlinde, Ulrich (exact ratio $u_0 u_4 / u_2^2 = 3(5n+7)/(5n+5)$), syzygy, Ottaviani spinor, and smooth-divisor Fourier–Mukai bundles at $n \ge 4$.
  4. **Schottky–Semiregularity Obstruction & Uniqueness of $n = 5$:** Proves any semiregular $K$-secant object must deform over an open ball in the full Siegel space $\mathcal{A}_n$ — ruling out all Jacobian $W_k$-sheaves for $n \ge 4$ and isolating **$n = 5$ as the unique dimension $\ge 4$** where both $\chi(F, F) = 0$ and Donagi–Smith's Prym map $\mathcal{P}_6 : \mathcal{R}_6 \to \mathcal{A}_5$ is dominant (degree 27).
  5. **First $\mathcal{A}_5$-universal zero-excess $\mathbb{Q}(\sqrt{-7})$-secant Prym sheaf & curve-normal obstruction:** Constructs $F = e_* I_{V^2_p \sqcup C'_1 \sqcup C'_2/\Xi}(\Theta/2)$ using two distinct Donagi–Smith Prym representations over any general $(X^5, \Xi) \in \mathcal{A}_5$ (exact Chern character $\beta_5(7/4)$, zero point excess), and proves a sharp curve-normal obstruction ($\dim\ker(\sigma_{F_m}|_{\mathrm{Ext}^2_G}) \ge 22m - 10 \ge 12$).
  6. **Mandatory Codimension-1 Fourier–Mukai Jump-Divisor Theorem:** Isolates a curve-free, $\mathcal{A}_5$-deformable rank-2 bundle $F$ on $(X^5, \Theta)$ with $c_1 = 0, c_2 = d\Theta^2$ ($d \in \mathbb{Z}_{>0}$) or $c_1 = \Theta, c_2 = k\Theta^2$ ($d_{\mathrm{eff}} = (4k-1)/4$) as the sole surviving candidate, and proves any slope-stable rank-2 bundle must carry ample jump divisors $D_F \ge d^2\Theta$ and $D_{\mathrm{ext}} \ge 16d^2\Theta$ (never $\mathrm{IT}_i$ or $\mathrm{GV}_0$), alongside Schwarzenberger integrality and spectral-cover Lefschetz obstructions.

*(Additional Hodge research tracks — including Kuznetsov components, Bridgeland stability, and the $\mathrm{SO}(N)$ determinant line on marked hypersurfaces — will be added to this directory as they are verified.)*

---

## 2. Machine-Checked Lean 4 Closes on `wp-hodge-conjecture`

All 8 formalizations below are verified in Lean 4 + Mathlib with standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`, and green upstream CI on `lefttosolve2/open-math-agents`:

| Upstream PR | OMA Node (`wp-hodge-conjecture.*`) | Mathematical Result | CI Status |
| :--- | :--- | :--- | :--- |
| [#408586](https://github.com/lefttosolve2/open-math-agents/pull/408586) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2` | Countable rational singular cohomology representatives for smooth projective varieties | Green |
| [#408771](https://github.com/lefttosolve2/open-math-agents/pull/408771) | `R3.H2.R1.H3.R1.H1.R1.H3.R2.H1` | Uniform rescaled homogeneous polynomial basis, Lipschitz bound, and rank-nullity | Green |
| [#408772](https://github.com/lefttosolve2/open-math-agents/pull/408772) | `R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` | Constructive uniform one-scale discrete Cauchy–Riemann interpolation | Green |
| [#408839](https://github.com/lefttosolve2/open-math-agents/pull/408839) | `R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2` | Finite complex rank of simultaneous closed-cochain evaluations | Green |
| [#409079](https://github.com/lefttosolve2/open-math-agents/pull/409079) | `R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2` | Tubular neighborhood retraction for smooth projective varieties | Green |
| [#409217](https://github.com/lefttosolve2/open-math-agents/pull/409217) | `R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3` | Finite Betti numbers / finite-dimensional rational singular homology of smooth projective varieties | Green |
| [#409392](https://github.com/lefttosolve2/open-math-agents/pull/409392) | `R1.H3.R1.H2.R3.H1.R1.H2` | Relative de Rham separation for smooth projective pairs `(X, Y)` via recursive Bott–Tu Čech–de Rham double complex | Green |
| [#409461](https://github.com/lefttosolve2/open-math-agents/pull/409461) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H1` | Uniform finite rational homology generators modulo boundaries for hyperplane-section algebraic `p`-cycles | Green |

---

## AI Assistance Disclosure

These preprints, verification scripts, and Lean 4 formalizations were produced with AI research assistance and independently audited via deterministic symbolic replay and Lean 4 kernel checking.
