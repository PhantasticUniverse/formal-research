# A Semialgebraic Interval-Projection Lemma in a Reduction of Smale's 6th Problem (`wpc-smale-6-central-configurations.R2.H1.R1.H2`)

**Date:** 2026-12-07
**Target:** `wpc-smale-6-central-configurations.R2.H1.R1.H2` (reduction step; difficulty `88/100`; **does not establish finiteness of central configurations for any $n$** — the open finiteness content sits in sibling `R2.H2`, and `H2` itself is a direct corollary of Tarski–Seidenberg in which mass positivity and edge distinctness are unused)
**PR:** `#220359` (merged Dec. 8, 2026 AEST)
**Status:** Verified single-file Lean 4 proof (`165.47 KiB`, `3,085` lines, `11.33 s`, `5.88 GB` peak RSS, `0` errors, `0` warnings, `0` `sorry`, `tools/lint.py` `"ok": true`, axioms `[propext, Classical.choice, Quot.sound]`)

---

## 1. Problem Statement

Smale's 6th problem (Smale, 1998) asks whether the number of planar central configurations (relative equilibria) in the Newtonian $n$-body problem is finite up to similarity (translation, rotation, and positive scaling; and optionally reflection) for every choice of positive masses $m_1, \dots, m_n > 0$. The reduction chain `wpc-smale-6-central-configurations.R2.H1.R1` isolates a core real-algebraic-geometry lemma (`H2`): for every $n \ge 3$, positive unit-sum masses $m : \mathrm{Fin}\, n \to \mathbb{R}$ ($\sum_k m_k = 1$), and distinct ordered edges $x < y$, $i < j$ with $(i, j) \ne (x, y)$, if the set of normalized pairwise distance ratios
$$S = \left\{ \frac{\|q_i - q_j\|}{\|q_x - q_y\|} \;\middle|\; q : \mathrm{Fin}\, n \to \mathbb{C},\; \mathrm{IsCentralConfiguration}\, m\, q \right\}$$
is infinite, then $S$ contains a nonempty open interval $(l, r) \subseteq S$.

---

## 2. Proof Architecture

The proof is completely self-contained, combining an independent single-file Lean 4 formalization of **Tarski–Seidenberg quantifier elimination over $\mathbb{R}$** via the Cohen–Hörmander sign-table method (`TarskiSeidenberg`) with an explicit polynomial lifting of the planar $n$-body central-configuration equations (`CentralConfigSemialg`). *(Prior formalizations: Tarski–Seidenberg / real quantifier elimination has been formalized before in Coq by Cohen & Mahboubi (2012), in HOL Light using the same Cohen–Hörmander algorithm by McLaughlin & Harrison (2005), in Isabelle/HOL by Kosaian, Tan & Platzer (2022), and in Lean 4 via CAD in `TauCeti` (Oct.–Nov. 2026). For Smale's 6th problem itself, finiteness was proved for $n = 4$ by Hampton & Moeckel (2006) and for generic $n = 5$ by Albouy & Kaloshin (2012), with recent 2026 preprints addressing $n = 5, 6$.)*

### 2.1 Semialgebraic Sets & 1D Interval Dichotomy (`TarskiSeidenberg`)

Rather than building syntactic first-order formula ASTs, we define a subset $A \subseteq \mathbb{R}^k$ to be semialgebraic (`Semialgebraic k A`) directly by the existence of a finite list of multivariate polynomials $L \subset \mathbb{R}[x_1, \dots, x_k]$ whose sign vector $(\mathrm{sgn}(p(a)))_{p \in L}$ determines membership in $A$:
$$\forall a, b \in \mathbb{R}^k,\; \left(\forall p \in L,\; \mathrm{sgn}(p(a)) = \mathrm{sgn}(p(b))\right) \implies (a \in A \iff b \in A).$$

1. **1D Interval Dichotomy (`semialgebraic_1d_interval_of_infinite`):** For $k = 1$, let $R \subset \mathbb{R}$ be the finite set of real roots of all nonzero $p \in L$. If $S$ is infinite, $S \setminus R$ is nonempty; choosing $t_0 \in S \setminus R$ and an open ball $(t_0 - \varepsilon/2, t_0 + \varepsilon/2) \subseteq \mathbb{R} \setminus R$, the intermediate value theorem forces every $p \in L$ to have constant sign on $(t_0 - \varepsilon/2, t_0 + \varepsilon/2)$, hence $(t_0 - \varepsilon/2, t_0 + \varepsilon/2) \subseteq S$.
2. **Univariate Sign Tables (`signTable`, `restrictSignTable`, `extendSignTable`):** For any finite list $P \subset \mathbb{R}[X]$, we order its real roots $r_0 < \dots < r_{m-1}$, interleave them with sample points $(r_0 - 1, r_0, (r_0+r_1)/2, \dots, r_{m-1}+1)$, and record the full ordered sign table `signTable P`. Two purely combinatorial operators—`restrictSignTable` (projecting `signTable (A ++ B)` to `signTable A`) and `extendSignTable` (reconstructing `signTable (f :: (Q ++ [f']))` from `signTable (Q ++ [f'])` and the signs of $f$ at the roots of $Q \cup \{f'\}$ via Rolle's theorem and IVT in `signTable_cons_eq_extend`)—isolate all real-analytic reasoning cleanly.
3. **Pseudo-Remainder & Static-Profile Hörmander Induction (`pseudoRem`, `hormander_profile`, `hormander_signTable`):** Viewing $\mathbb{R}[x_1, \dots, x_k, t]$ as $(\mathbb{R}[x_1, \dots, x_k])[t]$ (`splitLastVar`), we fix the finite degree profile of a list $L$ and induct well-foundedly on the lexicographic pair $(\max \deg L, \mathrm{count}(\max \deg L))$ using pseudo-remainders `pseudoRem` (eliminating division by leading coefficients). Unioning over all finitely many degree profiles yields `hormander_signTable`, and hence 1-variable projection (`Semialgebraic.exists_proj`) and $m$-variable projection (`Semialgebraic.exists_proj_many`), establishing the Tarski–Seidenberg theorem (Tarski, 1951; Seidenberg, 1954; Cohen, 1969; Hörmander, 1983; Bochnak–Coste–Roy, 1998).

### 2.2 Polynomial Lifting of Planar Central Configurations (`CentralConfigSemialg`)

Given $n \ge 3$ and unit-sum positive masses $m$, we introduce auxiliary real variables
$$v = (q_x, q_y, \lambda, d, u) \in \mathbb{R}^{2n + 1 + 2n^2}$$
representing the real and imaginary coordinates of $q : \mathrm{Fin}\, n \to \mathbb{C}$, the Lagrange multiplier $\lambda \in \mathbb{R}$, the pairwise distances $d_{ab} = \|q_a - q_b\| > 0$ ($a \ne b$), and the inverse cubes $u_{ab} = d_{ab}^{-3}$ ($a \ne b$). The lifted locus `LiftSet m x y i j` is cut out by finitely many polynomial equalities and strict inequalities:
- $d_{ab} > 0$, $d_{ab}^2 - ((q_{x,a} - q_{x,b})^2 + (q_{y,a} - q_{y,b})^2) = 0$, and $u_{ab} d_{ab}^3 - 1 = 0$ for all $a \ne b$;
- the real and imaginary parts of $\sum_{b \ne a} m_b u_{ab} (q_b - q_a) - \lambda (q_a - \sum_k m_k q_k) = 0$ for all $a \in \mathrm{Fin}\, n$;
- $t \cdot d_{xy} - d_{ij} = 0$.

Proving `mem_ratioSet_iff_exists_lift` and `liftSet_sign_determined`, projecting out the $2n + 1 + 2n^2$ existential variables via `Semialgebraic.exists_proj_many`, and applying `semialgebraic_1d_interval_of_infinite` yields the open interval $(l, r) \subseteq S$.

---

## 3. Verification Summary

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **File size:** `165.47 KiB` (well below the `512 KiB` limit)
- **Single-file compile:** `11.33 s`, `5.88 GB` peak RSS (`1.27 GB` footprint), `0` errors, `0` warnings, `0` `sorry`
- **Linter:** `tools/lint.py` returned `{"ok": true, "errors": []}`
- **Axioms:** `#print axioms OMA.solution` = `[propext, Classical.choice, Quot.sound]`

---

## References

- **Albouy, A., & Kaloshin, V. (2012).** *Finiteness of central configurations of five bodies in the plane.* Annals of Mathematics, 176(1), 535–588. DOI: `10.4007/annals.2012.176.1.10`.
- **Basu, S., Pollack, R., & Roy, M.-F. (2006).** *Algorithms in Real Algebraic Geometry* (2nd ed.). Algorithms and Computation in Mathematics, Vol. 10, Springer-Verlag, Berlin. DOI: `10.1007/3-540-33099-2`.
- **Bochnak, J., Coste, M., & Roy, M.-F. (1998).** *Real Algebraic Geometry.* Ergebnisse der Mathematik und ihrer Grenzgebiete, 3. Folge, Vol. 36, Springer-Verlag, Berlin.
- **Cohen, C., & Mahboubi, A. (2012).** *Formal proofs in real algebraic geometry: from ordered fields to quantifier elimination.* Logical Methods in Computer Science, 8(1), article 2. DOI: `10.2168/LMCS-8(1:2)2012`.
- **Cohen, P. J. (1969).** *Decision procedures for real and $p$-adic fields.* Communications on Pure and Applied Mathematics, 22(2), 131–151. DOI: `10.1002/cpa.3160220202`.
- **Hampton, M., & Moeckel, R. (2006).** *Finiteness of relative equilibria of the four-body problem.* Inventiones Mathematicae, 163(2), 289–312. DOI: `10.1007/s00222-005-0461-0`.
- **Hörmander, L. (1983).** *The Analysis of Linear Partial Differential Operators II: Differential Operators with Constant Coefficients.* Grundlehren der mathematischen Wissenschaften, Vol. 257, Springer-Verlag, Berlin (Appendix A).
- **Kosaian, K., Tan, Y. K., & Platzer, A. (2022).** *A First Complete Algorithm for Real Quantifier Elimination in Isabelle/HOL.* Archive of Formal Proofs.
- **McLaughlin, S., & Harrison, J. (2005).** *A proof-producing decision procedure for real arithmetic.* CADE-20, LNCS 3632, 295–314. DOI: `10.1007/11532231_22`.
- **Seidenberg, A. (1954).** *A new decision method for elementary algebra.* Annals of Mathematics (Second Series), 60(2), 365–374.
- **Smale, S. (1998).** *Mathematical problems for the next century.* The Mathematical Intelligencer, 20(2), 7–15.
- **Tarski, A. (1951).** *A Decision Method for Elementary Algebra and Geometry* (2nd rev. ed., prepared for publication with the assistance of J. C. C. McKinsey). University of California Press, Berkeley and Los Angeles.

---

*AI-Assistance Disclosure: This technical note and the accompanying Lean 4 formalization were developed with AI assistance and verified mechanically by the Lean 4 kernel (`v4.33.1`) using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).*
