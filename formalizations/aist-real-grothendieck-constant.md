# Formal Analytic Reduction of the Real Grothendieck Constant Bounds (`aist-real-grothendieck-constant`)

**Target problem:** `aist-real-grothendieck-constant` (Difficulty 92/100; **reduction only — does not prove `main`**, isolating finite certificates `H1` and `H2`)  
**Deliverable:** Verified Lean 4 reduction (`reductions/aist-real-grothendieck-constant.R2.lean`, `2,043` lines, PR `#219372`: `https://github.com/lefttosolve2/open-math-agents/pull/219372`, head `71babdb68e`, merged Dec. 7, 2026)  
**Verification status:** 0 errors, 0 warnings, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` (`127.2 KiB`, `13.2 s` build time, `tools/lint.py` `"ok": true`)

---

## 1. Problem Statement and Motivation

The real Grothendieck constant $K_G^{\mathbb{R}}$ is the smallest constant $K > 0$ such that for every $m, n, d \in \mathbb{N}$, every real matrix $A \in \mathbb{R}^{m \times n}$, and every choice of unit vectors $u_1, \dots, u_m, v_1, \dots, v_n \in \mathbb{S}^{d-1}$,
$$\left|\sum_{i,j} A_{ij} \langle u_i, v_j \rangle\right| \le K \max_{x \in \{-1, 1\}^m,\; y \in \{-1, 1\}^n} \left|\sum_{i,j} A_{ij} x_i y_j\right|.$$

The benchmark statement `OMA.S_aist_real_grothendieck_constant.main` asks for the two-sided bound pinning down the hundredths digit of $K_G^{\mathbb{R}}$:
$$1.773 \le K_G^{\mathbb{R}} < 1.77987164 = \frac{44496791}{25000000}.$$

Historically, Grothendieck (1953) proved $K_G^{\mathbb{R}} < \infty$, Krivine (1979) proved $K_G^{\mathbb{R}} \le \frac{\pi}{2 \ln(1 + \sqrt{2})} \approx 1.78221$, and Braverman, Makarychev, Makarychev, and Naor (2011/2013) refuted Krivine's conjecture by showing $K_G^{\mathbb{R}} < \frac{\pi}{2 \ln(1 + \sqrt{2})} - \varepsilon_0$ via two-dimensional Gaussian rounding. In 2026, following Saha, Li, Xue, Chaudhuri, Klivans, Kothari, and Meka (`arXiv:2608.11158`), Steven Heilman, Chris Jones, and Giulio Malavolta (`arXiv:2610.10477`, proving both $1.773 \le K_G^{\mathbb{R}} \le 1.7799$ via primal/dual Hermite projection games) pinned down the hundredths digit, and Bo Peng (`arXiv:2609.20074` for $K_G^{\mathbb{R}} \le 1.7813$, followed by `arXiv:2610.24417` for the certified interval-arithmetic realization of Junyu Ren's five-variable sign function, giving $K_G^{\mathbb{R}} < 1.77987164$) sharpened the upper bound in the sixth decimal place. (Related partial Lean formalization work for BMMN-type bounds with oracle axioms also appears in Saha et al., `arXiv:2611.10961`.)

## 2. Reduction Architecture (`H1 → H2 → main`)

Rather than leaving the entire functional-analytic and Gaussian-measure machinery entangled with large-scale numerical quadrature (and improving on the earlier reduction `R1` by `@IvanWest33` by shaping `H1`/`H2` directly after the source papers' certificates), our reduction `R2` factors `main` into **two self-contained quantitative hypotheses (`H1` and `H2`)** and formalizes the standard rounding and discretization transfers (Peng Prop. 3.1; HJM Thm. 4.1's discretization step) `H1 → H2 → main` in Lean 4 + Mathlib:

### 2.1 Upper-Bound Transfer (`H1 → K_G^{\mathbb{R}} < 44496791 / 25000000`)

- **Hypothesis `H1`** asks for a measurable sign function $f : \mathbb{R} \times \mathbb{R}^4 \to \{-1, 1\}$, a polynomial contraction $p(t) = \sum_{k=1}^D p_k t^k$ with $\sum |p_k| \le 1$, and a summable power-series expansion of the 5-variable correlated Gaussian kernel
  $$\mathbb{E}\!\left[f(W, X)\, f\!\left(p(t) W + \sqrt{1 - p(t)^2}\, W',\; -t X + \sqrt{1 - t^2}\, X'\right)\right] = \frac{2}{\pi} \sum_{n \ge 1} c_n t^n$$
  for all $|t| \le 1$, satisfying $c_1 - \sum_{n \ge 2} |c_n| > 0$ and $\frac{\pi}{2(c_1 - \sum_{n \ge 2} |c_n|)} < \frac{44496791}{25000000}$.
- **Formalized analytic bridge:**
  1. **Isometric embedding** of arbitrary $m + n$ unit vectors into $\mathbb{R}^{m+n}$ via Gram-matrix factorization.
  2. **Tensor-power Schur-product lifting** of the polynomial contraction $p(t)$ and the negated 4-fold copy $(-t, -t, -t, -t)$ to build positive-semidefinite Gram matrices encoding the Gaussian covariance structure.
  3. **Grothendieck–Krivine–Ren–Peng sign-rounding transfer** via Fubini's theorem on product Gaussian measures, converting the power-series dominance $c_1 > \sum_{n \ge 2} |c_n|$ directly into the global matrix inequality with constant $\frac{\pi}{2(c_1 - \sum_{n \ge 2} |c_n|)}$.

### 2.2 Lower-Bound Transfer (`H2 → K_G^{\mathbb{R}} ≥ 1.773`)

- **Hypothesis `H2`** asks for a degree-$M$ Hermite polynomial kernel $q : \mathbb{N} \to \mathbb{R}$ ($q_1 = 1$) and dual value $v_* > 0$ with $1/v_* \ge 1.773$ such that **universally across every Gaussian dimension $n \ge 1$ and every pair of measurable bounded functions $f, g : \mathbb{R}^n \to [-1, 1]$**,
  $$\left|\sum_{m=0}^M q_m \sum_{|\alpha| = m} \widehat{f}(\alpha)\, \widehat{g}(\alpha)\right| \le v_*,$$
  where $\widehat{f}(\alpha) = \int_{\mathbb{R}^n} f(x) \prod_{r=1}^n \frac{H_{\alpha_r}(x_r)}{\sqrt{\alpha_r!}}\, d\gamma_n(x)$ are the normalized probabilists' Hermite coefficients. In Heilman–Jones–Malavolta (`arXiv:2610.10477`), this dimension-independent bound is resolved via Proposition B.2's reduction to a 44-dimensional optimization problem followed by finite numerical certification, making Proposition B.2 the natural next formalization target for discharging `H2`.
- **Formalized analytic bridge:**
  1. **1D and $n$-dimensional Hermite orthogonality & Bessel inequality:** Formalized in Lean 4 using `Polynomial.hermite` and `ProbabilityTheory.gaussianReal 0 1`, proving $L^2(\gamma_1)$ orthogonality (`integral_hermiteR_mul`, l.830), the multivariate Bessel inequality (`bessel_hermite_aux`, l.1176), isometric embedding (`exists_isometric_embed`, l.56), tensor-power inner products (l.114), and the unit-vector SDP estimate (`sdp_unitVec_ge_aux`, l.1319) for arbitrary $n \ge 1$.
  2. **Gaussian-to-discrete matrix transfer:** Discretizing the Gaussian projection game on $\mathbb{R}^n$ via finite-support approximations of the Hermite eigenfunctions, proving that any matrix $A$ witnessing the dual bound $v_*$ forces $K_G^{\mathbb{R}} \ge 1/v_* \ge 1.773$.

## 3. Why a Reduction (Computational Feasibility Audit)

A quantitative audit of the numerical certification step in Peng (`arXiv:2610.24417`) and Heilman–Jones–Malavolta (`arXiv:2610.10477`) clarifies why pure-kernel `decide` in a single-file Lean 4 proof (without `native_decide`, under a 30-minute CI budget) is not directly suited to the raw quadrature step:
- A naive 5-dimensional grid with 640 subdivisions per axis has $640^5 \approx 1.07 \times 10^{14}$ cells, completely intractable inside a proof kernel.
- Peng's actual Fourier certificate (`arXiv:2610.24417`) avoids a naive 5D grid by separating the power series into a finite odd-index coefficient head $A = c_1 - \sum_{n=3,\text{ odd}}^{403} |c_n| > 0.88263349$ ($c_{2k} = 0$ by odd symmetry) and an analytic tail bound $B = \sum_{n > 403,\text{ odd}} |c_n| < 0.0001$, yielding $\Gamma = A - B > 0.88253349$ and $\frac{\pi}{2\Gamma} < 1.7798716362 < 1.77987164$ with a razor-thin margin of $3.86 \times 10^{-9}$.
- Discharging `H1` at this $10^{-9}$ precision is therefore best attacked via an externally generated rational interval certificate verified inside Lean, while discharging `H2` pairs a formalization of Proposition B.2 of `arXiv:2610.10477` (reducing all dimensions $n \ge 1$ to a fixed 44-dimensional problem) with finite interval certification.

Isolating the measure-theoretic, functional-analytic, and Hermite/Mehler reduction in `aist-real-grothendieck-constant.R2.lean` formalizes the analytic transfer, leaving the two finite certificates `H1` and `H2` as open formal targets.

## 4. Verification Summary

- **File:** `reductions/aist-real-grothendieck-constant.R2.lean` (`127.2 KiB`)
- **Compilation:** Lean 4.33.1 + Mathlib, `13.22 s`, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`
- **Axioms:** `#print axioms` verified strictly `[propext, Classical.choice, Quot.sound]`
- **Linter:** `tools/lint.py` passed with `"ok": true` (no forbidden `def`/`structure`/`instance` declarations outside `H1`, `H2`, and `main`)

## 5. References

1. A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*, Boletim da Sociedade de Matemática de São Paulo **8** (1953), 1–79.
2. J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*, Advances in Mathematics **31**(1) (1979), 16–30. DOI: `10.1016/0001-8708(79)90017-3`.
3. M. Braverman, K. Makarychev, Y. Makarychev, and A. Naor, *The Grothendieck constant is strictly smaller than Krivine's bound*, Forum of Mathematics, Pi **1** (2013), e4 (preprint `arXiv:1103.6161`, 2011).
4. R. Saha, A. Li, A. Xue, S. Chaudhuri, A. Klivans, P. Kothari, and R. Meka, *New lower and upper bounds for the Grothendieck constant*, `arXiv:2608.11158` (August 2026); see also R. Saha et al., *Improving Analytic Constants via Interpretable AI-Guided Lean Proof Refinement*, `arXiv:2611.10961` (November 2026).
5. J. Ren, *A real Grothendieck upper bound from a five-variable sign function*, note and code (`7pocheR/grothendieck_constants`, September 2026).
6. B. Peng, *A computer-assisted upper bound of 1.7813 for the real Grothendieck constant*, `arXiv:2609.20074` (September 2026).
7. S. Heilman, C. Jones, and G. Malavolta, *Primal/Dual Method for the Grothendieck Constant*, `arXiv:2610.10477` (October 2026).
8. B. Peng, *Certified Fourier rounding for the real Grothendieck inequality*, `arXiv:2610.24417` (October 2026).

---

*AI-assistance disclosure: This formalization and technical note were developed with the assistance of AI coding and mathematical reasoning agents (Google Antigravity), with all Lean 4 proofs machine-checked by the Lean 4.33.1 kernel against standard axioms.*
