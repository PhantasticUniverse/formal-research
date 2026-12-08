# Sharp Dimensional Threshold for Inferring an Error Channel's Choi Spectrum from Scrambled Conditional States (C19)

Complete analytic resolution, standalone exact symbolic verifier, and partial Lean 4 formalization (selected algebraic identities, the rank-4 symmetrized Mellin collision, strict purity inequalities, and collision-polynomial root-existence results) for **Open Quantum Problem C19** (*Inferring an error channel's Choi spectrum from scrambled conditional states*, Yu & Kos, `arXiv:2610.31580v1`).

---

## Main Result

Let $\lambda = (\lambda_1, \dots, \lambda_r)$ ($\lambda_j > 0$, $\sum_j \lambda_j = 1$) be the positive eigenvalues, with multiplicity, of a normalized error-channel Choi state $M$, and let $\mathcal{B}_D(\lambda)$ denote the Born-weighted normalized complex Wishart law of $X = W / \operatorname{Tr}(W)$ with $W = G\,\mathrm{diag}(\lambda)\,G^\dagger / D$ ($G_{aj} \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, 1)$), weighted by $\operatorname{Tr}(W)$.

1. **$D = 1$:** $\mathcal{B}_1(\lambda) = \delta_1$ is independent of $\lambda$.
2. **$D \ge 3$ (all ranks $r \ge 1$):** $\lambda \mapsto \mathcal{B}_D(\lambda)$ is **globally injective** across all unknown finite ranks.
   - **Universal 3-expectation Choi purity formula** (uniform over all $D \ge 3$ and $r \ge 1$):
     $$\sum_{j=1}^r \lambda_j^2 = \frac{\mathbb{E}_{\mathrm{Born}}\!\left[\frac{X_{11}^2}{\sqrt{X_{22}X_{33}}}\right] \cdot \mathbb{E}_{\mathrm{Born}}\!\left[\sqrt{X_{11}X_{22}}\right]}{\left(\mathbb{E}_{\mathrm{Born}}\!\left[X_{11}\sqrt{\frac{X_{22}}{X_{33}}}\right]\right)^2} - 1.$$
   - **Optimal bounded finite-expectation inversion:** For any rank bound $R \ge 2$, **exactly $N_{\min} = R - 1$ bounded scalar expectations** (**3** for any single-qubit channel, with zero negative powers) are both sufficient and necessary (by Brouwer's invariance of domain) to uniquely determine $\lambda$.
   - **Algebraic symmetric-polynomial inversion ($D \ge R + 1$):** Explicit radical-free 4-expectation formulas recover $h_2(\lambda), \dots, h_R(\lambda)$.
3. **$D = 2$ (one retained qubit):** $\mathcal{B}_2(\lambda)$ determines the exact Choi rank $r$ and the symmetrized Mellin exponential polynomial $G_\lambda(s) = H_\lambda(s) H_\lambda(1 - s)$ (fixed by $(R - 1)^2$ bounded expectations on $\operatorname{Spec}_{\le R}$, i.e., **9** for a single-qubit channel). The map is **injective for $r \le 3$** and **non-injective at every rank $r \ge 4$**.
   - **Unique single-qubit collision ($r \le 4$):** Precisely one unordered pair of distinct spectra generates the same law $\mathcal{B}_2(\lambda_A) = \mathcal{B}_2(\lambda_B)$, namely $\lambda_A = \operatorname{norm}(1, q_4, q_4^2, q_4^4)$ and $\lambda_B = \operatorname{norm}(1, q_4, q_4^3, q_4^4)$ where $q_4 > 1$ solves $q^6 = q^2 + q + 1$ ($q_4 \approx 1.249851588864255$). Both are realized by single-qubit Pauli channels and have strictly different Choi purities ($0.280304000 > 0.279420375$).
   - **Joint-error tensor-product obstruction ($r = 6$):** Non-injectivity persists for tensor products of two local single-qubit Pauli channels at $q_6 > 1$ solving $q^8 = q^2 + 1$ ($q_6 \approx 1.104872881650084$): $\operatorname{norm}(1, q_6, q_6^2) \otimes \operatorname{norm}(1, q_6^4)$ and $\operatorname{norm}(1, q_6^2, q_6^5) \otimes \operatorname{norm}(1, q_6)$ induce identical Born-weighted qubit ensembles with strictly different joint Choi purities ($0.174270541 < 0.174319237$).

---

## Contents

| Path | Description |
| :--- | :--- |
| [`paper/c19_choi_spectrum_inference.pdf`](paper/c19_choi_spectrum_inference.pdf) ([`.tex`](paper/c19_choi_spectrum_inference.tex)) | Self-contained typeset manuscript (0 LaTeX warnings, 0 overfull hboxes, 0 Type 3 fonts) |
| [`verify_c19.py`](verify_c19.py) | Standalone exact SymPy symbolic verifier (plus optional Monte Carlo regression checks) |
| [`ChoiSpectrumInference/Basic.lean`](ChoiSpectrumInference/Basic.lean) | Lean 4.33.1 proofs of `born_weight_cancellation`, `purity_three_expectation_elim`, `algebraic_hk_elim`, `fractional_grid_telescope`, `single_qubit_three_bounded_recovery` |
| [`ChoiSpectrumInference/Collisions.lean`](ChoiSpectrumInference/Collisions.lean) | Lean 4.33.1 proofs of `exists_rank4_root`, `rank4_collision_G_eq`, `rank4_collision_purity_gt`, `exists_rank6_root`, `nodes6_tensor_identities`, `rank6_tensor_collision_purity_lt`, `general_rank_deleted_node_root` |

---

## Reproduction

```bash
# 1. Exact symbolic verification (~2–12 s depending on hardware)
PYTHONDONTWRITEBYTECODE=1 python3 -O -I -u verify_c19.py

# 1b. Optional Monte Carlo regression suite (~8–16 s depending on hardware)
PYTHONDONTWRITEBYTECODE=1 python3 -O -I -u verify_c19.py --monte-carlo

# 2. Lean 4.33.1 build & kernel check
lake build ChoiSpectrumInference
lake env leanchecker ChoiSpectrumInference.Basic ChoiSpectrumInference.Collisions ChoiSpectrumInference
```

All 12 formalized theorems compile with zero `sorry` and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). **Scope note:** Selected algebraic identities, the rank-4 symmetrized Mellin collision, strict purity inequalities, and collision-polynomial root-existence results are formalized in Lean 4; the probability-law equivalence, global identifiability, and complete classification arguments remain analytic.

---

*AI-assistance and provenance disclosure: Directed and reviewed by Xavier Butler with AI assistance (Google Antigravity / Gemini for initial proof discovery, symbolic/numerical verification, Lean 4 formalization, and manuscript drafting; OpenAI ChatGPT for independent adversarial refereeing, which identified the rank-4 $D=2$ collision, the $R - 1$ bounded fractional-grid reduction, the general-rank non-injectivity construction, and the rank-6 tensor-product obstruction). Historical priority note: Jinfu Gu submitted an earlier C19 contribution (30 November 2026; listed as Claimed solved on 1 December 2026 in commit [`9245c4e`](https://github.com/jpbruneton/open_quantum_problems/commit/9245c4e), and withdrawn 3–4 December 2026 — recorded on the maintainer's audit page as "withdrawn by their author pending formal publication"; historical audit preserved at [`open_quantum_problems@6bcfa69`](https://github.com/jpbruneton/open_quantum_problems/blob/6bcfa69/docs/reviews/2026-11-30-external-issues-audit.md) and issue [`#51`](https://github.com/jpbruneton/open_quantum_problems/issues/51)). That public record already documented the same rank-4 collision with Pauli realization and purities, uniqueness of that pair among all $r \le 4$ by exhaustive classification, two collisions at rank 5, and $D \ge 3$ identification from $R - 1$ fractional-grid ratios via the exponential-polynomial zero bound (including repeated eigenvalues and dilute separated joint channels). Following the catalogue's practice of not citing withdrawn work, we do not list the withdrawn draft as a formal bibliography reference, while crediting Gu's prior reporting of those results; those parts are re-derived here, and AI tools' exposure to the public 1–3 December record cannot be excluded. Relative to that public record, the new results established here are the universal 3-expectation Choi purity formula, unknown-rank global injectivity, the Brouwer invariance-of-domain necessity half of $N_{\min} = R - 1$, the Descartes–Chebyshev and radical-free $h_k$ formulas, the sharpened $(R - 1)^2$ bound at $D = 2$, the arbitrary-rank $r \ge 6$ deleted-node family, and the rank-6 tensor-product joint-error obstruction, together with the partial Lean 4 formalization. Independent human expert review remains pending.*
