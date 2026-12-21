# A correction and a divisibility theorem for Sun’s Legendre determinants

**Xavier Butler · December 10, 2026 (Lean 4 formalization completed December 21, 2026)**

[Manuscript (PDF)](paper/sun_legendre_determinants.pdf) · [LaTeX source](paper/sun_legendre_determinants.tex) · [Sun’s preprint](https://arxiv.org/abs/2405.03626v8) · [LTS report](https://github.com/lefttosolve2/open-math-agents/issues/114854#issuecomment-7586474824)

This paper corrects the odd-parity ($p \equiv 3 \pmod 4$) formula in Sun’s Conjecture 3.9 (`arXiv:2405.03626v8`, eq. (3.25)), evaluates the truncated Legendre-symbol determinant after any set of principal deletions $R \subseteq I = \{1, \dots, (p-1)/2\}$ in both parities, and proves Sun’s Conjecture 3.7(ii) ($p \equiv 1 \pmod 4$) with an explicit integral formula for $x_p$ showing $x_{41} = 8$ (correcting Remark 3.5, which lists $x_{41} = 6$).

All three general results—**Theorem 1**, **Proposition 2**, and **Theorem 3** (including the unconditional evaluation $\det D = (-p)^{(p-1)/4}$ and the kernel-verified evaluations at $p = 7$ and $p = 41$)—are formally machine-checked in Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`).

---

## Formalization Scope & Traceability

- **[`SunLegendreDeterminants.lean`](SunLegendreDeterminants.lean)** (`2,410` lines, `37` public theorems): Complete Lean 4 formalization of the general matrix lemmas (bordered determinants, rank-1 Matrix Determinant Lemma without invertibility hypotheses, Jacobi’s complementary principal-minor identity), elementary Jacobsthal-sum derivations of the Fourier block identities, Equations (1)–(4), Theorem 1, Proposition 2, Theorem 3, $\det D = (-p)^{(p-1)/4}$, and explicit kernel-verified evaluations at $p = 7$ and $p = 41$.
- **[`SunTruncationCounterexample.lean`](SunTruncationCounterexample.lean)** (`19` lines, `1` theorem): Original standalone finite Lean 4 certificate verifying $\det M_{\widehat 3}(0, 0, 1, 0) = -8$ at $p = 7$.

Both modules compile with **zero `sorry`**, **zero `admit`**, **zero custom axioms**, and **zero `native_decide`**. Every theorem depends strictly on the three standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), and `lake env leanchecker` passes cleanly on both modules.

| Manuscript result | Verified Lean 4 declaration(s) in `SunLegendreDeterminants` |
| :--- | :--- |
| General matrix & Jacobi identities | `det_fromBlocks_border`, `det_add_smul_vecMulVec`, `det_option_border_sub`, `det_jacobi_complementary_principal_minor` |
| Fourier block identities (Eq. (3), both parities) | `jacobsthal_sum`, `matB_mulVec_u`, `matB_transpose_mulVec_v`, `matB_mul_transpose_odd`, `matB_mul_odd_inverse`, `matB_mul_self_even`, `matB_mul_even_inverse`, `matD_mul_self_even` |
| Odd-parity magnitude $(\det B)^2 = p^{(p-3)/2}$ | `matB_det_sq_odd` |
| Border expansion (Eq. (4)) | `polyF_eq_linear`, `det_matM_del_border` |
| **Theorem 1** — integrality $a_r \in \mathbb{Z}$ and Eq. (1) | `two_dvd_coeffA_num`, `theorem_correction_eq1` |
| **Theorem 1** — corrected Sun Eq. (3.25) / Eq. (2) at $r = m$ | `theorem_correction_eq2_via_detB`, `theorem_correction_eq2` |
| **Proposition 2** — arbitrary deletions $R \subseteq I$ (both parities) | `prop_complement_odd`, `prop_complement_even`, `det_matM_single_even` |
| **Theorem 3** — unconditional $\det D = (-p)^{(p-1)/4}$ | `det_matD_even` |
| **Theorem 3** — divisibility $4 \mid v^\top D v$ & Conjecture 3.7(ii) | `four_dvd_vDv_even`, `theorem_divisibility` |
| Explicit counterexample at $p = 7$ ($\det M_{\widehat 3} = -8$) | `coeffMp_at_seven`, `det_matB_at_seven`, `det_matM_del_at_seven` (and `SunTruncationCounterexample.determinant_at_seven`) |
| Explicit kernel-verified evaluation at $p = 41$ ($x_{41} = 8$) | `vDv_at_41`, `coeffX_at_41`, `det_matSun320_at_41` |

*Scope note on Eq. (2):* `theorem_correction_eq1`, `theorem_correction_eq2_via_detB`, and `matB_det_sq_odd` are unconditional. `theorem_correction_eq2` takes the Chen–Sun class-number evaluation $\det B = (-1)^{(h-1)/2} p^{(p-3)/4}$ as an explicit hypothesis; all other theorems—including `det_matD_even`, `theorem_divisibility`, and the evaluations at $p = 7$ and $p = 41$—are unconditional.

---

## Verification & Reproduction

The Lean 4 project builds with `leanprover/lean4:v4.33.1` and Mathlib `v4.33.1`. The companion Python replay (`replay_sun_determinants.py`) uses exact integer arithmetic with zero third-party packages, checking all complementary principal minors through $p = 13$, all single and pair deletions through $p = 31$, and full plus sampled single-deletion identities ($r \in \{1, \lfloor m/2 \rfloor, m\}$) through $p = 151$.

```sh
lake exe cache get
lake build SunTruncationCounterexample SunLegendreDeterminants
lake env leanchecker SunTruncationCounterexample SunLegendreDeterminants
python3 -B replay_sun_determinants.py --limit 151
```

[Full Lean 4 formalization](SunLegendreDeterminants.lean) · [Original $p=7$ certificate](SunTruncationCounterexample.lean) · [Exact Python replay](replay_sun_determinants.py)

---

*AI-assistance disclosure: Xavier Butler directed the investigation. On December 10, 2026, OpenAI Codex developed the proofs, wrote and ran the exact integer replay, checked the $p = 7$ counterexample in `SunTruncationCounterexample.lean`, and drafted the initial manuscript. On December 21, 2026, Google Antigravity (Gemini) formalized all general results and concrete evaluations in `SunLegendreDeterminants.lean` (2,410 lines, Lean `v4.33.1`, zero `sorry`, standard axioms only) and updated the manuscript and documentation.*
