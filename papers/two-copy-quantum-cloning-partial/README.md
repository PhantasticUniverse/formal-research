# Certified Partial Results on the Unrestricted Two-Copy Quantum Cloning Game (`PC-90170`)

- **Problem Identifier:** `PC-90170` — Unrestricted Two-Player, Two-Copy Quantum Cloning Game $\mathrm{QCG}_2^{\times 2}$ (Naig and Fenner, [`arXiv:2608.00930v1`](https://arxiv.org/abs/2608.00930v1))
- **Global Problem Status:** **`PC-90170` REMAINS OPEN GLOBALLY.** We do not resolve the unrestricted supremum $\omega^*(\mathrm{QCG}_2^{\times 2})$ across arbitrary coupled multi-ancilla unitary pairs $(V_1, V_2) \in U(4 d_E)^2$.
- **Timestamp (UTC):** `2026-12-27T23:30Z`
- **Verification Standard:** 100% pure Python standard library (`imports == ['__future__', 'fractions']`), zero floating-point operations, zero external SDP solvers, zero SciPy/NumPy dependencies in proofs, `<= 1,003.56 MiB` Peak RSS (`< 2,048 MiB` ceiling).

---

## 1. Executive Summary & Problem Statement

In the two-player Bell-test quantum cloning game introduced by Colisson Palais, Escolà-Farràs, and Speelman (2025) and analyzed in two-copy parallel repetition by Naig and Fenner (`arXiv:2608.00930v1`, 2026), a referee holds two qubits $\mathcal{H}_R = \mathbb{C}^2_{R_1} \otimes \mathbb{C}^2_{R_2}$, Alice holds $\mathcal{H}_A = \mathbb{C}^2_{A_1} \otimes \mathbb{C}^2_{A_2} \otimes \mathbb{C}^{d_A}_{E_A}$, and Bob holds $\mathcal{H}_B = \mathbb{C}^2_{B_1} \otimes \mathbb{C}^2_{B_2} \otimes \mathbb{C}^{d_B}_{E_B}$ with arbitrary finite private dimensions $d_A, d_B \ge 1$. On a uniformly random public challenge $x = (x_1, x_2) \in \{0, 1\}^2$ broadcast to both players, Alice and Bob apply local challenge-dependent unitaries $U_x \in U(4 d_A)$ and $V_x \in U(4 d_B)$ without communicating. The referee tests maximally entangled Bell projections $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ on $(R_1, Q_{x_1, 1})$ and $(R_2, Q_{x_2, 2})$, where $Q_{0, j} = A_j$ and $Q_{1, j} = B_j$. With $P_x$ denoting the joint Bell acceptance projector and $W_x = I_R \otimes U_x \otimes V_x$, the unrestricted game value is
$$\omega^*\bigl(\mathrm{QCG}_2^{\times 2}\bigr) \;=\; \sup_{d_A, d_B \ge 1}\;\sup_{\rho,\, U,\, V}\;\frac{1}{4}\sum_{x \in \{0, 1\}^2} \mathrm{Tr}\!\bigl(P_x W_x \rho W_x^\dagger\bigr) \;=:\; \frac{1}{4}\,\lambda^*\bigl(\mathrm{QCG}_2^{\times 2}\bigr).$$

### Literature Baseline

- **Challenge-independent baseline & Naig–Fenner interval:** Challenge-independent strategies achieve $\frac{9}{16} = 0.5625$. Naig and Fenner (2026) proved that challenge-dependent strategies break parallel repetition and established
  $$\frac{5 + \sqrt{17}}{16} \approx 0.57019410 \;\le\; \omega^*\bigl(\mathrm{QCG}_2^{\times 2}\bigr) \;\le\; \frac{11 + \sqrt{65}}{32} \approx 0.59569555,$$
  alongside the elementary 8-projector upper bound $\omega^* \le \frac{19}{32} = 0.59375$ ($\lambda^* \le \frac{19}{8} = 2.375$).
- **Two-copy cubic lower bound $\tau_*/16$:** Xiang (2026, `doi:10.5281/zenodo.25004547`) and Patel (2026) constructed explicit $d_A = d_B = 2$ strategies attaining
  $$\omega_{\mathrm{cub}} \;=\; \frac{\tau_*}{16} \;\approx\; 0.5748151562056305 \qquad \bigl(\lambda_* = \frac{\tau_*}{4} \approx 2.2992606248\bigr),$$
  where $\tau_* \approx 9.1970424993$ is the largest real root of the irreducible cubic $p(\tau) = \tau^3 - 14\tau^2 + 47\tau - 26 = 0$. On the upper-bound side, Xiang proved an SDP-extracted 28-block Wedderburn rational SOS bound $\omega^* \le \frac{719528587}{1250000000} = 0.5756228696$, and Patel proved an SDP-extracted 3,892-word dressed Pauli rational SOS bound $\omega^* \le 0.5753593692441067$.
- **Restricted and stability results:** Peng (2026) and Abdul-Hadi (2026) proved single-Bell-failure excess bounds $W - \frac{\tau_*}{16} \le \frac{7}{4} m$ (attaining $\frac{\tau_*}{16}$ at $m = 0$), and Zhang and Cui (2026) proved $\omega \le \frac{\tau_*}{16}$ under pairwise-compatible bit and mate readouts. Whether $\omega^*(\mathrm{QCG}_2^{\times 2}) = \frac{\tau_*}{16}$ holds unconditionally remains **open**.

---

## 2. Summary of Certified Headline Results

All theorems below are proved in [`PROOF.md`](PROOF.md) and certified without floating-point arithmetic or external SDP solvers by the standalone scripts in [`check/`](check/). Against a single player's Bob unitaries $(V_1, V_2) \in U(4 d_E)^2$ (after absorbing endpoint unitaries into the shared state), every single-player closure below holds unconditionally against **arbitrary-dimension ($d_A \ge 1$), arbitrarily entangled 4-Pauli Alice strategies**.

| Section in `PROOF.md` | Theorem | Scope | Certified Mathematical Statement | Standalone Zero-Float Verifier |
| :--- | :--- | :--- | :--- | :--- |
| **Section 1** | **Thm 1.1 & Thm 1.2** | All $d_A, d_B \ge 1$ (Global) | Four-channel Pauli Kraus factorization $\|O_{MM}\|_{\mathrm{op}} \le \frac{1}{2}$ and compact **23-square zero-SDP global upper bound** $\lambda^* \le \frac{571}{248}$, $\omega^* \le \frac{571}{992} < 0.5756048388$ (`95.83%` of $\frac{19}{32} \to \frac{\tau_*}{16}$ gap; `96.22%` of Naig–Fenner gap) | [`check/verify_01_global_23sq_571_over_992.py`](check/verify_01_global_23sq_571_over_992.py) |
| **Section 2** | **Thm 2.1** | All $d_E \ge 1$ | Zero-loss Alice elimination, Bell-basis tensor collapse, **$16n \to 2n$ Bell–Schur collapse** $\mathcal{S}_{2n}(H_+) \preceq \gamma_*^{-1} I_{2n}$, rank-$d_E$ $V_{B,0}$-elimination, and PT-free Schur-Peel identity | [`check/verify_02_bell_schur_and_const_det.py`](check/verify_02_bell_schur_and_const_det.py), [`check/verify_07_one_product_gate_23d.py`](check/verify_07_one_product_gate_23d.py) |
| **Section 2** | **Thm 2.2** | All $d_E \ge 1$ | **Non-local $(9 d_E^2 + 5)$-dimensional gauge group** $U(2 d_E)^2 \times U(2)^2 \times U(d_E)/U(1)^3$ simultaneously diagonalizing $(D_1, D_2)$ in every $d_E \ge 1$, plus tight constant-`3` two-term defect law | [`check/verify_03_nonlocal_gauge_and_moduli.py`](check/verify_03_nonlocal_gauge_and_moduli.py) |
| **Section 3** | **Thm 3.1 & Thm 3.2** | $d_E = 2$ & all even $d_E = 2m$ | `128D` complex Hessian inertia `(82 pos, 46 zero, 0 neg)` and **unconditional `128D` complex open ball** $\|(V_1 - V_{1,0}, V_2 - V_{2,0})\|_F \le \frac{1}{1{,}500{,}000}$ in $U(8)^2$ with $\omega^* \le \frac{\tau_*}{16}$ and **equality iff $(V_1, V_2) \in \mathcal{M}_{46}$** (+ $U(8m)^2$ direct-sum lift) | [`check/verify_04_patel_128d_open_ball_and_2d_closures.py`](check/verify_04_patel_128d_open_ball_and_2d_closures.py), [`check/verify_03_nonlocal_gauge_and_moduli.py`](check/verify_03_nonlocal_gauge_and_moduli.py) |
| **Section 4** | **Thm 4.1** | All $d_E \ge 1$ | Exact $\omega^* \le \frac{\tau_*}{16}$ closures: **4-line Constant-Determinant** ($\max\|D_j\| \le 0.85700853$, $\min\|D_j\| \le 0.69734676$), **`1.590` entangling sum-uncertainty**, unified 2D $(\rho, d_{\mathrm{sum}})$ & asymmetric $(d_1, d_2, \rho)$, non-commuting Dual C-U (`r <= 0.201`, avg `1.347`), and **High-$D$ Corner** $\sqrt{\|I-D_1\|}+\sqrt{\|I-D_2\|} \le \frac{1}{8}$ | [`check/verify_02_bell_schur_and_const_det.py`](check/verify_02_bell_schur_and_const_det.py), [`check/verify_04_patel_128d_open_ball_and_2d_closures.py`](check/verify_04_patel_128d_open_ball_and_2d_closures.py), [`check/verify_10_du_ellipse_and_high_d_corner.py`](check/verify_10_du_ellipse_and_high_d_corner.py), [`check/verify_11_entangling_sum_uncertainty_1590.py`](check/verify_11_entangling_sum_uncertainty_1590.py) |
| **Section 4** | **Thm 4.2** | $d_E = 1$ & all $d_E \ge 1$ direct sums / tubes | **18D Double Cartan–Weyl** closure ($\omega^* < \frac{\tau_*}{16}$, + $8 d_E$-param commuting Bell-diagonal & non-abelian $\sigma_{\min}(K_0) \ge 1.813$) and **18D Extremal $\|D_1\| = \|D_2\| = 1$** boundary closure (+ `18 d_E`-D direct sums & all-$d_E$ open non-DS tubes $\frac{47}{100000}, \frac{77}{100000}$) | [`check/verify_05_double_cartan_weyl_18d.py`](check/verify_05_double_cartan_weyl_18d.py), [`check/verify_06_extremal_boundary_18d.py`](check/verify_06_extremal_boundary_18d.py), [`check/verify_02_bell_schur_and_const_det.py`](check/verify_02_bell_schur_and_const_det.py) |
| **Section 4** | **Thm 4.3** | $d_E = 1$ & all $d_E \ge 1$ direct sums / tubes | **23D One-Product-Gate manifold** $(U(4)\times(U(2)\otimes U(2))) \cup ((U(2)\otimes U(2))\times U(4))$ closure ($\omega^* \le \frac{\tau_*}{16}$), all $23 d_E$-D mixed direct sums, and explicit all-$d_E \ge 1$ open non-DS tubes ($\frac{1}{13000}$ two-sided, $\frac{1}{7000}$ one-sided) | [`check/verify_07_one_product_gate_23d.py`](check/verify_07_one_product_gate_23d.py) |
| **Section 4** | **Thm 4.4** | All $d_E = k m \ge 1$ & even $d_E = 2m$ | **Block-Monomial Dual-Unitary** family & **Non-Monomial $\mathrm{DU}(2m)$** deformation manifold (both containing the $d_E = 2$ cubic maximizer at $\omega^* = \frac{\tau_*}{16}$), **Sharp $\frac{3}{2}$ Dual-Unitary Ellipse Law** ($\bar{d}_1 + \bar{d}_2 \le \frac{3}{2}$), Non-Uniform DU Tier A/B, & $M^{(\mathrm{mult})}(r_{\mathrm{Pat}})$ | [`check/verify_08_block_monomial_and_double_peel_nogo.py`](check/verify_08_block_monomial_and_double_peel_nogo.py), [`check/verify_09_du2m_deformation_manifold.py`](check/verify_09_du2m_deformation_manifold.py), [`check/verify_10_du_ellipse_and_high_d_corner.py`](check/verify_10_du_ellipse_and_high_d_corner.py) |
| **Section 5** | **Thm 5.1 & Thm 5.2** | $d_E = 1, 2$ & all $d_E \ge 2$ | **Exact structural obstructions:** single-player & Bell–Schur Decoupling No-Gos, Pinched-Dual No-Go, Complex Double-Peel No-Go & Peeling Dichotomy, and **$d_E \ge 2$ Clifford Dual-Unitary pure-$V$ Wall-Buster** $(V_1^{\mathrm{DU}}, I_8)$ ($\lambda_{\mathrm{crit}} \approx 2.3268$, conquered by $D$-coupled shifts) | [`check/verify_01_global_23sq_571_over_992.py`](check/verify_01_global_23sq_571_over_992.py), [`check/verify_05_double_cartan_weyl_18d.py`](check/verify_05_double_cartan_weyl_18d.py), [`check/verify_06_extremal_boundary_18d.py`](check/verify_06_extremal_boundary_18d.py), [`check/verify_08_block_monomial_and_double_peel_nogo.py`](check/verify_08_block_monomial_and_double_peel_nogo.py), [`check/verify_12_clifford_du_wall_buster.py`](check/verify_12_clifford_du_wall_buster.py) |
| **Section 5** | **Thm 5.3** | All $d_E \ge 1$ (Global Bell–Schur) | Sharp uncoupled Bell–Schur quartic wall $\lambda_{\mathrm{unc}} \approx 2.33667492$ ($16 x^4 + 8 x^3 - 27 x^2 - 8 x + 8 = 0$) and **first unitarity-coupled global Bell–Schur upper bound** $\lambda_{\mathrm{glob}} = \frac{233659}{100000} = 2.33659 < \lambda_{\mathrm{unc}}$ | [`check/verify_13_unitarity_coupled_global_bell_schur.py`](check/verify_13_unitarity_coupled_global_bell_schur.py) |

---

## 3. Package Contents & Quick Verification

- [`PROOF.md`](PROOF.md) — Self-contained mathematical exposition and proofs of Theorems 1.1–5.3.
- [`AUDIT.md`](AUDIT.md) — Theorem-by-theorem certificate mapping, sharpness controls, and independent verification summary.
- [`REPRODUCE.md`](REPRODUCE.md) — Exact one-command reproduction instructions, AST zero-float gate, and dual-Python benchmark table.
- [`SHA256SUMS.txt`](SHA256SUMS.txt) — Cryptographic SHA-256 manifest covering every file in this package.
- [`check/`](check/) — 13 standalone pure-stdlib zero-float verification scripts (`verify_01_*.py` through `verify_13_*.py`).

To verify integrity and run every zero-float certificate from inside `results/two-copy-quantum-cloning-partial/`:

```bash
shasum -a 256 -c SHA256SUMS.txt && \
for f in check/verify_*.py; do PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$f" || exit 1; done
```

---

## 4. AI-Assistance Disclosure

The operator reductions, algebraic sum-of-squares and Bell–Schur certificates, standalone pure-stdlib zero-float verification scripts, independent clean-room verification audits, and mathematical documentation in this package were developed and verified with AI assistance (Claude Opus and Gemini models) under deterministic exact-rational (`fractions.Fraction`), cubic number-field ($\mathbb{Q}(\tau_*)$), outward interval-arithmetic, and blind fault-injection gates.
