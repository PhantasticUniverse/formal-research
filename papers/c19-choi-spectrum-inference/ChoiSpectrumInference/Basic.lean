import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Master Born-Weight Cancellation & Exact Inversion Identities for C19

This file formalizes the core algebraic cancellation and elimination identities
for the Born-weighted normalized complex Wishart ensemble of Yu & Kos
(`arXiv:2610.31580v1`):

1. `born_weight_cancellation`: Pointwise cancellation of the Born weight
   `Tr(W) = (∑ a, U a) / D` against `(∑ a, U a) ^ (∑ a, s a)` whenever
   `∑ a, s a = 1`.
2. `purity_three_expectation_elim`: Algebraic 3-expectation Choi purity elimination
   `A * B / C ^ 2 - 1 = M2 - 1`.
3. `algebraic_hk_elim`: Exact radical-free 4-expectation elimination
   `Ak * Bk ^ k / (Ck ^ k * Ek) = Mk`.
4. `fractional_grid_telescope`: Exact telescoping product for the optimal
   `R - 1` bounded fractional-grid inversion (`3` bounded expectations for `R = 4`).
-/

namespace ChoiSpectrumInference

open scoped BigOperators

/-- **Master Born-Weight Cancellation Identity** (pointwise form).
For positive diagonal entries `U : Fin D → ℝ` with sum `S = ∑ a, U a`,
normalized entries `X a = U a / S`, and any exponents `s : Fin D → ℝ`
summing to `1`, the Born weight `S / D` cancels the normalization denominator
identically: `(S / D) * ∏ a, (U a / S) ^ (s a) = (1 / D) * ∏ a, (U a) ^ (s a)`. -/
theorem born_weight_cancellation {D : ℕ} (hD : (D : ℝ) ≠ 0)
    (U : Fin D → ℝ) (hU : ∀ a, 0 < U a)
    (s : Fin D → ℝ) (hs : ∑ a : Fin D, s a = 1) :
    let S := ∑ a : Fin D, U a
    (S / (D : ℝ)) * (∏ a : Fin D, (U a / S) ^ (s a)) =
      (1 / (D : ℝ)) * (∏ a : Fin D, (U a) ^ (s a)) := by
  intro S
  have hS : 0 < S := by
    have hDpos : 0 < D := Nat.pos_of_ne_zero (by exact_mod_cast hD)
    exact Finset.sum_pos (fun a _ => hU a) ⟨⟨0, hDpos⟩, Finset.mem_univ _⟩
  have hdiv : ∀ a : Fin D, (U a / S) ^ (s a) = (U a) ^ (s a) / S ^ (s a) := fun a =>
    Real.div_rpow (le_of_lt (hU a)) (le_of_lt hS) (s a)
  simp_rw [hdiv, Finset.prod_div_distrib]
  have hprodS : (∏ a : Fin D, S ^ (s a)) = S := by
    rw [← Real.rpow_sum_of_pos hS, hs, Real.rpow_one]
  rw [hprodS]
  have hSne : S ≠ 0 := ne_of_gt hS
  field_simp [hD, hSne]

/-- **Universal Three-Expectation Choi Purity Elimination** (`D ≥ 3`, arbitrary rank).
Given `D * A = M2 * M_neg ^ 2`, `D * B = M_pos ^ 2`, and `D * C = M_pos * M_neg`
with `D, M_pos, M_neg ≠ 0`, eliminating `D` and `M_pos, M_neg` recovers `M2 - 1`
(which equals the Choi purity `∑ λ_j^2` since `M2 = 1 + ∑ λ_j^2`). -/
theorem purity_three_expectation_elim
    {D A B C M2 M_pos M_neg : ℝ}
    (hD : D ≠ 0) (hpos : M_pos ≠ 0) (hneg : M_neg ≠ 0)
    (hA : D * A = M2 * M_neg ^ 2)
    (hB : D * B = M_pos ^ 2)
    (hC : D * C = M_pos * M_neg) :
    A * B / C ^ 2 - 1 = M2 - 1 := by
  have hCne : C ≠ 0 := by
    intro hC0
    rw [hC0, mul_zero] at hC
    exact mul_ne_zero hpos hneg hC.symm
  have hA' : A = M2 * M_neg ^ 2 / D := eq_div_of_mul_eq hD (by linarith)
  have hB' : B = M_pos ^ 2 / D := eq_div_of_mul_eq hD (by linarith)
  have hC' : C = M_pos * M_neg / D := eq_div_of_mul_eq hD (by linarith)
  rw [hA', hB', hC']
  field_simp [hD, hpos, hneg]

/-- **Algebraic Symmetric-Polynomial Elimination** (`D ≥ k + 1`, `k ≥ 2`).
Given `D * Ak = Mk * M_neg ^ k`, `D * Bk = M_alpha * M_inv`,
`D * Ck = M_neg * M_alpha`, and `D * Ek = M_inv ^ k` with nonzero factors,
`Ak * Bk ^ k / (Ck ^ k * Ek) = Mk` (independent of `D` and radical-free). -/
theorem algebraic_hk_elim {k : ℕ}
    {D Ak Bk Ck Ek Mk M_neg M_alpha M_inv : ℝ}
    (hD : D ≠ 0) (hneg : M_neg ≠ 0) (halpha : M_alpha ≠ 0) (hinv : M_inv ≠ 0)
    (hA : D * Ak = Mk * M_neg ^ k)
    (hB : D * Bk = M_alpha * M_inv)
    (hC : D * Ck = M_neg * M_alpha)
    (hE : D * Ek = M_inv ^ k) :
    Ak * Bk ^ k / (Ck ^ k * Ek) = Mk := by
  have hA' : Ak = Mk * M_neg ^ k / D := eq_div_of_mul_eq hD (by linarith)
  have hB' : Bk = M_alpha * M_inv / D := eq_div_of_mul_eq hD (by linarith)
  have hC' : Ck = M_neg * M_alpha / D := eq_div_of_mul_eq hD (by linarith)
  have hE' : Ek = M_inv ^ k / D := eq_div_of_mul_eq hD (by linarith)
  rw [hA', hB', hC', hE']
  have h1 : (M_alpha * M_inv / D) ^ k = M_alpha ^ k * M_inv ^ k / D ^ k := by
    rw [div_pow, mul_pow]
  have h2 : (M_neg * M_alpha / D) ^ k = M_neg ^ k * M_alpha ^ k / D ^ k := by
    rw [div_pow, mul_pow]
  rw [h1, h2]
  field_simp [hD, hneg, halpha, hinv]

/-- **Bounded Fractional-Grid Telescoping Identity** (`D ≥ 3`, rank bound `R ≥ 2`).
If `m : ℕ → ℝ` is positive on `{1, ..., R}` with `m R = 1`, and
`T j = m j * m 1 / m (j + 1)` for `j ∈ {1, ..., R - 1}`, then
`∏ j ∈ Finset.Ico 1 R, T j = (m 1) ^ R`. -/
theorem fractional_grid_telescope {R : ℕ} (hR : 1 ≤ R)
    (m : ℕ → ℝ) (hm_pos : ∀ j, 1 ≤ j → j ≤ R → m j ≠ 0) (hmR : m R = 1) :
    (∏ j ∈ Finset.Ico 1 R, (m j * m 1 / m (j + 1))) = (m 1) ^ R := by
  have htel : ∀ k, 1 ≤ k → k ≤ R →
      (∏ j ∈ Finset.Ico 1 k, (m j * m 1 / m (j + 1))) * m k = (m 1) ^ k := by
    intro k hk1 hkR
    induction k with
    | zero => omega
    | succ t iht =>
      by_cases ht : t = 0
      · subst ht; simp
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
        rw [Finset.prod_Ico_succ_top ht1]
        have hmt1 : m (t + 1) ≠ 0 := hm_pos (t + 1) (by omega) hkR
        have hprev := iht ht1 (Nat.le_of_succ_le hkR)
        calc
          (∏ j ∈ Finset.Ico 1 t, (m j * m 1 / m (j + 1))) *
              (m t * m 1 / m (t + 1)) * m (t + 1)
            = ((∏ j ∈ Finset.Ico 1 t, (m j * m 1 / m (j + 1))) * m t) * m 1 := by
                rw [mul_assoc, div_mul_cancel₀ _ hmt1]; ring
          _ = (m 1) ^ t * m 1 := by rw [hprev]
          _ = (m 1) ^ (t + 1) := by rw [pow_succ]
  have hfull := htel R hR le_rfl
  rwa [hmR, mul_one] at hfull

/-- **Optimal Three-Bounded-Expectation Single-Qubit Recovery (`R = 4`, `D ≥ 3`):**
Given the three bounded expectations `A = E[X1^(1/4) X2^(3/4)]`, `B = E[X1^(1/2) X2^(1/2)]`,
`C = E[X1^(1/4) X2^(1/4) X3^(1/2)]` satisfying `D * A = m1 * m3`, `D * B = m2 ^ 2`,
and `D * C = m1 ^ 2 * m2` with `m1, m2 > 0`, the fractional Mellin moments
`m2 = √(D * B)`, `m1 = √(D * C / m2)`, and `m3 = D * A / m1` are recovered uniquely. -/
theorem single_qubit_three_bounded_recovery
    {D A B C m1 m2 m3 : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hA : D * A = m1 * m3)
    (hB : D * B = m2 ^ 2)
    (hC : D * C = m1 ^ 2 * m2) :
    Real.sqrt (D * B) = m2 ∧
    Real.sqrt (D * C / m2) = m1 ∧
    D * A / m1 = m3 := by
  have hm1ne : m1 ≠ 0 := ne_of_gt hm1
  have hm2ne : m2 ≠ 0 := ne_of_gt hm2
  refine ⟨?_, ?_, ?_⟩
  · rw [hB, Real.sqrt_sq (le_of_lt hm2)]
  · rw [hC, mul_div_cancel_right₀ _ hm2ne, Real.sqrt_sq (le_of_lt hm1)]
  · rw [hA, mul_div_cancel_left₀ _ hm1ne]

end ChoiSpectrumInference
