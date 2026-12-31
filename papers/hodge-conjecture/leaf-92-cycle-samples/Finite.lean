import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Finite-sample lemmas for the average determinant and deletion conditions
in Zihanbubu's reduction #420348. The row selector need not be injective.
-/

namespace LeafBridge

open scoped BigOperators Matrix Classical

/-- A rank bound for the complete sample forces every ordered minor to vanish. -/
theorem det_eq_zero_of_rank {l a : ℕ} (u : Fin l → Fin a → ℂ)
    (hr : (Matrix.of u).rank < a) (f : Fin a → Fin l) :
    (Matrix.of fun i j => u (f i) j).det = 0 := by
  change ((Matrix.of u).submatrix f id).det = 0
  by_contra h
  have hlt := lt_of_le_of_lt ((Matrix.of u).rank_submatrix_le f id) hr
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hlt
  exact (lt_irrefl _) hlt

/-- In the exact rank-deficient case the same sample works for every tolerance. -/
theorem avg_of_rank {l a : ℕ} (u : Fin l → Fin a → ℂ) (hl : 0 < l)
    (hr : (Matrix.of u).rank < a) (γ : ℝ) (hγ : 0 < γ) :
    (∑ f : Fin a → Fin l, ‖(Matrix.of fun i j => u (f i) j).det‖) < γ * (l : ℝ)^a := by
  have hzero : (∑ f : Fin a → Fin l, ‖(Matrix.of fun i j => u (f i) j).det‖) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    rw [det_eq_zero_of_rank u hr f, norm_zero]
  rw [hzero]
  exact mul_pos hγ (pow_pos (Nat.cast_pos.mpr hl) a)

/-- A rectangular factorization is a sufficient rank certificate. -/
theorem avg_of_factor {l a r : ℕ} (u : Fin l → Fin a → ℂ)
    (hl : 0 < l) (hr : r < a)
    (A : Matrix (Fin l) (Fin r) ℂ) (B : Matrix (Fin r) (Fin a) ℂ)
    (hu : ∀ i j, u i j = ∑ k, A i k * B k j) (γ : ℝ) (hγ : 0 < γ) :
    (∑ f : Fin a → Fin l, ‖(Matrix.of fun i j => u (f i) j).det‖) < γ * (l : ℝ)^a := by
  apply avg_of_rank u hl _ γ hγ
  have hmul : Matrix.of u = A * B := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.mul_apply] using hu i j
  rw [hmul]
  exact lt_of_le_of_lt ((Matrix.rank_mul_le_left A B).trans A.rank_le_width) hr

/-- Fix the loss before varying the tolerance, even for an empty index type. -/
theorem exists_loss (l : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : Finset (Fin l), (((Sᶜ).card : ℕ) : ℝ) ≤ ρ * l →
      S = Finset.univ := by
  have hpos : 0 < (l : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  refine ⟨((l : ℝ) + 1)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro S h
  have hsmall : ((l : ℝ) + 1)⁻¹ * l < 1 := by
    rw [inv_mul_lt_iff₀ hpos, mul_one]
    exact lt_add_one _
  have hcard : (Sᶜ).card < 1 := by exact_mod_cast (lt_of_le_of_lt h hsmall)
  exact (Finset.compl_eq_empty_iff S).mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcard))

end LeafBridge

#print axioms LeafBridge.avg_of_rank
#print axioms LeafBridge.avg_of_factor
#print axioms LeafBridge.exists_loss
