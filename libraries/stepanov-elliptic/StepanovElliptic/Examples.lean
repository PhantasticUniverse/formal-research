import StepanovElliptic.PointCount
import Mathlib.Tactic.NormNum.Prime

/-!
# Usage Examples for `StepanovElliptic`

Demonstrates applying `card_weierstrass_sub_bound_sqrt` and `stepanov_card_le_sqrt` to concrete
prime-field curves (`ℓ = 4099`).
-/

namespace StepanovElliptic.Examples

open Polynomial

private lemma prime_4099 : Nat.Prime 4099 := by norm_num

private instance instFactPrime4099 : Fact (Nat.Prime 4099) := ⟨prime_4099⟩

/-- The congruent-number curve `y² = x³ - x` over `𝔽_4099`. -/
def congruentCurve4099 : WeierstrassCurve (ZMod 4099) := ⟨0, 0, 0, -1, 0⟩

private instance instIsEllipticCongruentCurve4099 : congruentCurve4099.IsElliptic := by
  refine ⟨?_⟩
  have hΔ : congruentCurve4099.Δ = 64 := by
    simp [congruentCurve4099, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [hΔ, isUnit_iff_ne_zero]
  intro h0
  have hdvd : 4099 ∣ 64 := (ZMod.natCast_eq_zero_iff 64 4099).mp (by simpa using h0)
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Square-root Stepanov bound on the congruent-number curve `y² = x³ - x` over `𝔽_4099`. -/
theorem example_congruent_curve_4099 :
    |((4099 : ℤ) + 1 - (Nat.card congruentCurve4099.toAffine.Point : ℤ))| ≤
      13 * Real.sqrt (4099 : ℝ) :=
  card_weierstrass_sub_bound_sqrt congruentCurve4099 prime_4099 (by norm_num) (ZMod.card 4099)

/-- Direct character-set estimate for `f(X) = X³ + X + 1` over `𝔽_4099`. -/
theorem example_quadratic_residues_4099 :
    let f : (ZMod 4099)[X] := X ^ 3 + C 1 * X + C 1
    let S : Finset (ZMod 4099) := Finset.univ.filter fun x => (f.eval x) ^ ((4099 - 1) / 2) = 1
    (S.card : ℝ) ≤ (4099 : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (4099 : ℝ) :=
  stepanov_card_le_sqrt (ℓ := 4099) (by norm_num) 1 1 1 (Or.inl rfl)

end StepanovElliptic.Examples
