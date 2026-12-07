import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characteristic-`p` Stepanov Differential Operators

Defines the linear differential operators `stepU`, `stepV`, `U_op`, `V_op` over `(ZMod ℓ)[X]`
and proves their degree bounds and the characteristic-`ℓ` iterated-derivative identity
`iterate_derivative_term`:
`(2 * f)^k * derivative^[k] ((u + v * f^e) * X^(j*ℓ)) = (U_op f k u + V_op f k v * f^e) * X^(j*ℓ)`.
-/

namespace StepanovElliptic

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- One step of the `u`-part differential operator: `g ↦ 2 * f * g' - (2 * k) * f' * g`. -/
noncomputable def stepU (f : (ZMod ℓ)[X]) (k : ℕ) : (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
  (LinearMap.mulLeft (ZMod ℓ) (2 * f)).comp derivative -
    LinearMap.mulLeft (ZMod ℓ) (C ((2 * k : ℕ) : ZMod ℓ) * derivative f)

/-- One step of the `v`-part differential operator: `h ↦ 2 * f * h' - (2 * k + 1) * f' * h`. -/
noncomputable def stepV (f : (ZMod ℓ)[X]) (k : ℕ) : (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
  (LinearMap.mulLeft (ZMod ℓ) (2 * f)).comp derivative -
    LinearMap.mulLeft (ZMod ℓ) (C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f)

/-- Iterated `u`-part differential operator `U_op f k`. -/
noncomputable def U_op (f : (ZMod ℓ)[X]) : ℕ → (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X]
  | 0 => LinearMap.id
  | k + 1 => (stepU f k).comp (U_op f k)

/-- Iterated `v`-part differential operator `V_op f k`. -/
noncomputable def V_op (f : (ZMod ℓ)[X]) : ℕ → (ZMod ℓ)[X] →ₗ[ZMod ℓ] (ZMod ℓ)[X]
  | 0 => LinearMap.id
  | k + 1 => (stepV f k).comp (V_op f k)

lemma natDegree_step_lt {f g : (ZMod ℓ)[X]} {d : ℕ} (c : ZMod ℓ)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree < d ∨ g = 0) :
    (2 * f * derivative g - C c * derivative f * g).natDegree < d + 2 ∨
      2 * f * derivative g - C c * derivative f * g = 0 := by
  by_cases h0 : 2 * f * derivative g - C c * derivative f * g = 0
  · exact Or.inr h0
  · left
    rcases hg with hgd | rfl
    · have h1 : (2 * f * derivative g).natDegree < d + 2 ∨ 2 * f * derivative g = 0 := by
        by_cases hz : 2 * f * derivative g = 0
        · exact Or.inr hz
        · left
          by_cases hd0 : g.natDegree = 0
          · exfalso
            rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, derivative_C, mul_zero] at hz
            exact hz rfl
          · have hlt := natDegree_derivative_lt hd0
            have h2f : (2 * f).natDegree ≤ 3 :=
              le_trans natDegree_mul_le (by simp only [natDegree_ofNat, zero_add]; exact hf)
            have := natDegree_mul_le (p := 2 * f) (q := derivative g)
            omega
      have h2 : (C c * derivative f * g).natDegree < d + 2 ∨ C c * derivative f * g = 0 := by
        by_cases hz : C c * derivative f * g = 0
        · exact Or.inr hz
        · left
          have hdf : (derivative f).natDegree ≤ 2 := by
            have := natDegree_derivative_le f; omega
          have hc : (C c * derivative f).natDegree ≤ 2 :=
            le_trans natDegree_mul_le (by simp only [natDegree_C, zero_add]; exact hdf)
          have := natDegree_mul_le (p := C c * derivative f) (q := g)
          omega
      have hsub := natDegree_sub_le (2 * f * derivative g) (C c * derivative f * g)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · omega
      · rw [h2, sub_zero]; exact h1
      · rw [h1, zero_sub, natDegree_neg]; exact h2
      · exfalso; exact h0 (by rw [h1, h2, sub_zero])
    · exfalso; apply h0; simp

lemma natDegree_U_op_lt {f g : (ZMod ℓ)[X]} {d : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree < d ∨ g = 0) :
    (U_op f k g).natDegree < d + 2 * k ∨ U_op f k g = 0 := by
  induction k with
  | zero => simpa [U_op] using hg
  | succ k ih =>
    have h := natDegree_step_lt ((2 * k : ℕ) : ZMod ℓ) hf ih
    have heq : U_op f (k + 1) g = 2 * f * derivative (U_op f k g) -
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k g := by
      simp [U_op, stepU, mul_assoc]
    rw [heq, show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    exact h

lemma natDegree_V_op_lt {f h : (ZMod ℓ)[X]} {d : ℕ} (k : ℕ)
    (hf : f.natDegree ≤ 3) (hh : h.natDegree < d ∨ h = 0) :
    (V_op f k h).natDegree < d + 2 * k ∨ V_op f k h = 0 := by
  induction k with
  | zero => simpa [V_op] using hh
  | succ k ih =>
    have h' := natDegree_step_lt ((2 * k + 1 : ℕ) : ZMod ℓ) hf ih
    have heq : V_op f (k + 1) h = 2 * f * derivative (V_op f k h) -
        C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f * V_op f k h := by
      simp [V_op, stepV, mul_assoc]
    rw [heq, show d + 2 * (k + 1) = (d + 2 * k) + 2 by omega]
    exact h'

/-- Derivative of `X ^ (j * ℓ)` vanishes in `(ZMod ℓ)[X]`. -/
lemma derivative_X_pow_mul_char (j : ℕ) :
    derivative ((X : (ZMod ℓ)[X]) ^ (j * ℓ)) = 0 := by
  rw [derivative_X_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero, map_zero, zero_mul]

/-- Key derivative identity: for odd prime `ℓ`, `e = (ℓ - 1) / 2`, and any `u, v : (ZMod ℓ)[X]`,
`(2 * f)^k * derivative^[k] ((u + v * f^e) * X^(j*ℓ)) = (U_op f k u + V_op f k v * f^e) * X^(j*ℓ)`. -/
lemma iterate_derivative_term (hℓ_odd : ℓ % 2 = 1) (f u v : (ZMod ℓ)[X]) (j k : ℕ) :
    let e := (ℓ - 1) / 2
    (2 * f) ^ k * derivative^[k] ((u + v * f ^ e) * X ^ (j * ℓ)) =
      (U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ) := by
  intro e
  have hℓ_gt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have he2 : 2 * e + 1 = ℓ := by omega
  have h2e : ((2 * e : ℕ) : ZMod ℓ) = -1 := by
    have h0 : ((2 * e + 1 : ℕ) : ZMod ℓ) = 0 := by rw [he2, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hfe_deriv : 2 * f * derivative (f ^ e) = -(derivative f * f ^ e) := by
    rw [derivative_pow]
    have he_pos : 0 < e := by omega
    have hpow : f * f ^ (e - 1) = f ^ e := by
      conv_rhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have hC2e : C ((2 * e : ℕ) : ZMod ℓ) = 2 * C (e : ZMod ℓ) := by
      rw [Nat.cast_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    calc 2 * f * (C (e : ZMod ℓ) * f ^ (e - 1) * derivative f)
        = (2 * C (e : ZMod ℓ)) * (f * f ^ (e - 1)) * derivative f := by ring
      _ = C ((2 * e : ℕ) : ZMod ℓ) * f ^ e * derivative f := by rw [← hC2e, hpow]
      _ = C (-1 : ZMod ℓ) * f ^ e * derivative f := by rw [h2e]
      _ = -(derivative f * f ^ e) := by simp; ring
  induction k with
  | zero => simp [U_op, V_op]
  | succ k ih =>
    set P := (u + v * f ^ e) * X ^ (j * ℓ)
    have hdiff := congrArg derivative ih
    rw [derivative_mul, derivative_pow, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_mul, derivative_X_pow_mul_char, mul_zero, add_zero, derivative_add,
      derivative_mul] at hdiff
    have hmul := congrArg (fun q => 2 * f * q) hdiff
    have hlhs : 2 * f * (C (k : ZMod ℓ) * (2 * f) ^ (k - 1) * (2 * derivative f) *
          derivative^[k] P + (2 * f) ^ k * derivative (derivative^[k] P)) =
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f * ((2 * f) ^ k * derivative^[k] P) +
          (2 * f) ^ (k + 1) * derivative^[k + 1] P := by
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp
      · have hkp : (2 * f) * (2 * f) ^ (k - 1) = (2 * f) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hkp1 : (2 * f) * (2 * f) ^ k = (2 * f) ^ (k + 1) := by rw [pow_succ']
        have hC2k : C ((2 * k : ℕ) : ZMod ℓ) = 2 * C (k : ZMod ℓ) := by
          rw [Nat.cast_mul, map_mul, Nat.cast_ofNat, map_ofNat]
        calc 2 * f * (C (k : ZMod ℓ) * (2 * f) ^ (k - 1) * (2 * derivative f) *
              derivative^[k] P + (2 * f) ^ k * derivative (derivative^[k] P))
            = (2 * C (k : ZMod ℓ)) * derivative f *
                ((2 * f * (2 * f) ^ (k - 1)) * derivative^[k] P) +
                (2 * f * (2 * f) ^ k) * derivative (derivative^[k] P) := by ring
          _ = C ((2 * k : ℕ) : ZMod ℓ) * derivative f * ((2 * f) ^ k * derivative^[k] P) +
                (2 * f) ^ (k + 1) * derivative (derivative^[k] P) := by
              rw [← hC2k, hkp, hkp1]
    rw [hlhs, ih] at hmul
    have hrhs : 2 * f * ((derivative (U_op f k u) +
          (derivative (V_op f k v) * f ^ e + V_op f k v * derivative (f ^ e))) * X ^ (j * ℓ)) -
        C ((2 * k : ℕ) : ZMod ℓ) * derivative f *
          ((U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ)) =
        (U_op f (k + 1) u + V_op f (k + 1) v * f ^ e) * X ^ (j * ℓ) := by
      simp only [U_op, V_op, LinearMap.comp_apply, stepU, stepV, LinearMap.sub_apply,
        LinearMap.mulLeft_apply]
      have hterm : 2 * f * (V_op f k v * derivative (f ^ e)) =
          -(V_op f k v * derivative f * f ^ e) := by
        calc 2 * f * (V_op f k v * derivative (f ^ e))
            = V_op f k v * (2 * f * derivative (f ^ e)) := by ring
          _ = V_op f k v * -(derivative f * f ^ e) := by rw [hfe_deriv]
          _ = -(V_op f k v * derivative f * f ^ e) := by ring
      have hC2k1 : C ((2 * k + 1 : ℕ) : ZMod ℓ) = C ((2 * k : ℕ) : ZMod ℓ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
      calc 2 * f * ((derivative (U_op f k u) +
              (derivative (V_op f k v) * f ^ e + V_op f k v * derivative (f ^ e))) * X ^ (j * ℓ)) -
            C ((2 * k : ℕ) : ZMod ℓ) * derivative f *
              ((U_op f k u + V_op f k v * f ^ e) * X ^ (j * ℓ))
          = (2 * f * derivative (U_op f k u) + 2 * f * derivative (V_op f k v) * f ^ e +
              2 * f * (V_op f k v * derivative (f ^ e)) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * V_op f k v * f ^ e) * X ^ (j * ℓ) := by ring
        _ = (2 * f * derivative (U_op f k u) + 2 * f * derivative (V_op f k v) * f ^ e +
              -(V_op f k v * derivative f * f ^ e) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * V_op f k v * f ^ e) * X ^ (j * ℓ) := by
            rw [hterm]
        _ = ((2 * f * derivative (U_op f k u) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u) +
              (2 * f * derivative (V_op f k v) -
              (C ((2 * k : ℕ) : ZMod ℓ) + 1) * derivative f * V_op f k v) * f ^ e) * X ^ (j * ℓ) := by
            ring
        _ = ((2 * f * derivative (U_op f k u) -
              C ((2 * k : ℕ) : ZMod ℓ) * derivative f * U_op f k u) +
              (2 * f * derivative (V_op f k v) -
              C ((2 * k + 1 : ℕ) : ZMod ℓ) * derivative f * V_op f k v) * f ^ e) * X ^ (j * ℓ) := by
            rw [← hC2k1]
    linear_combination hmul + hrhs

end StepanovElliptic
