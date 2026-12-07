import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Derivative Vanishing and Polynomial Root Multiplicity in Characteristic `p`

Provides the characteristic-`p` multiplicity criterion (`pow_sub_dvd_of_iterate_derivative_eval_zero`)
and pairwise-coprime product divisibility (`prod_pow_sub_dvd`) used by Stepanov's polynomial method.
-/

namespace StepanovElliptic

open Polynomial

/-- If derivatives of `P` of orders `0, ..., m - 1` vanish at `x` in `ZMod ℓ` with `m ≤ ℓ`
(`ℓ` prime), then `(X - C x) ^ m ∣ P`. -/
lemma pow_sub_dvd_of_iterate_derivative_eval_zero {ℓ : ℕ} [Fact ℓ.Prime]
    (m : ℕ) (hm : m ≤ ℓ) (x : ZMod ℓ) :
    ∀ P : (ZMod ℓ)[X], (∀ k < m, (derivative^[k] P).eval x = 0) →
      (X - C x) ^ m ∣ P := by
  induction m with
  | zero => intro P _; simp
  | succ m ih =>
    intro P hP
    have hP0 : P.eval x = 0 := hP 0 (by omega)
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hP0
    have hQ_deriv : ∀ k < m, (derivative^[k] Q).eval x = 0 := by
      intro k hk
      have h1 : (derivative^[k + 1] P).eval x = 0 := hP (k + 1) (by omega)
      rw [hQ] at h1
      have hleib : ∀ n : ℕ, ∀ R : (ZMod ℓ)[X],
          (derivative^[n + 1] ((X - C x) * R)).eval x =
            ((n + 1 : ℕ) : ZMod ℓ) * (derivative^[n] R).eval x := by
        intro n
        induction n with
        | zero =>
          intro R
          simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
        | succ n ihn =>
          intro R
          rw [Function.iterate_succ_apply]
          have hstep : derivative ((X - C x) * R) = R + (X - C x) * derivative R := by
            simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
          have hadd : ∀ t : ℕ, ∀ p q : (ZMod ℓ)[X],
              derivative^[t] (p + q) = derivative^[t] p + derivative^[t] q := by
            intro t
            induction t with
            | zero => intros; rfl
            | succ t iht =>
              intro p q
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', iht, map_add]
          rw [hstep, hadd, eval_add, ihn (derivative R)]
          rw [← Function.iterate_succ_apply derivative n R]
          push_cast; ring
      rw [hleib k Q] at h1
      have hkne : ((k + 1 : ℕ) : ZMod ℓ) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp h1).resolve_left hkne
    obtain ⟨R, hR⟩ := ih (by omega) Q hQ_deriv
    refine ⟨R, ?_⟩
    rw [hQ, hR, pow_succ']
    ring

/-- Product of `(X - C x) ^ m` over a finset `S` divides `P` if each `(X - C x) ^ m ∣ P`. -/
lemma prod_pow_sub_dvd {F : Type*} [Field F] [DecidableEq F] (S : Finset F) (m : ℕ)
    (P : F[X]) (h : ∀ x ∈ S, (X - C x) ^ m ∣ P) :
    (∏ x ∈ S, (X - C x) ^ m) ∣ P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have h1 : (X - C a) ^ m ∣ P := h a (Finset.mem_insert_self a s)
    have h2 : (∏ x ∈ s, (X - C x) ^ m) ∣ P :=
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hcop : IsCoprime ((X - C a) ^ m) (∏ x ∈ s, (X - C x) ^ m) := by
      apply IsCoprime.prod_right
      intro b hb
      apply IsCoprime.pow
      have hab : a ≠ b := fun h => has (h ▸ hb)
      have hinv : a - b ≠ 0 := sub_ne_zero.mpr hab
      refine ⟨C (-(a - b)⁻¹), C ((a - b)⁻¹), ?_⟩
      have : C (-(a - b)⁻¹) * (X - C a) + C ((a - b)⁻¹) * (X - C b) =
          C ((a - b)⁻¹ * (a - b)) := by
        simp only [map_neg, map_mul, map_sub]
        ring
      rw [this, inv_mul_cancel₀ hinv, map_one]
    exact hcop.mul_dvd h1 h2


end StepanovElliptic
