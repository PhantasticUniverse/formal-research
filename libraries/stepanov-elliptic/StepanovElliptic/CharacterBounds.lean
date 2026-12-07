import StepanovElliptic.Multiplicity
import StepanovElliptic.AuxiliaryPolynomial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameterized Character-Sum Bounds via Stepanov's Polynomial Method

Proves:
1. `stepanov_card_mul_le`: General parameterized auxiliary-polynomial estimate
   `m * |S_ε| ≤ (J - 1) * ℓ + I + 3 * ((ℓ - 1) / 2)` for any valid `(I, J, m)` over prime `ℓ ≥ 5`.
2. `stepanov_card_le_sqrt`: Square-root instantiation (`m = ⌊√ℓ / 2⌋`, `I = m^2 - 1`,
   `J = ⌊m / 2⌋ + 2`) for prime `ℓ ≥ 4096`, giving
   `(|S_ε| : ℝ) ≤ (ℓ : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ)`.
3. `stepanov_card_le_rpow`: Immediate `ℓ^(3/4)` corollary `(|S_ε| : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ)`.
-/

namespace StepanovElliptic

open Polynomial

/-- **General parameterized Stepanov bound:** for any prime `ℓ ≥ 5`, `A, B, ε : ZMod ℓ` with
`ε ∈ {1, -1}`, and any parameters `I, J, m : ℕ` satisfying `m ≤ ℓ`, `4 * I + 3 < ℓ`, and
`m * (I + J + 2 * m) < 2 * (J * I)`, the set `S_ε = {x : ZMod ℓ | f(x)^((ℓ-1)/2) = ε}`
(where `f(X) = X^3 + A X + B`) satisfies
`m * S_ε.card ≤ (J - 1) * ℓ + I + 3 * ((ℓ - 1) / 2)`. -/
theorem stepanov_card_mul_le {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_ge : 5 ≤ ℓ)
    (A B ε : ZMod ℓ) (hε : ε = 1 ∨ ε = -1)
    (I J m : ℕ) (hm_le_ℓ : m ≤ ℓ) (hI_lt : 4 * I + 3 < ℓ)
    (hdim : m * (I + J + 2 * m) < 2 * (J * I)) :
    let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
    let S : Finset (ZMod ℓ) := Finset.univ.filter fun x => (f.eval x) ^ ((ℓ - 1) / 2) = ε
    m * S.card ≤ (J - 1) * ℓ + I + 3 * ((ℓ - 1) / 2) := by
  intro f S
  have hℓ_prime : ℓ.Prime := Fact.out
  have hℓ_odd : ℓ % 2 = 1 := by
    have := hℓ_prime.eq_two_or_odd; omega
  set e := (ℓ - 1) / 2
  have hf_deg : f.natDegree = 3 := by
    have h1 : (C A * X + C B).natDegree ≤ 1 := by
      calc (C A * X + C B).natDegree
          ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
        _ = 1 := by decide
    have hX3 : (X ^ 3 : (ZMod ℓ)[X]).natDegree = 3 := natDegree_X_pow 3
    have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt (by omega), hX3]
  have hf_monic : f.Monic := by
    have h1 : (C A * X + C B).natDegree < (X ^ 3 : (ZMod ℓ)[X]).natDegree := by
      have : (C A * X + C B).natDegree ≤ 1 := by
        calc (C A * X + C B).natDegree
            ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
          _ = 1 := by decide
      rw [natDegree_X_pow]; omega
    have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
    rw [this]
    exact (monic_X_pow 3).add_of_left (degree_lt_degree h1)
  obtain ⟨c, d, hcd_ne, heval_zero⟩ := exists_stepanov_coeffs f ε I J m (by omega) hdim
  let mk (v : Fin I → ZMod ℓ) : (ZMod ℓ)[X] := ∑ i : Fin I, C (v i) * X ^ (i : ℕ)
  have hmk_coeff : ∀ (v : Fin I → ZMod ℓ) (r : ℕ), I ≤ r → (mk v).coeff r = 0 := fun v r hr => by
    simp only [mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : r ≠ (i : ℕ) := by omega
    simp [this]
  let U : (ZMod ℓ)[X] := ∑ j : Fin J, mk (c j) * X ^ ((j : ℕ) * ℓ)
  let V : (ZMod ℓ)[X] := ∑ j : Fin J, mk (d j) * X ^ ((j : ℕ) * ℓ)
  let P : (ZMod ℓ)[X] := U + V * f ^ e
  have hI_lt_ℓ : I < ℓ := by omega
  have hcoeff_block : ∀ (a : Fin J → Fin I → ZMod ℓ) (j : Fin J) (i : Fin I),
      (∑ j' : Fin J, mk (a j') * X ^ ((j' : ℕ) * ℓ)).coeff ((i : ℕ) + (j : ℕ) * ℓ) = a j i := by
    intro a j i
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_mul_X_pow']
      have hge : (j : ℕ) * ℓ ≤ (i : ℕ) + (j : ℕ) * ℓ := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel, mk, finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i' _ hi'
        have hne : (i : ℕ) ≠ (i' : ℕ) := fun h => hi' (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j' _ hj'
      by_cases hge : (j' : ℕ) * ℓ ≤ (i : ℕ) + (j : ℕ) * ℓ
      · rw [coeff_mul_X_pow', if_pos hge]
        have hlt_j : (j' : ℕ) < (j : ℕ) := by
          by_contra hnot
          have hle_j : (j : ℕ) + 1 ≤ (j' : ℕ) := by
            have hne : (j' : ℕ) ≠ (j : ℕ) := fun h => hj' (Fin.ext h)
            omega
          have hmul : ((j : ℕ) + 1) * ℓ ≤ (j' : ℕ) * ℓ := Nat.mul_le_mul_right ℓ hle_j
          rw [add_mul, one_mul] at hmul
          have : (i : ℕ) < ℓ := lt_trans i.isLt hI_lt_ℓ
          omega
        have hbig : I ≤ (i : ℕ) + (j : ℕ) * ℓ - (j' : ℕ) * ℓ := by
          have hmul : ((j' : ℕ) + 1) * ℓ ≤ (j : ℕ) * ℓ := Nat.mul_le_mul_right ℓ hlt_j
          rw [add_mul, one_mul] at hmul
          omega
        exact hmk_coeff (a j') _ hbig
      · rw [coeff_mul_X_pow', if_neg hge]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdeg_mod_lt : ∀ (a : Fin J → Fin I → ZMod ℓ),
      let Q := ∑ j' : Fin J, mk (a j') * X ^ ((j' : ℕ) * ℓ)
      Q ≠ 0 → Q.natDegree % ℓ < I ∧ Q.natDegree < J * ℓ := by
    intro a Q hQ
    have hcoeff_ne : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    rw [finsetSum_coeff] at hcoeff_ne
    obtain ⟨j', _, hj'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    by_cases hge : (j' : ℕ) * ℓ ≤ Q.natDegree
    · rw [coeff_mul_X_pow', if_pos hge] at hj'ne
      have hlt_I : Q.natDegree - (j' : ℕ) * ℓ < I := by
        by_contra hbig
        push Not at hbig
        exact hj'ne (hmk_coeff (a j') _ hbig)
      have hQ_eq : Q.natDegree = (Q.natDegree - (j' : ℕ) * ℓ) + (j' : ℕ) * ℓ := by omega
      have hmod : Q.natDegree % ℓ = Q.natDegree - (j' : ℕ) * ℓ := by
        conv_lhs => rw [hQ_eq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_trans hlt_I hI_lt_ℓ)]
      refine ⟨by omega, ?_⟩
      have hmul : ((j' : ℕ) + 1) * ℓ ≤ J * ℓ := Nat.mul_le_mul_right ℓ j'.isLt
      rw [add_mul, one_mul] at hmul
      omega
    · rw [coeff_mul_X_pow', if_neg hge] at hj'ne
      exact absurd rfl hj'ne
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hcd_ne
      ext j i
      · have := hcoeff_block c j i
        simpa [U, hboth.1] using this.symm
      · have := hcoeff_block d j i
        simpa [V, hboth.2] using this.symm
    have hfe_monic : (f ^ e).Monic := hf_monic.pow e
    have hfe_ne : f ^ e ≠ 0 := hfe_monic.ne_zero
    have hfe_deg : (f ^ e).natDegree = 3 * e := by
      rw [hf_monic.natDegree_pow, hf_deg]; ring
    have hU_eq : U = -(V * f ^ e) := eq_neg_of_add_eq_zero_left hP0
    have hU_ne : U ≠ 0 := by
      rcases hUV_ne with hU | hV
      · exact hU
      · rw [hU_eq, neg_ne_zero]; exact mul_ne_zero hV hfe_ne
    have hV_ne : V ≠ 0 := by
      intro hV0; rw [hV0, zero_mul, neg_zero] at hU_eq; exact hU_ne hU_eq
    have hdeg_eq : U.natDegree = V.natDegree + 3 * e := by
      rw [hU_eq, natDegree_neg, natDegree_mul hV_ne hfe_ne, hfe_deg]
    have hU_mod : U.natDegree % ℓ < I := (hdeg_mod_lt c hU_ne).1
    have hV_mod : V.natDegree % ℓ < I := (hdeg_mod_lt d hV_ne).1
    have h3e : 3 * e = ℓ + (ℓ - 3) / 2 := by omega
    have hmod_rhs : (V.natDegree + 3 * e) % ℓ = V.natDegree % ℓ + (ℓ - 3) / 2 := by
      have hsum_lt : V.natDegree % ℓ + (ℓ - 3) / 2 < ℓ := by omega
      rw [h3e, show V.natDegree + (ℓ + (ℓ - 3) / 2) = (V.natDegree + (ℓ - 3) / 2) + 1 * ℓ by omega,
        Nat.add_mul_mod_self_right, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : (ℓ - 3) / 2 < ℓ),
        Nat.mod_eq_of_lt hsum_lt]
    rw [hdeg_eq, hmod_rhs] at hU_mod
    omega
  have hdvd_S : ∀ x ∈ S, (X - C x) ^ m ∣ P := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply pow_sub_dvd_of_iterate_derivative_eval_zero m hm_le_ℓ x P
    intro k hk
    have hP_sum : P = ∑ j : Fin J, (mk (c j) + mk (d j) * f ^ e) * X ^ ((j : ℕ) * ℓ) := by
      simp only [P, U, V, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    have hderiv_P : (2 * f) ^ k * derivative^[k] P =
        ∑ j : Fin J, (U_op f k (mk (c j)) + V_op f k (mk (d j)) * f ^ e) *
          X ^ ((j : ℕ) * ℓ) := by
      have hlin : ∀ t : ℕ, derivative^[t] P =
          ∑ j : Fin J, derivative^[t] ((mk (c j) + mk (d j) * f ^ e) * X ^ ((j : ℕ) * ℓ)) := by
        intro t
        rw [hP_sum]
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Function.iterate_succ_apply', iht, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Function.iterate_succ_apply']
      rw [hlin k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => iterate_derivative_term hℓ_odd f _ _ j k
    have heval_eq : ((2 * f) ^ k * derivative^[k] P).eval x =
        (∑ j : Fin J, (U_op f k (mk (c j)) + C ε * V_op f k (mk (d j))) * X ^ (j : ℕ)).eval x := by
      rw [hderiv_P]
      simp only [eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hxpow : x ^ ((j : ℕ) * ℓ) = x ^ (j : ℕ) := by
        rw [mul_comm, pow_mul, ZMod.pow_card]
      rw [hxpow, hx]
      ring
    rw [heval_zero k hk, eval_zero, eval_mul, eval_pow, eval_mul, eval_ofNat] at heval_eq
    have h2ne : (2 : ZMod ℓ) ≠ 0 := by
      rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    have hfx_ne : f.eval x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : e ≠ 0)] at hx
      rcases hε with rfl | rfl
      · exact zero_ne_one hx
      · exact zero_ne_one (neg_eq_zero.mp hx.symm).symm
    exact (mul_eq_zero.mp heval_eq).resolve_left (pow_ne_zero k (mul_ne_zero h2ne hfx_ne))
  have hprod_dvd : (∏ x ∈ S, (X - C x) ^ m) ∣ P := prod_pow_sub_dvd S m P hdvd_S
  have hprod_deg : (∏ x ∈ S, (X - C x) ^ m).natDegree = m * S.card := by
    have hmonic : ∀ x ∈ S, ((X - C x) ^ m).Monic := fun x _ => (monic_X_sub_C x).pow m
    rw [natDegree_prod_of_monic _ _ hmonic]
    simp only [Monic.natDegree_pow (monic_X_sub_C _), natDegree_X_sub_C, mul_one,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hmS_le : m * S.card ≤ P.natDegree := by
    rw [← hprod_deg]
    exact natDegree_le_of_dvd hprod_dvd hP_ne
  have hP_deg_le : P.natDegree ≤ (J - 1) * ℓ + I + 3 * e := by
    have hU_le : U.natDegree ≤ (J - 1) * ℓ + I := by
      by_cases hU0 : U = 0
      · simp [hU0]
      · have h1 := hdeg_mod_lt c hU0
        have : U.natDegree = ℓ * (U.natDegree / ℓ) + U.natDegree % ℓ := (Nat.div_add_mod _ _).symm
        have hdiv : U.natDegree / ℓ ≤ J - 1 := by
          have : U.natDegree / ℓ < J := Nat.div_lt_of_lt_mul (by linarith [h1.2])
          omega
        nlinarith [h1.1]
    have hV_le : V.natDegree ≤ (J - 1) * ℓ + I := by
      by_cases hV0 : V = 0
      · simp [hV0]
      · have h1 := hdeg_mod_lt d hV0
        have : V.natDegree = ℓ * (V.natDegree / ℓ) + V.natDegree % ℓ := (Nat.div_add_mod _ _).symm
        have hdiv : V.natDegree / ℓ ≤ J - 1 := by
          have : V.natDegree / ℓ < J := Nat.div_lt_of_lt_mul (by linarith [h1.2])
          omega
        nlinarith [h1.1]
    have hfe_deg : (f ^ e).natDegree = 3 * e := by
      rw [hf_monic.natDegree_pow, hf_deg]; ring
    have hVfe_le : (V * f ^ e).natDegree ≤ (J - 1) * ℓ + I + 3 * e := by
      have := natDegree_mul_le (p := V) (q := f ^ e)
      omega
    calc P.natDegree = (U + V * f ^ e).natDegree := rfl
      _ ≤ max U.natDegree (V * f ^ e).natDegree := natDegree_add_le _ _
      _ ≤ (J - 1) * ℓ + I + 3 * e := max_le (by omega) hVfe_le
  exact le_trans hmS_le hP_deg_le

/-- **Square-root Stepanov bound (Stepanov 1969):** for any prime `ℓ ≥ 4096`, `A, B, ε : ZMod ℓ`
with `ε ∈ {1, -1}`, choosing `m = ⌊√ℓ / 2⌋`, `I = m^2 - 1`, `J = ⌊m / 2⌋ + 2` yields
`(S_ε.card : ℝ) ≤ (ℓ : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ)`. -/
theorem stepanov_card_le_sqrt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_ge : 4096 ≤ ℓ)
    (A B ε : ZMod ℓ) (hε : ε = 1 ∨ ε = -1) :
    let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
    let S : Finset (ZMod ℓ) := Finset.univ.filter fun x => (f.eval x) ^ ((ℓ - 1) / 2) = ε
    (S.card : ℝ) ≤ (ℓ : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ) := by
  intro f S
  set e := (ℓ - 1) / 2
  set s := Nat.sqrt ℓ
  set m := s / 2
  have hs_ge : 64 ≤ s := (Nat.le_sqrt).mpr (by omega)
  have hm_ge : 32 ≤ m := by omega
  have hs_sq_le : s * s ≤ ℓ := Nat.sqrt_le ℓ
  have hℓ_lt_s1 : ℓ < (s + 1) * (s + 1) := Nat.lt_succ_sqrt ℓ
  have h4m2_le : 4 * m ^ 2 ≤ ℓ := by
    have h2m : 2 * m ≤ s := by omega
    have hmul : (2 * m) * (2 * m) ≤ s * s := Nat.mul_le_mul h2m h2m
    calc 4 * m ^ 2 = (2 * m) * (2 * m) := by ring
      _ ≤ s * s := hmul
      _ ≤ ℓ := hs_sq_le
  have hℓ_lt_2m2 : ℓ < 4 * (m + 1) ^ 2 := by
    have hs1 : s + 1 ≤ 2 * (m + 1) := by omega
    have hmul : (s + 1) * (s + 1) ≤ (2 * (m + 1)) * (2 * (m + 1)) := Nat.mul_le_mul hs1 hs1
    calc ℓ < (s + 1) * (s + 1) := hℓ_lt_s1
      _ ≤ (2 * (m + 1)) * (2 * (m + 1)) := hmul
      _ = 4 * (m + 1) ^ 2 := by ring
  set I := m ^ 2 - 1
  set J := m / 2 + 2
  have hI_lt : 4 * I + 3 < ℓ := by
    have hm1 : 1 ≤ m ^ 2 := by nlinarith
    have h4I : 4 * I + 3 = 4 * m ^ 2 - 1 := by omega
    omega
  have hm_le_ℓ : m ≤ ℓ := by nlinarith
  have hdim : m * (I + J + 2 * m) < 2 * (J * I) := by
    have h2J : m + 3 ≤ 2 * J := by omega
    have h2J_le : 2 * J ≤ m + 4 := by omega
    have hI_eq : I + 1 = m ^ 2 := by
      have : 1 ≤ m ^ 2 := by nlinarith
      omega
    have h2JI : (m + 3) * I ≤ 2 * (J * I) := by
      calc (m + 3) * I ≤ (2 * J) * I := Nat.mul_le_mul_right I h2J
        _ = 2 * (J * I) := by ring
    nlinarith
  have hmS_le : m * S.card ≤ (J - 1) * ℓ + I + 3 * e :=
    stepanov_card_mul_le (by omega) A B ε hε I J m hm_le_ℓ hI_lt hdim
  have hbound_nat : m * S.card ≤ (m / 2) * ℓ + 3 * ℓ := by
    have hJ1 : J - 1 = m / 2 + 1 := by omega
    have h2e : 2 * e ≤ ℓ := by omega
    have h4I : 4 * I ≤ ℓ := by omega
    rw [hJ1] at hmS_le
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hbound_real : (m : ℝ) * (S.card : ℝ) ≤ ((m : ℝ) / 2) * (ℓ : ℝ) + 3 * (ℓ : ℝ) := by
    have h1 : ((m * S.card : ℕ) : ℝ) ≤ (((m / 2) * ℓ + 3 * ℓ : ℕ) : ℝ) := by
      exact_mod_cast hbound_nat
    have hdiv2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
      have : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1
    nlinarith
  have hS_le : (S.card : ℝ) ≤ (ℓ : ℝ) / 2 + 3 * (ℓ : ℝ) / (m : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hbound_real (le_of_lt hm_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hm_pos)] at h1
    calc (S.card : ℝ) ≤ ((m : ℝ) / 2 * (ℓ : ℝ) + 3 * (ℓ : ℝ)) / (m : ℝ) := h1
      _ = (ℓ : ℝ) / 2 + 3 * (ℓ : ℝ) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    have hlt_R : (ℓ : ℝ) ≤ (2 * ((m : ℝ) + 1)) ^ 2 := by
      have h1 : (ℓ : ℝ) < (4 * (m + 1) ^ 2 : ℕ) := by exact_mod_cast hℓ_lt_2m2
      push_cast at h1
      linarith
    have h1 := Real.sqrt_le_sqrt hlt_R
    rw [Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hm1_le : (m : ℝ) + 1 ≤ (33 / 32 : ℝ) * (m : ℝ) := by
    have : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hsqrt_m : Real.sqrt (ℓ : ℝ) ≤ (33 / 16 : ℝ) * (m : ℝ) := by linarith
  have h3_le : 3 * (ℓ : ℝ) / (m : ℝ) ≤ (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hsq : Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hℓ_pos)
    calc 3 * (ℓ : ℝ)
        = 3 * (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) := by rw [hsq]
      _ ≤ 3 * (((33 / 16 : ℝ) * (m : ℝ)) * Real.sqrt (ℓ : ℝ)) := by gcongr
      _ = (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ) * (m : ℝ) := by ring
  linarith

/-- Immediate `ℓ^(3/4)` corollary of `stepanov_card_le_sqrt`. -/
theorem stepanov_card_le_rpow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_ge : 4096 ≤ ℓ)
    (A B ε : ZMod ℓ) (hε : ε = 1 ∨ ε = -1) :
    let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
    let S : Finset (ZMod ℓ) := Finset.univ.filter fun x => (f.eval x) ^ ((ℓ - 1) / 2) = ε
    (S.card : ℝ) ≤ (ℓ : ℝ) / 2 + 6 * (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
  intro f S
  have h1 := stepanov_card_le_sqrt hℓ_ge A B ε hε
  have hℓ_ge_R : (4096 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hsqrt_eq : Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (ℓ : ℝ)
  have hrpow_le : (ℓ : ℝ) ^ (1 / 2 : ℝ) * (8 : ℝ) ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
    have h8 : (8 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : (4096 : ℝ) ^ (1 / 4 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hℓ_ge_R (by norm_num)
      have h4096 : (4096 : ℝ) ^ (1 / 4 : ℝ) = 8 := by
        have : (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    calc (ℓ : ℝ) ^ (1 / 2 : ℝ) * (8 : ℝ)
        ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) * (ℓ : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = (ℓ : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ)) := (Real.rpow_add hℓ_pos _ _).symm
      _ = (ℓ : ℝ) ^ (3 / 4 : ℝ) := by norm_num
  dsimp only at h1
  rw [hsqrt_eq] at h1
  have hnn : (0 : ℝ) ≤ (ℓ : ℝ) ^ (1 / 2 : ℝ) := by positivity
  linarith

end StepanovElliptic
