import Mathlib

/-!
# Local Polynomial Invariance for `j = 1728` Weierstrass Curves over DVRs

For any discrete valuation ring `R` with fraction field `K` of characteristic `0` satisfying the
unramified-at-2 condition (`v(2) = 1 ∨ ∀ x ∈ K, v(x) < 1 → v(x) ≤ v(2)`, using Mathlib's
multiplicative valuation where `v(x) = 1` means `x` is a unit), and any two isomorphic
Weierstrass curves `W₁, W₂ = C • W₁` over `K` with `W₁.Δ ≠ 0` and `W₁.c₄ ^ 3 = 1728 * W₁.Δ`,
we prove `W₁.localPolynomial R = W₂.localPolynomial R`.
-/

namespace LocalPolyInvariance

open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum

section PointEquiv

variable {F : Type*} [Field F]

/-- Under an admissible `VariableChange F`, the affine Weierstrass equation transforms
by a factor of `(C.u : F)⁻¹ ^ 6`. -/
lemma equation_variableChange_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation ((C.u : F)⁻¹ ^ 2 * (x - C.r))
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ↔ W.toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
  have hu : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero C.u)
  have hpow : ((C.u : F)⁻¹ ^ 6) ≠ 0 := pow_ne_zero 6 hu
  have hpoly :
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
        (C • W).a₁ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) *
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
        (C • W).a₃ * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
      (((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 3 +
        (C • W).a₂ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
        (C • W).a₄ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + (C • W).a₆) =
      (C.u : F)⁻¹ ^ 6 *
        (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
    ring
  constructor
  · intro h
    have h0 : ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
        (C • W).a₁ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) *
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
        (C • W).a₃ * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
      (((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 3 +
        (C • W).a₂ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
        (C • W).a₄ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + (C • W).a₆) = 0 := sub_eq_zero.mpr h
    rw [hpoly, mul_eq_zero] at h0
    exact sub_eq_zero.mp (h0.resolve_left hpow)
  · intro h
    have h0 : y ^ 2 + W.a₁ * x * y + W.a₃ * y -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 := sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    rw [hpoly, h0, mul_zero]

/-- Two elliptic curves over a field `F` related by a `VariableChange F` have
equipotent sets of affine points. -/
noncomputable def affinePointEquivOfVariableChange (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    W.toAffine.Point ≃ (C • W).toAffine.Point := by
  haveI hCW : (C • W).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, variableChange_Δ]
    exact IsUnit.mul (Units.isUnit (C.u⁻¹ ^ 12)) (W.isElliptic_iff.mp ‹W.IsElliptic›)
  have hu_inv : (C.u : F)⁻¹ * (C.u : F) = 1 := inv_mul_cancel₀ (Units.ne_zero C.u)
  have hu_mul : (C.u : F) * (C.u : F)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero C.u)
  have hfwd : ∀ x y : F, W.toAffine.Nonsingular x y →
      (C • W).toAffine.Nonsingular ((C.u : F)⁻¹ ^ 2 * (x - C.r))
        ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y h
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular] at h ⊢
    exact (equation_variableChange_iff W C x y).mpr h
  have hbwd : ∀ x' y' : F, (C • W).toAffine.Nonsingular x' y' →
      W.toAffine.Nonsingular ((C.u : F) ^ 2 * x' + C.r)
        ((C.u : F) ^ 3 * y' + C.s * ((C.u : F) ^ 2 * x') + C.t) := by
    intro x' y' h
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular] at h ⊢
    apply (equation_variableChange_iff W C _ _).mp
    have hx : (C.u : F)⁻¹ ^ 2 * ((C.u : F) ^ 2 * x' + C.r - C.r) = x' := by
      calc (C.u : F)⁻¹ ^ 2 * ((C.u : F) ^ 2 * x' + C.r - C.r)
          = ((C.u : F)⁻¹ * (C.u : F)) ^ 2 * x' := by ring
        _ = x' := by rw [hu_inv]; ring
    have hy : (C.u : F)⁻¹ ^ 3 *
        ((C.u : F) ^ 3 * y' + C.s * ((C.u : F) ^ 2 * x') + C.t -
          C.s * ((C.u : F) ^ 2 * x' + C.r - C.r) - C.t) = y' := by
      calc (C.u : F)⁻¹ ^ 3 *
            ((C.u : F) ^ 3 * y' + C.s * ((C.u : F) ^ 2 * x') + C.t -
              C.s * ((C.u : F) ^ 2 * x' + C.r - C.r) - C.t)
          = ((C.u : F)⁻¹ * (C.u : F)) ^ 3 * y' := by ring
        _ = y' := by rw [hu_inv]; ring
    rwa [hx, hy]
  refine
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some _ _ (hfwd x y h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x' y' h => .some _ _ (hbwd x' y' h)
      left_inv := ?_
      right_inv := ?_ }
  · intro P
    cases P with
    | zero => rfl
    | some x y h =>
      dsimp only
      congr 1
      · calc (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r
            = ((C.u : F) * (C.u : F)⁻¹) ^ 2 * (x - C.r) + C.r := by ring
          _ = x := by rw [hu_mul]; ring
      · calc (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
              C.s * ((C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r))) + C.t
            = ((C.u : F) * (C.u : F)⁻¹) ^ 3 * (y - C.s * (x - C.r) - C.t) +
              C.s * (((C.u : F) * (C.u : F)⁻¹) ^ 2 * (x - C.r)) + C.t := by ring
          _ = y := by rw [hu_mul]; ring
  · intro P
    cases P with
    | zero => rfl
    | some x' y' h =>
      dsimp only
      congr 1
      · calc (C.u : F)⁻¹ ^ 2 * ((C.u : F) ^ 2 * x' + C.r - C.r)
            = ((C.u : F)⁻¹ * (C.u : F)) ^ 2 * x' := by ring
          _ = x' := by rw [hu_inv]; ring
      · calc (C.u : F)⁻¹ ^ 3 * ((C.u : F) ^ 3 * y' + C.s * ((C.u : F) ^ 2 * x') + C.t -
              C.s * ((C.u : F) ^ 2 * x' + C.r - C.r) - C.t)
            = ((C.u : F)⁻¹ * (C.u : F)) ^ 3 * y' := by ring
          _ = y' := by rw [hu_inv]; ring

end PointEquiv

section LocalDVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- In a DVR `R` with fraction field `K`, every natural number has valuation `≤ 1`. -/
private lemma val_nat_le_one (n : ℕ) :
    valuation K (maximalIdeal R) (n : K) ≤ 1 := by
  have h : (n : K) = algebraMap R K (n : R) := by simp
  rw [h]
  exact valuation_le_one (maximalIdeal R) (n : R)

/-- In a DVR `R` with fraction field `K`, every element of `K` with valuation `≤ 1` lies in `R`. -/
private lemma exists_lift_of_val_le_one {x : K}
    (hx : valuation K (maximalIdeal R) x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb0
  have ha0 : a ≠ 0 := by
    intro h; rw [h, map_zero, zero_div] at hab; exact hx0 hab.symm
  have haK : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha0
  obtain ⟨c, hr | hq⟩ := ValuationRing.cond b a
  · refine ⟨c, ?_⟩
    rw [← hab, ← hr, map_mul, mul_div_cancel_left₀ _ hbK]
  · by_cases hqu : IsUnit c
    · obtain ⟨u, rfl⟩ := hqu
      refine ⟨(u⁻¹ : Rˣ), ?_⟩
      rw [← hab, ← hq, map_mul]
      have hu1 : algebraMap R K (u : R) * algebraMap R K ((u⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul]; simp
      have hdiv : algebraMap R K a / (algebraMap R K a * algebraMap R K (u : R)) =
          algebraMap R K ((u⁻¹ : Rˣ) : R) := by
        rw [div_eq_iff (mul_ne_zero haK (by
          intro h0; rw [h0, zero_mul] at hu1; exact zero_ne_one hu1))]
        calc algebraMap R K a
            = algebraMap R K a * 1 := (mul_one _).symm
          _ = algebraMap R K a * (algebraMap R K (u : R) * algebraMap R K ((u⁻¹ : Rˣ) : R)) := by
              rw [hu1]
          _ = algebraMap R K ((u⁻¹ : Rˣ) : R) * (algebraMap R K a * algebraMap R K (u : R)) := by
              ring
      exact hdiv.symm
    · exfalso
      have hqm : c ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal c).mpr hqu
      have hqv : valuation K (maximalIdeal R) (algebraMap R K c) < 1 :=
        (valuation_lt_one_iff_mem (maximalIdeal R) c).mpr hqm
      have hva_pos : (0 : WithZero (Multiplicative ℤ)) <
          valuation K (maximalIdeal R) (algebraMap R K a) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr haK)
      have hvb_lt : valuation K (maximalIdeal R) (algebraMap R K b) <
          valuation K (maximalIdeal R) (algebraMap R K a) := by
        rw [← hq, map_mul, map_mul]
        calc valuation K (maximalIdeal R) (algebraMap R K a) *
              valuation K (maximalIdeal R) (algebraMap R K c)
            < valuation K (maximalIdeal R) (algebraMap R K a) * 1 :=
              mul_lt_mul_of_pos_left hqv hva_pos
          _ = valuation K (maximalIdeal R) (algebraMap R K a) := mul_one _
      have hdiv : valuation K (maximalIdeal R) x =
          valuation K (maximalIdeal R) (algebraMap R K a) /
          valuation K (maximalIdeal R) (algebraMap R K b) := by
        rw [← hab, map_div₀]
      have hvb_pos : (0 : WithZero (Multiplicative ℤ)) <
          valuation K (maximalIdeal R) (algebraMap R K b) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hbK)
      have hle : valuation K (maximalIdeal R) (algebraMap R K a) ≤
          valuation K (maximalIdeal R) (algebraMap R K b) := by
        rw [hdiv] at hx
        have := mul_le_mul_left hx (valuation K (maximalIdeal R) (algebraMap R K b))
        rwa [div_mul_cancel₀ _ (ne_of_gt hvb_pos), one_mul] at this
      exact not_lt_of_ge hle hvb_lt

/-- An element `r : R` with valuation `1` is a unit of `R`. -/
private lemma isUnit_of_val_eq_one {r : R}
    (hr : valuation K (maximalIdeal R) (algebraMap R K r) = 1) :
    IsUnit r := by
  by_contra hnu
  have hm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hnu
  have hlt : valuation K (maximalIdeal R) (algebraMap R K r) < 1 :=
    (valuation_lt_one_iff_mem (maximalIdeal R) r).mpr hm
  exact ne_of_lt hlt hr

/-- Coefficients of an `IsIntegral R` Weierstrass curve have valuation `≤ 1`. -/
private lemma val_coeffs_le_one (W : WeierstrassCurve K) [IsIntegral R W] :
    valuation K (maximalIdeal R) W.a₁ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₂ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₃ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₄ ≤ 1 ∧
    valuation K (maximalIdeal R) W.a₆ ≤ 1 := by
  have h := baseChange_integralModel_eq R W
  set I := integralModel R W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : W.a₁ = algebraMap R K I.a₁ := by rw [← h]; rfl
    rw [this]; exact valuation_le_one (maximalIdeal R) I.a₁
  · have : W.a₂ = algebraMap R K I.a₂ := by rw [← h]; rfl
    rw [this]; exact valuation_le_one (maximalIdeal R) I.a₂
  · have : W.a₃ = algebraMap R K I.a₃ := by rw [← h]; rfl
    rw [this]; exact valuation_le_one (maximalIdeal R) I.a₃
  · have : W.a₄ = algebraMap R K I.a₄ := by rw [← h]; rfl
    rw [this]; exact valuation_le_one (maximalIdeal R) I.a₄
  · have : W.a₆ = algebraMap R K I.a₆ := by rw [← h]; rfl
    rw [this]; exact valuation_le_one (maximalIdeal R) I.a₆

/-- `c₄ ^ 3 = 1728 * Δ` is preserved under any `VariableChange K`. -/
private lemma c4_cube_eq_1728_Δ_variableChange {W : WeierstrassCurve K}
    (h : W.c₄ ^ 3 = 1728 * W.Δ) (C : VariableChange K) :
    (C • W).c₄ ^ 3 = 1728 * (C • W).Δ := by
  rw [variableChange_c₄, variableChange_Δ]
  simp only [Units.val_inv_eq_inv_val]
  calc ((C.u : K)⁻¹ ^ 4 * W.c₄) ^ 3
      = (C.u : K)⁻¹ ^ 12 * W.c₄ ^ 3 := by ring
    _ = (C.u : K)⁻¹ ^ 12 * (1728 * W.Δ) := by rw [h]
    _ = 1728 * ((C.u : K)⁻¹ ^ 12 * W.Δ) := by ring

/-- Any minimal Weierstrass curve with `c₄ ^ 3 = 1728 * Δ` cannot have multiplicative reduction. -/
private lemma not_hasMultiplicativeReduction_of_c4_cube {W : WeierstrassCurve K}
    [IsMinimal R W] (h : W.c₄ ^ 3 = 1728 * W.Δ) :
    ¬ W.HasMultiplicativeReduction R := by
  intro hm
  have hΔ : valuation K (maximalIdeal R) W.Δ < 1 := hm.badReduction
  have hc4 : valuation K (maximalIdeal R) W.c₄ = 1 := hm.multiplicativeReduction
  have h1728 : valuation K (maximalIdeal R) (1728 : K) ≤ 1 := by
    simpa using val_nat_le_one R (K := K) 1728
  have hval : valuation K (maximalIdeal R) (W.c₄ ^ 3) =
      valuation K (maximalIdeal R) (1728 : K) * valuation K (maximalIdeal R) W.Δ := by
    rw [h, map_mul]
  rw [map_pow, hc4, one_pow] at hval
  have hlt : valuation K (maximalIdeal R) (1728 : K) * valuation K (maximalIdeal R) W.Δ < 1 := by
    calc valuation K (maximalIdeal R) (1728 : K) * valuation K (maximalIdeal R) W.Δ
        ≤ 1 * valuation K (maximalIdeal R) W.Δ := mul_le_mul_left h1728 _
      _ = valuation K (maximalIdeal R) W.Δ := one_mul _
      _ < 1 := hΔ
  exact ne_of_lt hlt hval.symm

/-- If `W` is minimal with `c₄ ^ 3 = 1728 * Δ` and `2` is either a unit or a uniformizer of `R`,
then `HasGoodReduction R W` implies `valuation K (maximalIdeal R) 2 = 1`. -/
private lemma valuation_two_eq_one_of_hasGoodReduction [CharZero K] {W : WeierstrassCurve K}
    [IsMinimal R W] (h : W.c₄ ^ 3 = 1728 * W.Δ)
    (h2unif : valuation K (maximalIdeal R) (2 : K) = 1 ∨
      ∀ x : K, valuation K (maximalIdeal R) x < 1 →
        valuation K (maximalIdeal R) x ≤ valuation K (maximalIdeal R) (2 : K))
    (hgood : W.HasGoodReduction R) :
    valuation K (maximalIdeal R) (2 : K) = 1 := by
  rcases h2unif with h2 | h2
  · exact h2
  · by_contra hne
    set v := valuation K (maximalIdeal R)
    have h2_le : v (2 : K) ≤ 1 := by simpa [v] using val_nat_le_one R (K := K) 2
    have h2_lt : v (2 : K) < 1 := lt_of_le_of_ne h2_le hne
    have h2_pos : (0 : WithZero (Multiplicative ℤ)) < v (2 : K) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (by norm_num))
    have h3_le : v (3 : K) ≤ 1 := by simpa [v] using val_nat_le_one R (K := K) 3
    have h3_eq : v (3 : K) = 1 := by
      by_contra h3ne
      have h3_lt : v (3 : K) < 1 := lt_of_le_of_ne h3_le h3ne
      have h1 : v (1 : K) ≤ max (v (3 : K)) (v (2 : K)) := by
        have : (1 : K) = 3 - 2 := by norm_num
        rw [this]
        exact v.map_sub 3 2
      rw [map_one] at h1
      exact not_lt_of_ge h1 (max_lt h3_lt h2_lt)
    have h1728_val : v (1728 : K) = v (2 : K) ^ 6 := by
      have : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
      rw [this, map_mul, map_pow, map_pow, h3_eq, one_pow, mul_one]
    have hc4_cube : v W.c₄ ^ 3 = v (2 : K) ^ 6 := by
      rw [← map_pow, h, map_mul, h1728_val, hgood.goodReduction, mul_one]
    have hc4_lt : v W.c₄ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ v W.c₄ ^ 3 := by
        simpa using pow_le_pow_left' hge 3
      have h26 : v (2 : K) ^ 6 < 1 := by
        have : v (2 : K) ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ h2_lt (le_of_lt h2_pos) (by omega)
        simpa using this
      rw [hc4_cube] at h1
      exact not_lt_of_ge h1 h26
    obtain ⟨ha₁, ha₂, ha₃, ha₄, _⟩ := val_coeffs_le_one R W
    have hc4_id : W.c₄ =
        W.a₁ ^ 4 + 8 * W.a₁ ^ 2 * W.a₂ + 16 * W.a₂ ^ 2 - 48 * W.a₄ - 24 * W.a₁ * W.a₃ := by
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have h2_pow3_lt : v (2 : K) ^ 3 < 1 := by
      simpa using pow_lt_pow_left₀ h2_lt (le_of_lt h2_pos) (by omega : 3 ≠ 0)
    have h2_pow4_lt : v (2 : K) ^ 4 < 1 := by
      simpa using pow_lt_pow_left₀ h2_lt (le_of_lt h2_pos) (by omega : 4 ≠ 0)
    have ha₁4_lt : v (W.a₁ ^ 4) < 1 := by
      have hid : W.a₁ ^ 4 =
          W.c₄ - 8 * W.a₁ ^ 2 * W.a₂ - 16 * W.a₂ ^ 2 + 48 * W.a₄ + 24 * W.a₁ * W.a₃ := by
        rw [hc4_id]; ring
      rw [hid]
      have h8 : v (8 * W.a₁ ^ 2 * W.a₂) < 1 := by
        have h8eq : (8 : K) = 2 ^ 3 := by norm_num
        rw [map_mul, map_mul, h8eq, map_pow, map_pow]
        have h1 : v (2 : K) ^ 3 * v W.a₁ ^ 2 ≤ v (2 : K) ^ 3 * 1 :=
          mul_le_mul_right (by simpa using pow_le_pow_left' ha₁ 2) _
        have h2' : v (2 : K) ^ 3 * v W.a₁ ^ 2 * v W.a₂ ≤ v (2 : K) ^ 3 * 1 * 1 :=
          mul_le_mul' h1 ha₂
        simpa using lt_of_le_of_lt h2' (by simpa using h2_pow3_lt)
      have h16 : v (16 * W.a₂ ^ 2) < 1 := by
        have h16eq : (16 : K) = 2 ^ 4 := by norm_num
        rw [map_mul, h16eq, map_pow, map_pow]
        have h1 : v (2 : K) ^ 4 * v W.a₂ ^ 2 ≤ v (2 : K) ^ 4 * 1 :=
          mul_le_mul_right (by simpa using pow_le_pow_left' ha₂ 2) _
        simpa using lt_of_le_of_lt h1 (by simpa using h2_pow4_lt)
      have h48 : v (48 * W.a₄) < 1 := by
        have h48eq : (48 : K) = 2 ^ 4 * 3 := by norm_num
        rw [map_mul, h48eq, map_mul, map_pow, h3_eq, mul_one]
        have h1 : v (2 : K) ^ 4 * v W.a₄ ≤ v (2 : K) ^ 4 * 1 := mul_le_mul_right ha₄ _
        simpa using lt_of_le_of_lt h1 (by simpa using h2_pow4_lt)
      have h24 : v (24 * W.a₁ * W.a₃) < 1 := by
        have h24eq : (24 : K) = 2 ^ 3 * 3 := by norm_num
        rw [map_mul, map_mul, h24eq, map_mul, map_pow, h3_eq, mul_one]
        have h1 : v (2 : K) ^ 3 * v W.a₁ * v W.a₃ ≤ v (2 : K) ^ 3 * 1 * 1 :=
          mul_le_mul' (mul_le_mul_right ha₁ _) ha₃
        simpa using lt_of_le_of_lt h1 (by simpa using h2_pow3_lt)
      exact v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt hc4_lt h8) h16) h48) h24
    have ha₁_lt : v W.a₁ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ v W.a₁ ^ 4 := by
        simpa using pow_le_pow_left' hge 4
      rw [← map_pow] at h1
      exact not_lt_of_ge h1 ha₁4_lt
    have ha₁_le2 : v W.a₁ ≤ v (2 : K) := h2 W.a₁ ha₁_lt
    have hc4_le4 : v W.c₄ ≤ v (2 : K) ^ 4 := by
      rw [hc4_id]
      have t1 : v (W.a₁ ^ 4) ≤ v (2 : K) ^ 4 := by
        rw [map_pow]; exact pow_le_pow_left' ha₁_le2 4
      have t2 : v (8 * W.a₁ ^ 2 * W.a₂) ≤ v (2 : K) ^ 4 := by
        have h8eq : (8 : K) = 2 ^ 3 := by norm_num
        rw [map_mul, map_mul, h8eq, map_pow, map_pow]
        have h1 : v (2 : K) ^ 3 * v W.a₁ ^ 2 * v W.a₂ ≤ v (2 : K) ^ 3 * v (2 : K) ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul_right (pow_le_pow_left' ha₁_le2 2) _) ha₂
        have h2' : v (2 : K) ^ 3 * v (2 : K) ^ 2 * 1 = v (2 : K) ^ 4 * v (2 : K) := by
          rw [mul_one, ← pow_add, ← pow_succ]
        have h3' : v (2 : K) ^ 4 * v (2 : K) ≤ v (2 : K) ^ 4 * 1 := mul_le_mul_right h2_le _
        exact le_trans h1 (le_trans (le_of_eq h2') (by simpa using h3'))
      have t3 : v (16 * W.a₂ ^ 2) ≤ v (2 : K) ^ 4 := by
        have h16eq : (16 : K) = 2 ^ 4 := by norm_num
        rw [map_mul, h16eq, map_pow, map_pow]
        have h1 : v (2 : K) ^ 4 * v W.a₂ ^ 2 ≤ v (2 : K) ^ 4 * 1 :=
          mul_le_mul_right (by simpa using pow_le_pow_left' ha₂ 2) _
        simpa using h1
      have t4 : v (48 * W.a₄) ≤ v (2 : K) ^ 4 := by
        have h48eq : (48 : K) = 2 ^ 4 * 3 := by norm_num
        rw [map_mul, h48eq, map_mul, map_pow, h3_eq, mul_one]
        simpa using mul_le_mul_right ha₄ (v (2 : K) ^ 4)
      have t5 : v (24 * W.a₁ * W.a₃) ≤ v (2 : K) ^ 4 := by
        have h24eq : (24 : K) = 2 ^ 3 * 3 := by norm_num
        rw [map_mul, map_mul, h24eq, map_mul, map_pow, h3_eq, mul_one]
        have h1 : v (2 : K) ^ 3 * v W.a₁ * v W.a₃ ≤ v (2 : K) ^ 3 * v (2 : K) * 1 :=
          mul_le_mul' (mul_le_mul_right ha₁_le2 _) ha₃
        simpa [pow_succ] using h1
      exact v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le t1 t2) t3) t4) t5
    have hle12 : v (2 : K) ^ 6 ≤ v (2 : K) ^ 12 := by
      rw [← hc4_cube]
      have h1 : v W.c₄ ^ 3 ≤ (v (2 : K) ^ 4) ^ 3 := pow_le_pow_left' hc4_le4 3
      rwa [← pow_mul] at h1
    have hlt12 : v (2 : K) ^ 12 < v (2 : K) ^ 6 := by
      have h6_pos : (0 : WithZero (Multiplicative ℤ)) < v (2 : K) ^ 6 := pow_pos h2_pos 6
      have h6_lt : v (2 : K) ^ 6 < 1 := by
        simpa using pow_lt_pow_left₀ h2_lt (le_of_lt h2_pos) (by omega : 6 ≠ 0)
      have h12eq : v (2 : K) ^ 12 = v (2 : K) ^ 6 * v (2 : K) ^ 6 := by rw [← pow_add]
      rw [h12eq]
      calc v (2 : K) ^ 6 * v (2 : K) ^ 6
          < v (2 : K) ^ 6 * 1 := mul_lt_mul_of_pos_left h6_lt h6_pos
        _ = v (2 : K) ^ 6 := mul_one _
    exact not_lt_of_ge hle12 hlt12

/-- When `v(2) = 1` and `v(D.u) = 1`, any `VariableChange K` between two `IsIntegral R`
Weierstrass curves has `v(D.r) ≤ 1`, `v(D.s) ≤ 1`, and `v(D.t) ≤ 1`. -/
private lemma variableChange_params_le_one {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : W₂ = D • W₁)
    (h2 : valuation K (maximalIdeal R) (2 : K) = 1)
    (hu : valuation K (maximalIdeal R) (D.u : K) = 1) :
    valuation K (maximalIdeal R) D.r ≤ 1 ∧
    valuation K (maximalIdeal R) D.s ≤ 1 ∧
    valuation K (maximalIdeal R) D.t ≤ 1 := by
  set v := valuation K (maximalIdeal R)
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₆⟩ := val_coeffs_le_one R W₁
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₆⟩ := val_coeffs_le_one R W₂
  have hu_ne : (D.u : K) ≠ 0 := Units.ne_zero D.u
  have h1eq : (D.u : K) * W₂.a₁ = W₁.a₁ + 2 * D.s := by
    rw [hD, variableChange_a₁, Units.val_inv_eq_inv_val]; field_simp [hu_ne]
  have h3eq : (D.u : K) ^ 3 * W₂.a₃ = W₁.a₃ + D.r * W₁.a₁ + 2 * D.t := by
    rw [hD, variableChange_a₃, Units.val_inv_eq_inv_val]; field_simp [hu_ne]
  have h6eq : (D.u : K) ^ 6 * W₂.a₆ =
      W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3 -
      D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [hD, variableChange_a₆, Units.val_inv_eq_inv_val]; field_simp [hu_ne]
  have hr : v D.r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hr_pos : (0 : WithZero (Multiplicative ℤ)) < v D.r := lt_trans zero_lt_one hgt
    have ht_le : v D.t ≤ v D.r := by
      have h2t : 2 * D.t = (D.u : K) ^ 3 * W₂.a₃ - W₁.a₃ - D.r * W₁.a₁ := by
        linear_combination -h3eq
      have hvt : v D.t = v (2 * D.t) := by rw [map_mul, h2, one_mul]
      rw [hvt, h2t]
      have t1 : v ((D.u : K) ^ 3 * W₂.a₃) ≤ v D.r := by
        rw [map_mul, map_pow, hu, one_pow, one_mul]; exact le_trans hb₃ (le_of_lt hgt)
      have t2 : v W₁.a₃ ≤ v D.r := le_trans ha₃ (le_of_lt hgt)
      have t3 : v (D.r * W₁.a₁) ≤ v D.r := by
        rw [map_mul]; simpa using mul_le_mul_right ha₁ (v D.r)
      exact v.map_sub_le (v.map_sub_le t1 t2) t3
    have hr3_eq : D.r ^ 3 = (D.u : K) ^ 6 * W₂.a₆ - W₁.a₆ - D.r * W₁.a₄ - D.r ^ 2 * W₁.a₂ +
        D.t * W₁.a₃ + D.t ^ 2 + D.r * D.t * W₁.a₁ := by
      linear_combination -h6eq
    have hr_lt2 : v D.r < v D.r ^ 2 := by
      calc v D.r = v D.r * 1 := (mul_one _).symm
        _ < v D.r * v D.r := mul_lt_mul_of_pos_left hgt hr_pos
        _ = v D.r ^ 2 := (sq _).symm
    have hr2_lt3 : v D.r ^ 2 < v D.r ^ 3 := by
      calc v D.r ^ 2 = v D.r ^ 2 * 1 := (mul_one _).symm
        _ < v D.r ^ 2 * v D.r := mul_lt_mul_of_pos_left hgt (pow_pos hr_pos 2)
        _ = v D.r ^ 3 := (pow_succ _ 2).symm
    have hr_lt3 : v D.r < v D.r ^ 3 := lt_trans hr_lt2 hr2_lt3
    have h1_lt3 : (1 : WithZero (Multiplicative ℤ)) < v D.r ^ 3 := lt_trans hgt hr_lt3
    have s1 : v ((D.u : K) ^ 6 * W₂.a₆) < v D.r ^ 3 := by
      rw [map_mul, map_pow, hu, one_pow, one_mul]; exact lt_of_le_of_lt hb₆ h1_lt3
    have s2 : v W₁.a₆ < v D.r ^ 3 := lt_of_le_of_lt ha₆ h1_lt3
    have s3 : v (D.r * W₁.a₄) < v D.r ^ 3 := by
      rw [map_mul]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_right ha₄ (v D.r)) hr_lt3
    have s4 : v (D.r ^ 2 * W₁.a₂) < v D.r ^ 3 := by
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (by simpa using mul_le_mul_right ha₂ (v D.r ^ 2)) hr2_lt3
    have s5 : v (D.t * W₁.a₃) < v D.r ^ 3 := by
      rw [map_mul]
      exact lt_of_le_of_lt (by simpa using mul_le_mul' ht_le ha₃) hr_lt3
    have s6 : v (D.t ^ 2) < v D.r ^ 3 := by
      rw [map_pow]
      exact lt_of_le_of_lt (pow_le_pow_left' ht_le 2) hr2_lt3
    have s7 : v (D.r * D.t * W₁.a₁) < v D.r ^ 3 := by
      rw [map_mul, map_mul]
      have h1 : v D.r * v D.t * v W₁.a₁ ≤ v D.r * v D.r * 1 :=
        mul_le_mul' (mul_le_mul_right ht_le _) ha₁
      rw [mul_one, ← sq] at h1
      exact lt_of_le_of_lt h1 hr2_lt3
    have hlt3 : v (D.r ^ 3) < v D.r ^ 3 := by
      rw [hr3_eq]
      exact v.map_add_lt (v.map_add_lt (v.map_add_lt
        (v.map_sub_lt (v.map_sub_lt (v.map_sub_lt s1 s2) s3) s4) s5) s6) s7
    rw [map_pow] at hlt3
    exact lt_irrefl _ hlt3
  have hs : v D.s ≤ 1 := by
    have h2s : 2 * D.s = (D.u : K) * W₂.a₁ - W₁.a₁ := by linear_combination -h1eq
    have hvs : v D.s = v (2 * D.s) := by rw [map_mul, h2, one_mul]
    rw [hvs, h2s]
    have t1 : v ((D.u : K) * W₂.a₁) ≤ 1 := by rw [map_mul, hu, one_mul]; exact hb₁
    exact v.map_sub_le t1 ha₁
  have ht : v D.t ≤ 1 := by
    have h2t : 2 * D.t = (D.u : K) ^ 3 * W₂.a₃ - W₁.a₃ - D.r * W₁.a₁ := by linear_combination -h3eq
    have hvt : v D.t = v (2 * D.t) := by rw [map_mul, h2, one_mul]
    rw [hvt, h2t]
    have t1 : v ((D.u : K) ^ 3 * W₂.a₃) ≤ 1 := by rw [map_mul, map_pow, hu, one_pow, one_mul]; exact hb₃
    have t3 : v (D.r * W₁.a₁) ≤ 1 := by
      rw [map_mul]; simpa using mul_le_mul' hr ha₁
    exact v.map_sub_le (v.map_sub_le t1 ha₃) t3
  exact ⟨hr, hs, ht⟩

open Classical in
/-- Main theorem: For any DVR `R` with fraction field `K` of characteristic `0` where `2` is either
a unit or a uniformizer, and any two isomorphic curves `W₁, W₂ = C • W₁` over `K` with `W₁.Δ ≠ 0`
and `W₁.c₄ ^ 3 = 1728 * W₁.Δ`, we have `W₁.localPolynomial R = W₂.localPolynomial R`. -/
theorem localPolynomial_eq_of_variableChange [CharZero K] {W₁ W₂ : WeierstrassCurve K}
    (C : VariableChange K) (hC : W₂ = C • W₁) (hΔ : W₁.Δ ≠ 0) (hj : W₁.c₄ ^ 3 = 1728 * W₁.Δ)
    (h2unif : valuation K (maximalIdeal R) (2 : K) = 1 ∨
      ∀ x : K, valuation K (maximalIdeal R) x < 1 →
        valuation K (maximalIdeal R) x ≤ valuation K (maximalIdeal R) (2 : K)) :
    W₁.localPolynomial R = W₂.localPolynomial R := by
  set W₁' := W₁.minimal R
  set W₂' := W₂.minimal R
  have hW₁'_def : ∃ C₁ : VariableChange K, W₁' = C₁ • W₁ :=
    ⟨(W₁.exists_isMinimal R).choose, rfl⟩
  have hW₂'_def : ∃ C₂ : VariableChange K, W₂' = C₂ • W₂ :=
    ⟨(W₂.exists_isMinimal R).choose, rfl⟩
  obtain ⟨C₁, hC₁⟩ := hW₁'_def
  obtain ⟨C₂, hC₂⟩ := hW₂'_def
  let D : VariableChange K := C₂ * C * C₁⁻¹
  have hD : W₂' = D • W₁' := by
    simp only [D, hC₁, hC₂, hC, mul_smul, inv_smul_smul]
  have hW₁'_Δ_ne : W₁'.Δ ≠ 0 := by
    rw [hC₁, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hj₁' : W₁'.c₄ ^ 3 = 1728 * W₁'.Δ := hC₁ ▸ c4_cube_eq_1728_Δ_variableChange hj C₁
  have hj₂' : W₂'.c₄ ^ 3 = 1728 * W₂'.Δ := hD ▸ c4_cube_eq_1728_Δ_variableChange hj₁' D
  have hval_Δ_eq : valuation K (maximalIdeal R) W₁'.Δ = valuation K (maximalIdeal R) W₂'.Δ := by
    have heq : valuation_Δ_aux R W₁' = valuation_Δ_aux R W₂' := by
      rcases le_total (valuation_Δ_aux R W₁') (valuation_Δ_aux R W₂') with hle | hle
      · have hmin := (IsMinimal.val_Δ_maximal (R := R) (W := W₁')).2
        have hDW : IsIntegral R (D • W₁') := hD ▸ inferInstance
        exact le_antisymm hle (by simpa [hD] using hmin hDW (by simpa [hD] using hle))
      · have hDinv : W₁' = D⁻¹ • W₂' := by rw [hD, inv_smul_smul]
        have hmin := (IsMinimal.val_Δ_maximal (R := R) (W := W₂')).2
        have hDW : IsIntegral R (D⁻¹ • W₂') := hDinv ▸ inferInstance
        exact le_antisymm (by simpa [hDinv] using hmin hDW (by simpa [hDinv] using hle)) hle
    have h1 := valuation_Δ_aux_eq_of_isIntegral R W₁'
    have h2 := valuation_Δ_aux_eq_of_isIntegral R W₂'
    exact_mod_cast (h1.symm.trans (congrArg Subtype.val heq)).trans h2
  have hgood_iff : W₁'.HasGoodReduction R ↔ W₂'.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff]
    constructor
    · intro h; exact ⟨inferInstance, hval_Δ_eq ▸ h.2⟩
    · intro h; exact ⟨inferInstance, hval_Δ_eq.symm ▸ h.2⟩
  have hnm₁ : ¬ W₁'.HasMultiplicativeReduction R := not_hasMultiplicativeReduction_of_c4_cube R hj₁'
  have hnm₂ : ¬ W₂'.HasMultiplicativeReduction R := not_hasMultiplicativeReduction_of_c4_cube R hj₂'
  have hnsm₁ : ¬ W₁'.HasSplitMultiplicativeReduction R := fun h => hnm₁ h.toHasMultiplicativeReduction
  have hnsm₂ : ¬ W₂'.HasSplitMultiplicativeReduction R := fun h => hnm₂ h.toHasMultiplicativeReduction
  unfold WeierstrassCurve.localPolynomial
  change (if W₁'.HasGoodReduction R then _ else if W₁'.HasSplitMultiplicativeReduction R then _
    else if W₁'.HasMultiplicativeReduction R then _ else 1) =
    (if W₂'.HasGoodReduction R then _ else if W₂'.HasSplitMultiplicativeReduction R then _
    else if W₂'.HasMultiplicativeReduction R then _ else 1)
  by_cases hg₁ : W₁'.HasGoodReduction R
  · have hg₂ : W₂'.HasGoodReduction R := hgood_iff.mp hg₁
    simp only [hg₁, hg₂, ↓reduceIte]
    have h2eq : valuation K (maximalIdeal R) (2 : K) = 1 :=
      valuation_two_eq_one_of_hasGoodReduction R hj₁' h2unif hg₁
    have hu_val : valuation K (maximalIdeal R) (D.u : K) = 1 := by
      have hΔD : valuation K (maximalIdeal R) W₂'.Δ =
          valuation K (maximalIdeal R) ((D.u : K)⁻¹) ^ 12 *
          valuation K (maximalIdeal R) W₁'.Δ := by
        rw [hD, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, map_pow]
      rw [← hval_Δ_eq] at hΔD
      have hΔpos : valuation K (maximalIdeal R) W₁'.Δ ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hW₁'_Δ_ne
      have h12 : valuation K (maximalIdeal R) ((D.u : K)⁻¹) ^ 12 = 1 := by
        have := congrArg (· / valuation K (maximalIdeal R) W₁'.Δ) hΔD
        simpa [div_self hΔpos, mul_div_cancel_right₀ _ hΔpos] using this.symm
      have huinv : valuation K (maximalIdeal R) ((D.u : K)⁻¹) = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpos : (0 : WithZero (Multiplicative ℤ)) < valuation K (maximalIdeal R) ((D.u : K)⁻¹) :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (inv_ne_zero (Units.ne_zero D.u)))
          have : valuation K (maximalIdeal R) ((D.u : K)⁻¹) ^ 12 < 1 ^ 12 :=
            pow_lt_pow_left₀ hlt (le_of_lt hpos) (by omega)
          rw [h12, one_pow] at this; exact lt_irrefl _ this
        · have : (1 : WithZero (Multiplicative ℤ)) ^ 12 < valuation K (maximalIdeal R) ((D.u : K)⁻¹) ^ 12 :=
            pow_lt_pow_left₀ hgt zero_le_one (by omega)
          rw [h12, one_pow] at this; exact lt_irrefl _ this
      have hmul : valuation K (maximalIdeal R) (D.u : K) *
          valuation K (maximalIdeal R) ((D.u : K)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (Units.ne_zero D.u), map_one]
      rwa [huinv, mul_one] at hmul
    obtain ⟨hr_le, hs_le, ht_le⟩ := variableChange_params_le_one R D hD h2eq hu_val
    obtain ⟨uR, huR⟩ := exists_lift_of_val_le_one R (le_of_eq hu_val)
    obtain ⟨rR, hrR⟩ := exists_lift_of_val_le_one R hr_le
    obtain ⟨sR, hsR⟩ := exists_lift_of_val_le_one R hs_le
    obtain ⟨tR, htR⟩ := exists_lift_of_val_le_one R ht_le
    have huR_unit : IsUnit uR := isUnit_of_val_eq_one R (huR.symm ▸ hu_val)
    let DR : VariableChange R := ⟨huR_unit.unit, rR, sR, tR⟩
    have hDR_map : DR.map (algebraMap R K) = D := by
      ext
      · simp [DR, huR]
      · simp [DR, hrR]
      · simp [DR, hsR]
      · simp [DR, htR]
    have hint_eq : integralModel R W₂' = DR • integralModel R W₁' := by
      have hinj := IsFractionRing.injective R K
      have hbase : (integralModel R W₂')⁄K = (DR • integralModel R W₁')⁄K := by
        rw [baseChange_integralModel_eq, baseChange, ← WeierstrassCurve.map_variableChange, hDR_map,
          ← baseChange, baseChange_integralModel_eq, hD]
      ext
      · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₁ hbase)
      · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₂ hbase)
      · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₃ hbase)
      · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₄ hbase)
      · exact hinj (by simpa [baseChange] using congrArg WeierstrassCurve.a₆ hbase)
    let Dκ : VariableChange (ResidueField R) := DR.map (residue R)
    have hred_eq : W₂'.reduction R = Dκ • W₁'.reduction R := by
      simp only [WeierstrassCurve.reduction, hint_eq, ← WeierstrassCurve.map_variableChange, Dκ]
    have : (W₁'.reduction R).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction R).mp hg₁
    have hcard : Nat.card (W₁'.reduction R).toAffine.Point =
        Nat.card (W₂'.reduction R).toAffine.Point := by
      rw [hred_eq]
      exact Nat.card_congr (affinePointEquivOfVariableChange (W₁'.reduction R) Dκ)
    rw [hcard]
  · have hg₂ : ¬ W₂'.HasGoodReduction R := fun h => hg₁ (hgood_iff.mpr h)
    simp only [hg₁, hg₂, hnsm₁, hnsm₂, hnm₁, hnm₂, ↓reduceIte]

end LocalDVR

end LocalPolyInvariance

namespace CongruentNumber

/-- Re-export of general `j = 1728` local Euler polynomial invariance under admissible variable
changes over DVRs where `2` is a unit or a uniformizer. -/
theorem localPolynomial_eq_of_variableChange {K : Type*} [Field K] [CharZero K]
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]
    {W₁ W₂ : WeierstrassCurve K} (C : WeierstrassCurve.VariableChange K)
    (hW : W₂ = C • W₁) (hΔ : W₁.Δ ≠ 0) (hj : W₁.c₄ ^ 3 = 1728 * W₁.Δ)
    (h2 : (IsDiscreteValuationRing.maximalIdeal R).valuation K (2 : K) = 1 ∨
      ∀ x : K, (IsDiscreteValuationRing.maximalIdeal R).valuation K x < 1 →
        (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤
          (IsDiscreteValuationRing.maximalIdeal R).valuation K (2 : K)) :
    W₁.localPolynomial R = W₂.localPolynomial R :=
  LocalPolyInvariance.localPolynomial_eq_of_variableChange R C hW hΔ hj h2

end CongruentNumber
