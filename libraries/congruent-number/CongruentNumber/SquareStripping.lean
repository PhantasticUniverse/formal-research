import CongruentNumber.Basic
import CongruentNumber.LocalPolynomial

/-!
# Square-Stripping Invariance of Congruent-Number Curves and Formal L-Functions

Proves that whenever `b ≠ 0` and `b ^ 2 * d = n`:
- `(congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point` (`pointAddEquiv_of_sq_mul`),
- `(congCurve n).LFunction = (congCurve d).LFunction` (`lFunction_eq_of_sq_mul`, for `n ≠ 0`).

Here `WeierstrassCurve.LFunction` is Mathlib's formal Dirichlet series (arithmetic function).
-/

namespace CongruentNumber

open NumberField IsDedekindDomain Ideal

/-- Variable change `C = ⟨b, 0, 0, 0⟩` maps `E_{b² d}` to `E_d`. -/
noncomputable def scaleVarChange {b : ℕ} (hb : b ≠ 0) : WeierstrassCurve.VariableChange ℚ :=
  ⟨Units.mk0 (b : ℚ) (by exact_mod_cast hb), 0, 0, 0⟩

lemma scaleVarChange_smul {d b n : ℕ} (hb : b ≠ 0) (hbd : b ^ 2 * d = n) :
    scaleVarChange hb • congCurve n = congCurve d := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hnQ : (n : ℚ) = (b : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hbd.symm
  ext
  · simp [WeierstrassCurve.variableChange_a₁, scaleVarChange]
  · simp [WeierstrassCurve.variableChange_a₂, scaleVarChange]
  · simp [WeierstrassCurve.variableChange_a₃, scaleVarChange]
  · simp only [WeierstrassCurve.variableChange_a₄, scaleVarChange, Units.val_inv_eq_inv_val,
      Units.val_mk0, hnQ]
    field_simp [hbQ]
    ring
  · simp [WeierstrassCurve.variableChange_a₆, scaleVarChange]

/-- Scaling nonsingularity between `E_n` and `E_d` when `b² d = n` and `b ≠ 0`. -/
lemma nonsingular_scale_to {d b n : ℕ} (hb : b ≠ 0) (hbd : b ^ 2 * d = n)
    {x y : ℚ} (h : (congCurve n).toAffine.Nonsingular x y) :
    (congCurve d).toAffine.Nonsingular (x / (b : ℚ) ^ 2) (y / (b : ℚ) ^ 3) := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hnQ : (n : ℚ) = (b : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hbd.symm
  rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
  obtain ⟨heq, hdx⟩ := h
  rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
  simp only [zero_mul, add_zero, sub_zero, hnQ] at heq ⊢
  refine ⟨?_, ?_⟩
  · field_simp [hbQ]
    linear_combination heq
  · rcases hdx with h1 | h2
    · left
      intro h0
      apply h1
      simp only [hnQ] at h0 ⊢
      field_simp [hbQ] at h0
      linear_combination h0
    · right
      intro h0
      apply h2
      field_simp [hbQ] at h0
      linear_combination h0

lemma nonsingular_scale_from {d b n : ℕ} (hb : b ≠ 0) (hbd : b ^ 2 * d = n)
    {x y : ℚ} (h : (congCurve d).toAffine.Nonsingular x y) :
    (congCurve n).toAffine.Nonsingular ((b : ℚ) ^ 2 * x) ((b : ℚ) ^ 3 * y) := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hnQ : (n : ℚ) = (b : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hbd.symm
  rw [WeierstrassCurve.Affine.nonsingular_iff] at h ⊢
  obtain ⟨heq, hdx⟩ := h
  rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
  simp only [zero_mul, add_zero, sub_zero, hnQ] at heq ⊢
  refine ⟨?_, ?_⟩
  · linear_combination (b : ℚ) ^ 6 * heq
  · rcases hdx with h1 | h2
    · left
      intro h0
      apply h1
      have hfac : (b : ℚ) ^ 4 * (-(3 * x ^ 2) + (d : ℚ) ^ 2) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hpow | hrest
      · exact absurd (eq_zero_of_pow_eq_zero hpow) hbQ
      · linear_combination hrest
    · right
      intro h0
      apply h2
      have hfac : (b : ℚ) ^ 3 * (2 * y) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hpow | hrest
      · exact absurd (eq_zero_of_pow_eq_zero hpow) hbQ
      · linear_combination hrest

/-- Explicit `AddEquiv : (congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point`
    given by `(x, y) ↦ (x / b², y / b³)`. -/
noncomputable def congPointAddEquiv {d b n : ℕ} (hb : b ≠ 0) (hbd : b ^ 2 * d = n) :
    (congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (x / (b : ℚ) ^ 2) (y / (b : ℚ) ^ 3) (nonsingular_scale_to hb hbd h)
  invFun
    | .zero => .zero
    | .some x y h => .some ((b : ℚ) ^ 2 * x) ((b : ℚ) ^ 3 * y) (nonsingular_scale_from hb hbd h)
  left_inv P := by
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨mul_div_cancel₀ x (pow_ne_zero 2 hbQ), mul_div_cancel₀ y (pow_ne_zero 3 hbQ)⟩
  right_inv P := by
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨mul_div_cancel_left₀ x (pow_ne_zero 2 hbQ), mul_div_cancel_left₀ y (pow_ne_zero 3 hbQ)⟩
  map_add' P Q := by
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hb2 : (b : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hbQ
    have hb3 : (b : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hbQ
    have hnQ : (n : ℚ) = (b : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hbd.symm
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        change WeierstrassCurve.Affine.Point.some (x₂ / (b : ℚ) ^ 2) (y₂ / (b : ℚ) ^ 3) _ =
          0 + WeierstrassCurve.Affine.Point.some (x₂ / (b : ℚ) ^ 2) (y₂ / (b : ℚ) ^ 3) _
        rw [zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change WeierstrassCurve.Affine.Point.some (x₁ / (b : ℚ) ^ 2) (y₁ / (b : ℚ) ^ 3) _ =
          WeierstrassCurve.Affine.Point.some (x₁ / (b : ℚ) ^ 2) (y₁ / (b : ℚ) ^ 3) _ + 0
        rw [add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx : x₁ = x₂
        · subst hx
          by_cases hy : y₁ = (congCurve n).toAffine.negY x₁ y₂
          · have hy' : y₁ / (b : ℚ) ^ 3 =
                (congCurve d).toAffine.negY (x₁ / (b : ℚ) ^ 2) (y₂ / (b : ℚ) ^ 3) := by
              simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at hy ⊢
              rw [hy, neg_div]
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy,
              WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy']
            rfl
          · have hy' : y₁ / (b : ℚ) ^ 3 ≠
                (congCurve d).toAffine.negY (x₁ / (b : ℚ) ^ 2) (y₂ / (b : ℚ) ^ 3) := by
              intro h0
              apply hy
              simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero] at h0 ⊢
              field_simp [hbQ] at h0
              linarith
            rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy,
              WeierstrassCurve.Affine.Point.add_of_Y_ne hy']
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            have hslope : (congCurve d).toAffine.slope (x₁ / (b : ℚ) ^ 2) (x₁ / (b : ℚ) ^ 2)
                (y₁ / (b : ℚ) ^ 3) (y₂ / (b : ℚ) ^ 3) =
                (congCurve n).toAffine.slope x₁ x₁ y₁ y₂ / (b : ℚ) := by
              rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
                WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
              simp only [WeierstrassCurve.Affine.negY, zero_mul, sub_zero, hnQ]
              field_simp [hbQ]
              ring
            constructor
            · simp only [WeierstrassCurve.Affine.addX, hslope,
                zero_mul, add_zero, sub_zero]
              field_simp [hbQ]
            · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hslope,
                zero_mul, add_zero, sub_zero]
              field_simp [hbQ]
        · have hx' : x₁ / (b : ℚ) ^ 2 ≠ x₂ / (b : ℚ) ^ 2 := by
            intro h0
            apply hx
            field_simp [hbQ] at h0
            linarith
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx,
            WeierstrassCurve.Affine.Point.add_of_X_ne hx']
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          have hslope : (congCurve d).toAffine.slope (x₁ / (b : ℚ) ^ 2) (x₂ / (b : ℚ) ^ 2)
              (y₁ / (b : ℚ) ^ 3) (y₂ / (b : ℚ) ^ 3) =
              (congCurve n).toAffine.slope x₁ x₂ y₁ y₂ / (b : ℚ) := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx',
              WeierstrassCurve.Affine.slope_of_X_ne hx]
            field_simp [hbQ]
          constructor
          · simp only [WeierstrassCurve.Affine.addX, hslope,
              zero_mul, add_zero, sub_zero]
            field_simp [hbQ]
          · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hslope,
              zero_mul, add_zero, sub_zero]
            field_simp [hbQ]

/-- For every finite place `p` of `ℚ`, either `Valued.v (2 : p.adicCompletion ℚ) = 1` or `2` is a
    uniformizer of `p.adicCompletionIntegers ℚ` (so every element of valuation `< 1` has valuation
    `≤ Valued.v 2`). -/
lemma adicCompletion_rat_two_unit_or_uniformizer (p : HeightOneSpectrum (𝓞 ℚ)) :
    Valued.v (2 : p.adicCompletion ℚ) = 1 ∨
    ∀ x : p.adicCompletionIntegers ℚ, Valued.v x.1 < 1 →
      Valued.v x.1 ≤ Valued.v (2 : p.adicCompletion ℚ) := by
  have hval2_eq : Valued.v (2 : p.adicCompletion ℚ) = p.intValuation 2 := by
    have h1 : (2 : p.adicCompletion ℚ) = algebraMap ℚ (p.adicCompletion ℚ) (algebraMap (𝓞 ℚ) ℚ 2) := by
      rw [map_ofNat, map_ofNat]
    rw [h1]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p _).trans
      (HeightOneSpectrum.valuation_of_algebraMap p 2)
  by_cases h2 : (2 : 𝓞 ℚ) ∈ p.asIdeal
  · right
    have hnorm2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2 := by
      have hcast : Ideal.span {(2 : 𝓞 ℚ)} = Ideal.span {((2 : ℕ) : 𝓞 ℚ)} := by simp
      rw [hcast, Ideal.absNorm_span_natCast]
      have hr : Module.finrank ℤ (𝓞 ℚ) = 1 := by
        rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
      rw [hr, pow_one]
    have hle : Ideal.span {(2 : 𝓞 ℚ)} ≤ p.asIdeal :=
      (Ideal.span_singleton_le_iff_mem p.asIdeal).mpr h2
    have hnorm_p : Ideal.absNorm p.asIdeal = 2 := by
      have hdvd : Ideal.absNorm p.asIdeal ∣ 2 := hnorm2 ▸ Ideal.absNorm_dvd_absNorm_of_le hle
      have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := by
        rw [ne_eq, Ideal.absNorm_eq_one_iff]
        exact p.isPrime.ne_top
      have hpos : 0 < Ideal.absNorm p.asIdeal :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
      have hle2 : Ideal.absNorm p.asIdeal ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hp_eq : p.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
      have hJnorm : Ideal.absNorm J = 1 := by
        have h := congrArg Ideal.absNorm hJ
        rw [hnorm2, map_mul, hnorm_p] at h
        omega
      have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJnorm
      rw [hJ, hJtop, Ideal.mul_top]
    have hval2 : Valued.v (2 : p.adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
      rw [hval2_eq, HeightOneSpectrum.intValuation_if_neg _ (by norm_num)]
      have hcnt : (Associates.mk p.asIdeal).count
          (Associates.factors (Associates.mk (Ideal.span {(2 : 𝓞 ℚ)}))) = 1 := by
        rw [← hp_eq]
        have hirr : Irreducible (Associates.mk p.asIdeal) :=
          Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime p.ne_bot p.isPrime).irreducible
        exact Associates.count_self hirr
      rw [hcnt]
      rfl
    intro x hx
    rw [hval2]
    rcases eq_or_ne (Valued.v x.1) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hk] at hx ⊢
      have hk_lt : Multiplicative.toAdd k < (0 : ℤ) := by
        change WithZero.exp (Multiplicative.toAdd k) < WithZero.exp (0 : ℤ) at hx
        exact WithZero.exp_lt_exp.mp hx
      have hk_le : Multiplicative.toAdd k ≤ (-1 : ℤ) := by omega
      exact WithZero.exp_le_exp.mpr hk_le
  · left
    rw [hval2_eq]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one p 2)
      (le_of_not_gt fun hlt => h2 ((HeightOneSpectrum.intValuation_lt_one_iff_mem p 2).mp hlt))


private lemma dvr_two_unit_or_uniformizer (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    let R := p.adicCompletionIntegers ℚ
    let K := p.adicCompletion ℚ
    let m := IsDiscreteValuationRing.maximalIdeal R
    m.valuation K (2 : K) = 1 ∨
      ∀ x : K, m.valuation K x < 1 → m.valuation K x ≤ m.valuation K (2 : K) := by
  intro R K m
  have h2_eq : (2 : K) = algebraMap R K (2 : R) := by rw [map_ofNat]
  rcases adicCompletion_rat_two_unit_or_uniformizer p with hunit | hunif
  · left
    have hu : IsUnit (2 : R) :=
      IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hunit
    have hnotmem : (2 : R) ∉ m.asIdeal := by
      intro hm
      have hne : m.asIdeal ≠ ⊤ := m.isPrime.ne_top
      exact hne (Ideal.eq_top_of_isUnit_mem m.asIdeal hm hu)
    rw [h2_eq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one m 2)
      (le_of_not_gt fun hlt => hnotmem
        ((IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem m 2).mp hlt))
  · right
    intro x hx
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_mk'] at hx
    have hs0 : m.intValuation (s : R) ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero m (s : R) (nonZeroDivisors.ne_zero s.2)
    have hlt : m.intValuation r < m.intValuation (s : R) := by
      by_contra h
      push Not at h
      have h1 : 1 ≤ m.intValuation r / m.intValuation (s : R) := by
        rw [div_eq_mul_inv, ← mul_inv_cancel₀ hs0]
        exact mul_le_mul_of_nonneg_right h zero_le
      exact not_lt_of_ge h1 hx
    -- In a DVR, `v(r) < v(s)` implies `s ∣ r` and `r / s ∈ m.asIdeal`.
    have hdvd_sr : (s : R) ∣ r := by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      rcases eq_or_ne r 0 with rfl | hr0
      · exact dvd_zero _
      · obtain ⟨nr, ur, hur⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
        obtain ⟨ns, us, hus⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
          (nonZeroDivisors.ne_zero s.2) hϖ
        have hϖ_mem : ϖ ∈ m.asIdeal := by
          change ϖ ∈ IsLocalRing.maximalIdeal R
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          exact hϖ.not_isUnit
        have hϖ_lt : m.intValuation ϖ < 1 :=
          (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem m ϖ).mpr hϖ_mem
        have hunit_val : ∀ u : Rˣ, m.intValuation (u : R) = 1 := fun u =>
          le_antisymm (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one m _)
            (le_of_not_gt fun h => m.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
              ((IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem m _).mp h) u.isUnit))
        rw [hur, hus, map_mul, map_mul, map_pow, map_pow, hunit_val ur, hunit_val us,
          one_mul, one_mul] at hlt
        have hns_lt : ns < nr := by
          by_contra hle
          push Not at hle
          have hpow : m.intValuation ϖ ^ nr ≥ m.intValuation ϖ ^ ns :=
            pow_le_pow_right_of_le_one' hϖ_lt.le hle
          exact not_lt_of_ge hpow hlt
        refine ⟨(us⁻¹ * ur : Rˣ) * ϖ ^ (nr - ns), ?_⟩
        rw [hur, hus]
        have hpow_eq : ϖ ^ nr = ϖ ^ ns * ϖ ^ (nr - ns) := by
          rw [← pow_add, Nat.add_sub_of_le hns_lt.le]
        rw [hpow_eq]
        calc (ur : R) * (ϖ ^ ns * ϖ ^ (nr - ns))
            = (us : R) * (us⁻¹ : Rˣ) * (ur : R) * (ϖ ^ ns * ϖ ^ (nr - ns)) := by
              rw [Units.mul_inv, one_mul]
          _ = (us : R) * ϖ ^ ns * ((us⁻¹ * ur : Rˣ) * ϖ ^ (nr - ns)) := by
              simp only [Units.val_mul]; ring
    obtain ⟨y, hy⟩ := hdvd_sr
    have hmk_eq : IsLocalization.mk' K r s = algebraMap R K y := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, hy, map_mul, mul_comm]
    dsimp only
    rw [hmk_eq, h2_eq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hy_lt : m.intValuation y < 1 := by
      have h1 : m.intValuation (s : R) * m.intValuation y < m.intValuation (s : R) * 1 := by
        rw [← map_mul, ← hy, mul_one]; exact hlt
      by_contra hge
      push Not at hge
      have hle' : m.intValuation (s : R) * 1 ≤ m.intValuation (s : R) * m.intValuation y :=
        mul_le_mul_of_nonneg_left hge zero_le
      exact not_lt_of_ge hle' h1
    have hy_mem : y ∈ IsLocalRing.maximalIdeal R :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem m y).mp hy_lt
    have hy_val_lt : Valued.v y.1 < 1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hy_mem
      exact lt_of_le_of_ne y.2 hy_mem
    have hy_le_2 : Valued.v y.1 ≤ Valued.v (2 : K) := hunif y hy_val_lt
    have h2_ne_K : (2 : K) ≠ 0 := by
      have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
      norm_num
    have hdiv_mem : y.1 / (2 : K) ∈ R := by
      change Valued.v (y.1 / (2 : K)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ hy_le_2 zero_le
    let q : R := ⟨y.1 / (2 : K), hdiv_mem⟩
    have hy_eq_2q : y = (2 : R) * q := by
      apply Subtype.ext
      change y.1 = (2 : K) * (y.1 / (2 : K))
      rw [mul_div_cancel₀ _ h2_ne_K]
    rw [hy_eq_2q, map_mul]
    calc m.intValuation 2 * m.intValuation q
        ≤ m.intValuation 2 * 1 :=
          mul_le_mul_of_nonneg_left (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one m q) zero_le
      _ = m.intValuation 2 := mul_one _


/-- Explicit Mordell–Weil isomorphism `(congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point`
given by `(x, y) ↦ (x / b², y / b³)` whenever `b ≠ 0` and `b² d = n`. -/
noncomputable def pointAddEquiv_of_sq_mul {d b n : ℕ} (hb : b ≠ 0) (hbd : b ^ 2 * d = n) :
    (congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point :=
  congPointAddEquiv hb hbd

/-- Formal Dirichlet-series (`WeierstrassCurve.LFunction`) invariance under square stripping:
whenever `n ≠ 0`, `b ≠ 0`, and `b² d = n`, `(congCurve n).LFunction = (congCurve d).LFunction`. -/
theorem lFunction_eq_of_sq_mul {d b n : ℕ} (hn : n ≠ 0) (hb : b ≠ 0) (hbd : b ^ 2 * d = n) :
    (congCurve n).LFunction = (congCurve d).LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  ext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  congr 3
  let C_p := (scaleVarChange hb).map (algebraMap ℚ (p.adicCompletion ℚ))
  have hbase : (congCurve d).baseChange (p.adicCompletion ℚ) =
      C_p • (congCurve n).baseChange (p.adicCompletion ℚ) := by
    rw [← scaleVarChange_smul hb hbd]
    exact (WeierstrassCurve.map_variableChange (congCurve n)
      (scaleVarChange hb) (algebraMap ℚ (p.adicCompletion ℚ))).symm
  have hΔ : ((congCurve n).baseChange (p.adicCompletion ℚ)).Δ ≠ 0 := by
    dsimp only [WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_Δ]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (congCurve_Δ_ne_zero hn))
  have hj : ((congCurve n).baseChange (p.adicCompletion ℚ)).c₄ ^ 3 =
      1728 * ((congCurve n).baseChange (p.adicCompletion ℚ)).Δ := by
    dsimp only [WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow]
    have h := congrArg (algebraMap ℚ (p.adicCompletion ℚ)) (congCurve_c₄_cube n)
    simpa [map_mul] using h
  have : CharZero (p.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (p.adicCompletion ℚ)).injective
  rw [localPolynomial_eq_of_variableChange
    (p.adicCompletionIntegers ℚ) C_p hbase hΔ hj (dvr_two_unit_or_uniformizer p)]

/-- Every nonzero `n : ℕ` factors as `b² d = n` with `Squarefree d` and `b ≠ 0` such that
`congCurve n` and `congCurve d` have identical formal `LFunction`s and isomorphic rational
Mordell–Weil groups. -/
theorem sq_mul_squarefree_invariance {n : ℕ} (hn : n ≠ 0) :
    ∃ d b : ℕ, Squarefree d ∧ b ≠ 0 ∧ b ^ 2 * d = n ∧
      (congCurve n).LFunction = (congCurve d).LFunction ∧
      Nonempty ((congCurve n).toAffine.Point ≃+ (congCurve d).toAffine.Point) := by
  obtain ⟨d, b, _, hb_pos, hbd, hd_sq⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  have hb : b ≠ 0 := hb_pos.ne'
  exact ⟨d, b, hd_sq, hb, hbd, lFunction_eq_of_sq_mul hn hb hbd, ⟨pointAddEquiv_of_sq_mul hb hbd⟩⟩

end CongruentNumber
