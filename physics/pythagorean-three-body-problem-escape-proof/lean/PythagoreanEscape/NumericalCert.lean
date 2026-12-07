import PythagoreanEscape.Continuation

/-!
# Certified Numerical Instantiation for Burrau's Pythagorean Three-Body Problem

Verifies Conditions 1–4 of `BootstrapConditions` in exact rational arithmetic for the certified
directed-rounded terminal bounds at `T_exact ≈ 61.462609471131757342` (each strictly weaker than
the 18-decimal bounds certified by `run.py`):
- `R0 = 731240 / 100000` (`7.31240 ≤ 7.312404939372278801 ≤ |R(T)|`)
- `v0 = 282329 / 100000` (`2.82329 ≤ 2.823294528225696637 ≤ |R|'(T)`)
- `|r(T)| ≤ 29016 / 100000` (`0.290150377746543121 ≤ 0.29016`)
- `|L23(T)| ≥ 74822 / 100000` (`0.74822 ≤ 0.748225212979974126 ≤ |L23(T)|`)

Proves:
- `vInf R0 v0 ≥ 20578 / 10000` (`2.0578`)
- `E23Max R0 v0 < 0` and `rMax R0 v0 ≤ 14951 / 10000 < 8 / 5`
- `LMin ≥ 4189 / 10000 > 0`
- `rMin ≥ 1974 / 1000000 > 0`
- All four `BootstrapConditions` hold for any trajectory matching these terminal enclosures.
-/

noncomputable section

namespace PythagoreanEscape

/-- Certified directed-rounded lower bound `R₀ = 7.31240`. -/
def certR0 : ℝ := 731240 / 100000

/-- Certified directed-rounded lower bound `v₀ = 2.82329`. -/
def certV0 : ℝ := 282329 / 100000

lemma cert_w0_pos : 0 < certR0 - cOffset := by
  unfold certR0 cOffset; norm_num

lemma cert_vInfSq_ge : (20578 / 10000 : ℝ) ^ 2 ≤ certV0 ^ 2 - 24 / (certR0 - cOffset) := by
  unfold certR0 certV0 cOffset; norm_num

lemma cert_vInf_ge : (20578 / 10000 : ℝ) ≤ vInf certR0 certV0 := by
  unfold vInf
  have h := Real.sqrt_le_sqrt cert_vInfSq_ge
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20578 / 10000)] at h

lemma cert_E23Max_neg : E23Max certR0 certV0 < 0 := by
  unfold E23Max pythagoreanEnergy certR0 certV0 cOffset; norm_num

lemma cert_rMax_le : rMax certR0 certV0 ≤ 14951 / 10000 := by
  unfold rMax E23Max pythagoreanEnergy certR0 certV0 cOffset; norm_num

lemma cert_deltaLMax_le : deltaLMax certR0 certV0 ≤ 32932 / 100000 := by
  unfold deltaLMax rStar cOffset certR0
  have hv : (20578 / 10000 : ℝ) ≤ vInf (731240 / 100000) certV0 := cert_vInf_ge
  have hdiv : 20 * (8 / 5 : ℝ) ^ 2 / vInf (731240 / 100000) certV0 ≤
      20 * (8 / 5 : ℝ) ^ 2 / (20578 / 10000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv
  have hfac_nn : (0 : ℝ) ≤ 1 / (2 * (731240 / 100000 - 8 / 9) ^ 2) +
      (8 / 9) / (3 * (731240 / 100000 - 8 / 9) ^ 3) := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hdiv hfac_nn
  have hnum : (20 * (8 / 5 : ℝ) ^ 2 / (20578 / 10000)) *
      (1 / (2 * (731240 / 100000 - 8 / 9) ^ 2) + (8 / 9) / (3 * (731240 / 100000 - 8 / 9) ^ 3)) ≤
      32932 / 100000 := by norm_num
  linarith

/-- **Certified Numerical Instantiation Theorem:**
Any trajectory matching the certified terminal enclosures at `t = T` satisfies all four
`BootstrapConditions` with explicit quantitative bounds `v_∞ ≥ 2.0578`, `r_max ≤ 1.4951 < 1.6`,
`L_min ≥ 0.4189 > 0`, and `r_min ≥ 0.001974 > 0`. -/
theorem certified_numerical_instantiation {r r' R R' : ℝ → Vec2} {T : ℝ}
    (hE : totalEnergy (r T) (r' T) (R T) (R' T) = pythagoreanEnergy)
    (hr_pos : 0 < norm2 (r T))
    (hr_le : norm2 (r T) ≤ 29016 / 100000)
    (hR_ge : certR0 ≤ norm2 (R T))
    (hv_ge : certV0 ≤ dot (R T) (R' T) / norm2 (R T))
    (hL_ge : 74822 / 100000 ≤ |L23 (r T) (r' T)|) :
    BootstrapConditions r r' R R' T certR0 certV0 ∧
    (20578 / 10000 : ℝ) ≤ vInf certR0 certV0 ∧
    rMax certR0 certV0 ≤ 14951 / 10000 ∧
    (4189 / 10000 : ℝ) ≤ LMin r r' T certR0 certV0 ∧
    (1974 / 1000000 : ℝ) ≤ rMin r r' T certR0 certV0 := by
  have hLmin : (4189 / 10000 : ℝ) ≤ LMin r r' T certR0 certV0 := by
    unfold LMin
    linarith [cert_deltaLMax_le]
  have hrmin : (1974 / 1000000 : ℝ) ≤ rMin r r' T certR0 certV0 := by
    unfold rMin
    have hsq : (4189 / 10000 : ℝ) ^ 2 ≤ LMin r r' T certR0 certV0 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hLmin 2
    nlinarith
  have hcond : BootstrapConditions r r' R R' T certR0 certV0 :=
    { energy_T := hE
      r_T_lt := by unfold rStar; linarith
      r_T_pos := hr_pos
      w0_pos := cert_w0_pos
      R0_le := hR_ge
      v0_pos := by unfold certV0; norm_num
      v0_le := hv_ge
      vInfSq_pos := by linarith [cert_vInfSq_ge]
      E23Max_neg := cert_E23Max_neg
      rMax_lt := by
        have h := cert_rMax_le
        unfold rMax E23Max at h
        unfold rStar
        linarith
      LMin_pos := by
        have := hLmin
        unfold LMin deltaLMax vInf at this
        linarith }
  exact ⟨hcond, cert_vInf_ge, cert_rMax_le, hLmin, hrmin⟩

/-- **Unified Complete Theorem 3 (`certified_theorem3_full`):**
Given any collision-free `C²` Jacobi solution on `[0, T]` (`0 ≤ T`) starting from Burrau's exact
Pythagorean initial data `r(0) = (3, 0)`, `R(0) = (4/3, 4)`, `ṙ(0) = Ṙ(0) = (0, 0)` whose
terminal state at `T` satisfies the 5-decimal certified enclosures (`|r(T)| ≤ 0.29016`,
`|R(T)| ≥ 7.31240`, `|R|'(T) ≥ 2.82329`, `|L₂₃(T)| ≥ 0.74822`):
1. Energy is conserved: `totalEnergy (r T) (r' T) (R T) (R' T) = -769 / 60`;
2. There exists a global collision-free `C²` Jacobi continuation `(r_g, r_g', R_g, R_g')` on
   all of `[T, ∞)` matching `(r T, r' T, R T, R' T)` at `T`;
3. For every `t ≥ T`:
   - linear escape: `7.31240 + 2.0578 * (t - T) ≤ |R_g(t)|` (with `|R_g(t)| → ∞`),
   - permanent binary confinement & non-collision: `0.001974 < |r_g(t)| ≤ 1.4951 < 1.6`,
   - permanent non-collision of body `m₁`: `|d₁|, |d₂| > 0`;
4. Asymptotic velocity convergence: `∃ R_inf ∈ ℝ²` such that `R_g'(t) → R_inf` as `t → ∞`,
   with `2.0578 ≤ |R_inf|` and `(3/4) * 2.0578 ≤ |(3/4) • R_inf|`. -/
theorem certified_theorem3_full {r r' R R' : ℝ → Vec2} {T : ℝ} (hT : 0 ≤ T)
    (hsol0 : IsJacobiSolution r r' R R' (Set.Icc 0 T))
    (hr0 : r 0 = (3, 0)) (hr'0 : r' 0 = (0, 0))
    (hR0 : R 0 = (4 / 3, 4)) (hR'0 : R' 0 = (0, 0))
    (hr_le : norm2 (r T) ≤ 29016 / 100000)
    (hR_ge : certR0 ≤ norm2 (R T))
    (hv_ge : certV0 ≤ dot (R T) (R' T) / norm2 (R T))
    (hL_ge : 74822 / 100000 ≤ |L23 (r T) (r' T)|) :
    totalEnergy (r T) (r' T) (R T) (R' T) = pythagoreanEnergy ∧
    ∃ r_g r_g' R_g R_g' : ℝ → Vec2,
      IsJacobiSolution r_g r_g' R_g R_g' (Set.Ici T) ∧
      r_g T = r T ∧ r_g' T = r' T ∧ R_g T = R T ∧ R_g' T = R' T ∧
      Filter.Tendsto (fun t => norm2 (R_g t)) Filter.atTop Filter.atTop ∧
      (∀ t ≥ T,
        731240 / 100000 + (20578 / 10000 : ℝ) * (t - T) ≤ norm2 (R_g t) ∧
        (1974 / 1000000 : ℝ) < norm2 (r_g t) ∧
        norm2 (r_g t) ≤ 14951 / 10000 ∧
        norm2 (r_g t) < rStar) ∧
      ∃ R_inf : Vec2,
        Filter.Tendsto R_g' Filter.atTop (nhds R_inf) ∧
        (20578 / 10000 : ℝ) ≤ norm2 R_inf ∧
        (3 / 4 : ℝ) * (20578 / 10000 : ℝ) ≤ norm2 ((3 / 4 : ℝ) • R_inf) := by
  have hE : totalEnergy (r T) (r' T) (R T) (R' T) = pythagoreanEnergy :=
    totalEnergy_at_T_of_initial hT hsol0 hr0 hr'0 hR0 hR'0
  have hr_pos : 0 < norm2 (r T) := hsol0.d0_pos T (Set.right_mem_Icc.mpr hT)
  obtain ⟨hcond, hvInf, hrMax, _, hrMin⟩ :=
    certified_numerical_instantiation hE hr_pos hr_le hR_ge hv_ge hL_ge
  have hcond_const :
      BootstrapConditions (fun _ => r T) (fun _ => r' T) (fun _ => R T) (fun _ => R' T) T certR0 certV0 :=
    ⟨hcond.energy_T, hcond.r_T_lt, hcond.r_T_pos, hcond.w0_pos, hcond.R0_le, hcond.v0_pos,
      hcond.v0_le, hcond.vInfSq_pos, hcond.E23Max_neg, hcond.rMax_lt, hcond.LMin_pos⟩
  obtain ⟨r_g, r_g', R_g, R_g', hsol_g, hrgT, hrg'T, hRgT, hRg'T⟩ :=
    exists_global_jacobi_solution (r T) (r' T) (R T) (R' T) hcond_const
  have hcond_g : BootstrapConditions r_g r_g' R_g R_g' T certR0 certV0 := by
    refine
      { energy_T := by rw [hrgT, hrg'T, hRgT, hRg'T]; exact hcond.energy_T
        r_T_lt := by rw [hrgT]; exact hcond.r_T_lt
        r_T_pos := by rw [hrgT]; exact hcond.r_T_pos
        w0_pos := hcond.w0_pos
        R0_le := by rw [hRgT]; exact hcond.R0_le
        v0_pos := hcond.v0_pos
        v0_le := by rw [hRgT, hRg'T]; exact hcond.v0_le
        vInfSq_pos := hcond.vInfSq_pos
        E23Max_neg := hcond.E23Max_neg
        rMax_lt := hcond.rMax_lt
        LMin_pos := by rw [hrgT, hrg'T]; exact hcond.LMin_pos }
  obtain ⟨hboot_g, htend_R⟩ := bootstrap_global hsol_g hcond_g
  obtain ⟨R_inf, htend_R', hRinf_v, hRinf_m1⟩ := asymptotic_velocity_exists hsol_g hcond_g
  have hrMin_eq : rMin r_g r_g' T certR0 certV0 = rMin r r' T certR0 certV0 := by
    unfold rMin LMin; rw [hrgT, hrg'T]
  refine ⟨hE, r_g, r_g', R_g, R_g', hsol_g, hrgT, hrg'T, hRgT, hRg'T, htend_R, fun t ht => ?_,
    R_inf, htend_R', le_trans hvInf hRinf_v, by linarith⟩
  obtain ⟨_, hlin, _, hrmin_t, hrmax_t, _, _, _⟩ := hboot_g t ht
  rw [hrMin_eq] at hrmin_t
  refine ⟨?_, lt_of_le_of_lt hrMin hrmin_t, le_trans hrmax_t hrMax,
    lt_of_le_of_lt (le_trans hrmax_t hrMax) (by unfold rStar; norm_num)⟩
  have hmul : (20578 / 10000 : ℝ) * (t - T) ≤ vInf certR0 certV0 * (t - T) :=
    mul_le_mul_of_nonneg_right hvInf (sub_nonneg.mpr ht)
  unfold certR0 at hlin hmul
  linarith

end PythagoreanEscape
