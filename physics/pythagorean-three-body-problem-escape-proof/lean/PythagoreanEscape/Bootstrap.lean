import PythagoreanEscape.JacobiODE
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.GCongr

/-!
# Self-Contained Analytic Bootstrap Theorem on `[T, ∞)`

Formalizes Theorem 3 (Section 4 of the Pythagorean three-body escape proof):
given a collision-free `C²` Jacobi solution on `[T, t_end)` (for any `t_end > T`, or globally on
`[T, ∞)`) with energy `-769 / 60` satisfying Conditions 1–4 at `t = T`, proves:
1. Radial acceleration lower bound and escape speed floor `|R|' ≥ v_∞ > 0` (`radialSpeed_ge_vInf`)
   and linear escape `|R(t)| ≥ R₀ + v_∞ (t - T)` (`norm2_R_ge_linear`);
2. Binary energy ceiling `E₂₃(t) ≤ E₂₃_max < 0` and confinement `|r(t)| ≤ r_max < r_*`
   (`norm2_r_le_rMax`);
3. Tidal-torque integral bound via exact antiderivative + monotonicity (`abs_L23_ge_LMin`),
   yielding the permanent centrifugal barrier `9 L_min² / 800 < |r(t)|` (`centrifugal_barrier`);
4. Main bootstrap theorem on `[T, t_end)` (`bootstrap_on_Ico`) and `[T, ∞)` (`bootstrap_global`),
   plus the finite-time non-exit / uniform velocity-bound theorem (`bootstrap_no_finite_exit`).
-/

noncomputable section

namespace PythagoreanEscape

/-- Fixed binary confinement radius `r_* = 8/5 = 1.6`. -/
def rStar : ℝ := 8 / 5

/-- Fixed inner-mass offset `c = (5/9) r_* = 8/9`. -/
def cOffset : ℝ := 8 / 9

/-- Conditions 1–4 of the self-contained escape and non-collision bootstrap at time `T`. -/
structure BootstrapConditions (r r' R R' : ℝ → Vec2) (T R0 v0 : ℝ) : Prop where
  energy_T : totalEnergy (r T) (r' T) (R T) (R' T) = pythagoreanEnergy
  r_T_lt : norm2 (r T) < rStar
  r_T_pos : 0 < norm2 (r T)
  w0_pos : 0 < R0 - cOffset
  R0_le : R0 ≤ norm2 (R T)
  v0_pos : 0 < v0
  v0_le : v0 ≤ dot (R T) (R' T) / norm2 (R T)
  vInfSq_pos : 0 < v0 ^ 2 - 24 / (R0 - cOffset)
  E23Max_neg : pythagoreanEnergy - (9 / 8 : ℝ) * (v0 ^ 2 - 24 / (R0 - cOffset)) +
    27 / (R0 - cOffset) < 0
  rMax_lt : 20 / (-(pythagoreanEnergy - (9 / 8 : ℝ) * (v0 ^ 2 - 24 / (R0 - cOffset)) +
    27 / (R0 - cOffset))) < rStar
  LMin_pos : 0 < |L23 (r T) (r' T)| -
    (20 * rStar ^ 2 / Real.sqrt (v0 ^ 2 - 24 / (R0 - cOffset))) *
      (1 / (2 * (R0 - cOffset) ^ 2) + cOffset / (3 * (R0 - cOffset) ^ 3))

/-- Certified escape-speed lower bound `v_∞ = √(v₀² - 24 / w₀)`. -/
noncomputable def vInf (R0 v0 : ℝ) : ℝ := Real.sqrt (v0 ^ 2 - 24 / (R0 - cOffset))

/-- Certified upper bound on binary energy `E₂₃_max`. -/
noncomputable def E23Max (R0 v0 : ℝ) : ℝ :=
  pythagoreanEnergy - (9 / 8 : ℝ) * (v0 ^ 2 - 24 / (R0 - cOffset)) + 27 / (R0 - cOffset)

/-- Certified upper bound on binary separation `r_max = 20 / (-E₂₃_max)`. -/
noncomputable def rMax (R0 v0 : ℝ) : ℝ := 20 / (-E23Max R0 v0)

/-- Certified total tidal-torque drift `ΔL_max` on `[T, ∞)`. -/
noncomputable def deltaLMax (R0 v0 : ℝ) : ℝ :=
  (20 * rStar ^ 2 / vInf R0 v0) *
    (1 / (2 * (R0 - cOffset) ^ 2) + cOffset / (3 * (R0 - cOffset) ^ 3))

/-- Certified lower bound on binary angular momentum `L_min = |L₂₃(T)| - ΔL_max`. -/
noncomputable def LMin (r r' : ℝ → Vec2) (T R0 v0 : ℝ) : ℝ :=
  |L23 (r T) (r' T)| - deltaLMax R0 v0

/-- Certified permanent binary separation floor `r_min = 9 L_min² / 800`. -/
noncomputable def rMin (r r' : ℝ → Vec2) (T R0 v0 : ℝ) : ℝ :=
  9 * LMin r r' T R0 v0 ^ 2 / 800

/-! ### Elementary Distance & Algebraic Inequalities -/

lemma norm2_d1_ge {r R : Vec2} (hr : norm2 r ≤ rStar) :
    norm2 R - cOffset ≤ norm2 (d1 r R) := by
  have h1 : d1 r R = -(R + (5 / 9 : ℝ) • r) := by
    unfold d1; ext <;> simp [sub_eq_add_neg] <;> ring
  rw [h1, norm2_neg]
  have h2 := norm2_sub_ge R ((-(5 / 9 : ℝ)) • r)
  have h3 : R - (-(5 / 9 : ℝ)) • r = R + (5 / 9 : ℝ) • r := by
    ext <;> simp [sub_eq_add_neg]
  rw [h3, norm2_smul] at h2
  have habs : |-(5 / 9 : ℝ)| = 5 / 9 := by norm_num
  rw [habs] at h2
  unfold rStar at hr
  unfold cOffset
  linarith

lemma norm2_d2_ge {r R : Vec2} (hr : norm2 r ≤ rStar) :
    norm2 R - cOffset ≤ norm2 (d2 r R) := by
  have h1 : d2 r R = -(R - (4 / 9 : ℝ) • r) := by
    unfold d2; ext <;> simp [sub_eq_add_neg] <;> ring
  rw [h1, norm2_neg]
  have h2 := norm2_sub_ge R ((4 / 9 : ℝ) • r)
  rw [norm2_smul] at h2
  have habs : |(4 / 9 : ℝ)| = 4 / 9 := by norm_num
  rw [habs] at h2
  have hrnn := norm2_nonneg r
  unfold rStar at hr
  unfold cOffset
  linarith

lemma abs_norm2_d1_sub_d2_le (r R : Vec2) :
    |norm2 (d1 r R) - norm2 (d2 r R)| ≤ norm2 r := by
  have hsub : d1 r R - d2 r R = -r := by
    unfold d1 d2; ext <;> simp <;> ring
  have h := abs_norm2_sub_le (d1 r R) (d2 r R)
  rwa [hsub, norm2_neg] at h

lemma abs_inv_cube_sub_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |(a ^ 3)⁻¹ - (b ^ 3)⁻¹| ≤ 3 * |a - b| / m ^ 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have hfact : (a ^ 3)⁻¹ - (b ^ 3)⁻¹ = (b - a) * (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3) := by
    field_simp [ne_of_gt ha0, ne_of_gt hb0]
    ring
  rw [hfact, abs_div, abs_mul, abs_sub_comm b a]
  have hnum_pos : 0 ≤ b ^ 2 + a * b + a ^ 2 := by positivity
  have hden_pos : 0 < a ^ 3 * b ^ 3 := by positivity
  rw [abs_of_nonneg hnum_pos, abs_of_pos hden_pos]
  have hfrac : (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3) ≤ 3 / m ^ 4 := by
    have hsplit : (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3) =
        1 / (a ^ 3 * b) + 1 / (a ^ 2 * b ^ 2) + 1 / (a * b ^ 3) := by
      field_simp [ne_of_gt ha0, ne_of_gt hb0]
    rw [hsplit]
    have h1 : 1 / (a ^ 3 * b) ≤ 1 / m ^ 4 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc m ^ 4 = m ^ 3 * m := by ring
        _ ≤ a ^ 3 * b := mul_le_mul (pow_le_pow_left₀ (le_of_lt hm) ha 3) hb (le_of_lt hm) (by positivity)
    have h2 : 1 / (a ^ 2 * b ^ 2) ≤ 1 / m ^ 4 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc m ^ 4 = m ^ 2 * m ^ 2 := by ring
        _ ≤ a ^ 2 * b ^ 2 := mul_le_mul (pow_le_pow_left₀ (le_of_lt hm) ha 2)
            (pow_le_pow_left₀ (le_of_lt hm) hb 2) (by positivity) (by positivity)
    have h3 : 1 / (a * b ^ 3) ≤ 1 / m ^ 4 := by
      apply one_div_le_one_div_of_le (by positivity)
      calc m ^ 4 = m * m ^ 3 := by ring
        _ ≤ a * b ^ 3 := mul_le_mul ha (pow_le_pow_left₀ (le_of_lt hm) hb 3) (by positivity) (le_of_lt ha0)
    have hsum : 1 / m ^ 4 + 1 / m ^ 4 + 1 / m ^ 4 = 3 / m ^ 4 := by ring
    linarith
  calc |a - b| * (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3)
      = |a - b| * ((b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3)) := by ring
    _ ≤ |a - b| * (3 / m ^ 4) := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
    _ = 3 * |a - b| / m ^ 4 := by ring

/-- Pointwise upper bound `|R̈| ≤ 12 / (|R| - c)²` whenever `|r| ≤ r_*` and `|R| > c`. -/
lemma norm2_acc_R_le {r R : Vec2} (hr : norm2 r ≤ rStar) (hw : 0 < norm2 R - cOffset) :
    norm2 (acc_R r R) ≤ 12 / (norm2 R - cOffset) ^ 2 := by
  have hd1 := norm2_d1_ge (R := R) hr
  have hd2 := norm2_d2_ge (R := R) hr
  have hd1_pos : 0 < norm2 (d1 r R) := lt_of_lt_of_le hw hd1
  have hd2_pos : 0 < norm2 (d2 r R) := lt_of_lt_of_le hw hd2
  have htri := norm2_add_le
    (((16 / 3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R)
    (((20 / 3 : ℝ) / norm2 (d2 r R) ^ 3) • d2 r R)
  change norm2 (acc_R r R) ≤ _
  unfold acc_R
  rw [norm2_smul, norm2_smul] at htri
  have h1 : |(16 / 3 : ℝ) / norm2 (d1 r R) ^ 3| * norm2 (d1 r R) = (16 / 3 : ℝ) / norm2 (d1 r R) ^ 2 := by
    rw [abs_of_pos (by positivity)]
    field_simp [ne_of_gt hd1_pos]
  have h2 : |(20 / 3 : ℝ) / norm2 (d2 r R) ^ 3| * norm2 (d2 r R) = (20 / 3 : ℝ) / norm2 (d2 r R) ^ 2 := by
    rw [abs_of_pos (by positivity)]
    field_simp [ne_of_gt hd2_pos]
  rw [h1, h2] at htri
  have hb1 : (16 / 3 : ℝ) / norm2 (d1 r R) ^ 2 ≤ (16 / 3 : ℝ) / (norm2 R - cOffset) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hw) hd1 2)
  have hb2 : (20 / 3 : ℝ) / norm2 (d2 r R) ^ 2 ≤ (20 / 3 : ℝ) / (norm2 R - cOffset) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hw) hd2 2)
  have hsum : (16 / 3 : ℝ) / (norm2 R - cOffset) ^ 2 + (20 / 3 : ℝ) / (norm2 R - cOffset) ^ 2 =
      12 / (norm2 R - cOffset) ^ 2 := by ring
  linarith

/-! ### Step 1: Radial Speed Monotonicity & Linear Escape -/

/-- On any interval `[T, b]` inside the bootstrap region (`|r| ≤ r_*`, `|R| ≥ R₀`),
`Φ(s) = (1/2) ρ'(s)² - 12 / (|R(s)| - c)` has nonnegative derivative whenever `ρ'(s) ≥ 0`,
forcing `ρ'(t) ≥ v_∞ > 0` and `|R(t)| ≥ R₀ + v_∞ (t - T)` throughout `[T, b]`. -/
theorem radialSpeed_ge_vInf_on_Icc {r r' R R' : ℝ → Vec2} {S : Set ℝ}
    (hsol : IsJacobiSolution r r' R R' S) {T b R0 v0 : ℝ}
    (hcond : BootstrapConditions r r' R R' T R0 v0)
    (hTb : T ≤ b) (hsub : Set.Icc T b ⊆ S)
    (hr_le : ∀ t ∈ Set.Icc T b, norm2 (r t) ≤ rStar)
    (hR_ge : ∀ t ∈ Set.Icc T b, R0 ≤ norm2 (R t)) :
    (∀ t ∈ Set.Icc T b, vInf R0 v0 ≤ dot (R t) (R' t) / norm2 (R t)) ∧
    (∀ t ∈ Set.Icc T b, R0 + vInf R0 v0 * (t - T) ≤ norm2 (R t)) := by
  let ρ : ℝ → ℝ := fun s => norm2 (R s)
  let ρ' : ℝ → ℝ := fun s => dot (R s) (R' s) / norm2 (R s)
  let Φ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ρ' s ^ 2 - 12 / (ρ s - cOffset)
  have hc_pos : 0 < cOffset := by unfold cOffset; norm_num
  have hR_pos : ∀ t ∈ Set.Icc T b, 0 < ρ t := fun t ht => by
    have := hR_ge t ht; linarith [hcond.w0_pos]
  have hw_pos : ∀ t ∈ Set.Icc T b, 0 < ρ t - cOffset := fun t ht => by
    have := hR_ge t ht; linarith [hcond.w0_pos]
  have hρ_deriv : ∀ t ∈ Set.Icc T b, HasDerivAt ρ (ρ' t) t := fun t ht =>
    hasDerivAt_norm2 (hsol.deriv_R t (hsub ht)) (hR_pos t ht)
  have hρ'_deriv : ∀ t ∈ Set.Icc T b,
      HasDerivAt ρ' ((dot (R t) (acc_R (r t) (R t)) +
        cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t)) t := fun t ht =>
    hasDerivAt_radialSpeed (hsol.deriv_R t (hsub ht)) (hsol.deriv_R' t (hsub ht)) (hR_pos t ht)
  have hρ''_ge : ∀ t ∈ Set.Icc T b,
      -(12 / (ρ t - cOffset) ^ 2) ≤
        (dot (R t) (acc_R (r t) (R t)) + cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t) := by
    intro t ht
    have hacc := norm2_acc_R_le (hr_le t ht) (hw_pos t ht)
    have hdot := abs_dot_le (R t) (acc_R (r t) (R t))
    have hdot_ge : -(norm2 (R t) * norm2 (acc_R (r t) (R t))) ≤ dot (R t) (acc_R (r t) (R t)) :=
      (abs_le.mp hdot).1
    have hcross_nn : 0 ≤ cross (R t) (R' t) ^ 2 / normSq (R t) := by
      have := normSq_nonneg (R t); positivity
    have hpos := hR_pos t ht
    have h1 : -norm2 (acc_R (r t) (R t)) ≤
        (dot (R t) (acc_R (r t) (R t)) + cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  have hΦ_deriv : ∀ t ∈ Set.Icc T b,
      HasDerivAt Φ (ρ' t * ((dot (R t) (acc_R (r t) (R t)) +
        cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t) + 12 / (ρ t - cOffset) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (1 / 2 : ℝ) * ρ' s ^ 2)
        (ρ' t * ((dot (R t) (acc_R (r t) (R t)) +
          cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t))) t := by
      have hp := ((hρ'_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)
      exact hp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => 12 / (ρ s - cOffset))
        (-(12 / (ρ t - cOffset) ^ 2) * ρ' t) t := by
      have hne : ρ t - cOffset ≠ 0 := ne_of_gt (hw_pos t ht)
      have hinv := ((hρ_deriv t ht).sub_const cOffset).inv hne
      have hm := hinv.const_mul (12 : ℝ)
      have hfun : (fun s => 12 / (ρ s - cOffset)) = (fun s => 12 * (ρ s - cOffset)⁻¹) := by
        ext s; simp [div_eq_mul_inv]
      rw [hfun]
      exact hm.congr_deriv (by field_simp [hne])
    exact (h1.sub h2).congr_deriv (by ring)
  -- Helper: if `ρ' ≥ 0` on `[T, u] ⊆ [T, b]`, then `ρ'(s) ≥ vInf` on `[T, u]`.
  have hstep : ∀ u ∈ Set.Icc T b, (∀ s ∈ Set.Icc T u, 0 ≤ ρ' s) →
      ∀ s ∈ Set.Icc T u, vInf R0 v0 ≤ ρ' s := by
    intro u hu hnn s hs
    have hsub_u : Set.Icc T u ⊆ Set.Icc T b := Set.Icc_subset_Icc_right hu.2
    have hmono : MonotoneOn Φ (Set.Icc T u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc T u)
      · exact fun x hx => (hΦ_deriv x (hsub_u hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (hΦ_deriv x (hsub_u (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxu : x ∈ Set.Icc T u := interior_subset hx
        have hxb : x ∈ Set.Icc T b := hsub_u hxu
        rw [(hΦ_deriv x hxb).deriv]
        exact mul_nonneg (hnn x hxu) (by linarith [hρ''_ge x hxb])
    have hΦ_ge : Φ T ≤ Φ s := hmono (Set.left_mem_Icc.mpr hu.1) hs hs.1
    have hΦT : (1 / 2 : ℝ) * (v0 ^ 2 - 24 / (R0 - cOffset)) ≤ Φ T := by
      have hv0 : v0 ^ 2 ≤ ρ' T ^ 2 := by
        nlinarith [hcond.v0_pos, hcond.v0_le]
      have hdiv : 12 / (ρ T - cOffset) ≤ 12 / (R0 - cOffset) :=
        div_le_div_of_nonneg_left (by norm_num) hcond.w0_pos (by linarith [hcond.R0_le])
      have halg : (1 / 2 : ℝ) * (v0 ^ 2 - 24 / (R0 - cOffset)) = (1 / 2 : ℝ) * v0 ^ 2 - 12 / (R0 - cOffset) := by ring
      change _ ≤ (1 / 2 : ℝ) * ρ' T ^ 2 - 12 / (ρ T - cOffset)
      linarith
    have hinv_pos : 0 < 12 / (ρ s - cOffset) := div_pos (by norm_num) (hw_pos s (hsub_u hs))
    have hsq_ge : v0 ^ 2 - 24 / (R0 - cOffset) ≤ ρ' s ^ 2 := by
      have hΦ_ge' : Φ T ≤ (1 / 2 : ℝ) * ρ' s ^ 2 - 12 / (ρ s - cOffset) := hΦ_ge
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_ge
    rw [Real.sqrt_sq (hnn s hs)] at hsqrt
    exact hsqrt
  -- First prove `0 ≤ ρ' t` for all `t ∈ [T, b]` by first-zero contradiction.
  have hρ'_nn : ∀ t ∈ Set.Icc T b, 0 ≤ ρ' t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t1, ht1, hneg⟩ := hnot
    let Z : Set ℝ := {s ∈ Set.Icc T b | ρ' s ≤ 0}
    have hZ_ne : Z.Nonempty := ⟨t1, ht1, le_of_lt hneg⟩
    have hZ_bdd : BddBelow Z := ⟨T, fun s hs => hs.1.1⟩
    have hρ'_cont : ContinuousOn ρ' (Set.Icc T b) :=
      fun t ht => (hρ'_deriv t ht).continuousAt.continuousWithinAt
    have hZ_closed : IsClosed Z :=
      hρ'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t0 := sInf Z
    have ht0_mem : t0 ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ht0_Icc : t0 ∈ Set.Icc T b := ht0_mem.1
    have ht0_le0 : ρ' t0 ≤ 0 := ht0_mem.2
    have hnn_t0 : ∀ s ∈ Set.Icc T t0, 0 ≤ ρ' s := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- By continuity at `t0`, if `T < t0` then `ρ' s > 0` for `s ∈ [T, t0)`, hence `ρ' t0 ≥ 0`.
        rcases eq_or_lt_of_le ht0_Icc.1 with hT0 | hT0
        · rw [← hT0]; linarith [hcond.v0_pos, hcond.v0_le]
        · by_contra hlt0
          push Not at hlt0
          have hcont0 : ContinuousWithinAt ρ' (Set.Icc T b) t0 := hρ'_cont t0 ht0_Icc
          have hev := hcont0.eventually (Iio_mem_nhds hlt0)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := hev
          let s0 := max T (t0 - δ / 2)
          have hs0_lt : s0 < t0 := max_lt hT0 (by linarith)
          have hs0_Icc : s0 ∈ Set.Icc T b := ⟨le_max_left _ _, le_trans (le_of_lt hs0_lt) ht0_Icc.2⟩
          have hs0_dist : dist s0 t0 < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs0_lt)]
            have : t0 - δ / 2 ≤ s0 := le_max_right _ _
            linarith
          have hs0_neg : ρ' s0 < 0 := hball hs0_dist hs0_Icc
          have hs0_mem : s0 ∈ Z := ⟨hs0_Icc, le_of_lt hs0_neg⟩
          exact not_lt_of_ge (csInf_le hZ_bdd hs0_mem) hs0_lt
      · by_contra hlt0
        push Not at hlt0
        have hs_mem : s ∈ Z := ⟨⟨hs.1, le_trans (le_of_lt hlt) ht0_Icc.2⟩, le_of_lt hlt0⟩
        exact not_lt_of_ge (csInf_le hZ_bdd hs_mem) hlt
    have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
    have hge := hstep t0 ht0_Icc hnn_t0 t0 (Set.right_mem_Icc.mpr ht0_Icc.1)
    linarith
  have hspeed : ∀ t ∈ Set.Icc T b, vInf R0 v0 ≤ ρ' t :=
    hstep b (Set.right_mem_Icc.mpr hTb) hρ'_nn
  refine ⟨hspeed, ?_⟩
  -- Integrate `ρ'(s) ≥ vInf` via `monotoneOn_of_deriv_nonneg` on `s ↦ ρ(s) - vInf * (s - T)`.
  let g : ℝ → ℝ := fun s => ρ s - vInf R0 v0 * (s - T)
  have hg_deriv : ∀ t ∈ Set.Icc T b, HasDerivAt g (ρ' t - vInf R0 v0) t := by
    intro t ht
    have h1 := hρ_deriv t ht
    have h2 : HasDerivAt (fun s => vInf R0 v0 * (s - T)) (vInf R0 v0) t := by
      have := ((hasDerivAt_id t).sub_const T).const_mul (vInf R0 v0)
      simpa using this
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Icc T b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc T b)
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg_deriv x (interior_subset hx)).deriv]
      linarith [hspeed x (interior_subset hx)]
  intro t ht
  have hgt := hg_mono (Set.left_mem_Icc.mpr hTb) ht ht.1
  change ρ T - vInf R0 v0 * (T - T) ≤ ρ t - vInf R0 v0 * (t - T) at hgt
  linarith [hcond.R0_le]

/-! ### Step 2: Binary Energy Ceiling & Confinement -/

lemma E23_le_E23Max {r r' R R' : Vec2} {R0 v0 : ℝ}
    (hE : totalEnergy r r' R R' = pythagoreanEnergy)
    (hw0 : 0 < R0 - cOffset) (hv_pos : 0 ≤ vInf R0 v0)
    (hR : R0 ≤ norm2 R) (hr : norm2 r ≤ rStar)
    (hspeed : vInf R0 v0 ≤ dot R R' / norm2 R) :
    E23 r r' ≤ E23Max R0 v0 := by
  have hR_pos : 0 < norm2 R := by linarith [show 0 < cOffset by unfold cOffset; norm_num]
  have hspeed_le_norm : dot R R' / norm2 R ≤ norm2 R' := by
    rw [div_le_iff₀ hR_pos]
    calc dot R R' ≤ |dot R R'| := le_abs_self _
      _ ≤ norm2 R * norm2 R' := abs_dot_le R R'
      _ = norm2 R' * norm2 R := mul_comm _ _
  have hv_le_norm : vInf R0 v0 ≤ norm2 R' := le_trans hspeed hspeed_le_norm
  have hvsq_le : v0 ^ 2 - 24 / (R0 - cOffset) ≤ normSq R' := by
    have h1 : vInf R0 v0 ^ 2 ≤ norm2 R' ^ 2 :=
      pow_le_pow_left₀ hv_pos hv_le_norm 2
    rw [norm2_sq] at h1
    have h2 : v0 ^ 2 - 24 / (R0 - cOffset) ≤ vInf R0 v0 ^ 2 := by
      unfold vInf
      by_cases hnn : 0 ≤ v0 ^ 2 - 24 / (R0 - cOffset)
      · rw [Real.sq_sqrt hnn]
      · push Not at hnn; linarith [sq_nonneg (Real.sqrt (v0 ^ 2 - 24 / (R0 - cOffset)))]
    linarith
  have hd1 : R0 - cOffset ≤ norm2 (d1 r R) := by linarith [norm2_d1_ge (R := R) hr]
  have hd2 : R0 - cOffset ≤ norm2 (d2 r R) := by linarith [norm2_d2_ge (R := R) hr]
  have h12 : 12 / norm2 (d1 r R) ≤ 12 / (R0 - cOffset) :=
    div_le_div_of_nonneg_left (by norm_num) hw0 hd1
  have h15 : 15 / norm2 (d2 r R) ≤ 15 / (R0 - cOffset) :=
    div_le_div_of_nonneg_left (by norm_num) hw0 hd2
  have hdec := totalEnergy_eq_E23 r r' R R'
  have hsum27 : 12 / (R0 - cOffset) + 15 / (R0 - cOffset) = 27 / (R0 - cOffset) := by ring
  unfold E23Max
  linarith

lemma norm2_r_le_rMax {r r' : Vec2} {R0 v0 : ℝ}
    (hr_pos : 0 < norm2 r) (hE23 : E23 r r' ≤ E23Max R0 v0) (hneg : E23Max R0 v0 < 0) :
    norm2 r ≤ rMax R0 v0 := by
  have h1 : -20 / norm2 r ≤ E23Max R0 v0 := by
    unfold E23 at hE23
    have := normSq_nonneg r'
    have hneg_div : -20 / norm2 r = -(20 / norm2 r) := by ring
    linarith
  have h2 : (-E23Max R0 v0) * norm2 r ≤ 20 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hr_pos)
    have hne : norm2 r ≠ 0 := ne_of_gt hr_pos
    have hsimp : (-20 / norm2 r) * norm2 r = -20 := by field_simp [hne]
    rw [hsimp] at hmul
    linarith
  unfold rMax
  rw [le_div_iff₀ (by linarith : 0 < -E23Max R0 v0)]
  linarith

/-! ### Step 3: Tidal-Torque Bound & Centrifugal Barrier -/

/-- Exact antiderivative `F(u) = -1/(2(u - c)²) - c/(3(u - c)³)` with `F'(u) = u / (u - c)⁴`. -/
noncomputable def torqueAntideriv (u : ℝ) : ℝ :=
  -(1 / (2 * (u - cOffset) ^ 2)) - cOffset / (3 * (u - cOffset) ^ 3)

lemma hasDerivAt_torqueAntideriv {u : ℝ} (hw : 0 < u - cOffset) :
    HasDerivAt torqueAntideriv (u / (u - cOffset) ^ 4) u := by
  have hne : u - cOffset ≠ 0 := ne_of_gt hw
  have hsub : HasDerivAt (fun x => x - cOffset) 1 u := (hasDerivAt_id u).sub_const cOffset
  have h2 : HasDerivAt (fun x => -(1 / (2 * (x - cOffset) ^ 2))) (1 / (u - cOffset) ^ 3) u := by
    have hp : HasDerivAt (fun x => (x - cOffset) ^ 2) (2 * (u - cOffset)) u :=
      (hsub.pow 2).congr_deriv (by ring)
    have hinv := hp.inv (pow_ne_zero 2 hne)
    have hsc := hinv.const_mul (-(1 / 2 : ℝ))
    have hfun : (fun x => -(1 / (2 * (x - cOffset) ^ 2))) = (fun x => -(1 / 2 : ℝ) * ((x - cOffset) ^ 2)⁻¹) := by
      ext x; rw [one_div, mul_inv]; ring
    rw [hfun]
    exact hsc.congr_deriv (by field_simp [hne])
  have h3 : HasDerivAt (fun x => cOffset / (3 * (x - cOffset) ^ 3))
      (-(cOffset / (u - cOffset) ^ 4)) u := by
    have hp : HasDerivAt (fun x => (x - cOffset) ^ 3) (3 * (u - cOffset) ^ 2) u :=
      (hsub.pow 3).congr_deriv (by ring)
    have hinv := hp.inv (pow_ne_zero 3 hne)
    have hsc := hinv.const_mul (cOffset / 3)
    have hfun : (fun x => cOffset / (3 * (x - cOffset) ^ 3)) = (fun x => (cOffset / 3) * ((x - cOffset) ^ 3)⁻¹) := by
      ext x; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hfun]
    exact hsc.congr_deriv (by field_simp [hne])
  exact (h2.sub h3).congr_deriv (by field_simp [hne]; ring)

/-- Tidal-torque bound on `[T, b]`: `|L₂₃(t)| ≥ L_min > 0` throughout `[T, b]`. -/
theorem abs_L23_ge_LMin_on_Icc {r r' R R' : ℝ → Vec2} {S : Set ℝ}
    (hsol : IsJacobiSolution r r' R R' S) {T b R0 v0 : ℝ}
    (hcond : BootstrapConditions r r' R R' T R0 v0)
    (hTb : T ≤ b) (hsub : Set.Icc T b ⊆ S)
    (hr_le : ∀ t ∈ Set.Icc T b, norm2 (r t) ≤ rStar)
    (hR_ge : ∀ t ∈ Set.Icc T b, R0 ≤ norm2 (R t))
    (hspeed : ∀ t ∈ Set.Icc T b, vInf R0 v0 ≤ dot (R t) (R' t) / norm2 (R t)) :
    ∀ t ∈ Set.Icc T b, LMin r r' T R0 v0 ≤ |L23 (r t) (r' t)| := by
  let K : ℝ := 20 * rStar ^ 2 / vInf R0 v0
  let B : ℝ → ℝ := fun s => K * torqueAntideriv (norm2 (R s))
  have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
  have hK_nn : 0 ≤ K := by unfold K rStar; positivity
  have hc_pos : 0 < cOffset := by unfold cOffset; norm_num
  have hR_pos : ∀ t ∈ Set.Icc T b, 0 < norm2 (R t) := fun t ht => by
    linarith [hR_ge t ht, hcond.w0_pos]
  have hw_pos : ∀ t ∈ Set.Icc T b, 0 < norm2 (R t) - cOffset := fun t ht => by
    linarith [hR_ge t ht, hcond.w0_pos]
  have hB_deriv : ∀ t ∈ Set.Icc T b,
      HasDerivAt B (K * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) *
        (dot (R t) (R' t) / norm2 (R t))) t := by
    intro t ht
    have hcomp := (hasDerivAt_torqueAntideriv (hw_pos t ht)).comp t
      (hasDerivAt_norm2 (hsol.deriv_R t (hsub ht)) (hR_pos t ht))
    have hsc := hcomp.const_mul K
    exact hsc.congr_deriv (by ring)
  have hL_abs_le : ∀ t ∈ Set.Icc T b,
      |(20 / 3 : ℝ) * (-cross (r t) (R t)) *
        ((norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹)| ≤
        K * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) *
          (dot (R t) (R' t) / norm2 (R t)) := by
    intro t ht
    have hcr := abs_cross_le (r t) (R t)
    have hdif := abs_norm2_d1_sub_d2_le (r t) (R t)
    have hcub := abs_inv_cube_sub_le (hw_pos t ht) (norm2_d1_ge (hr_le t ht)) (norm2_d2_ge (hr_le t ht))
    have hr_bd := hr_le t ht
    have hr_nn := norm2_nonneg (r t)
    have hR_nn := norm2_nonneg (R t)
    have h1 : |(20 / 3 : ℝ) * (-cross (r t) (R t)) *
        ((norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹)| ≤
        20 * rStar ^ 2 * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 3)]
      have hcr' : |cross (r t) (R t)| ≤ rStar * norm2 (R t) := by
        calc |cross (r t) (R t)| ≤ norm2 (r t) * norm2 (R t) := hcr
          _ ≤ rStar * norm2 (R t) := mul_le_mul_of_nonneg_right hr_bd hR_nn
      have hcub' : |(norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹| ≤
          3 * rStar / (norm2 (R t) - cOffset) ^ 4 := by
        calc |(norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹|
            ≤ 3 * |norm2 (d1 (r t) (R t)) - norm2 (d2 (r t) (R t))| / (norm2 (R t) - cOffset) ^ 4 := hcub
          _ ≤ 3 * norm2 (r t) / (norm2 (R t) - cOffset) ^ 4 := by gcongr
          _ ≤ 3 * rStar / (norm2 (R t) - cOffset) ^ 4 := by gcongr
      have hrStar_nn : 0 ≤ rStar := by unfold rStar; norm_num
      calc (20 / 3 : ℝ) * |cross (r t) (R t)| *
              |(norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹|
          ≤ (20 / 3 : ℝ) * (rStar * norm2 (R t)) * (3 * rStar / (norm2 (R t) - cOffset) ^ 4) := by
            gcongr
        _ = 20 * rStar ^ 2 * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) := by ring
    have h2 : 20 * rStar ^ 2 * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) ≤
        K * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) * (dot (R t) (R' t) / norm2 (R t)) := by
      have hfrac_nn : 0 ≤ norm2 (R t) / (norm2 (R t) - cOffset) ^ 4 := by
        have := hw_pos t ht; positivity
      have hK_eq : K * vInf R0 v0 = 20 * rStar ^ 2 := by
        unfold K; field_simp [ne_of_gt hv_pos]
      calc 20 * rStar ^ 2 * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4)
          = K * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) * vInf R0 v0 := by
            rw [← hK_eq]; ring
        _ ≤ K * (norm2 (R t) / (norm2 (R t) - cOffset) ^ 4) * (dot (R t) (R' t) / norm2 (R t)) :=
            mul_le_mul_of_nonneg_left (hspeed t ht) (mul_nonneg hK_nn hfrac_nn)
    exact le_trans h1 h2
  -- Both `B - L23` and `B + L23` have nonnegative derivative on `[T, b]`.
  have hmono_sub : MonotoneOn (fun s => B s - L23 (r s) (r' s)) (Set.Icc T b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc T b)
    · exact fun x hx => ((hB_deriv x hx).sub (hasDerivAt_L23 hsol (hsub hx))).continuousAt.continuousWithinAt
    · exact fun x hx =>
        ((hB_deriv x (interior_subset hx)).sub (hasDerivAt_L23 hsol (hsub (interior_subset hx)))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxb := interior_subset hx
      change 0 ≤ deriv (B - fun s => L23 (r s) (r' s)) x
      rw [((hB_deriv x hxb).sub (hasDerivAt_L23 hsol (hsub hxb))).deriv]
      linarith [(abs_le.mp (hL_abs_le x hxb)).2]
  have hmono_add : MonotoneOn (fun s => B s + L23 (r s) (r' s)) (Set.Icc T b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc T b)
    · exact fun x hx => ((hB_deriv x hx).add (hasDerivAt_L23 hsol (hsub hx))).continuousAt.continuousWithinAt
    · exact fun x hx =>
        ((hB_deriv x (interior_subset hx)).add (hasDerivAt_L23 hsol (hsub (interior_subset hx)))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxb := interior_subset hx
      change 0 ≤ deriv (B + fun s => L23 (r s) (r' s)) x
      rw [((hB_deriv x hxb).add (hasDerivAt_L23 hsol (hsub hxb))).deriv]
      linarith [(abs_le.mp (hL_abs_le x hxb)).1]
  intro t ht
  have h1 := hmono_sub (Set.left_mem_Icc.mpr hTb) ht ht.1
  have h2 := hmono_add (Set.left_mem_Icc.mpr hTb) ht ht.1
  have hdiff_le : |L23 (r t) (r' t) - L23 (r T) (r' T)| ≤ B t - B T := by
    rw [abs_le]; constructor <;> linarith
  have hBt_neg : torqueAntideriv (norm2 (R t)) < 0 := by
    unfold torqueAntideriv
    have hw := hw_pos t ht
    have h1' : 0 < 1 / (2 * (norm2 (R t) - cOffset) ^ 2) := by positivity
    have h2' : 0 < cOffset / (3 * (norm2 (R t) - cOffset) ^ 3) := by positivity
    linarith
  have hBT_ge : torqueAntideriv R0 ≤ torqueAntideriv (norm2 (R T)) := by
    unfold torqueAntideriv
    have hw0 := hcond.w0_pos
    have hRT := hcond.R0_le
    have h2' : 1 / (2 * (norm2 (R T) - cOffset) ^ 2) ≤ 1 / (2 * (R0 - cOffset) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith [pow_le_pow_left₀ (le_of_lt hw0) (by linarith : R0 - cOffset ≤ norm2 (R T) - cOffset) 2])
    have h3' : cOffset / (3 * (norm2 (R T) - cOffset) ^ 3) ≤ cOffset / (3 * (R0 - cOffset) ^ 3) :=
      div_le_div_of_nonneg_left (le_of_lt hc_pos) (by positivity)
        (by nlinarith [pow_le_pow_left₀ (le_of_lt hw0) (by linarith : R0 - cOffset ≤ norm2 (R T) - cOffset) 3])
    linarith
  have hB_le_delta : B t - B T ≤ deltaLMax R0 v0 := by
    change K * torqueAntideriv (norm2 (R t)) - K * torqueAntideriv (norm2 (R T)) ≤ deltaLMax R0 v0
    have hdelta_eq : deltaLMax R0 v0 = -K * torqueAntideriv R0 := by
      unfold deltaLMax K torqueAntideriv; ring
    rw [hdelta_eq]
    have : K * torqueAntideriv (norm2 (R t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_nn (le_of_lt hBt_neg)
    have : K * torqueAntideriv R0 ≤ K * torqueAntideriv (norm2 (R T)) :=
      mul_le_mul_of_nonneg_left hBT_ge hK_nn
    linarith
  have htri : |L23 (r T) (r' T)| - |L23 (r t) (r' t)| ≤ |L23 (r t) (r' t) - L23 (r T) (r' T)| := by
    have := abs_sub_abs_le_abs_sub (L23 (r T) (r' T)) (L23 (r t) (r' t))
    rwa [abs_sub_comm] at this
  unfold LMin
  linarith

/-- Centrifugal barrier: `E₂₃(r, r') < 0` and `0 < L_min ≤ |L₂₃(r, r')|` force
`9 L_min² / 800 < |r|`. -/
theorem centrifugal_barrier {r r' : Vec2} {L_min : ℝ}
    (hr_pos : 0 < norm2 r) (hE23_neg : E23 r r' < 0)
    (hL_pos : 0 < L_min) (hL_ge : L_min ≤ |L23 r r'|) :
    9 * L_min ^ 2 / 800 < norm2 r := by
  have hlag := dot_sq_add_cross_sq r r'
  have hcr_sq : (9 / 20 : ℝ) ^ 2 * L_min ^ 2 ≤ cross r r' ^ 2 := by
    have h1 : L_min ^ 2 ≤ L23 r r' ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hL_pos) hL_ge 2
      rwa [sq_abs] at this
    unfold L23 at h1
    nlinarith
  have hprod : (81 / 400 : ℝ) * L_min ^ 2 ≤ normSq r * normSq r' := by
    nlinarith [sq_nonneg (dot r r')]
  have hE_mul : (10 / 9 : ℝ) * (normSq r * normSq r') < 20 * norm2 r := by
    unfold E23 at hE23_neg
    have hsq_pos : 0 < normSq r := (normSq_pos_iff r).mpr hr_pos
    have hmul := mul_lt_mul_of_pos_right hE23_neg hsq_pos
    have hne : norm2 r ≠ 0 := ne_of_gt hr_pos
    have hsimp : (20 / norm2 r) * normSq r = 20 * norm2 r := by
      rw [← norm2_sq r]; field_simp [hne]
    nlinarith
  linarith

/-! ### Step 4: Main Bootstrap Theorems (Finite Interval, Global `[T, ∞)`, and Non-Exit) -/

/-- **Main Bootstrap Theorem on `[T, t_end)`:**
For any collision-free `C²` Jacobi solution on `[T, t_end)` satisfying Conditions 1–4 at `T`,
every `t ∈ [T, t_end)` satisfies:
1. `|R|'(t) ≥ v_∞ > 0` and `|R(t)| ≥ R₀ + v_∞ (t - T)`;
2. `E₂₃(t) ≤ E₂₃_max < 0` and `|r(t)| ≤ r_max < r_*`;
3. `|L₂₃(t)| ≥ L_min > 0` and `r_min = 9 L_min² / 800 < |r(t)|`;
4. `|d₁(t)|, |d₂(t)| ≥ (R₀ - c) + v_∞ (t - T) > 0`. -/
theorem bootstrap_on_Ico {r r' R R' : ℝ → Vec2} {T t_end R0 v0 : ℝ}
    (hsol : IsJacobiSolution r r' R R' (Set.Ico T t_end))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    ∀ t ∈ Set.Ico T t_end,
      vInf R0 v0 ≤ dot (R t) (R' t) / norm2 (R t) ∧
      R0 + vInf R0 v0 * (t - T) ≤ norm2 (R t) ∧
      E23 (r t) (r' t) ≤ E23Max R0 v0 ∧
      rMin r r' T R0 v0 < norm2 (r t) ∧
      norm2 (r t) ≤ rMax R0 v0 ∧
      LMin r r' T R0 v0 ≤ |L23 (r t) (r' t)| ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d1 (r t) (R t)) ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d2 (r t) (R t)) := by
  -- First show that the bootstrap invariants `|r| ≤ r_*` and `|R| ≥ R₀` hold on all of `[T, t_end)`.
  have hr_R_all : ∀ t ∈ Set.Ico T t_end, norm2 (r t) ≤ rStar ∧ R0 ≤ norm2 (R t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t1, ht1, hfail⟩ := hnot
    have hsub1 : Set.Icc T t1 ⊆ Set.Ico T t_end := Set.Icc_subset_Ico_right ht1.2
    have hcont_r : ContinuousOn (fun s => norm2 (r s)) (Set.Icc T t1) := fun s hs =>
      (Real.continuous_sqrt.continuousAt.comp
        ((hasDerivAt_normSq (hsol.deriv_r s (hsub1 hs))).continuousAt)).continuousWithinAt
    have hcont_R : ContinuousOn (fun s => norm2 (R s)) (Set.Icc T t1) := fun s hs =>
      (Real.continuous_sqrt.continuousAt.comp
        ((hasDerivAt_normSq (hsol.deriv_R s (hsub1 hs))).continuousAt)).continuousWithinAt
    let Good : Set ℝ :=
      {u ∈ Set.Icc T t1 | ∀ s ∈ Set.Icc T u, norm2 (r s) ≤ rStar ∧ R0 ≤ norm2 (R s)}
    have hT_good : T ∈ Good := by
      refine ⟨Set.left_mem_Icc.mpr ht1.1, fun s hs => ?_⟩
      have hsT : s = T := le_antisymm hs.2 hs.1
      subst hsT
      exact ⟨le_of_lt hcond.r_T_lt, hcond.R0_le⟩
    have hGood_ne : Good.Nonempty := ⟨T, hT_good⟩
    have hGood_bdd : BddAbove Good := ⟨t1, fun u hu => hu.1.2⟩
    let t0 := sSup Good
    have ht0_ge : T ≤ t0 := le_csSup hGood_bdd hT_good
    have ht0_le : t0 ≤ t1 := csSup_le hGood_ne (fun u hu => hu.1.2)
    have ht0_Icc : t0 ∈ Set.Icc T t1 := ⟨ht0_ge, ht0_le⟩
    -- Every `s ∈ [T, t0)` satisfies the invariant.
    have hlt_inv : ∀ s ∈ Set.Ico T t0, norm2 (r s) ≤ rStar ∧ R0 ≤ norm2 (R s) := by
      intro s hs
      obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hGood_ne hs.2
      exact hu.2 s ⟨hs.1, le_of_lt hsu⟩
    -- By continuity at `t0`, `t0` itself satisfies the invariant.
    have ht0_inv : norm2 (r t0) ≤ rStar ∧ R0 ≤ norm2 (R t0) := by
      rcases eq_or_lt_of_le ht0_ge with hT0 | hT0
      · rw [← hT0]; exact ⟨le_of_lt hcond.r_T_lt, hcond.R0_le⟩
      · constructor
        · by_contra hgt
          push Not at hgt
          have hev := (hcont_r t0 ht0_Icc).eventually (Ioi_mem_nhds hgt)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := hev
          let s0 := max T (t0 - δ / 2)
          have hs0_lt : s0 < t0 := max_lt hT0 (by linarith)
          have hs0_Icc : s0 ∈ Set.Icc T t1 := ⟨le_max_left _ _, le_trans (le_of_lt hs0_lt) ht0_le⟩
          have hs0_dist : dist s0 t0 < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs0_lt)]
            have : t0 - δ / 2 ≤ s0 := le_max_right _ _
            linarith
          exact not_lt_of_ge (hlt_inv s0 ⟨le_max_left _ _, hs0_lt⟩).1 (hball hs0_dist hs0_Icc)
        · by_contra hlt
          push Not at hlt
          have hev := (hcont_R t0 ht0_Icc).eventually (Iio_mem_nhds hlt)
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
          obtain ⟨δ, hδ, hball⟩ := hev
          let s0 := max T (t0 - δ / 2)
          have hs0_lt : s0 < t0 := max_lt hT0 (by linarith)
          have hs0_Icc : s0 ∈ Set.Icc T t1 := ⟨le_max_left _ _, le_trans (le_of_lt hs0_lt) ht0_le⟩
          have hs0_dist : dist s0 t0 < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs0_lt)]
            have : t0 - δ / 2 ≤ s0 := le_max_right _ _
            linarith
          exact not_lt_of_ge (hlt_inv s0 ⟨le_max_left _ _, hs0_lt⟩).2 (hball hs0_dist hs0_Icc)
    have ht0_all : ∀ s ∈ Set.Icc T t0, norm2 (r s) ≤ rStar ∧ R0 ≤ norm2 (R s) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ht0_inv
      · exact hlt_inv s ⟨hs.1, hlt⟩
    have ht0_lt_t1 : t0 < t1 := by
      rcases eq_or_lt_of_le ht0_le with heq | hlt
      · exfalso
        rw [heq] at ht0_inv
        by_cases h1 : norm2 (r t1) ≤ rStar
        · exact not_le_of_gt (hfail h1) ht0_inv.2
        · exact h1 ht0_inv.1
      · exact hlt
    -- On `[T, t0]`, apply Step 1 & Step 2 to get strict margin at `t0`.
    have hsub0 : Set.Icc T t0 ⊆ Set.Ico T t_end :=
      Set.Subset.trans (Set.Icc_subset_Icc_right ht0_le) hsub1
    obtain ⟨hsp0, _⟩ := radialSpeed_ge_vInf_on_Icc hsol hcond ht0_ge hsub0
      (fun s hs => (ht0_all s hs).1) (fun s hs => (ht0_all s hs).2)
    have hE0 : totalEnergy (r t0) (r' t0) (R t0) (R' t0) = pythagoreanEnergy :=
      (totalEnergy_eq_of_Icc hsol ht0_ge hsub0).trans hcond.energy_T
    have hE23_0 : E23 (r t0) (r' t0) ≤ E23Max R0 v0 :=
      E23_le_E23Max hE0 hcond.w0_pos (Real.sqrt_nonneg _) ht0_inv.2 ht0_inv.1
        (hsp0 t0 (Set.right_mem_Icc.mpr ht0_ge))
    have hr0_lt : norm2 (r t0) < rStar :=
      lt_of_le_of_lt (norm2_r_le_rMax (hsol.d0_pos t0 (hsub0 (Set.right_mem_Icc.mpr ht0_ge)))
        hE23_0 hcond.E23Max_neg) hcond.rMax_lt
    have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
    have hR0_pos : 0 < norm2 (R t0) := by
      linarith [ht0_inv.2, hcond.w0_pos, show 0 < cOffset by unfold cOffset; norm_num]
    have hR0_deriv : HasDerivAt (fun s => norm2 (R s)) (dot (R t0) (R' t0) / norm2 (R t0)) t0 :=
      hasDerivAt_norm2 (hsol.deriv_R t0 (hsub0 (Set.right_mem_Icc.mpr ht0_ge))) hR0_pos
    have hR0_dpos : 0 < dot (R t0) (R' t0) / norm2 (R t0) :=
      lt_of_lt_of_le hv_pos (hsp0 t0 (Set.right_mem_Icc.mpr ht0_ge))
    -- Extend strictly past `t0` using continuity of `norm2 (r ·)` and positive derivative of `norm2 (R ·)`.
    have hev_r := (hcont_r t0 ht0_Icc).eventually (Iio_mem_nhds hr0_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_r
    obtain ⟨δ1, hδ1, hball_r⟩ := hev_r
    have hslope := hR0_deriv.tendsto_slope_zero_right
    have hev_R := hslope.eventually (Ioi_mem_nhds hR0_dpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_R
    obtain ⟨δ2, hδ2, hball_R⟩ := hev_R
    let δ := min (min (δ1 / 2) (δ2 / 2)) (t1 - t0)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ1) (half_pos hδ2)) (sub_pos.mpr ht0_lt_t1)
    let t2 := t0 + δ
    have ht2_le_t1 : t2 ≤ t1 := by
      have : δ ≤ t1 - t0 := min_le_right _ _
      linarith
    have ht2_good : t2 ∈ Good := by
      refine ⟨⟨by linarith, ht2_le_t1⟩, fun s hs => ?_⟩
      by_cases hle0 : s ≤ t0
      · exact ht0_all s ⟨hs.1, hle0⟩
      · push Not at hle0
        have hs_Icc : s ∈ Set.Icc T t1 := ⟨hs.1, le_trans hs.2 ht2_le_t1⟩
        have hs_sub : s - t0 ≤ δ := by linarith [hs.2]
        have hδ_le1 : δ ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hδ_le2 : δ ≤ δ2 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hdist1 : dist s t0 < δ1 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle0)]
          linarith
        have hr_s : norm2 (r s) ≤ rStar := le_of_lt (hball_r hdist1 hs_Icc)
        have hdist2 : dist (s - t0) 0 < δ2 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hle0)]
          linarith
        have hpos_slope : 0 < (s - t0)⁻¹ * (norm2 (R (t0 + (s - t0))) - norm2 (R t0)) := by
          have := hball_R hdist2 (Set.mem_Ioi.mpr (sub_pos.mpr hle0))
          simpa [smul_eq_mul] using this
        have hR_gt : norm2 (R t0) < norm2 (R s) := by
          have hsub_pos : 0 < s - t0 := sub_pos.mpr hle0
          have h1 : 0 < norm2 (R (t0 + (s - t0))) - norm2 (R t0) :=
            (mul_pos_iff_of_pos_left (inv_pos.mpr hsub_pos)).mp hpos_slope
          rw [add_sub_cancel] at h1
          linarith
        exact ⟨hr_s, le_trans ht0_inv.2 (le_of_lt hR_gt)⟩
    have ht2_le_t0 : t2 ≤ t0 := le_csSup hGood_bdd ht2_good
    linarith
  intro t ht
  have hsub : Set.Icc T t ⊆ Set.Ico T t_end := Set.Icc_subset_Ico_right ht.2
  have hr_le : ∀ s ∈ Set.Icc T t, norm2 (r s) ≤ rStar := fun s hs => (hr_R_all s (hsub hs)).1
  have hR_ge : ∀ s ∈ Set.Icc T t, R0 ≤ norm2 (R s) := fun s hs => (hr_R_all s (hsub hs)).2
  obtain ⟨hsp, hlin⟩ := radialSpeed_ge_vInf_on_Icc hsol hcond ht.1 hsub hr_le hR_ge
  have ht_mem : t ∈ Set.Icc T t := Set.right_mem_Icc.mpr ht.1
  have hE_t : totalEnergy (r t) (r' t) (R t) (R' t) = pythagoreanEnergy :=
    (totalEnergy_eq_of_Icc hsol ht.1 hsub).trans hcond.energy_T
  have hE23_t : E23 (r t) (r' t) ≤ E23Max R0 v0 :=
    E23_le_E23Max hE_t hcond.w0_pos (Real.sqrt_nonneg _) (hR_ge t ht_mem) (hr_le t ht_mem) (hsp t ht_mem)
  have hr_max_t : norm2 (r t) ≤ rMax R0 v0 :=
    norm2_r_le_rMax (hsol.d0_pos t ht) hE23_t hcond.E23Max_neg
  have hL_t : LMin r r' T R0 v0 ≤ |L23 (r t) (r' t)| :=
    abs_L23_ge_LMin_on_Icc hsol hcond ht.1 hsub hr_le hR_ge hsp t ht_mem
  have hr_min_t : rMin r r' T R0 v0 < norm2 (r t) :=
    centrifugal_barrier (hsol.d0_pos t ht) (lt_of_le_of_lt hE23_t hcond.E23Max_neg) hcond.LMin_pos hL_t
  have hd1_t : (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d1 (r t) (R t)) := by
    have := norm2_d1_ge (R := R t) (hr_le t ht_mem)
    linarith [hlin t ht_mem]
  have hd2_t : (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d2 (r t) (R t)) := by
    have := norm2_d2_ge (R := R t) (hr_le t ht_mem)
    linarith [hlin t ht_mem]
  exact ⟨hsp t ht_mem, hlin t ht_mem, hE23_t, hr_min_t, hr_max_t, hL_t, hd1_t, hd2_t⟩

/-- **Global Infinite-Time Escape & Non-Collision Theorem on `[T, ∞)`:**
Any collision-free `C²` Jacobi solution on `[T, ∞)` satisfying Conditions 1–4 at `T` satisfies
all escape, confinement, angular-momentum, and non-collision bounds for every `t ≥ T`, and
escapes linearly (`|R(t)| → ∞` as `t → ∞`). -/
theorem bootstrap_global {r r' R R' : ℝ → Vec2} {T R0 v0 : ℝ}
    (hsol : IsJacobiSolution r r' R R' (Set.Ici T))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    (∀ t ≥ T,
      vInf R0 v0 ≤ dot (R t) (R' t) / norm2 (R t) ∧
      R0 + vInf R0 v0 * (t - T) ≤ norm2 (R t) ∧
      E23 (r t) (r' t) ≤ E23Max R0 v0 ∧
      rMin r r' T R0 v0 < norm2 (r t) ∧
      norm2 (r t) ≤ rMax R0 v0 ∧
      LMin r r' T R0 v0 ≤ |L23 (r t) (r' t)| ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d1 (r t) (R t)) ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d2 (r t) (R t))) ∧
    Filter.Tendsto (fun t => norm2 (R t)) Filter.atTop Filter.atTop := by
  have hall : ∀ t ≥ T,
      vInf R0 v0 ≤ dot (R t) (R' t) / norm2 (R t) ∧
      R0 + vInf R0 v0 * (t - T) ≤ norm2 (R t) ∧
      E23 (r t) (r' t) ≤ E23Max R0 v0 ∧
      rMin r r' T R0 v0 < norm2 (r t) ∧
      norm2 (r t) ≤ rMax R0 v0 ∧
      LMin r r' T R0 v0 ≤ |L23 (r t) (r' t)| ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d1 (r t) (R t)) ∧
      (R0 - cOffset) + vInf R0 v0 * (t - T) ≤ norm2 (d2 (r t) (R t)) := by
    intro t ht
    have hsol_ico : IsJacobiSolution r r' R R' (Set.Ico T (t + 1)) :=
      { deriv_r := fun s hs => hsol.deriv_r s hs.1
        deriv_r' := fun s hs => hsol.deriv_r' s hs.1
        deriv_R := fun s hs => hsol.deriv_R s hs.1
        deriv_R' := fun s hs => hsol.deriv_R' s hs.1
        d0_pos := fun s hs => hsol.d0_pos s hs.1
        d1_pos := fun s hs => hsol.d1_pos s hs.1
        d2_pos := fun s hs => hsol.d2_pos s hs.1 }
    exact bootstrap_on_Ico hsol_ico hcond t ⟨ht, by linarith⟩
  refine ⟨hall, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
  refine ⟨max T (T + (M - R0) / vInf R0 v0), fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htM : T + (M - R0) / vInf R0 v0 ≤ t := le_trans (le_max_right _ _) ht
  have hlin := (hall t htT).2.1
  have hmul : M - R0 ≤ vInf R0 v0 * (t - T) := by
    have := (div_le_iff₀ hv_pos).mp (by linarith : (M - R0) / vInf R0 v0 ≤ t - T)
    linarith
  linarith

/-- **Finite-Time Non-Exit & Uniform Velocity Bounds:**
On any finite interval `[T, t_end)` where a collision-free `C²` Jacobi solution satisfies
Conditions 1–4 at `T`, both velocities `|r'(t)|²` and `|R'(t)|²` are uniformly bounded by
explicit constants (so the solution cannot blow up or approach any collision at `t_end`), and if
`r, R` extend continuously to `t_end`, then `t_end` stays strictly inside `{|r| < r_*, |R| > R₀, |r| > 0}`. -/
theorem bootstrap_no_finite_exit {r r' R R' : ℝ → Vec2} {T t_end R0 v0 : ℝ}
    (hTt : T < t_end)
    (hsol : IsJacobiSolution r r' R R' (Set.Ico T t_end))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    (∀ t ∈ Set.Ico T t_end,
      (10 / 9 : ℝ) * normSq (r' t) + (9 / 8 : ℝ) * normSq (R' t) ≤
        pythagoreanEnergy + 20 / rMin r r' T R0 v0 + 27 / (R0 - cOffset)) ∧
    (ContinuousWithinAt r (Set.Ico T t_end) t_end →
      ContinuousWithinAt R (Set.Ico T t_end) t_end →
      rMin r r' T R0 v0 ≤ norm2 (r t_end) ∧
      norm2 (r t_end) ≤ rMax R0 v0 ∧
      R0 + vInf R0 v0 * (t_end - T) ≤ norm2 (R t_end)) := by
  have hboot := bootstrap_on_Ico hsol hcond
  have hrMin_pos : 0 < rMin r r' T R0 v0 := by
    unfold rMin; have := hcond.LMin_pos; positivity
  constructor
  · intro t ht
    obtain ⟨_, hlin, _, hrmin, _, _, hd1, hd2⟩ := hboot t ht
    have hE_t : totalEnergy (r t) (r' t) (R t) (R' t) = pythagoreanEnergy :=
      (totalEnergy_eq_of_Icc hsol ht.1 (Set.Icc_subset_Ico_right ht.2)).trans hcond.energy_T
    have h20 : 20 / norm2 (d0 (r t)) ≤ 20 / rMin r r' T R0 v0 :=
      div_le_div_of_nonneg_left (by norm_num) hrMin_pos (le_of_lt hrmin)
    have hv_nn : 0 ≤ vInf R0 v0 * (t - T) :=
      mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht.1)
    have h12 : 12 / norm2 (d1 (r t) (R t)) ≤ 12 / (R0 - cOffset) :=
      div_le_div_of_nonneg_left (by norm_num) hcond.w0_pos (by linarith)
    have h15 : 15 / norm2 (d2 (r t) (R t)) ≤ 15 / (R0 - cOffset) :=
      div_le_div_of_nonneg_left (by norm_num) hcond.w0_pos (by linarith)
    have hsum27 : 12 / (R0 - cOffset) + 15 / (R0 - cOffset) = 27 / (R0 - cOffset) := by ring
    unfold totalEnergy at hE_t
    linarith
  · intro hcr hcR
    have hne : (nhdsWithin t_end (Set.Ico T t_end)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico (ne_of_lt hTt)]; exact Set.right_mem_Icc.mpr (le_of_lt hTt))
    have hcont_nr : ContinuousWithinAt (fun s => norm2 (r s)) (Set.Ico T t_end) t_end :=
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        ((hcr.fst.pow 2).add (hcr.snd.pow 2))
    have hcont_nR : ContinuousWithinAt (fun s => norm2 (R s)) (Set.Ico T t_end) t_end :=
      Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        ((hcR.fst.pow 2).add (hcR.snd.pow 2))
    refine ⟨?_, ?_, ?_⟩
    · exact ge_of_tendsto hcont_nr (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
        le_of_lt (hboot s hs).2.2.2.1)
    · exact le_of_tendsto hcont_nr (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
        (hboot s hs).2.2.2.2.1)
    · have hlin_cont : ContinuousWithinAt (fun s => R0 + vInf R0 v0 * (s - T)) (Set.Ico T t_end) t_end :=
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousWithinAt
      exact le_of_tendsto_of_tendsto hlin_cont hcont_nR
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => (hboot s hs).2.1)

/-! ### Step 5: Asymptotic Escape Velocity Convergence (`R'(t) → R_∞`) -/

/-- Explicit Cauchy tail estimate on `R'` along any global bootstrap solution:
for all `T ≤ a ≤ b`, `|R'(b) - R'(a)| ≤ (12 / v_∞) * (1/(w₀ + v_∞(a - T)) - 1/(w₀ + v_∞(b - T)))`. -/
theorem norm2_R'_sub_le {r r' R R' : ℝ → Vec2} {T R0 v0 : ℝ}
    (hsol : IsJacobiSolution r r' R R' (Set.Ici T))
    (hcond : BootstrapConditions r r' R R' T R0 v0)
    {a b : ℝ} (hTa : T ≤ a) (hab : a ≤ b) :
    norm2 (R' b - R' a) ≤
      (12 / vInf R0 v0) *
        (1 / ((R0 - cOffset) + vInf R0 v0 * (a - T)) -
          1 / ((R0 - cOffset) + vInf R0 v0 * (b - T))) := by
  have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
  have hboot := (bootstrap_global hsol hcond).1
  let H : ℝ → ℝ := fun s => -(12 / vInf R0 v0) / ((R0 - cOffset) + vInf R0 v0 * (s - T))
  have hw_pos : ∀ s ∈ Set.Icc a b, 0 < (R0 - cOffset) + vInf R0 v0 * (s - T) := fun s hs => by
    have : 0 ≤ vInf R0 v0 * (s - T) := mul_nonneg (le_of_lt hv_pos) (by linarith [hs.1])
    linarith [hcond.w0_pos]
  have hH_deriv : ∀ s ∈ Set.Icc a b,
      HasDerivAt H (12 / ((R0 - cOffset) + vInf R0 v0 * (s - T)) ^ 2) s := by
    intro s hs
    have hne : (R0 - cOffset) + vInf R0 v0 * (s - T) ≠ 0 := ne_of_gt (hw_pos s hs)
    have hlin : HasDerivAt (fun x => (R0 - cOffset) + vInf R0 v0 * (x - T)) (vInf R0 v0) s := by
      have h1 := ((hasDerivAt_id s).sub_const T).const_mul (vInf R0 v0)
      simpa using h1.const_add (R0 - cOffset)
    have hinv := hlin.inv hne
    have hsc := hinv.const_mul (-(12 / vInf R0 v0))
    have hfun : H = fun x => -(12 / vInf R0 v0) * ((R0 - cOffset) + vInf R0 v0 * (x - T))⁻¹ := by
      ext x; unfold H; rw [div_eq_mul_inv]
    rw [hfun]
    exact hsc.congr_deriv (by field_simp [hne, ne_of_gt hv_pos])
  have hacc_le : ∀ s ∈ Set.Icc a b,
      norm2 (acc_R (r s) (R s)) ≤ 12 / ((R0 - cOffset) + vInf R0 v0 * (s - T)) ^ 2 := by
    intro s hs
    have hsT : T ≤ s := le_trans hTa hs.1
    have hbs := hboot s hsT
    have hr_le : norm2 (r s) ≤ rStar := le_trans hbs.2.2.2.2.1 (le_of_lt hcond.rMax_lt)
    have hw_le : (R0 - cOffset) + vInf R0 v0 * (s - T) ≤ norm2 (R s) - cOffset := by
      linarith [hbs.2.1]
    have h1 := norm2_acc_R_le hr_le (lt_of_lt_of_le (hw_pos s hs) hw_le)
    have h2 : 12 / (norm2 (R s) - cOffset) ^ 2 ≤ 12 / ((R0 - cOffset) + vInf R0 v0 * (s - T)) ^ 2 := by
      have hws := hw_pos s hs
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (le_of_lt hws) hw_le 2)
    exact le_trans h1 h2
  have hH_diff : H b - H a =
      (12 / vInf R0 v0) *
        (1 / ((R0 - cOffset) + vInf R0 v0 * (a - T)) -
          1 / ((R0 - cOffset) + vInf R0 v0 * (b - T))) := by
    unfold H; ring
  rw [← hH_diff]
  by_cases hu0 : R' b - R' a = (0, 0)
  · rw [hu0]
    have h0 : norm2 (0, 0) = 0 := by unfold norm2 normSq; norm_num
    rw [h0]
    have hmono : MonotoneOn H (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun s hs => (hH_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hH_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hH_deriv s (interior_subset hs)).deriv]; positivity)
    linarith [hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab]
  · let u := R' b - R' a
    have hu_pos : 0 < norm2 u := (norm2_pos_iff_ne_zero u).mpr hu0
    let e : Vec2 := (norm2 u)⁻¹ • u
    have he_norm : norm2 e = 1 := by
      unfold e
      rw [norm2_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ (ne_of_gt hu_pos)]
    let ψ : ℝ → ℝ := fun s => H s - dot e (R' s)
    have hψ_deriv : ∀ s ∈ Set.Icc a b,
        HasDerivAt ψ (12 / ((R0 - cOffset) + vInf R0 v0 * (s - T)) ^ 2 -
          dot e (acc_R (r s) (R s))) s := by
      intro s hs
      have hdR' := hsol.deriv_R' s (le_trans hTa hs.1)
      have hdot := hasDerivAt_dot (hasDerivAt_const s e) hdR'
      have hdot' : HasDerivAt (fun x => dot e (R' x)) (dot e (acc_R (r s) (R s))) s :=
        hdot.congr_deriv (by unfold dot; simp)
      exact (hH_deriv s hs).sub hdot'
    have hψ_mono : MonotoneOn ψ (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun s hs => (hψ_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsb := interior_subset hs
        rw [(hψ_deriv s hsb).deriv]
        have hcs : dot e (acc_R (r s) (R s)) ≤ norm2 (acc_R (r s) (R s)) := by
          have := le_trans (le_abs_self _) (abs_dot_le e (acc_R (r s) (R s)))
          rwa [he_norm, one_mul] at this
        linarith [hacc_le s hsb]
    have hle := hψ_mono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    have hdot_u : dot e (R' b) - dot e (R' a) = norm2 u := by
      have h1 : dot e (R' b) - dot e (R' a) = dot e u := by
        unfold dot u; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [h1]
      unfold e dot
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hsq : u.1 * u.1 + u.2 * u.2 = norm2 u ^ 2 := by
        rw [norm2_sq]; unfold normSq; ring
      have hne : norm2 u ≠ 0 := ne_of_gt hu_pos
      calc (norm2 u)⁻¹ * u.1 * u.1 + (norm2 u)⁻¹ * u.2 * u.2
          = (norm2 u)⁻¹ * (u.1 * u.1 + u.2 * u.2) := by ring
        _ = (norm2 u)⁻¹ * norm2 u ^ 2 := by rw [hsq]
        _ = norm2 u := by field_simp [hne]
    change H a - dot e (R' a) ≤ H b - dot e (R' b) at hle
    linarith

/-- **Asymptotic Escape Velocity Theorem:**
Along any global bootstrap solution on `[T, ∞)`, there exists a finite limit velocity `R_inf ∈ ℝ²`
such that `R'(t) → R_inf` as `t → ∞`, `v_∞ ≤ |R_inf|`, and `(3/4) v_∞ ≤ |(3/4) R_inf|`
(the inertial asymptotic speed of body `m₁`). -/
theorem asymptotic_velocity_exists {r r' R R' : ℝ → Vec2} {T R0 v0 : ℝ}
    (hsol : IsJacobiSolution r r' R R' (Set.Ici T))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    ∃ R_inf : Vec2,
      Filter.Tendsto R' Filter.atTop (nhds R_inf) ∧
      vInf R0 v0 ≤ norm2 R_inf ∧
      (3 / 4 : ℝ) * vInf R0 v0 ≤ norm2 ((3 / 4 : ℝ) • R_inf) := by
  have hv_pos : 0 < vInf R0 v0 := Real.sqrt_pos.mpr hcond.vInfSq_pos
  -- Show `R'` is Cauchy along `atTop` in `Vec2 = ℝ × ℝ` (with sup-norm `dist ≤ norm2`).
  have hcauchy : Cauchy (Filter.map R' Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let M : ℝ := max T (T + (12 / (vInf R0 v0 * ε) - (R0 - cOffset)) / vInf R0 v0 + 1)
    refine ⟨R' '' Set.Ici M, Filter.image_mem_map (Filter.Ici_mem_atTop M), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hdist_le : ∀ u v : Vec2, dist u v ≤ norm2 (u - v) := fun u v => by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq]
        have h1 : (u.1 - v.1) ^ 2 ≤ normSq (u - v) := by
          unfold normSq; simp only [Prod.fst_sub, Prod.snd_sub]; linarith [sq_nonneg (u.2 - v.2)]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq_eq_abs] at h2
      · rw [Real.dist_eq]
        have h1 : (u.2 - v.2) ^ 2 ≤ normSq (u - v) := by
          unfold normSq; simp only [Prod.fst_sub, Prod.snd_sub]; linarith [sq_nonneg (u.1 - v.1)]
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq_eq_abs] at h2
    have htail : ∀ c d : ℝ, M ≤ c → c ≤ d → norm2 (R' d - R' c) < ε := by
      intro c d hc hcd
      have hTc : T ≤ c := le_trans (le_max_left _ _) hc
      have hle := norm2_R'_sub_le hsol hcond hTc hcd
      have hwc : 0 < (R0 - cOffset) + vInf R0 v0 * (c - T) := by
        have : 0 ≤ vInf R0 v0 * (c - T) := mul_nonneg (le_of_lt hv_pos) (sub_nonneg.mpr hTc)
        linarith [hcond.w0_pos]
      have hwd : 0 < (R0 - cOffset) + vInf R0 v0 * (d - T) := by
        have : 0 ≤ vInf R0 v0 * (d - T) := mul_nonneg (le_of_lt hv_pos) (by linarith)
        linarith [hcond.w0_pos]
      have h1 : (12 / vInf R0 v0) *
          (1 / ((R0 - cOffset) + vInf R0 v0 * (c - T)) -
            1 / ((R0 - cOffset) + vInf R0 v0 * (d - T))) <
          12 / (vInf R0 v0 * ((R0 - cOffset) + vInf R0 v0 * (c - T))) := by
        have hpos_b : 0 < 1 / ((R0 - cOffset) + vInf R0 v0 * (d - T)) := by positivity
        have hmul : (12 / vInf R0 v0) * (1 / ((R0 - cOffset) + vInf R0 v0 * (c - T))) =
            12 / (vInf R0 v0 * ((R0 - cOffset) + vInf R0 v0 * (c - T))) := by
          field_simp [ne_of_gt hv_pos, ne_of_gt hwc]
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 12) hv_pos]
      have h2 : 12 / (vInf R0 v0 * ((R0 - cOffset) + vInf R0 v0 * (c - T))) < ε := by
        have hcM : T + (12 / (vInf R0 v0 * ε) - (R0 - cOffset)) / vInf R0 v0 < c := by
          have : T + (12 / (vInf R0 v0 * ε) - (R0 - cOffset)) / vInf R0 v0 + 1 ≤ M := le_max_right _ _
          linarith
        have hmul1 : 12 / (vInf R0 v0 * ε) - (R0 - cOffset) < vInf R0 v0 * (c - T) := by
          have := (div_lt_iff₀ hv_pos).mp (by linarith :
            (12 / (vInf R0 v0 * ε) - (R0 - cOffset)) / vInf R0 v0 < c - T)
          linarith
        have hmul2 : 12 / (vInf R0 v0 * ε) < (R0 - cOffset) + vInf R0 v0 * (c - T) := by linarith
        rw [div_lt_iff₀ (mul_pos hv_pos hwc)]
        have hmul3 : 12 < (vInf R0 v0 * ε) * ((R0 - cOffset) + vInf R0 v0 * (c - T)) := by
          have := (div_lt_iff₀ (mul_pos hv_pos hε)).mp hmul2
          linarith
        linarith
      linarith
    rcases le_total a b with hab | hba
    · calc dist (R' a) (R' b) = dist (R' b) (R' a) := dist_comm _ _
        _ ≤ norm2 (R' b - R' a) := hdist_le _ _
        _ < ε := htail a b ha hab
    · exact lt_of_le_of_lt (hdist_le _ _) (htail b a hb hba)
  obtain ⟨R_inf, hlim⟩ := CompleteSpace.complete hcauchy
  have hnorm_lim : Filter.Tendsto (fun t => norm2 (R' t)) Filter.atTop (nhds (norm2 R_inf)) :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).tendsto.comp hlim
  have hboot := (bootstrap_global hsol hcond).1
  have hv_le : vInf R0 v0 ≤ norm2 R_inf := by
    refine ge_of_tendsto hnorm_lim (Filter.eventually_atTop.mpr ⟨T, fun t ht => ?_⟩)
    have hsp := (hboot t ht).1
    have hR_pos : 0 < norm2 (R t) := by
      have hlin := (hboot t ht).2.1
      have : 0 ≤ vInf R0 v0 * (t - T) := mul_nonneg (le_of_lt hv_pos) (sub_nonneg.mpr ht)
      linarith [hcond.w0_pos, show 0 < cOffset by unfold cOffset; norm_num]
    have hdot_le : dot (R t) (R' t) / norm2 (R t) ≤ norm2 (R' t) := by
      rw [div_le_iff₀ hR_pos]
      calc dot (R t) (R' t) ≤ |dot (R t) (R' t)| := le_abs_self _
        _ ≤ norm2 (R t) * norm2 (R' t) := abs_dot_le _ _
        _ = norm2 (R' t) * norm2 (R t) := mul_comm _ _
    exact le_trans hsp hdot_le
  refine ⟨R_inf, hlim, hv_le, ?_⟩
  rw [norm2_smul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

end PythagoreanEscape
