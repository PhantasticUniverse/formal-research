import PythagoreanEscape.Bootstrap
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global ODE Continuation for the Pythagorean Three-Body Bootstrap

Closes the global existence & continuation step of Theorem 3 via Mathlib's Picard–Lindelöf
(`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`) and
uniqueness (`ODE_solution_unique_of_mem_Icc_right`):
1. `contDiffAt_jacobiVF`: the 8D Jacobi vector field is `C¹` at every collision-free state.
2. `extend_past_endpoint`: any collision-free Jacobi solution on `[T, b)` (`T < b`) satisfying
   `BootstrapConditions` at `T` has uniformly bounded accelerations, converges to a finite
   collision-free limit at `b`, and extends to a collision-free solution on `[T, b + ε)` (`ε > 0`).
3. `no_finite_maximal_endpoint`: no finite `b > T` can be a maximal collision-free right endpoint.
4. `exists_global_jacobi_solution`: any initial state at `T` satisfying `BootstrapConditions`
   admits a global collision-free `C²` Jacobi solution on all of `[T, ∞)`.
-/

noncomputable section

namespace PythagoreanEscape

/-- 8D Jacobi phase-space state `((r, r'), (R, R'))`. -/
abbrev State := (Vec2 × Vec2) × (Vec2 × Vec2)

/-- The autonomous 8D Jacobi vector field `((r, r'), (R, R')) ↦ ((r', acc_r r R), (R', acc_R r R))`. -/
def jacobiVF (x : State) : State :=
  ((x.1.2, acc_r x.1.1 x.2.1), (x.2.2, acc_R x.1.1 x.2.1))

/-- Unpack a state curve `α : ℝ → State` into `(r, r', R, R')`. -/
def stateR (α : ℝ → State) : ℝ → Vec2 := fun t => (α t).1.1
def stateR' (α : ℝ → State) : ℝ → Vec2 := fun t => (α t).1.2
def stateBigR (α : ℝ → State) : ℝ → Vec2 := fun t => (α t).2.1
def stateBigR' (α : ℝ → State) : ℝ → Vec2 := fun t => (α t).2.2

/-- Pack `(r, r', R, R')` into a state curve `ℝ → State`. -/
def packState (r r' R R' : ℝ → Vec2) : ℝ → State :=
  fun t => ((r t, r' t), (R t, R' t))

lemma hasDerivAt_packState_iff {r r' R R' : ℝ → Vec2} {t : ℝ} :
    HasDerivAt (packState r r' R R') (jacobiVF (packState r r' R R' t)) t ↔
      HasDerivAt r (r' t) t ∧ HasDerivAt r' (acc_r (r t) (R t)) t ∧
      HasDerivAt R (R' t) t ∧ HasDerivAt R' (acc_R (r t) (R t)) t := by
  constructor
  · intro h
    exact ⟨h.fst.fst, h.fst.snd, h.snd.fst, h.snd.snd⟩
  · rintro ⟨hr, hr', hR, hR'⟩
    exact (hr.prodMk hr').prodMk (hR.prodMk hR')

/-! ### Smoothness (`C¹`) of the Jacobi Vector Field on the Collision-Free Domain -/

private lemma contDiffAt_inv_norm2_cube_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → Vec2} {x : E} (hv : ContDiffAt ℝ 1 v x) (hpos : 0 < norm2 (v x)) (c : ℝ) :
    ContDiffAt ℝ 1 (fun y => (c / norm2 (v y) ^ 3) • v y) x := by
  have hsq_pos : 0 < normSq (v x) := (normSq_pos_iff (v x)).mpr hpos
  have hv1 : ContDiffAt ℝ 1 (fun y => (v y).1) x := contDiffAt_fst.comp x hv
  have hv2 : ContDiffAt ℝ 1 (fun y => (v y).2) x := contDiffAt_snd.comp x hv
  have hnsq : ContDiffAt ℝ 1 (fun y => normSq (v y)) x := (hv1.pow 2).add (hv2.pow 2)
  have hn2 : ContDiffAt ℝ 1 (fun y => norm2 (v y)) x := hnsq.sqrt (ne_of_gt hsq_pos)
  have hpow : ContDiffAt ℝ 1 (fun y => norm2 (v y) ^ 3) x := hn2.pow 3
  have hdiv : ContDiffAt ℝ 1 (fun y => c / norm2 (v y) ^ 3) x :=
    contDiffAt_const.div hpow (pow_ne_zero 3 (ne_of_gt hpos))
  exact hdiv.smul hv

/-- The 8D Jacobi vector field `jacobiVF` is `C¹` at every collision-free state. -/
theorem contDiffAt_jacobiVF {x : State}
    (hd0 : 0 < norm2 (d0 x.1.1))
    (hd1 : 0 < norm2 (d1 x.1.1 x.2.1))
    (hd2 : 0 < norm2 (d2 x.1.1 x.2.1)) :
    ContDiffAt ℝ 1 jacobiVF x := by
  have hr : ContDiffAt ℝ 1 (fun y : State => y.1.1) x := contDiffAt_fst.comp x contDiffAt_fst
  have hr' : ContDiffAt ℝ 1 (fun y : State => y.1.2) x := contDiffAt_snd.comp x contDiffAt_fst
  have hR : ContDiffAt ℝ 1 (fun y : State => y.2.1) x := contDiffAt_fst.comp x contDiffAt_snd
  have hR' : ContDiffAt ℝ 1 (fun y : State => y.2.2) x := contDiffAt_snd.comp x contDiffAt_snd
  have hd1_cd : ContDiffAt ℝ 1 (fun y : State => d1 y.1.1 y.2.1) x :=
    hR.neg.sub (hr.const_smul (5 / 9 : ℝ))
  have hd2_cd : ContDiffAt ℝ 1 (fun y : State => d2 y.1.1 y.2.1) x :=
    hR.neg.add (hr.const_smul (4 / 9 : ℝ))
  have hacc_r : ContDiffAt ℝ 1 (fun y : State => acc_r y.1.1 y.2.1) x :=
    ((contDiffAt_inv_norm2_cube_smul hr hd0 (-9)).add
      (contDiffAt_inv_norm2_cube_smul hd1_cd hd1 3)).sub
      (contDiffAt_inv_norm2_cube_smul hd2_cd hd2 3)
  have hacc_R : ContDiffAt ℝ 1 (fun y : State => acc_R y.1.1 y.2.1) x :=
    (contDiffAt_inv_norm2_cube_smul hd1_cd hd1 (16 / 3)).add
      (contDiffAt_inv_norm2_cube_smul hd2_cd hd2 (20 / 3))
  exact (hr'.prodMk hacc_r).prodMk (hR'.prodMk hacc_R)

/-! ### Uniform Acceleration Bounds & Left-Limit Existence on `[T, b)` -/

lemma norm2_acc_r_le {r R : Vec2} {r_min w0 : ℝ}
    (hr_min_pos : 0 < r_min) (hw0_pos : 0 < w0)
    (hd0 : r_min ≤ norm2 (d0 r)) (hd1 : w0 ≤ norm2 (d1 r R)) (hd2 : w0 ≤ norm2 (d2 r R)) :
    norm2 (acc_r r R) ≤ 9 / r_min ^ 2 + 6 / w0 ^ 2 := by
  have hd0_pos : 0 < norm2 (d0 r) := lt_of_lt_of_le hr_min_pos hd0
  have hd1_pos : 0 < norm2 (d1 r R) := lt_of_lt_of_le hw0_pos hd1
  have hd2_pos : 0 < norm2 (d2 r R) := lt_of_lt_of_le hw0_pos hd2
  have hsub_eq : acc_r r R =
      (((-9 : ℝ) / norm2 (d0 r) ^ 3) • d0 r + ((3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R) +
      (-(((3 : ℝ) / norm2 (d2 r R) ^ 3) • d2 r R)) := by
    unfold acc_r; ext <;> simp [sub_eq_add_neg]
  rw [hsub_eq]
  have htri1 := norm2_add_le
    (((-9 : ℝ) / norm2 (d0 r) ^ 3) • d0 r + ((3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R)
    (-(((3 : ℝ) / norm2 (d2 r R) ^ 3) • d2 r R))
  rw [norm2_neg] at htri1
  have htri2 := norm2_add_le
    (((-9 : ℝ) / norm2 (d0 r) ^ 3) • d0 r)
    (((3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R)
  rw [norm2_smul, norm2_smul] at htri2
  rw [norm2_smul] at htri1
  have h0 : |(-9 : ℝ) / norm2 (d0 r) ^ 3| * norm2 (d0 r) = 9 / norm2 (d0 r) ^ 2 := by
    rw [abs_div, abs_of_neg (by norm_num : (-9 : ℝ) < 0), abs_of_pos (by positivity)]
    field_simp [ne_of_gt hd0_pos]
  have h1 : |(3 : ℝ) / norm2 (d1 r R) ^ 3| * norm2 (d1 r R) = 3 / norm2 (d1 r R) ^ 2 := by
    rw [abs_of_pos (by positivity)]; field_simp [ne_of_gt hd1_pos]
  have h2 : |(3 : ℝ) / norm2 (d2 r R) ^ 3| * norm2 (d2 r R) = 3 / norm2 (d2 r R) ^ 2 := by
    rw [abs_of_pos (by positivity)]; field_simp [ne_of_gt hd2_pos]
  rw [h0, h1] at htri2
  rw [h2] at htri1
  have hb0 : 9 / norm2 (d0 r) ^ 2 ≤ 9 / r_min ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hr_min_pos) hd0 2)
  have hb1 : 3 / norm2 (d1 r R) ^ 2 ≤ 3 / w0 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hw0_pos) hd1 2)
  have hb2 : 3 / norm2 (d2 r R) ^ 2 ≤ 3 / w0 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hw0_pos) hd2 2)
  have hsum6 : 3 / w0 ^ 2 + 3 / w0 ^ 2 = 6 / w0 ^ 2 := by ring
  linarith

private lemma exists_left_limit_of_deriv_bound {f : ℝ → ℝ} {T b M : ℝ} (hTb : T < b)
    (hM : 0 ≤ M)
    (hd : ∀ t ∈ Set.Ico T b, ∃ d, HasDerivAt f d t ∧ |d| ≤ M) :
    ∃ L : ℝ, Filter.Tendsto f (nhdsWithin b (Set.Ico T b)) (nhds L) := by
  have hlip : ∀ s t, s ∈ Set.Ico T b → t ∈ Set.Ico T b → s ≤ t → |f t - f s| ≤ M * (t - s) := by
    intro s t hs ht hst
    have hsub : Set.Icc s t ⊆ Set.Ico T b := fun x hx => ⟨le_trans hs.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have hmono1 : MonotoneOn (fun x => M * x - f x) (Set.Icc s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      · intro x hx
        obtain ⟨d, hdx, _⟩ := hd x (hsub hx)
        exact (((hasDerivAt_id x).const_mul M).sub hdx).continuousAt.continuousWithinAt
      · intro x hx
        obtain ⟨d, hdx, _⟩ := hd x (hsub (interior_subset hx))
        exact (((hasDerivAt_id x).const_mul M).sub hdx).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨d, hdx, hdb⟩ := hd x (hsub (interior_subset hx))
        change 0 ≤ deriv ((fun y => M * id y) - f) x
        have h1 := ((hasDerivAt_id x).const_mul M).sub hdx
        rw [h1.deriv]
        linarith [(abs_le.mp hdb).2]
    have hmono2 : MonotoneOn (fun x => M * x + f x) (Set.Icc s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      · intro x hx
        obtain ⟨d, hdx, _⟩ := hd x (hsub hx)
        exact (((hasDerivAt_id x).const_mul M).add hdx).continuousAt.continuousWithinAt
      · intro x hx
        obtain ⟨d, hdx, _⟩ := hd x (hsub (interior_subset hx))
        exact (((hasDerivAt_id x).const_mul M).add hdx).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨d, hdx, hdb⟩ := hd x (hsub (interior_subset hx))
        change 0 ≤ deriv ((fun y => M * id y) + f) x
        have h1 := ((hasDerivAt_id x).const_mul M).add hdx
        rw [h1.deriv]
        linarith [(abs_le.mp hdb).1]
    have h1 := hmono1 (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
    have h2 := hmono2 (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst) hst
    rw [abs_le]; constructor <;> linarith
  have hne : (nhdsWithin b (Set.Ico T b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico (ne_of_lt hTb)]; exact Set.right_mem_Icc.mpr (le_of_lt hTb))
  have hcauchy : Cauchy (Filter.map f (nhdsWithin b (Set.Ico T b))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let δ := ε / (2 * (M + 1))
    have hδ : 0 < δ := by positivity
    let U := Set.Ioo (b - δ) (b + δ) ∩ Set.Ico T b
    have hU : U ∈ nhdsWithin b (Set.Ico T b) := by
      have := inter_mem_nhdsWithin (Set.Ico T b) (Ioo_mem_nhds (sub_lt_self b hδ) (lt_add_of_pos_right b hδ))
      rwa [Set.inter_comm] at this
    refine ⟨f '' U, Filter.image_mem_map hU, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [Real.dist_eq]
    have hst_dist : |t - s| < 2 * δ := by
      rw [abs_lt]; constructor <;> linarith [hs.1.1, hs.2.2, ht.1.1, ht.2.2]
    have hle : |f s - f t| ≤ M * |t - s| := by
      rcases le_total s t with hst | hts
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hlip s t hs.2 ht.2 hst
      · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
        exact hlip t s ht.2 hs.2 hts
    have h1 : M * |t - s| < (M + 1) * (2 * δ) := by
      have : M * |t - s| ≤ (M + 1) * |t - s| := by nlinarith [abs_nonneg (t - s)]
      nlinarith
    have h2 : (M + 1) * (2 * δ) = ε := by unfold δ; field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    linarith
  exact CompleteSpace.complete hcauchy

private lemma exists_left_limit_vec2 {f f' : ℝ → Vec2} {T b M : ℝ} (hTb : T < b)
    (hM : 0 ≤ M)
    (hf : ∀ t ∈ Set.Ico T b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Ico T b, norm2 (f' t) ≤ M) :
    ∃ L : Vec2, Filter.Tendsto f (nhdsWithin b (Set.Ico T b)) (nhds L) := by
  have h1 : ∀ t ∈ Set.Ico T b, ∃ d, HasDerivAt (fun s => (f s).1) d t ∧ |d| ≤ M := by
    intro t ht
    refine ⟨(f' t).1, (hf t ht).fst, ?_⟩
    have hsq : (f' t).1 ^ 2 ≤ normSq (f' t) := by unfold normSq; linarith [sq_nonneg (f' t).2]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    exact le_trans hrt (hb t ht)
  have h2 : ∀ t ∈ Set.Ico T b, ∃ d, HasDerivAt (fun s => (f s).2) d t ∧ |d| ≤ M := by
    intro t ht
    refine ⟨(f' t).2, (hf t ht).snd, ?_⟩
    have hsq : (f' t).2 ^ 2 ≤ normSq (f' t) := by unfold normSq; linarith [sq_nonneg (f' t).1]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hrt
    exact le_trans hrt (hb t ht)
  obtain ⟨L1, hL1⟩ := exists_left_limit_of_deriv_bound hTb hM h1
  obtain ⟨L2, hL2⟩ := exists_left_limit_of_deriv_bound hTb hM h2
  exact ⟨(L1, L2), hL1.prodMk_nhds hL2⟩

/-- Left-derivative gluing lemma: if `g : ℝ → ℝ` is continuous on `[T, b]`, satisfies
`HasDerivAt g (g' t) t` on `[T, b)`, and `g'(t) → d` as `t → b⁻`, then
`HasDerivWithinAt g d (Set.Iic b) b`. -/
private lemma hasDerivWithinAt_Iic_of_tendsto_deriv {g g' : ℝ → ℝ} {T b d : ℝ} (hTb : T < b)
    (hcont : ContinuousOn g (Set.Icc T b))
    (hderiv : ∀ t ∈ Set.Ico T b, HasDerivAt g (g' t) t)
    (hlim : Filter.Tendsto g' (nhdsWithin b (Set.Ico T b)) (nhds d)) :
    HasDerivWithinAt g d (Set.Iic b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ1, hδ1, hball⟩ := hlim ε hε
  refine ⟨min δ1 (b - T), lt_min hδ1 (sub_pos.mpr hTb), fun s hs hdist => ?_⟩
  have hsb : s < b := lt_of_le_of_ne hs.1 hs.2
  have hsT : T < s := by
    have : |s - b| < b - T := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [abs_of_neg (sub_neg.mpr hsb)] at this
    linarith
  have hsub : Set.Icc s b ⊆ Set.Icc T b := Set.Icc_subset_Icc_left (le_of_lt hsT)
  have hmvt := exists_hasDerivAt_eq_slope g g' hsb (hcont.mono hsub)
    (fun c hc => hderiv c ⟨le_trans (le_of_lt hsT) (le_of_lt hc.1), hc.2⟩)
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hc_Ico : c ∈ Set.Ico T b := ⟨le_trans (le_of_lt hsT) (le_of_lt hc.1), hc.2⟩
  have hc_dist : dist c b < δ1 := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
    have hsb_d : b - s < δ1 := by
      have h1 := lt_of_lt_of_le hdist (min_le_left _ _)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)] at h1
      linarith
    linarith [hc.1]
  have hgc := hball hc_Ico hc_dist
  have hslope_eq : slope g b s = g' c := by
    rw [slope_def_field, hslope]
    have hne : b - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hsb)
    have hne' : s - b ≠ 0 := sub_ne_zero.mpr (ne_of_lt hsb)
    field_simp [hne, hne']; ring
  rwa [hslope_eq]

private lemma hasDerivAt_glue_real {f g f' g' : ℝ → ℝ} {T b ε : ℝ} (hTb : T < b) (hε : 0 < ε)
    (hf : ∀ t ∈ Set.Ico T b, HasDerivAt f (f' t) t)
    (hf_lim : Filter.Tendsto f (nhdsWithin b (Set.Ico T b)) (nhds (g b)))
    (hf'_lim : Filter.Tendsto f' (nhdsWithin b (Set.Ico T b)) (nhds (g' b)))
    (hg : ∀ t ∈ Set.Ioo (b - ε) (b + ε), HasDerivAt g (g' t) t) :
    ∀ t ∈ Set.Ico T (b + ε),
      HasDerivAt (fun s => if s < b then f s else g s)
        (if t < b then f' t else g' t) t := by
  let h : ℝ → ℝ := fun s => if s < b then f s else g s
  intro t ht
  rcases lt_trichotomy t b with hlt | hEq | hgt
  · rw [if_pos hlt]
    have hev : h =ᶠ[nhds t] f := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact if_pos hs
    exact (hf t ⟨ht.1, hlt⟩).congr_of_eventuallyEq hev
  · rw [hEq, if_neg (lt_irrefl b)]
    have hright : HasDerivWithinAt h (g' b) (Set.Ici b) b := by
      have hgb := (hg b ⟨by linarith, by linarith⟩).hasDerivWithinAt (s := Set.Ici b)
      exact hgb.congr (fun s hs => if_neg (not_lt.mpr hs)) (if_neg (lt_irrefl b))
    have hleft : HasDerivWithinAt h (g' b) (Set.Iic b) b := by
      have hcont : ContinuousOn h (Set.Icc T b) := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with hsb_eq | hsb
        · rw [hsb_eq]
          have hev : h =ᶠ[nhdsWithin b (Set.Ico T b)] f :=
            Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => if_pos hx.2
          have h1 : Filter.Tendsto h (nhdsWithin b (Set.Ico T b)) (nhds (h b)) := by
            rw [show h b = g b from if_neg (lt_irrefl b)]
            exact hf_lim.congr' hev.symm
          have hIcc : nhdsWithin b (Set.Icc T b) = nhdsWithin b (Set.Ico T b) ⊔ pure b := by
            rw [← Set.Ico_union_right (le_of_lt hTb), nhdsWithin_union, nhdsWithin_singleton]
          rw [ContinuousWithinAt, hIcc]
          exact Filter.tendsto_sup.mpr ⟨h1, tendsto_pure_nhds h b⟩
        · have hev : h =ᶠ[nhds s] f := by
            filter_upwards [Iio_mem_nhds hsb] with x hx; exact if_pos hx
          exact ((hf s ⟨hs.1, hsb⟩).congr_of_eventuallyEq hev).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ico T b, HasDerivAt h (f' s) s := by
        intro s hs
        have hev : h =ᶠ[nhds s] f := by
          filter_upwards [Iio_mem_nhds hs.2] with x hx; exact if_pos hx
        exact (hf s hs).congr_of_eventuallyEq hev
      exact hasDerivWithinAt_Iic_of_tendsto_deriv hTb hcont hderiv hf'_lim
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [if_neg (not_lt.mpr (le_of_lt hgt))]
    have hev : h =ᶠ[nhds t] g := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact if_neg (not_lt.mpr (le_of_lt hs))
    exact (hg t ⟨by linarith, ht.2⟩).congr_of_eventuallyEq hev

/-- **Finite-Endpoint Extension Theorem:**
Any collision-free `C²` Jacobi solution on `[T, b)` (`T < b`) satisfying `BootstrapConditions`
at `T` converges to a finite collision-free state at `b` and extends to a collision-free `C²`
Jacobi solution on `[T, b + ε)` for some `ε > 0`. -/
theorem extend_past_endpoint {r r' R R' : ℝ → Vec2} {T b R0 v0 : ℝ}
    (hTb : T < b)
    (hsol : IsJacobiSolution r r' R R' (Set.Ico T b))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    ∃ ε > 0, ∃ r₁ r₁' R₁ R₁' : ℝ → Vec2,
      IsJacobiSolution r₁ r₁' R₁ R₁' (Set.Ico T (b + ε)) ∧
      (∀ t ∈ Set.Ico T b, r₁ t = r t ∧ r₁' t = r' t ∧ R₁ t = R t ∧ R₁' t = R' t) := by
  have hboot := bootstrap_on_Ico hsol hcond
  have hnoexit := bootstrap_no_finite_exit hTb hsol hcond
  have hrMin_pos : 0 < rMin r r' T R0 v0 := by
    unfold rMin; have := hcond.LMin_pos; positivity
  let M_E : ℝ := pythagoreanEnergy + 20 / rMin r r' T R0 v0 + 27 / (R0 - cOffset)
  have hM_E_nn : 0 ≤ M_E := by
    have hT := hnoexit.1 T ⟨le_rfl, hTb⟩
    have := normSq_nonneg (r' T); have := normSq_nonneg (R' T)
    linarith
  let M_r' : ℝ := Real.sqrt ((9 / 10 : ℝ) * M_E)
  let M_R' : ℝ := Real.sqrt ((8 / 9 : ℝ) * M_E)
  let M_ar : ℝ := 9 / rMin r r' T R0 v0 ^ 2 + 6 / (R0 - cOffset) ^ 2
  let M_aR : ℝ := 12 / (R0 - cOffset) ^ 2
  have hbound_r' : ∀ t ∈ Set.Ico T b, norm2 (r' t) ≤ M_r' := fun t ht => by
    have h1 := hnoexit.1 t ht
    have h2 : normSq (r' t) ≤ (9 / 10 : ℝ) * M_E := by linarith [normSq_nonneg (R' t)]
    exact Real.sqrt_le_sqrt h2
  have hbound_R' : ∀ t ∈ Set.Ico T b, norm2 (R' t) ≤ M_R' := fun t ht => by
    have h1 := hnoexit.1 t ht
    have h2 : normSq (R' t) ≤ (8 / 9 : ℝ) * M_E := by linarith [normSq_nonneg (r' t)]
    exact Real.sqrt_le_sqrt h2
  have hbound_ar : ∀ t ∈ Set.Ico T b, norm2 (acc_r (r t) (R t)) ≤ M_ar := fun t ht => by
    obtain ⟨_, _, _, hrmin, _, _, hd1, hd2⟩ := hboot t ht
    have hv_nn : 0 ≤ vInf R0 v0 * (t - T) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht.1)
    exact norm2_acc_r_le hrMin_pos hcond.w0_pos (le_of_lt hrmin) (by linarith) (by linarith)
  have hbound_aR : ∀ t ∈ Set.Ico T b, norm2 (acc_R (r t) (R t)) ≤ M_aR := fun t ht => by
    obtain ⟨_, hlin, _, _, hrmax, _, _, _⟩ := hboot t ht
    have hv_nn : 0 ≤ vInf R0 v0 * (t - T) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ht.1)
    have hr_le : norm2 (r t) ≤ rStar := le_trans hrmax (le_of_lt hcond.rMax_lt)
    have hw_le : R0 - cOffset ≤ norm2 (R t) - cOffset := by linarith
    have h1 := norm2_acc_R_le hr_le (lt_of_lt_of_le hcond.w0_pos hw_le)
    have h2 : 12 / (norm2 (R t) - cOffset) ^ 2 ≤ 12 / (R0 - cOffset) ^ 2 := by
      have hw0 := hcond.w0_pos
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (le_of_lt hw0) hw_le 2)
    exact le_trans h1 h2
  obtain ⟨rb, hrb⟩ := exists_left_limit_vec2 hTb (Real.sqrt_nonneg _) hsol.deriv_r hbound_r'
  obtain ⟨r'b, hr'b⟩ := exists_left_limit_vec2 hTb (by unfold M_ar; positivity) hsol.deriv_r' hbound_ar
  obtain ⟨Rb, hRb⟩ := exists_left_limit_vec2 hTb (Real.sqrt_nonneg _) hsol.deriv_R hbound_R'
  obtain ⟨R'b, hR'b⟩ := exists_left_limit_vec2 hTb (by unfold M_aR; positivity) hsol.deriv_R' hbound_aR
  -- Show `(rb, Rb)` is strictly collision-free using the left limits.
  have hne : (nhdsWithin b (Set.Ico T b)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico (ne_of_lt hTb)]; exact Set.right_mem_Icc.mpr (le_of_lt hTb))
  have hcont_n : ∀ {f : ℝ → Vec2} {L : Vec2},
      Filter.Tendsto f (nhdsWithin b (Set.Ico T b)) (nhds L) →
      Filter.Tendsto (fun s => norm2 (f s)) (nhdsWithin b (Set.Ico T b)) (nhds (norm2 L)) :=
    fun h => (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).tendsto.comp h
  have hd0_b : 0 < norm2 (d0 rb) := by
    have hle : rMin r r' T R0 v0 ≤ norm2 (d0 rb) :=
      ge_of_tendsto (hcont_n hrb) (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs =>
        le_of_lt (hboot s hs).2.2.2.1)
    linarith
  have hd1_b : 0 < norm2 (d1 rb Rb) := by
    have hlim_d1 : Filter.Tendsto (fun s => d1 (r s) (R s)) (nhdsWithin b (Set.Ico T b)) (nhds (d1 rb Rb)) :=
      hRb.neg.sub (hrb.const_smul (5 / 9 : ℝ))
    have hle : R0 - cOffset ≤ norm2 (d1 rb Rb) :=
      ge_of_tendsto (hcont_n hlim_d1) (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
        have := (hboot s hs).2.2.2.2.2.2.1
        have : 0 ≤ vInf R0 v0 * (s - T) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.1)
        linarith)
    linarith [hcond.w0_pos]
  have hd2_b : 0 < norm2 (d2 rb Rb) := by
    have hlim_d2 : Filter.Tendsto (fun s => d2 (r s) (R s)) (nhdsWithin b (Set.Ico T b)) (nhds (d2 rb Rb)) :=
      hRb.neg.add (hrb.const_smul (4 / 9 : ℝ))
    have hle : R0 - cOffset ≤ norm2 (d2 rb Rb) :=
      ge_of_tendsto (hcont_n hlim_d2) (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => by
        have := (hboot s hs).2.2.2.2.2.2.2
        have : 0 ≤ vInf R0 v0 * (s - T) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hs.1)
        linarith)
    linarith [hcond.w0_pos]
  -- Apply Mathlib's `C¹` Picard–Lindelöf local existence theorem at `(b, x_b)`.
  let xb : State := ((rb, r'b), (Rb, R'b))
  have hcd : ContDiffAt ℝ 1 jacobiVF xb := contDiffAt_jacobiVF hd0_b hd1_b hd2_b
  obtain ⟨α, hαb, ε0, hε0, hα_deriv⟩ :=
    hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ b
  -- Shrink `ε ≤ ε0` so `α` stays strictly collision-free on `(b - ε, b + ε)`.
  have hα_cont : ContinuousAt α b := (hα_deriv b ⟨by linarith, by linarith⟩).continuousAt
  have hcont_d0 : ContinuousAt (fun t => norm2 (d0 (stateR α t))) b :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      (continuousAt_fst.comp (continuousAt_fst.comp hα_cont))
  have hcont_d1 : ContinuousAt (fun t => norm2 (d1 (stateR α t) (stateBigR α t))) b :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      ((continuousAt_fst.comp (continuousAt_snd.comp hα_cont)).neg.sub
        ((continuousAt_fst.comp (continuousAt_fst.comp hα_cont)).const_smul (5 / 9 : ℝ)))
  have hcont_d2 : ContinuousAt (fun t => norm2 (d2 (stateR α t) (stateBigR α t))) b :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      ((continuousAt_fst.comp (continuousAt_snd.comp hα_cont)).neg.add
        ((continuousAt_fst.comp (continuousAt_fst.comp hα_cont)).const_smul (4 / 9 : ℝ)))
  have hev0 := hcont_d0.eventually (Ioi_mem_nhds (by simpa [stateR, hαb, xb] using hd0_b))
  have hev1 := hcont_d1.eventually (Ioi_mem_nhds (by simpa [stateR, stateBigR, hαb, xb] using hd1_b))
  have hev2 := hcont_d2.eventually (Ioi_mem_nhds (by simpa [stateR, stateBigR, hαb, xb] using hd2_b))
  rw [Metric.eventually_nhds_iff] at hev0 hev1 hev2
  obtain ⟨δ0, hδ0, hball0⟩ := hev0
  obtain ⟨δ1, hδ1, hball1⟩ := hev1
  obtain ⟨δ2, hδ2, hball2⟩ := hev2
  let ε := min (min ε0 δ0) (min δ1 δ2)
  have hε : 0 < ε := lt_min (lt_min hε0 hδ0) (lt_min hδ1 hδ2)
  have hε_le0 : ε ≤ ε0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_d0 : ε ≤ δ0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_d1 : ε ≤ δ1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_d2 : ε ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Define glued trajectories on `[T, b + ε)`.
  let r₁ : ℝ → Vec2 := fun t => if t < b then r t else stateR α t
  let r₁' : ℝ → Vec2 := fun t => if t < b then r' t else stateR' α t
  let R₁ : ℝ → Vec2 := fun t => if t < b then R t else stateBigR α t
  let R₁' : ℝ → Vec2 := fun t => if t < b then R' t else stateBigR' α t
  -- Continuity of `jacobiVF` at `xb` gives left-limits of `acc_r` and `acc_R`.
  have hpack_lim : Filter.Tendsto (packState r r' R R') (nhdsWithin b (Set.Ico T b)) (nhds xb) :=
    (hrb.prodMk_nhds hr'b).prodMk_nhds (hRb.prodMk_nhds hR'b)
  have hvf_lim : Filter.Tendsto (fun t => jacobiVF (packState r r' R R' t))
      (nhdsWithin b (Set.Ico T b)) (nhds (jacobiVF xb)) :=
    hcd.continuousAt.tendsto.comp hpack_lim
  have hglue_vec : ∀ {f g f' g' : ℝ → Vec2},
      (∀ t ∈ Set.Ico T b, HasDerivAt f (f' t) t) →
      Filter.Tendsto f (nhdsWithin b (Set.Ico T b)) (nhds (g b)) →
      Filter.Tendsto f' (nhdsWithin b (Set.Ico T b)) (nhds (g' b)) →
      (∀ t ∈ Set.Ioo (b - ε) (b + ε), HasDerivAt g (g' t) t) →
      ∀ t ∈ Set.Ico T (b + ε),
        HasDerivAt (fun s => if s < b then f s else g s)
          (if t < b then f' t else g' t) t := by
    intro f g f' g' hf hfl hf'l hg t ht
    have h1 := hasDerivAt_glue_real hTb hε (fun s hs => (hf s hs).fst)
      (show Filter.Tendsto (fun s => (f s).1) (nhdsWithin b (Set.Ico T b)) (nhds (g b).1) from
        continuous_fst.continuousAt.tendsto.comp hfl)
      (show Filter.Tendsto (fun s => (f' s).1) (nhdsWithin b (Set.Ico T b)) (nhds (g' b).1) from
        continuous_fst.continuousAt.tendsto.comp hf'l)
      (fun s hs => (hg s hs).fst) t ht
    have h2 := hasDerivAt_glue_real hTb hε (fun s hs => (hf s hs).snd)
      (show Filter.Tendsto (fun s => (f s).2) (nhdsWithin b (Set.Ico T b)) (nhds (g b).2) from
        continuous_snd.continuousAt.tendsto.comp hfl)
      (show Filter.Tendsto (fun s => (f' s).2) (nhdsWithin b (Set.Ico T b)) (nhds (g' b).2) from
        continuous_snd.continuousAt.tendsto.comp hf'l)
      (fun s hs => (hg s hs).snd) t ht
    have hpair := h1.prodMk h2
    have hfun : (fun s => ((if s < b then (f s).1 else (g s).1), (if s < b then (f s).2 else (g s).2))) =
        (fun s => if s < b then f s else g s) := by
      ext s <;> split_ifs <;> rfl
    have hder : ((if t < b then (f' t).1 else (g' t).1), (if t < b then (f' t).2 else (g' t).2)) =
        (if t < b then f' t else g' t) := by
      split_ifs <;> rfl
    rw [hfun, hder] at hpair
    exact hpair
  have hα_oo : ∀ t ∈ Set.Ioo (b - ε) (b + ε), HasDerivAt α (jacobiVF (α t)) t :=
    fun t ht => hα_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ε, hε, r₁, r₁', R₁, R₁', ?_, fun t ht => ⟨if_pos ht.2, if_pos ht.2, if_pos ht.2, if_pos ht.2⟩⟩
  refine
    { deriv_r := fun t ht => hglue_vec hsol.deriv_r
        (by simpa [stateR, hαb, xb] using hrb)
        (by simpa [jacobiVF, stateR', hαb, xb] using hr'b)
        (fun s hs => (hα_oo s hs).fst.fst) t ht
      deriv_r' := fun t ht => by
        have hlim_ar : Filter.Tendsto (fun s => acc_r (r s) (R s))
            (nhdsWithin b (Set.Ico T b)) (nhds (acc_r (stateR α b) (stateBigR α b))) := by
          have h1 := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hvf_lim
          simpa [Function.comp_def, jacobiVF, packState, stateR, stateBigR, hαb, xb] using h1
        have h := hglue_vec hsol.deriv_r'
          (by simpa [stateR', hαb, xb] using hr'b)
          hlim_ar
          (fun s hs => (hα_oo s hs).fst.snd) t ht
        exact h.congr_deriv (by dsimp only [jacobiVF, r₁, R₁, stateR, stateBigR]; split_ifs <;> rfl)
      deriv_R := fun t ht => hglue_vec hsol.deriv_R
        (by simpa [stateBigR, hαb, xb] using hRb)
        (by simpa [jacobiVF, stateBigR', hαb, xb] using hR'b)
        (fun s hs => (hα_oo s hs).snd.fst) t ht
      deriv_R' := fun t ht => by
        have hlim_aR : Filter.Tendsto (fun s => acc_R (r s) (R s))
            (nhdsWithin b (Set.Ico T b)) (nhds (acc_R (stateR α b) (stateBigR α b))) := by
          have h1 := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hvf_lim
          simpa [Function.comp_def, jacobiVF, packState, stateR, stateBigR, hαb, xb] using h1
        have h := hglue_vec hsol.deriv_R'
          (by simpa [stateBigR', hαb, xb] using hR'b)
          hlim_aR
          (fun s hs => (hα_oo s hs).snd.snd) t ht
        exact h.congr_deriv (by dsimp only [jacobiVF, r₁, R₁, stateR, stateBigR]; split_ifs <;> rfl)
      d0_pos := fun t ht => by
        dsimp only [r₁]
        split_ifs with hlt
        · exact hsol.d0_pos t ⟨ht.1, hlt⟩
        · have hdist : dist t b < δ0 := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; linarith [ht.2]
          exact hball0 hdist
      d1_pos := fun t ht => by
        dsimp only [r₁, R₁]
        split_ifs with hlt
        · exact hsol.d1_pos t ⟨ht.1, hlt⟩
        · have hdist : dist t b < δ1 := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; linarith [ht.2]
          exact hball1 hdist
      d2_pos := fun t ht => by
        dsimp only [r₁, R₁]
        split_ifs with hlt
        · exact hsol.d2_pos t ⟨ht.1, hlt⟩
        · have hdist : dist t b < δ2 := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))]; linarith [ht.2]
          exact hball2 hdist }

/-- **No Finite Maximal Right Endpoint:**
Under `BootstrapConditions` at `T`, no finite `b > T` can be a maximal right endpoint of a
collision-free Jacobi solution: every solution on `[T, b)` strictly extends past `b`. -/
theorem no_finite_maximal_endpoint {r r' R R' : ℝ → Vec2} {T b R0 v0 : ℝ}
    (hTb : T < b)
    (hsol : IsJacobiSolution r r' R R' (Set.Ico T b))
    (hcond : BootstrapConditions r r' R R' T R0 v0) :
    ¬ (∀ ε > 0, ¬ ∃ r₁ r₁' R₁ R₁' : ℝ → Vec2,
      IsJacobiSolution r₁ r₁' R₁ R₁' (Set.Ico T (b + ε)) ∧
      (∀ t ∈ Set.Ico T b, r₁ t = r t ∧ r₁' t = r' t ∧ R₁ t = R t ∧ R₁' t = R' t)) := by
  intro hmax
  obtain ⟨ε, hε, r₁, r₁', R₁, R₁', hsol₁, hagree⟩ := extend_past_endpoint hTb hsol hcond
  exact hmax ε hε ⟨r₁, r₁', R₁, R₁', hsol₁, hagree⟩

/-! ### Uniqueness & Global Existence on `[T, ∞)` -/

/-- Uniqueness of collision-free Jacobi solutions on `[T, b)` with the same initial state at `T`. -/
theorem unique_jacobi_solution {r₁ r₁' R₁ R₁' r₂ r₂' R₂ R₂' : ℝ → Vec2} {T b : ℝ}
    (hsol₁ : IsJacobiSolution r₁ r₁' R₁ R₁' (Set.Ico T b))
    (hsol₂ : IsJacobiSolution r₂ r₂' R₂ R₂' (Set.Ico T b))
    (hinit : packState r₁ r₁' R₁ R₁' T = packState r₂ r₂' R₂ R₂' T) :
    ∀ t ∈ Set.Ico T b, packState r₁ r₁' R₁ R₁' t = packState r₂ r₂' R₂ R₂' t := by
  let x₁ := packState r₁ r₁' R₁ R₁'
  let x₂ := packState r₂ r₂' R₂ R₂'
  by_contra hnot
  push Not at hnot
  obtain ⟨t1, ht1, hne⟩ := hnot
  let EqSet : Set ℝ := {u ∈ Set.Icc T t1 | ∀ s ∈ Set.Icc T u, x₁ s = x₂ s}
  have hT_mem : T ∈ EqSet := by
    refine ⟨Set.left_mem_Icc.mpr ht1.1, fun s hs => ?_⟩
    rw [le_antisymm hs.2 hs.1]; exact hinit
  let t0 := sSup EqSet
  have ht0_ge : T ≤ t0 := le_csSup ⟨t1, fun u hu => hu.1.2⟩ hT_mem
  have ht0_le : t0 ≤ t1 := csSup_le ⟨T, hT_mem⟩ (fun u hu => hu.1.2)
  have hsub1 : Set.Icc T t1 ⊆ Set.Ico T b := Set.Icc_subset_Ico_right ht1.2
  have hcont₁ : ContinuousOn x₁ (Set.Icc T t1) := fun s hs =>
    (hasDerivAt_packState_iff.mpr
      ⟨hsol₁.deriv_r s (hsub1 hs), hsol₁.deriv_r' s (hsub1 hs),
       hsol₁.deriv_R s (hsub1 hs), hsol₁.deriv_R' s (hsub1 hs)⟩).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn x₂ (Set.Icc T t1) := fun s hs =>
    (hasDerivAt_packState_iff.mpr
      ⟨hsol₂.deriv_r s (hsub1 hs), hsol₂.deriv_r' s (hsub1 hs),
       hsol₂.deriv_R s (hsub1 hs), hsol₂.deriv_R' s (hsub1 hs)⟩).continuousAt.continuousWithinAt
  have hlt_eq : ∀ s ∈ Set.Ico T t0, x₁ s = x₂ s := fun s hs => by
    obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup ⟨T, hT_mem⟩ hs.2
    exact hu.2 s ⟨hs.1, le_of_lt hsu⟩
  have ht0_eq : x₁ t0 = x₂ t0 := by
    rcases eq_or_lt_of_le ht0_ge with hT0 | hT0
    · rw [← hT0]; exact hinit
    · have hne' : (nhdsWithin t0 (Set.Ico T t0)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico (ne_of_lt hT0)]; exact Set.right_mem_Icc.mpr (le_of_lt hT0))
      have hsub0 : Set.Ico T t0 ⊆ Set.Icc T t1 := fun s hs => ⟨hs.1, le_trans (le_of_lt hs.2) ht0_le⟩
      have h1 : Filter.Tendsto x₁ (nhdsWithin t0 (Set.Ico T t0)) (nhds (x₁ t0)) :=
        (hcont₁ t0 ⟨ht0_ge, ht0_le⟩).mono_left (nhdsWithin_mono t0 hsub0)
      have h2 : Filter.Tendsto x₂ (nhdsWithin t0 (Set.Ico T t0)) (nhds (x₂ t0)) :=
        (hcont₂ t0 ⟨ht0_ge, ht0_le⟩).mono_left (nhdsWithin_mono t0 hsub0)
      exact tendsto_nhds_unique h1 (h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => (hlt_eq s hs).symm))
  have ht0_lt_t1 : t0 < t1 := by
    rcases eq_or_lt_of_le ht0_le with heq | hlt
    · exfalso; rw [heq] at ht0_eq; exact hne ht0_eq
    · exact hlt
  have ht0_Ico : t0 ∈ Set.Ico T b := ⟨ht0_ge, lt_trans ht0_lt_t1 ht1.2⟩
  have hcd : ContDiffAt ℝ 1 jacobiVF (x₁ t0) :=
    contDiffAt_jacobiVF (hsol₁.d0_pos t0 ht0_Ico) (hsol₁.d1_pos t0 ht0_Ico) (hsol₁.d2_pos t0 ht0_Ico)
  obtain ⟨K, U, hU, hlip⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
  have hev₁ := (hcont₁ t0 ⟨ht0_ge, ht0_le⟩).eventually (Metric.ball_mem_nhds (x₁ t0) (half_pos hρ))
  have hev₂ := (hcont₂ t0 ⟨ht0_ge, ht0_le⟩).eventually (by rw [← ht0_eq]; exact Metric.ball_mem_nhds (x₁ t0) (half_pos hρ))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev₁ hev₂
  obtain ⟨δ1, hδ1, hb1⟩ := hev₁
  obtain ⟨δ2, hδ2, hb2⟩ := hev₂
  let δ := min (min (δ1 / 2) (δ2 / 2)) (t1 - t0)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ1) (half_pos hδ2)) (sub_pos.mpr ht0_lt_t1)
  let t2 := t0 + δ
  have ht2_le_t1 : t2 ≤ t1 := by have : δ ≤ t1 - t0 := min_le_right _ _; linarith
  have hsub2 : Set.Icc t0 t2 ⊆ Set.Icc T t1 := fun s hs => ⟨le_trans ht0_ge hs.1, le_trans hs.2 ht2_le_t1⟩
  have hmem_ball : ∀ s ∈ Set.Ico t0 t2, x₁ s ∈ Metric.closedBall (x₁ t0) (ρ / 2) ∧
      x₂ s ∈ Metric.closedBall (x₁ t0) (ρ / 2) := by
    intro s hs
    have hs_Icc := hsub2 ⟨hs.1, le_of_lt hs.2⟩
    have hd1 : dist s t0 < δ1 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : δ ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hs.2]
    have hd2 : dist s t0 < δ2 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have : δ ≤ δ2 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [hs.2]
    exact ⟨Metric.ball_subset_closedBall (hb1 hd1 hs_Icc), Metric.ball_subset_closedBall (hb2 hd2 hs_Icc)⟩
  have hlip_cb : LipschitzOnWith K jacobiVF (Metric.closedBall (x₁ t0) (ρ / 2)) :=
    hlip.mono (Set.Subset.trans (Metric.closedBall_subset_ball (half_lt_self hρ)) hball_sub)
  have heq_on := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => jacobiVF) (s := fun _ => Metric.closedBall (x₁ t0) (ρ / 2)) (K := K)
    (fun _ _ => hlip_cb)
    (hcont₁.mono hsub2)
    (fun s hs => (hasDerivAt_packState_iff.mpr
      ⟨hsol₁.deriv_r s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₁.deriv_r' s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₁.deriv_R s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₁.deriv_R' s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩))⟩).hasDerivWithinAt)
    (fun s hs => (hmem_ball s hs).1)
    (hcont₂.mono hsub2)
    (fun s hs => (hasDerivAt_packState_iff.mpr
      ⟨hsol₂.deriv_r s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₂.deriv_r' s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₂.deriv_R s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩)),
       hsol₂.deriv_R' s (hsub1 (hsub2 ⟨hs.1, le_of_lt hs.2⟩))⟩).hasDerivWithinAt)
    (fun s hs => (hmem_ball s hs).2)
    ht0_eq
  have ht2_mem : t2 ∈ EqSet := by
    refine ⟨⟨by linarith, ht2_le_t1⟩, fun s hs => ?_⟩
    by_cases hle0 : s < t0
    · exact hlt_eq s ⟨hs.1, hle0⟩
    · exact heq_on ⟨not_lt.mp hle0, hs.2⟩
  have ht2_le_t0 : t2 ≤ t0 := le_csSup ⟨t1, fun u hu => hu.1.2⟩ ht2_mem
  linarith

/-- **Global Existence & Non-Collision Continuation Theorem on `[T, ∞)`:**
Given any state `(rT, r'T, RT, R'T)` at time `T` satisfying `BootstrapConditions`, there exists
a global collision-free `C²` Jacobi solution `(r, r', R, R')` on all of `[T, ∞)` matching that
initial state at `T`. -/
theorem exists_global_jacobi_solution {T R0 v0 : ℝ} (rT r'T RT R'T : Vec2)
    (hcond : BootstrapConditions (fun _ => rT) (fun _ => r'T) (fun _ => RT) (fun _ => R'T) T R0 v0) :
    ∃ r r' R R' : ℝ → Vec2,
      IsJacobiSolution r r' R R' (Set.Ici T) ∧
      r T = rT ∧ r' T = r'T ∧ R T = RT ∧ R' T = R'T := by
  classical
  let xT : State := ((rT, r'T), (RT, R'T))
  let D : Set ℝ :=
    {b | T < b ∧ ∃ r r' R R' : ℝ → Vec2,
      IsJacobiSolution r r' R R' (Set.Ico T b) ∧
      packState r r' R R' T = xT}
  -- Step 1: Construct a fixed local two-sided solution `α₀` on `(T - ε₀, T + ε₀)` so `D` is nonempty
  -- and `X` has a clean two-sided derivative at `t = T`.
  have hd0_T : 0 < norm2 (d0 rT) := hcond.r_T_pos
  have hd1_T : 0 < norm2 (d1 rT RT) := by
    have := norm2_d1_ge (R := RT) (le_of_lt hcond.r_T_lt)
    linarith [hcond.w0_pos, hcond.R0_le]
  have hd2_T : 0 < norm2 (d2 rT RT) := by
    have := norm2_d2_ge (R := RT) (le_of_lt hcond.r_T_lt)
    linarith [hcond.w0_pos, hcond.R0_le]
  have hcd_T : ContDiffAt ℝ 1 jacobiVF xT := contDiffAt_jacobiVF hd0_T hd1_T hd2_T
  obtain ⟨α0, hα0T, ε0_raw, hε0_raw, hα0_deriv⟩ :=
    hcd_T.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ T
  have hα0_cont : ContinuousAt α0 T := (hα0_deriv T ⟨by linarith, by linarith⟩).continuousAt
  have hcont_d0 : ContinuousAt (fun t => norm2 (d0 (stateR α0 t))) T :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      (continuousAt_fst.comp (continuousAt_fst.comp hα0_cont))
  have hcont_d1 : ContinuousAt (fun t => norm2 (d1 (stateR α0 t) (stateBigR α0 t))) T :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      ((continuousAt_fst.comp (continuousAt_snd.comp hα0_cont)).neg.sub
        ((continuousAt_fst.comp (continuousAt_fst.comp hα0_cont)).const_smul (5 / 9 : ℝ)))
  have hcont_d2 : ContinuousAt (fun t => norm2 (d2 (stateR α0 t) (stateBigR α0 t))) T :=
    (Real.continuous_sqrt.continuousAt.comp
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt)).comp
      ((continuousAt_fst.comp (continuousAt_snd.comp hα0_cont)).neg.add
        ((continuousAt_fst.comp (continuousAt_fst.comp hα0_cont)).const_smul (4 / 9 : ℝ)))
  have hev0 := hcont_d0.eventually (Ioi_mem_nhds (by simpa [stateR, hα0T, xT] using hd0_T))
  have hev1 := hcont_d1.eventually (Ioi_mem_nhds (by simpa [stateR, stateBigR, hα0T, xT] using hd1_T))
  have hev2 := hcont_d2.eventually (Ioi_mem_nhds (by simpa [stateR, stateBigR, hα0T, xT] using hd2_T))
  rw [Metric.eventually_nhds_iff] at hev0 hev1 hev2
  obtain ⟨δ0, hδ0, hball0⟩ := hev0
  obtain ⟨δ1, hδ1, hball1⟩ := hev1
  obtain ⟨δ2, hδ2, hball2⟩ := hev2
  let ε0 := min (min ε0_raw δ0) (min δ1 δ2)
  have hε0 : 0 < ε0 := lt_min (lt_min hε0_raw hδ0) (lt_min hδ1 hδ2)
  have hε0_raw_le : ε0 ≤ ε0_raw := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε0_d0 : ε0 ≤ δ0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε0_d1 : ε0 ≤ δ1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε0_d2 : ε0 ≤ δ2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hα0_sol : IsJacobiSolution (stateR α0) (stateR' α0) (stateBigR α0) (stateBigR' α0) (Set.Ico T (T + ε0)) :=
    { deriv_r := fun t ht => (hα0_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).fst.fst
      deriv_r' := fun t ht => (hα0_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).fst.snd
      deriv_R := fun t ht => (hα0_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).snd.fst
      deriv_R' := fun t ht => (hα0_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).snd.snd
      d0_pos := fun t ht => hball0 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
      d1_pos := fun t ht => hball1 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
      d2_pos := fun t ht => hball2 (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]) }
  have hD_ne : D.Nonempty := ⟨T + ε0, by linarith, stateR α0, stateR' α0, stateBigR α0, stateBigR' α0, hα0_sol, hα0T⟩
  -- Step 2: Patch all local solutions in `D` into a single canonical trajectory `X`, falling back to `α0` for `t < T`.
  let X : ℝ → State := fun t =>
    if h : ∃ b ∈ D, t ∈ Set.Ico T b then
      let b := Classical.choose h
      let hb := Classical.choose_spec h
      let r := Classical.choose hb.1.2
      let hr := Classical.choose_spec hb.1.2
      let r' := Classical.choose hr
      let hr' := Classical.choose_spec hr
      let R := Classical.choose hr'
      let hR := Classical.choose_spec hr'
      let R' := Classical.choose hR
      packState r r' R R' t
    else α0 t
  have hX_eq : ∀ {b : ℝ} {r r' R R' : ℝ → Vec2},
      T < b → IsJacobiSolution r r' R R' (Set.Ico T b) → packState r r' R R' T = xT →
      ∀ t ∈ Set.Ico T b, X t = packState r r' R R' t := by
    intro b r r' R R' hTb hsol hinit t ht
    have hex : ∃ b' ∈ D, t ∈ Set.Ico T b' := ⟨b, ⟨hTb, r, r', R, R', hsol, hinit⟩, ht⟩
    dsimp only [X]
    rw [dif_pos hex]
    set b' := Classical.choose hex
    have hb' := Classical.choose_spec hex
    set r'1 := Classical.choose hb'.1.2
    have hr1 := Classical.choose_spec hb'.1.2
    set r'2 := Classical.choose hr1
    have hr2 := Classical.choose_spec hr1
    set R'1 := Classical.choose hr2
    have hR1 := Classical.choose_spec hr2
    set R'2 := Classical.choose hR1
    have hR2 := Classical.choose_spec hR1
    let m := min b b'
    have hm1 : IsJacobiSolution r'1 r'2 R'1 R'2 (Set.Ico T m) :=
      { deriv_r := fun s hs => hR2.1.deriv_r s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        deriv_r' := fun s hs => hR2.1.deriv_r' s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        deriv_R := fun s hs => hR2.1.deriv_R s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        deriv_R' := fun s hs => hR2.1.deriv_R' s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        d0_pos := fun s hs => hR2.1.d0_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        d1_pos := fun s hs => hR2.1.d1_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        d2_pos := fun s hs => hR2.1.d2_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩ }
    have hm2 : IsJacobiSolution r r' R R' (Set.Ico T m) :=
      { deriv_r := fun s hs => hsol.deriv_r s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        deriv_r' := fun s hs => hsol.deriv_r' s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        deriv_R := fun s hs => hsol.deriv_R s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        deriv_R' := fun s hs => hsol.deriv_R' s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        d0_pos := fun s hs => hsol.d0_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        d1_pos := fun s hs => hsol.d1_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
        d2_pos := fun s hs => hsol.d2_pos s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩ }
    exact unique_jacobi_solution hm1 hm2 (hR2.2.trans hinit.symm) t ⟨ht.1, lt_min ht.2 hb'.2.2⟩
  -- Helper: `X` solves the Jacobi ODE at any `t` covered by some `b ∈ D`.
  have hX_at : ∀ t, (∃ b ∈ D, t ∈ Set.Ico T b) →
      HasDerivAt X (jacobiVF (X t)) t ∧
      0 < norm2 (d0 (stateR X t)) ∧
      0 < norm2 (d1 (stateR X t) (stateBigR X t)) ∧
      0 < norm2 (d2 (stateR X t) (stateBigR X t)) := by
    rintro t ⟨b, ⟨hTb, r, r', R, R', hsol, hinit⟩, htb⟩
    have heq := hX_eq hTb hsol hinit
    have hpt : X t = packState r r' R R' t := heq t htb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le htb.1 with rfl | hTt
      · have hev : X =ᶠ[nhds T] α0 := by
          filter_upwards [Ioo_mem_nhds (by linarith : T - ε0 < T) (by linarith : T < T + ε0)] with s hs
          by_cases hTs : T ≤ s
          · exact hX_eq (by linarith : T < T + ε0) hα0_sol hα0T s ⟨hTs, hs.2⟩
          · dsimp only [X]
            rw [dif_neg]
            rintro ⟨_, _, hmem⟩
            exact hTs hmem.1
        have hXT : X T = α0 T := (hX_eq (by linarith : T < T + ε0) hα0_sol hα0T T ⟨le_rfl, by linarith⟩)
        rw [hXT]
        exact (hα0_deriv T ⟨by linarith, by linarith⟩).congr_of_eventuallyEq hev
      · have hev : X =ᶠ[nhds t] packState r r' R R' := by
          filter_upwards [Ioo_mem_nhds hTt htb.2] with s hs
          exact heq s ⟨le_of_lt hs.1, hs.2⟩
        rw [hpt]
        exact (hasDerivAt_packState_iff.mpr
          ⟨hsol.deriv_r t htb, hsol.deriv_r' t htb, hsol.deriv_R t htb, hsol.deriv_R' t htb⟩).congr_of_eventuallyEq hev
    · simpa [stateR, hpt, packState] using hsol.d0_pos t htb
    · simpa [stateR, stateBigR, hpt, packState] using hsol.d1_pos t htb
    · simpa [stateR, stateBigR, hpt, packState] using hsol.d2_pos t htb
  -- Step 3: `D` is unbounded above (otherwise `sSup D` extends via `extend_past_endpoint`).
  have hD_unbdd : ¬ BddAbove D := by
    intro hbdd
    let bStar := sSup D
    have ⟨b0, hb0⟩ := hD_ne
    have hTbStar : T < bStar := lt_of_lt_of_le hb0.1 (le_csSup hbdd hb0)
    have hcov : ∀ t ∈ Set.Ico T bStar, ∃ b ∈ D, t ∈ Set.Ico T b := fun t ht => by
      obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hD_ne ht.2
      exact ⟨b, hb, ht.1, htb⟩
    have hX_sol : IsJacobiSolution (stateR X) (stateR' X) (stateBigR X) (stateBigR' X) (Set.Ico T bStar) :=
      { deriv_r := fun t ht => (hX_at t (hcov t ht)).1.fst.fst
        deriv_r' := fun t ht => (hX_at t (hcov t ht)).1.fst.snd
        deriv_R := fun t ht => (hX_at t (hcov t ht)).1.snd.fst
        deriv_R' := fun t ht => (hX_at t (hcov t ht)).1.snd.snd
        d0_pos := fun t ht => (hX_at t (hcov t ht)).2.1
        d1_pos := fun t ht => (hX_at t (hcov t ht)).2.2.1
        d2_pos := fun t ht => (hX_at t (hcov t ht)).2.2.2 }
    have hX_T : X T = xT :=
      (hX_eq (by linarith : T < T + ε0) hα0_sol hα0T T ⟨le_rfl, by linarith⟩).trans hα0T
    have hXT1 : stateR X T = rT := congrArg (fun z : State => z.1.1) hX_T
    have hXT2 : stateR' X T = r'T := congrArg (fun z : State => z.1.2) hX_T
    have hXT3 : stateBigR X T = RT := congrArg (fun z : State => z.2.1) hX_T
    have hXT4 : stateBigR' X T = R'T := congrArg (fun z : State => z.2.2) hX_T
    have hcond_X : BootstrapConditions (stateR X) (stateR' X) (stateBigR X) (stateBigR' X) T R0 v0 :=
      { energy_T := by rw [hXT1, hXT2, hXT3, hXT4]; exact hcond.energy_T
        r_T_lt := by rw [hXT1]; exact hcond.r_T_lt
        r_T_pos := by rw [hXT1]; exact hcond.r_T_pos
        w0_pos := hcond.w0_pos
        R0_le := by rw [hXT3]; exact hcond.R0_le
        v0_pos := hcond.v0_pos
        v0_le := by rw [hXT3, hXT4]; exact hcond.v0_le
        vInfSq_pos := hcond.vInfSq_pos
        E23Max_neg := hcond.E23Max_neg
        rMax_lt := hcond.rMax_lt
        LMin_pos := by rw [hXT1, hXT2]; exact hcond.LMin_pos }
    obtain ⟨ε, hε, r₁, r₁', R₁, R₁', hsol₁, hagree⟩ := extend_past_endpoint hTbStar hX_sol hcond_X
    have hinit₁ : packState r₁ r₁' R₁ R₁' T = xT := by
      have ha := hagree T ⟨le_rfl, hTbStar⟩
      have h1 : packState r₁ r₁' R₁ R₁' T = X T := by
        unfold packState
        ext <;> simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, stateR, stateR', stateBigR, stateBigR']
      exact h1.trans hX_T
    have hmem : bStar + ε ∈ D := ⟨by linarith, r₁, r₁', R₁, R₁', hsol₁, hinit₁⟩
    have hle : bStar + ε ≤ bStar := le_csSup hbdd hmem
    linarith
  -- Step 4: Since `D` is unbounded above, every `t ≥ T` is covered, so `X` is global on `[T, ∞)`.
  have hcov_all : ∀ t ∈ Set.Ici T, ∃ b ∈ D, t ∈ Set.Ico T b := by
    intro t ht
    by_contra hnot
    apply hD_unbdd
    refine ⟨t, fun b hb => ?_⟩
    by_contra hgt
    push Not at hgt
    exact hnot ⟨b, hb, ht, hgt⟩
  have hX_global : IsJacobiSolution (stateR X) (stateR' X) (stateBigR X) (stateBigR' X) (Set.Ici T) :=
    { deriv_r := fun t ht => (hX_at t (hcov_all t ht)).1.fst.fst
      deriv_r' := fun t ht => (hX_at t (hcov_all t ht)).1.fst.snd
      deriv_R := fun t ht => (hX_at t (hcov_all t ht)).1.snd.fst
      deriv_R' := fun t ht => (hX_at t (hcov_all t ht)).1.snd.snd
      d0_pos := fun t ht => (hX_at t (hcov_all t ht)).2.1
      d1_pos := fun t ht => (hX_at t (hcov_all t ht)).2.2.1
      d2_pos := fun t ht => (hX_at t (hcov_all t ht)).2.2.2 }
  have hX_T : X T = xT :=
    (hX_eq (by linarith : T < T + ε0) hα0_sol hα0T T ⟨le_rfl, by linarith⟩).trans hα0T
  exact ⟨stateR X, stateR' X, stateBigR X, stateBigR' X, hX_global,
    congrArg (fun z : State => z.1.1) hX_T,
    congrArg (fun z : State => z.1.2) hX_T,
    congrArg (fun z : State => z.2.1) hX_T,
    congrArg (fun z : State => z.2.2) hX_T⟩

end PythagoreanEscape
