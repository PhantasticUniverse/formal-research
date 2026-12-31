-- Derived from lefttosolve2/open-math-agents, Apache-2.0. See NOTICE.
-- Local replay. Imports, file boundaries and names adapted as listed in README.md.
import Reductions
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
namespace OMA.R_wp_hodge_conjecture_R3_H2_R3
open OMA.S_wp_hodge_conjecture
open scoped ContDiff
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

namespace GeometricExtension

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))


end GeometricExtension
end OMA.R_wp_hodge_conjecture_R3_H2_R3
/-!
# Interpolating homogeneous sections from a single chart

The two coordinate Cauchy and regularity lemmas below are extracted
from @William7743's geometry in #396137 as included by @kimihiro64
in #415508. They supply continuous differentiability on an open
set of several complex variables. The chart projection, grid,
growth estimate and interpolation argument follow those two namespaces.
-/

noncomputable section
open scoped Classical Topology BigOperators
namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

namespace GridChart
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R3_H2_R3
open Filter Set

set_option maxHeartbeats 1200000 in
theorem project {n d : ℕ} {X : Set (HSpace n)} (sm : SmoothProj n d X) :
    ∃ (i : Fin (n+1)) (L : (Fin (n+1) → ℂ) →ₗ[ℂ] HChartSpace d)
      (p : HChartSpace d) (r : ℝ), 0 < r ∧
      ∀ y ∈ Metric.ball p r, ∃ w : Fin (n+1) → ℂ,
        w ≠ 0 ∧ projPt w ∈ X ∧ w i = 1 ∧ L w = y := by
  obtain ⟨x, hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,hv,eq,_,_,hinj⟩ := sm.2.2 x hx
  obtain ⟨u, hu, _⟩ := eq.symm ▸ (show x ∈ X ∩ V from ⟨hx,hv⟩)

  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hg.2.2 u hu).1
  change g u i ≠ 0 at hi
  have nh := hg.1.mem_nhds hu
  have cg : ContDiffAt ℂ 1 g u :=
    (W863HolomorphicC1.contDiffOn_one hg.1 hg.2.1).contDiffAt nh
  have ci : ContDiffAt ℂ 1 (fun y => g y i) u := contDiffAt_pi.mp cg i
  have ni : ∀ᶠ y in 𝓝 u, g y i ≠ 0 := ci.continuousAt.eventually_ne hi
  let G := fun y => (g y i)⁻¹ • g y
  have cG : ContDiffAt ℂ 1 G u := (ci.inv hi).smul cg
  have nG (y) (hy : g y i ≠ 0) : G y i = 1 := by
    simp [G, hy]
  have nz (y) (hy : g y i ≠ 0) : G y ≠ 0 := by
    intro e
    have e' := nG y hy
    simp [e] at e'
  have pp (y) (hy : g y i ≠ 0) : projPt (G y) = projPt (g y) :=
    projPt_smul _ (inv_ne_zero hy)
  let A := fderiv ℂ G u
  have inj : Function.Injective A.toLinearMap := by
    have pe : (fun t => projPt (g t)) =ᶠ[𝓝 u] projPt ∘ G :=
      ni.mono fun t ht => (pp t ht).symm
    have cp := (GeometricExtension.contDiffAt_projPt (nz u hi) 1).differentiableAt one_ne_zero
    have fd := cp.hasFDerivAt.comp u
      ((cG.differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ)
    have inj' := hinj u hu
    rw [pe.fderiv_eq, fd.fderiv] at inj'
    intro v w e
    apply inj'
    exact congrArg (fderiv ℝ projPt (G u)) (show A v = A w from e)
  let B := A.toLinearMap.leftInverse.toContinuousLinearMap
  have hb : (B.comp A).toLinearMap.range = ⊤ := by
    change (A.toLinearMap.leftInverse.comp A.toLinearMap).range = ⊤
    rw [LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr inj)]
    exact LinearMap.range_id
  have op := (B.hasStrictFDerivAt.comp u (cG.hasStrictFDerivAt one_ne_zero)).map_nhds_eq_of_surj hb
  let S := {y | y ∈ U ∧ g y i ≠ 0}
  have mem : (B ∘ G) '' S ∈ 𝓝 (B (G u)) := by
    rw [← op]
    exact image_mem_map (inter_mem nh ni)
  obtain ⟨r, hr, hsball⟩ := Metric.mem_nhds_iff.mp mem
  refine ⟨i, B.toLinearMap, B (G u), r, hr, fun y hy => ?_⟩
  obtain ⟨z, ⟨hz,hn⟩, rfl⟩ := hsball hy
  exact ⟨G z, nz z hn, (pp z hn).symm ▸ (hg.2.2 z hz).2, nG z hn, rfl⟩

open MvPolynomial

theorem linear_poly {n : ℕ} (l : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ) :
    ∃ P : MvPolynomial (Fin (n+1)) ℂ, P.IsHomogeneous 1 ∧
      ∀ w, eval w P = l w := by
  refine ⟨∑ j, C (l (Pi.single j 1)) * X j, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  · intro w
    have dec : (∑ j, w j • (Pi.single j 1 : Fin (n+1) → ℂ)) = w := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = l (∑ j, w j • (Pi.single j 1 : Fin (n+1) → ℂ)) := by
        simp [map_sum, mul_comm]
      _ = _ := congrArg l dec

set_option maxHeartbeats 1600000 in
theorem grid {n d N : ℕ} {Y : Set (HSpace n)} (sm : SmoothProj n d Y) :
    ∃ (P : (Fin d → Fin N) → MvPolynomial (Fin (n+1)) ℂ)
      (w : (Fin d → Fin N) → (Fin (n+1) → ℂ)),
      (∀ j, (P j).IsHomogeneous (d*N)) ∧
      (∀ j, w j ≠ 0 ∧ projPt (w j) ∈ Y) ∧
      ∀ i j, eval (w i) (P j) = if j = i then 1 else 0 := by
  obtain ⟨m,L,p,r,hr,hit⟩ := project sm
  have inf : (Metric.ball (0 : ℂ) r).Infinite :=
    infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  let z := Set.Infinite.natEmbedding _ inf
  let a : Fin N → ℂ := fun i => (z i.val).val
  have inj : Function.Injective a := by
    intro i j e
    exact Fin.ext (z.injective (Subtype.ext e))
  let y := fun (j : Fin d → Fin N) (k : Fin d) => p k + a (j k)
  have near (j) : y j ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hr).mpr fun k => ?_
    have h : a (j k) ∈ Metric.ball (0:ℂ) r := (z (j k).val).property
    simpa [y, Metric.mem_ball, dist_eq_norm] using h
  choose w hw hw' hw1 hwL using fun j => hit (y j) (near j)
  choose Q hQ ev using fun k : Fin d =>
    linear_poly ((LinearMap.proj k).comp L)
  let U : MvPolynomial (Fin (n+1)) ℂ := X m
  let T := fun (k : Fin d) (b c : Fin N) =>
    if b = c then U
    else C ((a b - a c)⁻¹) * (Q k - C (p k + a c) * U)
  have hu : U.IsHomogeneous 1 := isHomogeneous_X _ _
  have ht (k b c) : (T k b c).IsHomogeneous 1 := by
    dsimp only [T]
    split
    · exact hu
    · exact (isHomogeneous_C _ _).mul ((hQ k).sub ((isHomogeneous_C _ _).mul hu))
  let P := fun j : Fin d → Fin N => ∏ k : Fin d, ∏ c : Fin N, T k (j k) c
  refine ⟨P, w, ?_, fun j => ⟨hw j, hw' j⟩, ?_⟩
  · intro j
    have h (k : Fin d) : (∏ c : Fin N, T k (j k) c).IsHomogeneous N := by
      simpa using IsHomogeneous.prod Finset.univ (T k (j k)) (fun _ => 1)
        (fun c _ => ht k (j k) c)
    simpa [P] using IsHomogeneous.prod Finset.univ
      (fun k => ∏ c : Fin N, T k (j k) c) (fun _ => N) (fun k _ => h k)
  intro i j
  have he (k : Fin d) : eval (w i) (Q k) = p k + a (i k) := by
    rw [ev]
    change L (w i) k = _
    rw [hwL]
  have hv : eval (w i) U = 1 := by simp [U, hw1]
  simp only [P, map_prod]
  split
  · next e =>
      subst j
      refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun c _ => ?_
      by_cases eq : i k = c
      · simpa [T, eq] using hv
      · have ne := sub_ne_zero.mpr (inj.ne eq)
        simp [T, eq, he, hv, ne]
  · next e =>
      obtain ⟨k, hk⟩ := Function.ne_iff.mp e
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      apply Finset.prod_eq_zero (Finset.mem_univ (i k))
      simp [T, hk, he, hv]

end GridChart

open OMA.S_wp_hodge_conjecture in
theorem LeafBridge.Grid : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro n s Y sm C
  let N := C * (s+2)^s + 1
  have hn : 0 < N := by unfold N; omega
  have bound : C * ((s+1)*N+1)^s < N^(s+1) := by
    have h : (s+1)*N+1 ≤ (s+2)*N := by
      rw [show (s+2)*N = (s+1)*N+N by ring]
      omega
    calc
      _ ≤ C * ((s+2)*N)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = C * (s+2)^s * N^s := by rw [mul_pow, mul_assoc]
      _ < N * N^s :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hn _)
      _ = _ := (pow_succ' N s).symm
  obtain ⟨P,w,hP,hw,ev⟩ := GridChart.grid (N := N) sm
  let e := (Fintype.equivFin (Fin (s+1) → Fin N)).symm
  refine ⟨(s+1)*N, _, fun i => P (e i), fun i => w (e i), ?_,
    fun i => hP _, fun i => hw _, ?_⟩
  · simpa [Fintype.card_fun] using bound
  · intro i j
    simp only [ev, e.injective.eq_iff]

end



#print axioms LeafBridge.Grid
