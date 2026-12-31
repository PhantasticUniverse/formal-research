import Transport
import Mathlib.Analysis.Calculus.TangentCone.Real
noncomputable section
namespace LeafBridge
open OMA.S_wp_hodge_conjecture MeasureTheory
open scoped BigOperators Classical
variable {n j : ℕ}
local notation "T" => OMA.S_wp_hodge_conjecture.stdSimplex

theorem param_compact (k : ℕ) : IsCompact (T k) := by
  have closed : IsClosed (T k) := by
    change IsClosed ({u : Param k | ∀ i, 0 ≤ u i} ∩ {u | ∑ i, u i ≤ (1:ℝ)})
    rw [show {u : Param k | ∀ i, 0 ≤ u i} = ⋂ i, {u | 0 ≤ u i} by ext; simp]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc (a := (0:Param k)) (b := fun _ => (1:ℝ))).of_isClosed_subset closed
  intro u hu
  exact ⟨hu.1, fun i => (Finset.single_le_sum (f := u) (fun j _ => hu.1 j)
    (Finset.mem_univ i)).trans hu.2⟩

theorem param_unique (k : ℕ) : UniqueDiffOn ℝ (T k) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_of_le_one_right ha hx.2)
      (mul_le_of_le_one_right hb hy.2)).trans_eq hab
  let S := (⋂ i, {u : Param k | 0 < u i}) ∩ {u | ∑ i, u i < (1:ℝ)}
  have op : IsOpen S := (isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have sub : S ⊆ T k := fun u hu =>
    ⟨fun i => le_of_lt (Set.mem_iInter.mp hu.1 i), le_of_lt hu.2⟩
  refine ⟨fun _ => 1 / ((k:ℝ)+1), interior_maximal sub op ?_⟩
  refine ⟨Set.mem_iInter.mpr fun i => ?_, ?_⟩
  · change (0:ℝ) < 1 / (k+1:ℝ)
    positivity
  · change (∑ _ : Fin k, 1 / ((k:ℝ)+1)) < 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_div_assoc, mul_one]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)

theorem on_param {σ : Δ n j} {g : Param j → HSpace n}
    (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (he : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = σ t) :
    Set.EqOn (simplexExtension σ) g (T j) ∧
    Set.EqOn (fderiv ℝ (simplexExtension σ)) (fderiv ℝ g) (T j) := by
  have h : IsSmoothSimplex σ := ⟨g,hg,he⟩
  have hs := Classical.choose_spec h
  have eq : Set.EqOn (simplexExtension σ) g (T j) := by
    intro u hu
    let t : BarySimplex j := ⟨Fin.cons (1 - ∑ i, u i) u, by
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => simpa using (sub_nonneg.mpr hu.2)
        | succ i => simpa using hu.1 i
      · simp [Fin.sum_univ_succ]⟩
    rw [simplexExtension, dif_pos h]
    simpa [t] using (hs.2 t).trans (he t).symm
  refine ⟨eq, fun x hx => ?_⟩
  have hd : Differentiable ℝ (simplexExtension σ) := by
    rw [simplexExtension, dif_pos h]
    exact (hs.1 1).differentiable (by simp)
  exact (param_unique j x hx).eq ((hd x).hasFDerivAt.hasFDerivWithinAt)
    ((((hg 1).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt).congr eq (eq hx))

def SmoothFamily (σ : ℝ → Δ n j) : Prop :=
  ∃ G : ℝ × Param j → HSpace n, (∀ r : ℕ, ContDiff ℝ r G) ∧
    ∀ a (t : BarySimplex j), G (a, fun i => t.val i.succ) = σ a t

theorem SmoothFamily.smooth {σ : ℝ → Δ n j} (hs : SmoothFamily σ) (a : ℝ) :
    IsSmoothSimplex (σ a) := by
  obtain ⟨G,hG,he⟩ := hs
  exact ⟨fun u => G (a,u), fun r => (hG r).comp (contDiff_prodMk_right a), he a⟩

set_option maxHeartbeats 900000 in
theorem SmoothFamily.continuous {σ : ℝ → Δ n j} (hs : SmoothFamily σ)
    {η : AmbientForm (HSpace n) j} (hη : Continuous η) :
    Continuous fun a => simplexPeriod η (σ a) := by
  obtain ⟨G,hG,he⟩ := hs
  let V (a : ℝ) (t : Param j) := η (G (a,t))
    (fun i => fderiv ℝ G (a,t) (0, Pi.single i (1:ℝ)))
  have hV : Continuous (Function.uncurry V) := by
    apply (hη.comp (hG 1).continuous).eval
    exact continuous_pi fun i =>
      ((hG 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have cont : Continuous fun a => ∫ t in T j, V a t :=
    continuous_parametric_integral_of_continuous hV (param_compact j)
  convert cont using 1
  funext a
  apply setIntegral_congr_fun (param_compact j).measurableSet
  intro t ht
  have hf : ∀ r : ℕ, ContDiff ℝ r (fun u : Param j => G (a,u)) :=
    fun r => (hG r).comp (contDiff_prodMk_right a)
  obtain ⟨e1,e2⟩ := on_param hf (he a)
  have fd := (((hG 1).differentiable (by simp) (a,t)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_right a t)).fderiv
  dsimp only [V]
  rw [e1 ht, e2 ht]
  change η (G (a,t)) (fun i => fderiv ℝ (G ∘ fun u => (a,u)) t (Pi.single i 1)) = _
  rw [fd]
  rfl

theorem rational_const {f : ℝ → ℝ} (hc : Continuous f)
    (hq : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ q : ℚ, (q:ℝ) = f t) : f 1 = f 0 := by
  rcases lt_trichotomy (f 0) (f 1) with h|h|h
  · obtain ⟨x,hx,h0,h1⟩ := exists_irrational_btwn h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h0.le,h1.le⟩
    obtain ⟨q,hq⟩ := hq t ht
    exact False.elim (hx.ne_rat q (hq.trans he).symm)
  · exact h.symm
  · obtain ⟨x,hx,h1,h0⟩ := exists_irrational_btwn h
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn ⟨h1.le,h0.le⟩
    obtain ⟨q,hq⟩ := hq t ht
    exact False.elim (hx.ne_rat q (hq.trans he).symm)

end LeafBridge
