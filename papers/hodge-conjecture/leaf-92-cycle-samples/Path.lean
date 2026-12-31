import Variation
noncomputable section
namespace LeafBridge
open OMA.S_wp_hodge_conjecture
open scoped BigOperators Classical
variable {n j : ℕ}
local notation "V" => HSpace n

def move (R : C(V,V)) (a : V → V) (b : ℝ) (d : ℕ) (σ : Δ n d) : Δ n d :=
  ⟨fun t => R ((1-b) • σ t + b • ∑ i, t.val i • a (corners σ i)),
   by
     apply R.continuous.comp
     have h : Continuous (fun t : BarySimplex d => ∑ i, t.val i • a (corners σ i)) := by
       apply continuous_finsetSum
       intro i _
       exact ((continuous_apply i).comp (continuous_subtype_val (p := fun t => t ∈
         _root_.stdSimplex ℝ (Fin (d+1))))).smul (continuous_const (y := a (corners σ i)))
     exact ((continuous_const (y := 1-b)).smul σ.continuous).add
       ((continuous_const (y := b)).smul h)⟩

theorem move_faces (R : C(V,V)) (a : V → V) (b : ℝ) (d : ℕ)
    (σ : Δ n (d+1)) (i : Fin (d+2)) :
    simplexFace (move R a b _ σ) i = move R a b _ (simplexFace σ i) := by
  ext t : 1
  change R ((1-b) • simplexFace σ i t + b • ∑ j,
    (_root_.stdSimplex.map i.succAbove t).val j • a (corners σ j)) =
    R ((1-b) • simplexFace σ i t + b • ∑ j, t.val j • a (corners (simplexFace σ i) j))
  rw [corners_face]
  refine congrArg (fun z => R ((1-b) • simplexFace σ i t + b • z)) ?_
  change (∑ j, FunOnFinite.linearMap ℝ ℝ i.succAbove t.val j • a (corners σ j)) = _
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ i.succAbove
    (fun j => t.val j • a ((corners σ ∘ i.succAbove) j))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp hj).2]

theorem move_smooth {R : C(V,V)} (hr : ∀ m : ℕ, ContDiff ℝ m R)
    (a : V → V) {σ : Δ n j} (hσ : IsSmoothSimplex σ) :
    SmoothFamily (fun b => move R a b j σ) := by
  obtain ⟨g,hd,hg⟩ := hσ
  let y := fun i => a (corners σ i)
  let p (u : Param j) := (1 - ∑ i, u i) • y 0 + ∑ i, u i • y i.succ
  have hp : ∀ m : ℕ, ContDiff ℝ m p := by
    intro m
    apply ContDiff.add
    · exact (contDiff_const.sub (ContDiff.sum fun i _ =>
        contDiff_apply ℝ ℝ i)).smul contDiff_const
    · exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const
  refine ⟨fun x => R ((1-x.1) • g x.2 + x.1 • p x.2), fun m =>
    (hr m).comp (((contDiff_const.sub contDiff_fst).smul ((hd m).comp contDiff_snd)).add
      (contDiff_fst.smul ((hp m).comp contDiff_snd))), ?_⟩
  intro b t
  have ht := t.property.2
  rw [Fin.sum_univ_succ] at ht
  have ht0 : 1 - ∑ i : Fin j, t.val i.succ = t.val 0 := by linarith
  simp only [move, ContinuousMap.coe_mk, hg, p, ht0, y]
  rw [Fin.sum_univ_succ (fun i => t.val i • a (corners σ i))]

def Fine (r : ℝ) (c : Chain j V) : Prop :=
  ∀ σ, c σ ≠ 0 → ∀ t u, dist (σ t) (σ u) < r

theorem move_inside {X : Set V} {c : Chain j V} (hc : ChainIn X c)
    {r : ℝ} (hr : 0 < r) (hf : Fine r c)
    {R : C(V,V)} (hR : ∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X)
    {a : V → V} (ha : ∀ x ∈ X, dist (a x) x < r)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ChainIn X (Finsupp.mapDomain (move R a b j) c) := by
  intro τ hτ t
  obtain ⟨σ,hσ,rfl⟩ := from_source hτ
  apply hR _ (hc σ hσ t)
  let x := σ t
  let z := fun i => a (corners σ i)
  have hdist (i) : ‖z i - x‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    have h := ha (corners σ i) (hc σ hσ _)
    have g : dist (corners σ i) x < r := hf σ hσ _ _
    exact (dist_triangle _ (corners σ i) _).trans (by unfold z; linarith)
  have hnorm : ‖∑ i, t.val i • (z i - x)‖ ≤ 2*r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, t.val i * (2*r) := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i)]
        exact mul_le_mul_of_nonneg_left (hdist i) (t.property.1 i)
      _ = _ := by rw [← Finset.sum_mul, t.property.2, one_mul]
  change dist ((1-b) • x + b • ∑ i, t.val i • z i) x < 4*r
  have eq : (1-b) • x + b • (∑ i, t.val i • z i) - x =
      b • (∑ i, t.val i • (z i - x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.property.2,
      sub_smul, one_smul]
    abel
  rw [dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _) hb.2).trans hnorm) (by linarith)


set_option maxHeartbeats 1000000 in
theorem period_move {X : Set V} {c : Chain j V} (hc : ChainIn X c)
    (hs : IsSmoothChain c) (hz : IsCycle c)
    {η : AmbientForm V j} (hη : Continuous η)
    (hq : ∀ v, ChainIn X v → IsSmoothChain v → IsCycle v →
      ∃ q : ℚ, (q : ℝ) = (period η v).re)
    {r : ℝ} (hr : 0 < r) (hf : Fine r c)
    {R : C(V,V)} (hd : ∀ m : ℕ, ContDiff ℝ m R) (hid : ∀ x ∈ X, R x = x)
    (hR : ∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X)
    {a : V → V} (ha : ∀ x ∈ X, dist (a x) x < r) :
    (period η (Finsupp.mapDomain (move R a 1 j) c)).re = (period η c).re := by
  let y (b : ℝ) := Finsupp.mapDomain (move R a b j) c
  have h0 : y 0 = c := by
    have eq : y 0 = Finsupp.mapDomain id c := by
      apply Finsupp.mapDomain_congr
      intro σ hσ
      ext t : 1
      simp only [move, ContinuousMap.coe_mk, sub_zero, one_smul, zero_smul, add_zero, id_eq]
      exact hid _ (hc σ (Finsupp.mem_support_iff.mp hσ) t)
    simpa using eq
  have hy : Continuous (fun b => (period η (y b)).re) := by
    apply Complex.continuous_re.comp
    have eq : (fun b => period η (y b)) = fun b =>
        ∑ σ ∈ c.support, (c σ : ℂ) * simplexPeriod η (move R a b _ σ) := by
      funext b
      unfold period y
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
      rfl
    rw [eq]
    apply continuous_finsetSum
    intro σ hσ
    exact continuous_const.mul ((move_smooth hd a
      (hs σ (Finsupp.mem_support_iff.mp hσ))).continuous hη)
  have he := rational_const hy (by
    intro b hb
    apply hq _ (move_inside hc hr hf hR ha hb) _ (push_cycle c hz _ (move_faces R a b))
    intro τ hτ
    obtain ⟨σ,hσ,rfl⟩ := from_source hτ
    exact (move_smooth hd a (hs σ hσ)).smooth b)
  change (period η (y 1)).re = (period η (y 0)).re at he
  rwa [h0] at he

end LeafBridge

#print axioms LeafBridge.period_move
