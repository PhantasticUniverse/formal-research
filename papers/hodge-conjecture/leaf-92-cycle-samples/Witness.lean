import Path

/-! The problem quantifiers and the sample statement follow the same upstream
declarations as Bridge.lean (Apache-2.0). See NOTICE for attribution. -/
noncomputable section
namespace LeafBridge
open OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)
open scoped BigOperators Matrix Classical

/-- A fixed support for the vertices of arbitrarily fine detecting cycles.
The cycles themselves are smooth in X. No cover or interpolant is prescribed. -/
def FineWitness : Prop :=
  ∀ n s k X, let V := HSpace n; 1 ≤ k → k ≤ s → SmoothProj n (s+1) X →
  ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω, OffDiagonalTest X (s+1) k ω → period ω c = 0) →
  let W := HChartSpace (s+1)
  ∀ η : AmbientForm V (2*k),
  ((∀ r : ℕ, ContDiff ℝ r η) ∧
    ∀ (U : Set W) g,
      HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin (2*k+1) → W,
          extDeriv η (f u) (D ∘ v) = 0) ∧
        ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → W,
          η (f u) (fun j => D (z • v j)) =
            (z^k * (star z)^k) * η (f u) (D ∘ v)) →
  (∀ v, ChainIn X v → IsSmoothChain v → IsCycle v → ∃ q : ℚ, (q : ℝ) = (period η v).re) →
  0 < (period η c).re →
  (∀ Y ⊆ X, SmoothProj n s Y →
    ∀ v, ChainIn Y v → IsSmoothChain v → IsCycle v → (period η v).re = 0) →
  ∃ (C : ℕ) (Z : Set V),
    (∀ (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)),
      (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ Z) →
      ∀ e a : ℕ, ∀ P : Fin a → MvPolynomial (Fin (n+1)) ℂ,
        (∀ j, (P j).IsHomogeneous e) →
        (Matrix.of fun i j => eval (z i) (P j)).rank ≤ C * (e+1)^s) ∧
    ∀ δ : ℝ, 0 < δ → ∃ v : Chain (2*k) V,
      ChainIn X v ∧ IsSmoothChain v ∧ IsCycle v ∧ Fine δ v ∧
      (∀ σ, v σ ≠ 0 → ∀ i, corners σ i ∈ Z) ∧ (period η v).re ≠ 0

variable {n j : ℕ}

theorem unit_lift {X : Set (HSpace n)} (hX : ProjAlg n X) {x : HSpace n} (h : x ∈ X) :
    ∃ z : Fin (n+1) → ℂ, ‖z‖ = 1 ∧ projPt z = x := by
  obtain ⟨_,_,he⟩ := hX
  obtain ⟨z,hz,rfl,_⟩ := (he x).mp h
  have hp := norm_pos_iff.mpr hz
  refine ⟨((‖z‖ : ℂ)⁻¹) • z, ?_,
    OMA.R_wp_hodge_conjecture_R3_H2_R3.projPt_smul z (by exact inv_ne_zero (by exact_mod_cast hp.ne'))⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.le,
    inv_mul_cancel₀ hp.ne']

theorem closed_even {k l : ℕ} (hk : 1 ≤ k) (c : Chain (2*k) (HSpace n))
    (hc : IsCycle c) (idx : HSpace n → Fin l)
    (A : (Fin (2*k) → Fin l) → ℚ) :
    (∑ v, (Finsupp.mapDomain (fun σ => idx ∘ corners σ) c) v *
      ∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) = 0 := by
  generalize hd : 2*k = d at *
  cases d with
  | zero => omega
  | succ d => exact closed_vertices c hc idx A

def verts (c : Chain j (HSpace n)) : Finset (HSpace n) :=
  c.support.biUnion fun σ => Finset.univ.image (corners σ)

theorem in_verts {c : Chain j (HSpace n)} {σ} (hσ : c σ ≠ 0) (i) :
    corners σ i ∈ verts c :=
  Finset.mem_biUnion.mpr ⟨σ,Finsupp.mem_support_iff.mpr hσ,
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem vertex_source {c : Chain j (HSpace n)} {x} (hx : x ∈ verts c) :
    ∃ σ, c σ ≠ 0 ∧ ∃ i, corners σ i = x := by
  obtain ⟨σ,hσ,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  exact ⟨σ,Finsupp.mem_support_iff.mp hσ,i,hi⟩


set_option maxHeartbeats 2000000 in
theorem samples_of_fine : FineWitness → CycleSamples := by
  intro fw n s k X V hk hks sm c hc hsm hcy hoff W η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD
  obtain ⟨C,Z,hZ,hw⟩ := fw n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
  refine ⟨C, ?_⟩
  intro ε hε
  obtain ⟨v,hv,hs,hcyv,hf,hvz,hne⟩ := hw (min ε r) (lt_min hε hr)
  have hv0 : v ≠ 0 := by
    intro he
    apply hne
    simp [period, he]
  obtain ⟨σ,hσ⟩ := Finsupp.support_nonempty_iff.mpr hv0
  have hσ0 := Finsupp.mem_support_iff.mp hσ
  let x0 := corners σ 0
  have hx0 : x0 ∈ X := hv σ hσ0 _
  obtain ⟨i0,_⟩ := hcover x0 hx0
  let I := verts v
  have hn : 0 < I.card := Finset.card_pos.mpr ⟨x0, in_verts hσ0 0⟩
  let idx : V → Fin I.card := fun x =>
    if h : x ∈ I then I.equivFin ⟨x,h⟩ else ⟨0,hn⟩
  let pts : Fin I.card → V := fun i => (I.equivFin.symm i).val
  have hi (x : V) (hx : x ∈ I) : pts (idx x) = x := by simp [idx,hx,pts]
  have ok (i : Fin I.card) : pts i ∈ X ∧ pts i ∈ Z := by
    obtain ⟨τ,hτ,j,hj⟩ := vertex_source (c:=v) (I.equivFin.symm i).property
    change corners τ j = pts i at hj
    rw [← hj]
    exact ⟨hv τ hτ _, hvz τ hτ j⟩
  choose z hz hz' using fun i => unit_lift sm.1 (ok i).1
  have sel : ∀ x : V, ∃ i : Fin m, x ∈ X → dist (u i) x < r := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨i,h⟩ := hcover x hx
      exact ⟨i,fun _ => h⟩
    · exact ⟨i0,fun h => (hx h).elim⟩
  choose label hlabel using sel
  let a := u ∘ label
  let h := label ∘ pts
  let tuple := fun τ : Δ n (2*k) => idx ∘ corners τ
  let w := Finsupp.mapDomain tuple v
  refine ⟨I.card,z,h,w,hn,?_,?_,?_,?_,closed_even hk v hcyv idx,?_⟩
  · exact fun i => ⟨hz i, by rw [hz']; exact (ok i).1⟩
  · exact hZ _ z fun i => ⟨hz i, by rw [hz']; exact (ok i).2⟩
  · intro i
    rw [hz']
    exact hlabel _ (ok i).1
  · intro t ht i j
    obtain ⟨τ,hτ,rfl⟩ := from_source (x:=v) (f:=tuple) ht
    simp only [hz', tuple, Function.comp_apply, hi _ (in_verts hτ _)]
    exact lt_of_lt_of_le (hf τ hτ _ _) (min_le_left _ _)
  · obtain ⟨q,he⟩ := hq v hv hs hcyv
    refine ⟨q, fun hq0 => hne (by rw [←he,hq0]; simp), ?_⟩
    let interp := fun t : Fin (2*k+1) → Fin I.card => D (h ∘ t)
    have hfr : Fine r v := fun σ hσ i j => lt_of_lt_of_le (hf σ hσ i j) (min_le_right _ _)
    have eq : Finsupp.mapDomain interp w = Finsupp.mapDomain (move R a 1 (2*k)) v := by
      unfold w
      rw [← Finsupp.mapDomain_comp]
      apply Finsupp.mapDomain_congr
      intro τ hτ
      have pt (i) : pts (idx (corners τ i)) = corners τ i :=
        hi _ (in_verts (Finsupp.mem_support_iff.mp hτ) i)
      ext t : 1
      change D (h ∘ tuple τ) t = _
      rw [hD]
      simp only [move, ContinuousMap.coe_mk, sub_self,zero_smul,zero_add,one_smul,
        tuple, h,a,Function.comp_apply,pt]
    refine (grouped w interp η).symm.trans ?_
    rw [eq, period_move hv hs hcyv (hη.1 1).continuous hq hr hfr hR hrx hball (a:=a) hlabel, he]

theorem finite_obstruction_of_fine : FineWitness →
    OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H1 :=
  fun hw => finite_obstruction_of_cycle (samples_of_fine hw)

end LeafBridge

#print axioms LeafBridge.samples_of_fine
#print axioms LeafBridge.finite_obstruction_of_fine
