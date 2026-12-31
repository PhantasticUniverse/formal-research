import Reductions
import Finite

/-!
A sufficient condition for the average-minor hypothesis of @Zihanbubu's
reduction #420348. The geometric hypothesis CycleSamples is open.
The shared hypotheses below are from that reduction, Apache-2.0.
-/
namespace LeafBridge
open OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)
open scoped BigOperators Matrix Classical

/-- One rational closed witness per mesh, uniform in the choice of
polynomials and the rational retraction. This is an assumption. -/
def CycleSamples : Prop :=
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
  ∀ (R : C(V,V)) r, 0 < r →
    (∀ m : ℕ, ContDiff ℝ m R) → (∀ x ∈ X, R x = x) →
    (∀ x ∈ X, ∀ y, dist y x < 4*r → R y ∈ X) →
  ∀ (m : ℕ) (u : Fin m → V), (∀ i, u i ∈ X) →
    (∀ x ∈ X, ∃ i, dist (u i) x < r) →
  ∀ D : (Fin (2*k+1) → Fin m) → Simplex (2*k) V,
    (∀ v t, D v t = R (∑ i, t.val i • u (v i))) →
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (l : ℕ) (z : Fin l → (Fin (n+1) → ℂ)) (h : Fin l → Fin m)
      (w : (Fin (2*k+1) → Fin l) → ℚ),
      0 < l ∧ (∀ i, ‖z i‖ = 1 ∧ projPt (z i) ∈ X) ∧
      (∀ e a : ℕ, ∀ P : Fin a → MvPolynomial (Fin (n+1)) ℂ,
        (∀ j, (P j).IsHomogeneous e) →
        (Matrix.of fun i j => eval (z i) (P j)).rank ≤ C * (e+1)^s) ∧
      (∀ i, dist (u (h i)) (projPt (z i)) < r) ∧
      (∀ v, w v ≠ 0 → ∀ i j, dist (projPt (z (v i))) (projPt (z (v j))) < ε) ∧
      (∀ A : (Fin (2*k) → Fin l) → ℚ,
        (∑ v, w v * ∑ i : Fin (2*k+1), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) = 0) ∧
      ∃ q : ℚ, q ≠ 0 ∧
        (∑ v, (w v : ℝ) * (simplexPeriod η (D (h ∘ v))).re) = (q : ℝ)

/- Rank kills every minor. A finite cycle annihilates all the proposed
coboundaries, while its nonzero rational period survives every allowed L. -/
set_option maxHeartbeats 1600000 in
theorem robust_of_cycle : CycleSamples →
    OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro cyc n s k X V hk hks sm c hc hsm hcy hoff W η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD L hL
  obtain ⟨C, hC⟩ := cyc n s k X hk hks sm c hc hsm hcy hoff η hη hq hpos hy
    R r hr hR hrx hball m u hu hcover D hD
  refine ⟨C, ?_⟩
  intro e a large P hom ε hε
  obtain ⟨l,z,h,w,hl,hz,rank,near,small,closed,q,nq,nonzero⟩ := hC ε hε
  obtain ⟨ρ,hρ,all⟩ := exists_loss l
  refine ⟨ρ,hρ,?_⟩
  intro γ hγ
  refine ⟨l,z,h,hl,hz,avg_of_rank (fun i j => eval (z i) (P j)) hl
    (lt_of_le_of_lt (rank e a P hom) large) γ hγ,near,?_⟩
  intro S loss
  have hS := all S loss
  let idx : Fin l → ↥S := fun j => ⟨j, by rw [hS]; exact Finset.mem_univ _⟩
  rintro ⟨A,eq⟩
  have cut := closed (fun t => A (idx ∘ t))
  have tot : (∑ v, w v * L (simplexPeriod η (D (h ∘ v))).re) = 0 := by
    rw [← cut]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : w v = 0
    · simp [hv]
    · exact congrArg (w v * ·) (eq (idx ∘ v) (small v hv)).symm
  have hq' : L (q : ℝ) = q := by
    simpa [hL] using L.map_smul q (1 : ℝ)
  apply nq
  rw [← hq', ← nonzero, map_sum]
  rw [← tot]
  apply Finset.sum_congr rfl
  intro v _
  simpa [Rat.smul_def] using L.map_smul (w v) (simplexPeriod η (D (h ∘ v))).re
end LeafBridge
#print axioms LeafBridge.robust_of_cycle
