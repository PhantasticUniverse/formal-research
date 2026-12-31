import Assemble

/-! Face-compatible transport of the rational chains used by the Hodge statement. -/
noncomputable section
namespace LeafBridge
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators
variable {n j l : ℕ}
abbrev Δ (n j : ℕ) := Simplex j (HSpace n)
def corners (σ : Δ n j) : Fin (j+1) → HSpace n :=
  fun i => σ (_root_.stdSimplex.vertex i)

theorem corners_face (σ : Δ n (j+1)) (i : Fin (j+2)) :
    corners (simplexFace σ i) = corners σ ∘ i.succAbove := by
  funext t
  change σ (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex t)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

theorem from_source {A B : Type} {f : A → B} {x : A →₀ ℚ} {b : B}
    (hb : Finsupp.mapDomain f x b ≠ 0) :
    ∃ a, x a ≠ 0 ∧ f a = b := by
  by_contra! hn
  apply hb
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun a ha =>
    Finsupp.single_eq_of_ne (hn a (Finsupp.mem_support_iff.mp ha)).symm

theorem push_cycle {d : ℕ} (c : Chain d (HSpace n)) (hc : IsCycle c)
    (f : ∀ k, Δ n k → Δ n k)
    (hf : ∀ k (σ : Δ n (k+1)) i, simplexFace (f _ σ) i = f _ (simplexFace σ i)) :
    IsCycle (Finsupp.mapDomain (f d) c) := by
  cases d with
  | zero => trivial
  | succ k =>
    change boundary k c = 0 at hc
    change boundary k _ = 0
    have eq : ∀ x : Chain (k+1) (HSpace n),
        boundary k (Finsupp.mapDomain (f (k+1)) x) =
        Finsupp.mapDomain (f k) (boundary k x) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [Finsupp.mapDomain_add, map_add, hx, hy]
      | single σ r =>
        rw [Finsupp.mapDomain_single]
        simp only [boundary, Finsupp.linearCombination_single,
          ← Finsupp.lmapDomain_apply ℚ ℚ, map_smul, map_sum]
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hf]
    rw [eq, hc, Finsupp.mapDomain_zero]

theorem closed_vertices (c : Chain (j+1) (HSpace n)) (hc : IsCycle c)
    (idx : HSpace n → Fin l) (A : (Fin (j+1) → Fin l) → ℚ) :
    (∑ v, (Finsupp.mapDomain (fun σ => idx ∘ corners σ) c) v *
      ∑ i : Fin (j+2), (-1:ℚ)^i.val * A (v ∘ i.succAbove)) = 0 := by
  let B (σ : Δ n j) := A (idx ∘ corners σ)
  let g (v : Fin (j+2) → Fin l) (r : ℚ) :=
    r * ∑ i : Fin (j+2), (-1:ℚ)^i.val * A (v ∘ i.succAbove)
  rw [← Finsupp.sum_fintype _ g (by simp [g])]
  rw [Finsupp.sum_mapDomain_index (by simp [g]) (by intros; simp [g, add_mul])]
  have eq : ∀ x : Chain (j+1) (HSpace n),
      (x.sum fun σ r => g (idx ∘ corners σ) r) =
        Finsupp.linearCombination ℚ B (boundary j x) := by
    intro x
    rw [boundary, Finsupp.linearCombination_apply ℚ x, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_smul, map_sum, Finsupp.linearCombination_single, smul_eq_mul,
      B, corners_face, Function.comp_assoc, g]
  change boundary j c = 0 at hc
  rw [eq, hc, map_zero]

theorem grouped {A : Type} [Fintype A] (c : A →₀ ℚ) (D : A → Δ n j)
    (η : AmbientForm (HSpace n) j) :
    (period η (Finsupp.mapDomain D c)).re =
      ∑ i, (c i : ℝ) * (simplexPeriod η (D i)).re := by
  rw [period, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
    Finsupp.sum_fintype _ _ (by simp), Complex.re_sum]
  simp [Complex.mul_re]

end LeafBridge
