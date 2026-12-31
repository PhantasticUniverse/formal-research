-- Derived from lefttosolve2/open-math-agents, Apache-2.0. See NOTICE.
-- Local replay. Imports, file boundaries and names adapted as listed in README.md.
import Reductions
/-!
# From average absolute volume to uniform control on a large subsample

The argument works on the whole space of linear forms on the rows.
At each step take an almost extremal vector for one nonzero coordinate
and pass to the kernel of that coordinate. The resulting common majorant
has total mass at most 3^a - 1. We make no attempt to optimize constants.

Delete the exceptional coordinates once. Each row of a determinant,
with all other rows fixed, is now controlled by its empirical mean.
Averaging in successive rows proves a bound independent of sample size.
-/

namespace SampleVolume

open Finset Module
open scoped Classical Matrix

private noncomputable def mass {l : ℕ} (v : Fin l → ℂ) : ℝ := ∑ j, ‖v j‖

private lemma point_le {l : ℕ} (v : Fin l → ℂ) (j : Fin l) :
    ‖v j‖ ≤ mass v :=
  Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ j)

private lemma choosePivot {l : ℕ} (V : Submodule ℂ (Fin l → ℂ))
    (v : Fin l → ℂ) (hv : v ∈ V) (j : Fin l) (hj : v j ≠ 0) :
    ∃ u ∈ V, u j ≠ 0 ∧
      ∀ x ∈ V, ‖x j / u j‖ * mass u ≤ 2 * mass x := by
  let R := {r : ℝ | ∃ x ∈ V, 0 < mass x ∧ r = ‖x j‖ / mass x}
  have bounded : BddAbove R := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,hp,rfl⟩
    exact (div_le_one hp).2 (point_le _ _)
  have jpos := norm_pos_iff.mpr hj
  have hp := jpos.trans_le (point_le v j)
  have mem : ‖v j‖ / mass v ∈ R := ⟨_,hv,hp,rfl⟩
  have pos : 0 < sSup R := (div_pos jpos hp).trans_le (le_csSup bounded mem)
  obtain ⟨r,⟨u,hu,pu,rfl⟩,h⟩ := exists_lt_of_lt_csSup
    (show R.Nonempty from ⟨_,mem⟩) (show sSup R / 2 < sSup R by linarith)
  have uj : u j ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_div] at h
    linarith
  refine ⟨u,hu,uj,fun x hx => ?_⟩
  by_cases e : x j = 0
  · rw [e,zero_div,norm_zero,zero_mul]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (point_le x j))
  have px := (norm_pos_iff.mpr e).trans_le (point_le x j)
  have m : ‖x j‖ / mass x ≤ sSup R :=
    le_csSup bounded (show ‖x j‖ / mass x ∈ R from ⟨_,hx,px,rfl⟩)
  have q : ‖x j‖ / mass x ≤ 2 * ‖u j‖ / mass u := by
    rw [mul_div_assoc]; linarith
  have a := (div_le_div_iff₀ px pu).mp q
  rw [norm_div,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr uj)]
  exact a.trans_eq (by ring)

set_option maxHeartbeats 800000 in
private lemma dominate {l : ℕ} (d : ℕ) (V : Submodule ℂ (Fin l → ℂ))
    (hd : finrank ℂ V ≤ d) :
    ∃ w : Fin l → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 3^d - 1 ∧
      ∀ x ∈ V, ∀ i, ‖x i‖ ≤ w i * mass x := by
  induction d generalizing V with
  | zero =>
    have eq : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    subst V
    exact ⟨0,by simp,by simp,by simp⟩
  | succ d ih =>
    by_cases all : ∀ x ∈ V, ∀ i, x i = 0
    · have h : (1:ℝ) ≤ 3^(d+1) := one_le_pow₀ (by norm_num)
      exact ⟨0,by simp,by simpa using sub_nonneg.mpr h,fun x hx i => by simp [all x hx i]⟩
    push Not at all
    obtain ⟨v,hv,j,hj⟩ := all
    obtain ⟨u,hu,nz,bound⟩ := choosePivot V v hv j hj
    let U := V ⊓ LinearMap.ker (LinearMap.proj j)
    have lt : U < V := by
      refine lt_of_le_not_ge inf_le_left (fun bad => nz ?_)
      exact LinearMap.mem_ker.mp (bad hu).2
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    obtain ⟨w,hw,hw',maj⟩ := ih U (by omega)
    have pos := (norm_pos_iff.mpr nz).trans_le (point_le u j)
    refine ⟨fun i => 3*w i + 2*‖u i‖ / mass u,fun i =>
      add_nonneg (mul_nonneg (by norm_num) (hw i)) (by positivity),?_,?_⟩
    · rw [sum_add_distrib,← sum_div,← mul_sum,← mul_sum,pow_succ]
      change 3 * ∑ i, w i + 2 * mass u / mass u ≤ _
      rw [mul_div_cancel_right₀ _ pos.ne']
      linarith
    intro x hx i
    let c := x j / u j
    let y := x - c • u
    have hy : y ∈ U := by
      refine ⟨V.sub_mem hx (V.smul_mem c hu),LinearMap.mem_ker.mpr ?_⟩
      change x j - x j / u j * u j = 0
      rw [div_mul_cancel₀ _ nz,sub_self]
    have hc : ‖c‖ * mass u ≤ 2 * mass x := bound x hx
    have hm : mass y ≤ 3 * mass x := by
      calc
        mass y ≤ ∑ t, (‖x t‖ + ‖c‖ * ‖u t‖) := by
          refine sum_le_sum fun t _ => ?_
          change ‖x t - c • u t‖ ≤ _
          simpa only [norm_smul] using norm_sub_le (x t) (c • u t)
        _ = mass x + ‖c‖ * mass u := by rw [sum_add_distrib,← mul_sum]; rfl
        _ ≤ _ := by linarith
    have aux : ‖c‖ * ‖u i‖ ≤ 2 * ‖u i‖ / mass u * mass x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (u i))]
    have xeq : x i = y i + c • u i := (sub_add_cancel _ _).symm
    calc
      ‖x i‖ ≤ ‖y i‖ + ‖c‖ * ‖u i‖ := by rw [xeq]; simpa only [norm_smul] using norm_add_le (y i) (c • u i)
      _ ≤ _ := by nlinarith only [maj y hy i,mul_le_mul_of_nonneg_left hm (hw i),aux]


private lemma retain {a l : ℕ} (u : Fin l → Fin a → ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ S : Finset (Fin l), (((Sᶜ).card : ℕ) : ℝ) ≤ ρ * l ∧
      ∀ i ∈ S, ∀ f : Dual ℂ (Fin a → ℂ),
        l * ‖f (u i)‖ ≤ (3^a / ρ) * ∑ j, ‖f (u j)‖ := by
  let F : Dual ℂ (Fin a → ℂ) →ₗ[ℂ] (Fin l → ℂ) :=
    { toFun := fun f i => f (u i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have dim : finrank ℂ (LinearMap.range F) ≤ a := by
    apply (LinearMap.finrank_range_le F).trans
    rw [Subspace.dual_finrank_eq]
    simp
  obtain ⟨w,hw,hb,h⟩ := dominate a _ dim
  let S := univ.filter (fun i => (l:ℝ) * w i ≤ 3^a / ρ)
  refine ⟨S,?_,?_⟩
  · have hh : (((Sᶜ).card : ℕ) : ℝ) * (3^a / ρ) ≤ (l:ℝ) * 3^a := by
      calc
        _ = ∑ _i ∈ Sᶜ, (3^a / ρ) := by simp
        _ ≤ ∑ i ∈ Sᶜ, (l:ℝ) * w i := by
          refine sum_le_sum fun i hi => ?_
          exact le_of_not_ge (fun b => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ i,b⟩))
        _ ≤ ∑ i, (l:ℝ) * w i :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (by positivity) (hw i))
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ hρ] at hh
    exact le_of_mul_le_mul_right (hh.trans_eq (show (l:ℝ) * 3^a * ρ = (ρ * l) * 3^a by ring))
      (show (0:ℝ) < 3^a by positivity)
  intro i hi f
  have hx := h (F f) ⟨_,rfl⟩ i
  change (l:ℝ) * ‖F f i‖ ≤ (3^a / ρ) * mass (F f)
  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg l)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 ((norm_nonneg _).trans (point_le _ i))

private noncomputable def volume {a l : ℕ} (u : Fin l → Fin a → ℂ) (f : Fin a → Fin l) :=
  ‖(Matrix.of fun i j => u (f i) j).det‖

private lemma linearRow {a l : ℕ} (u : Fin l → Fin a → ℂ) (f : Fin a → Fin l) (i : Fin a) :
    ∃ h : Dual ℂ (Fin a → ℂ), ∀ j, ‖h (u j)‖ = volume u (Function.update f i j) := by
  let A := Matrix.of fun i k => u (f i) k
  refine ⟨(LinearMap.proj i).comp (Matrix.cramer Aᵀ),fun j => ?_⟩
  change ‖Aᵀ.cramer (u j) i‖ = _
  rw [Matrix.cramer_transpose_apply]
  unfold volume
  congr 2
  ext x y
  by_cases he : x = i
  · subst x; simp
  · simp [A,he,Matrix.updateRow_ne]


private def rotate {a l : ℕ} (i : Fin a) :
    (Fin a → Fin l) × Fin l ≃ (Fin a → Fin l) × Fin l where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv := by rintro ⟨g,j⟩; simp
  right_inv := by rintro ⟨g,j⟩; simp

private lemma replaceSum {a l : ℕ} (V : (Fin a → Fin l) → ℝ) (i : Fin a) :
    (∑ g, ∑ j, V (Function.update g i j)) = (l:ℝ) * ∑ g, V g := by
  have h := (rotate (l := l) i).sum_comp (fun z => V z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa [rotate,mul_sum] using h

private lemma iterate {a l : ℕ} (hl : 0 < l) (C : ℝ) (hc : 0 ≤ C)
    (V : (Fin a → Fin l) → ℝ) (f : Fin a → Fin l)
    (h : ∀ g i, (l:ℝ) * V (Function.update g i (f i)) ≤ C * ∑ j, V (Function.update g i j)) :
    (l:ℝ)^a * V f ≤ C^a * ∑ g, V g := by
  let F (K : Finset (Fin a)) (g : Fin a → Fin l) (i : Fin a) := if i ∈ K then f i else g i
  suffices aux : ∀ K : Finset (Fin a), (∑ g, V (F K g)) ≤ C^K.card * ∑ g, V g by
    simpa [F,Fintype.card_fun] using aux univ
  intro K
  induction K using Finset.induction_on with
  | empty => simp [F]
  | @insert i K hi ih =>
    have one : ∀ g, (l:ℝ) * V (F (insert i K) g) ≤
        C * ∑ j, V (F K (Function.update g i j)) := by
      intro g
      have e : F (insert i K) g = Function.update (F K g) i (f i) := by
        funext r
        by_cases hr : r = i
        · subst r; simp [F]
        · simp [F,hr]
      have e' : ∀ j, F K (Function.update g i j) = Function.update (F K g) i j := by
        intro j
        funext r
        by_cases hr : r = i
        · subst r; simp [F,hi]
        · simp [F,hr]
      simp_rw [e,e']
      exact h _ _
    have b := Finset.sum_le_sum (s := univ) (fun g _ => one g)
    rw [← mul_sum,← mul_sum,replaceSum (fun g => V (F K g)),mul_left_comm C] at b
    have r := le_of_mul_le_mul_left b (Nat.cast_pos (α := ℝ) |>.mpr hl)
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact r.trans (mul_le_mul_of_nonneg_left ih hc)

end SampleVolume

open SampleVolume Finset Module
open scoped Classical Matrix

theorem LeafBridge.Prune : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro a ρ δ hρ hδ
  let C : ℝ := 3^a / ρ
  have hC : 0 < C := by unfold C; positivity
  refine ⟨δ / C^a, by positivity, ?_⟩
  intro l u hl small
  obtain ⟨S,hS,est⟩ := retain u ρ hρ
  refine ⟨S,hS,fun f hf => ?_⟩
  have h : ∀ g i, (l:ℝ) * volume u (Function.update g i (f i)) ≤
      C * ∑ j, volume u (Function.update g i j) := by
    intro g i
    obtain ⟨r,hr⟩ := linearRow u g i
    have e := est (f i) (hf i) r
    simp_rw [hr] at e
    exact e
  have bound := iterate hl C hC.le (volume u) f h
  have lt := bound.trans_lt (mul_lt_mul_of_pos_left small (pow_pos hC a))
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_pos hC a).ne',mul_comm δ] at lt
  exact lt_of_mul_lt_mul_left lt (by positivity)

#print axioms LeafBridge.Prune
