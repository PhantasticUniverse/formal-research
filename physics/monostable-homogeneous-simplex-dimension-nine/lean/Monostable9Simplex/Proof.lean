import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.List.TakeWhile
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of the physics problem monostable-homogeneous-simplex-dimension-nine:
Is there a monostable homogeneous simplex in dimension nine?
https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine
-/

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine

open scoped BigOperators

/-! ## Section 1: Problem Statement -/

/-- A nondegenerate $d$-simplex in $\mathbb{R}^d$ given by $d + 1$ affinely independent vertices. -/
abbrev Simplex (d : ℕ) :=
  { v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) // AffineIndependent ℝ v }

/-- The centroid (mean of the vertices) of a $d$-simplex. -/
noncomputable def centroid {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((d + 1 : ℝ)⁻¹) • ∑ i : Fin (d + 1), v i

/-- Facet $F_i$ (opposite vertex $v_i$) is stable if the orthogonal projection of the centroid
onto the affine hull of $\{v_j : j \ne i\}$ lies in the relative interior of $F_i$. -/
def IsStableFacet {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) : Prop :=
  ∃ t : Fin (d + 1) → ℝ,
    t i = 0 ∧
    (∀ j, j ≠ i → 0 < t j) ∧
    (∑ j, t j = 1) ∧
    ∀ j k, j ≠ i → k ≠ i →
      inner ℝ (centroid v - ∑ m, t m • v m) (v j - v k) = 0

/-- A $d$-simplex is monostable if exactly one of its $d + 1$ facets is stable. -/
def IsMonostable {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃! i : Fin (d + 1), IsStableFacet v i

/-! ## Section 2: Dual Barycentric Gradients & Stability Characterization -/

section Geometry

lemma dual_vecs_of_simplex {d : ℕ} (hd : 2 ≤ d) (s : Simplex d) :
    ∃ w : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∑ i, w i = 0) ∧
      (∀ i, w i ≠ 0) ∧
      Function.Injective w ∧
      (∀ i, ¬ IsStableFacet s.1 i →
        ∃ j, j ≠ i ∧ ‖w i‖ ^ 2 ≤ inner ℝ (w i) (w j) ∧ ‖w i‖ < ‖w j‖) := by
  set v := s.1
  have hv : AffineIndependent ℝ v := s.2
  have hlin : LinearIndependent ℝ (fun k : Fin d => v k.succ -ᵥ v 0) := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin (d + 1))).mp hv
    have hinj : Function.Injective (fun k : Fin d => (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (d + 1) // x ≠ 0})) := by
      intro a b hab
      exact Fin.succ_injective _ (congrArg Subtype.val hab)
    simpa [Function.comp_def] using
      h.comp (fun k : Fin d => (⟨k.succ, Fin.succ_ne_zero k⟩ : {x : Fin (d + 1) // x ≠ 0})) hinj
  have hlin' : LinearIndependent ℝ (fun k : Fin d => v k.succ - v 0) := by
    simpa [vsub_eq_sub] using hlin
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    basisOfLinearIndependentOfCardEqFinrank hlin' (by rw [finrank_euclideanSpace])
  have hb_apply : ∀ k : Fin d, b k = v k.succ - v 0 := by
    intro k
    simp [b]
  let toDual := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
  let wSucc : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun k => toDual.symm (b.coord k).toContinuousLinearMap
  have hwSucc_inner : ∀ k j : Fin d, inner ℝ (wSucc k) (v j.succ - v 0) = if k = j then 1 else 0 := by
    intro k j
    have h1 : inner ℝ (wSucc k) (b j) = (b.coord k) (b j) := by
      simp [wSucc, toDual]
    rw [← hb_apply j, h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hkj : j = k
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  let w : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases (- ∑ k : Fin d, wSucc k) wSucc
  have hw_sum : ∑ i : Fin (d + 1), w i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [w]
  have hw_inner0 : ∀ i j : Fin (d + 1),
      inner ℝ (w i) (v j - v 0) = (if i = j then 1 else 0) - (if i = 0 then 1 else 0) := by
    intro i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp
      · intro j'
        have hne0 : (0 : Fin (d + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp only [w, Fin.cases_zero, inner_neg_left, sum_inner, hne0, ↓reduceIte]
        have : ∑ k : Fin d, inner ℝ (wSucc k) (v j'.succ - v 0) = 1 := by
          simp [hwSucc_inner]
        linarith
    · intro i'
      refine Fin.cases ?_ ?_ j
      · simp [w]
      · intro j'
        simp only [w, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, sub_zero]
        rw [hwSucc_inner i' j']
        by_cases h : i' = j'
        · subst h; simp
        · have h' : i'.succ ≠ j'.succ := fun h0 => h (Fin.succ_injective _ h0)
          simp [h, h']
  have hw_inner : ∀ i j k : Fin (d + 1),
      inner ℝ (w i) (v j - v k) = (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
    intro i j k
    have hsub : v j - v k = (v j - v 0) - (v k - v 0) := by abel
    rw [hsub, inner_sub_right, hw_inner0 i j, hw_inner0 i k]
    ring
  have hw_ne_zero : ∀ i : Fin (d + 1), w i ≠ 0 := by
    intro i h0
    have hex : ∃ j : Fin (d + 1), j ≠ i := by
      by_cases hi : i = 0
      · exact ⟨⟨1, by omega⟩, by simp [hi, Fin.ext_iff]⟩
      · exact ⟨0, Ne.symm hi⟩
    rcases hex with ⟨j, hji⟩
    have h1 := hw_inner i i j
    rw [h0, inner_zero_left] at h1
    simp [Ne.symm hji] at h1
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    -- Since d + 1 ≥ 3, pick k ∉ {i, j}
    have hcard : (Finset.univ.erase i |>.erase j).Nonempty := by
      have hc : 0 < ((Finset.univ : Finset (Fin (d + 1))).erase i |>.erase j).card := by
        have h1 : ((Finset.univ : Finset (Fin (d + 1))).erase i).card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
          omega
        have h2 : j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem h2, h1]
        omega
      exact Finset.card_pos.mp hc
    rcases hcard with ⟨k, hk⟩
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have h1 := hw_inner i i k
    have h2 := hw_inner j i k
    rw [hij] at h1
    rw [h1] at h2
    simp [Ne.symm hki, Ne.symm hkj] at h2
    exact hne h2.symm
  have hw_sep : ∀ u : EuclideanSpace ℝ (Fin d), (∀ k : Fin d, inner ℝ (wSucc k) u = 0) → u = 0 := by
    intro u hu
    apply b.ext_elem
    intro k
    have h1 : inner ℝ (wSucc k) u = (b.coord k) u := by
      simp [wSucc, toDual]
    rw [← Module.Basis.coord_apply, ← h1, hu k, map_zero]
    simp
  have hstable : ∀ i : Fin (d + 1),
      (∀ j, j ≠ i → inner ℝ (w i) (w j) < ‖w i‖ ^ 2) → IsStableFacet v i := by
    intro i hlt
    have hni : 0 < ‖w i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw_ne_zero i))
    have hdpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    let t : Fin (d + 1) → ℝ := fun j => ((d + 1 : ℝ)⁻¹) * (1 - inner ℝ (w i) (w j) / ‖w i‖ ^ 2)
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simp only [t, real_inner_self_eq_norm_sq, div_self (ne_of_gt hni), sub_self, mul_zero]
    · intro j hji
      have hdiv : inner ℝ (w i) (w j) / ‖w i‖ ^ 2 < 1 := (div_lt_one hni).mpr (hlt j hji)
      exact mul_pos (inv_pos.mpr hdpos) (sub_pos.mpr hdiv)
    · have hsum_inner : ∑ j : Fin (d + 1), inner ℝ (w i) (w j) = 0 := by
        rw [← inner_sum, hw_sum, inner_zero_right]
      calc ∑ j : Fin (d + 1), t j
          = ((d + 1 : ℝ)⁻¹) * ∑ j : Fin (d + 1), (1 - inner ℝ (w i) (w j) / ‖w i‖ ^ 2) := by
              rw [← Finset.mul_sum]
        _ = ((d + 1 : ℝ)⁻¹) * ((∑ _j : Fin (d + 1), (1 : ℝ)) -
              (∑ j : Fin (d + 1), inner ℝ (w i) (w j)) / ‖w i‖ ^ 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = ((d + 1 : ℝ)⁻¹) * ((d + 1 : ℝ) - 0 / ‖w i‖ ^ 2) := by
              rw [hsum_inner]; simp
        _ = 1 := by field_simp; ring
    · -- Show centroid v - ∑ m, t m • v m = ((d + 1 : ℝ) * ‖w i‖ ^ 2)⁻¹ • w i
      have hdiff : centroid v - ∑ m : Fin (d + 1), t m • v m =
          (((d + 1 : ℝ) * ‖w i‖ ^ 2)⁻¹) • w i := by
        apply sub_eq_zero.mp
        apply hw_sep
        intro k
        rw [inner_sub_right, inner_sub_right, inner_smul_right]
        -- Compute inner (wSucc k) (centroid v - ∑ m, t m • v m)
        have hsum_c : ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) = 0 := by
          rw [Finset.sum_sub_distrib]
          have ht1 : ∑ m : Fin (d + 1), t m = 1 := by
            have hsum_inner : ∑ j : Fin (d + 1), inner ℝ (w i) (w j) = 0 := by
              rw [← inner_sum, hw_sum, inner_zero_right]
            calc ∑ j : Fin (d + 1), t j
                = ((d + 1 : ℝ)⁻¹) * ∑ j : Fin (d + 1), (1 - inner ℝ (w i) (w j) / ‖w i‖ ^ 2) := by
                    rw [← Finset.mul_sum]
              _ = ((d + 1 : ℝ)⁻¹) * ((∑ _j : Fin (d + 1), (1 : ℝ)) -
                    (∑ j : Fin (d + 1), inner ℝ (w i) (w j)) / ‖w i‖ ^ 2) := by
                    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
              _ = ((d + 1 : ℝ)⁻¹) * ((d + 1 : ℝ) - 0 / ‖w i‖ ^ 2) := by
                    rw [hsum_inner]; simp
              _ = 1 := by field_simp; ring
          rw [ht1]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
          rw [mul_inv_cancel₀ (ne_of_gt hdpos), sub_self]
        have hvec : centroid v - ∑ m : Fin (d + 1), t m • v m =
            ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • (v m - v 0) := by
          have hz : ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • v 0 = 0 := by
            rw [← Finset.sum_smul, hsum_c, zero_smul]
          calc centroid v - ∑ m : Fin (d + 1), t m • v m
              = ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • v m := by
                  simp only [centroid, Finset.smul_sum, ← Finset.sum_sub_distrib, sub_smul]
            _ = (∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • v m) -
                  ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • v 0 := by
                  rw [hz, sub_zero]
            _ = ∑ m : Fin (d + 1), (((d + 1 : ℝ)⁻¹) - t m) • (v m - v 0) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun m _ => (smul_sub _ _ _).symm
        rw [← inner_sub_right, hvec, inner_sum]
        have hterm : ∀ m : Fin (d + 1),
            inner ℝ (wSucc k) ((((d + 1 : ℝ)⁻¹) - t m) • (v m - v 0)) =
            if m = k.succ then (((d + 1 : ℝ)⁻¹) - t k.succ) else 0 := by
          intro m
          rw [inner_smul_right]
          have hm := hw_inner0 k.succ m
          simp only [w, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, sub_zero] at hm
          rw [hm]
          by_cases hmk : m = k.succ
          · subst hmk; simp
          · simp [hmk, Ne.symm hmk]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ k.succ]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hwk : wSucc k = w k.succ := rfl
        have hcomm : inner ℝ (w k.succ) (w i) = inner ℝ (w i) (w k.succ) := real_inner_comm _ _
        simp only [t, hwk, hcomm]
        field_simp
        ring
      intro j k hji hki
      rw [hdiff, inner_smul_left, hw_inner i j k]
      simp [Ne.symm hji, Ne.symm hki]
  refine ⟨w, hw_sum, hw_ne_zero, hw_inj, ?_⟩
  intro i hnot
  by_contra hnone
  push Not at hnone
  apply hnot
  apply hstable i
  intro j hji
  by_contra hge
  push Not at hge
  have hni_pos : 0 < ‖w i‖ := norm_pos_iff.mpr (hw_ne_zero i)
  have hcs : inner ℝ (w i) (w j) ≤ ‖w i‖ * ‖w j‖ := real_inner_le_norm (w i) (w j)
  have hle : ‖w i‖ ≤ ‖w j‖ := by
    nlinarith
  have hlt : ‖w i‖ < ‖w j‖ := by
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hsq : ‖w i - w j‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real]
        nlinarith
      have hzero : ‖w i - w j‖ = 0 := by nlinarith [norm_nonneg (w i - w j)]
      have heq_vec : w i = w j := sub_eq_zero.mp (norm_eq_zero.mp hzero)
      exact hji (hw_inj heq_vec).symm
  exact not_lt_of_ge (hnone j hji hge) hlt

end Geometry

/-! ## Section 3: Exact-Integer Bareiss SPD Soundness -/

section Bareiss

def getEntry (m : List (List Int)) (i j : Nat) : Int :=
  (m.getD i []).getD j 0

def isSym (n : ℕ) (m : List (List Int)) : Prop :=
  m.length = n ∧ ∀ i < n, (m.getD i []).length = n ∧ ∀ j < n, getEntry m i j = getEntry m j i

def quadForm (n : ℕ) (m : List (List Int)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (getEntry m i.val j.val : ℝ) * x i * x j

def bareissCols (prev piv rik : Int) : List Int → List Int → Option (List Int)
  | [], [] => some []
  | aij :: cs, r0j :: r0s =>
    let num := aij * piv - rik * r0j
    if num % prev == 0 then
      match bareissCols prev piv rik cs r0s with
      | none => none
      | some rest => some ((num / prev) :: rest)
    else none
  | _, _ => none

def bareissRows (prev piv : Int) (r0 : List Int) : List (List Int) → Option (List (List Int))
  | [] => some []
  | ri :: rs =>
    match ri with
    | [] => none
    | rik :: ri_tail =>
      match bareissCols prev piv rik ri_tail r0, bareissRows prev piv r0 rs with
      | some newRow, some restRows => some (newRow :: restRows)
      | _, _ => none

def bareissStep (prev : Int) (m : List (List Int)) : Option (Int × List (List Int)) :=
  match m with
  | [] => some (prev, [])
  | row0 :: rest =>
    match row0 with
    | [] => none
    | piv :: r0 =>
      if piv ≤ 0 then none
      else
        match bareissRows prev piv r0 rest with
        | none => none
        | some m' => some (piv, m')

def bareissSPD : ℕ → Int → List (List Int) → Bool
  | 0, _, _ => true
  | k + 1, prev, m =>
    match bareissStep prev m with
    | none => false
    | some (piv, m') => bareissSPD k piv m'

lemma bareissCols_spec {prev piv rik : Int} {cs r0s out : List Int}
    (h : bareissCols prev piv rik cs r0s = some out) :
    out.length = cs.length ∧ cs.length = r0s.length ∧
    ∀ j < cs.length, prev * out.getD j 0 = cs.getD j 0 * piv - rik * r0s.getD j 0 := by
  induction cs generalizing r0s out with
  | nil =>
    cases r0s with
    | nil =>
      simp only [bareissCols, Option.some.injEq] at h
      subst h; simp
    | cons _ _ => simp [bareissCols] at h
  | cons aij cs' ih =>
    cases r0s with
    | nil => simp [bareissCols] at h
    | cons r0j r0s' =>
      simp only [bareissCols] at h
      split at h
      · rename_i hmod
        cases hrec : bareissCols prev piv rik cs' r0s' with
        | none => simp [hrec] at h
        | some rest =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          rcases ih hrec with ⟨hl1, hl2, hspec⟩
          refine ⟨by simp [hl1], by simp [hl2], ?_⟩
          intro j hj
          cases j with
          | zero =>
            simp only [List.getD_cons_zero]
            have hmod0 : (aij * piv - rik * r0j) % prev = 0 := by simpa using hmod
            exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod0)
          | succ j' =>
            simp only [List.getD_cons_succ]
            exact hspec j' (Nat.lt_of_succ_lt_succ hj)
      · simp at h

lemma bareissRows_spec {prev piv : Int} {r0 : List Int} {rs out : List (List Int)}
    (h : bareissRows prev piv r0 rs = some out) :
    out.length = rs.length ∧
    ∀ i < rs.length,
      (out.getD i []).length = r0.length ∧
      (rs.getD i []).length = r0.length + 1 ∧
      ∀ j < r0.length,
        prev * getEntry out i j =
          getEntry rs i (j + 1) * piv - getEntry rs i 0 * r0.getD j 0 := by
  induction rs generalizing out with
  | nil =>
    simp only [bareissRows, Option.some.injEq] at h
    subst h; simp
  | cons ri rs' ih =>
    cases ri with
    | nil => simp [bareissRows] at h
    | cons rik ri_tail =>
      simp only [bareissRows] at h
      cases hc : bareissCols prev piv rik ri_tail r0 with
      | none => simp [hc] at h
      | some newRow =>
        cases hr : bareissRows prev piv r0 rs' with
        | none => simp [hc, hr] at h
        | some restRows =>
          simp only [hc, hr, Option.some.injEq] at h
          subst h
          rcases bareissCols_spec hc with ⟨hcl1, hcl2, hcspec⟩
          rcases ih hr with ⟨hrl, hrspec⟩
          refine ⟨by simp [hrl], ?_⟩
          intro i hi
          cases i with
          | zero =>
            refine ⟨by simp [hcl1, hcl2], by simp [hcl2], ?_⟩
            intro j hj
            simp only [getEntry, List.getD_cons_zero, List.getD_cons_succ]
            exact hcspec j (hcl2.symm ▸ hj)
          | succ i' =>
            rcases hrspec i' (Nat.lt_of_succ_lt_succ hi) with ⟨h1, h2, h3⟩
            refine ⟨by simpa using h1, by simpa using h2, ?_⟩
            intro j hj
            simpa [getEntry] using h3 j hj

lemma bareissStep_sound {n : ℕ} {prev piv : Int} {m m' : List (List Int)}
    (hsym : isSym (n + 1) m)
    (hstep : bareissStep prev m = some (piv, m')) :
    0 < piv ∧
    (0 < prev → isSym n m') ∧
    piv = getEntry m 0 0 ∧
    ∀ i < n, ∀ j < n,
      prev * getEntry m' i j =
        getEntry m (i + 1) (j + 1) * piv - getEntry m (i + 1) 0 * getEntry m 0 (j + 1) := by
  rcases hsym with ⟨hlen, hrow⟩
  cases m with
  | nil => simp at hlen
  | cons row0 rest =>
    have hrow0_len : row0.length = n + 1 := by
      simpa using (hrow 0 (Nat.zero_lt_succ n)).1
    cases row0 with
    | nil => simp at hrow0_len
    | cons a00 r0 =>
      simp only [bareissStep] at hstep
      split at hstep
      · simp at hstep
      · rename_i hpiv_gt
        have ha00_pos : 0 < a00 := lt_of_not_ge hpiv_gt
        cases hbr : bareissRows prev a00 r0 rest with
        | none => simp [hbr] at hstep
        | some mm =>
          simp only [hbr, Option.some.injEq, Prod.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          rcases bareissRows_spec hbr with ⟨hmlen, hmspec⟩
          have hrest_len : rest.length = n := by simpa using hlen
          have hr0_len : r0.length = n := by simpa using hrow0_len
          have hrel : ∀ i < n, ∀ j < n,
              prev * getEntry mm i j =
                getEntry ((a00 :: r0) :: rest) (i + 1) (j + 1) * a00 -
                getEntry ((a00 :: r0) :: rest) (i + 1) 0 * getEntry ((a00 :: r0) :: rest) 0 (j + 1) := by
            intro i hi j hj
            have h1 := (hmspec i (hrest_len.symm ▸ hi)).2.2 j (hr0_len.symm ▸ hj)
            simpa [getEntry] using h1
          refine ⟨ha00_pos, ?_, by simp [getEntry], hrel⟩
          intro hprev_pos
          refine ⟨by rw [hmlen, hrest_len], ?_⟩
          intro i hi
          refine ⟨by rw [(hmspec i (hrest_len.symm ▸ hi)).1, hr0_len], ?_⟩
          intro j hj
          have h1 := hrel i hi j hj
          have h2 := hrel j hj i hi
          have hs1 : getEntry ((a00 :: r0) :: rest) (i + 1) (j + 1) =
                     getEntry ((a00 :: r0) :: rest) (j + 1) (i + 1) :=
            (hrow (i + 1) (Nat.succ_lt_succ hi)).2 (j + 1) (Nat.succ_lt_succ hj)
          have hs2 : getEntry ((a00 :: r0) :: rest) (i + 1) 0 =
                     getEntry ((a00 :: r0) :: rest) 0 (i + 1) :=
            (hrow (i + 1) (Nat.succ_lt_succ hi)).2 0 (Nat.zero_lt_succ n)
          have hs3 : getEntry ((a00 :: r0) :: rest) (j + 1) 0 =
                     getEntry ((a00 :: r0) :: rest) 0 (j + 1) :=
            (hrow (j + 1) (Nat.succ_lt_succ hj)).2 0 (Nat.zero_lt_succ n)
          have heq : prev * getEntry mm i j = prev * getEntry mm j i := by
            rw [h1, h2, hs1, hs2, hs3]; ring
          exact mul_left_cancel₀ (ne_of_gt hprev_pos) heq

lemma quadForm_schur {n : ℕ} {prev piv : Int} {m m' : List (List Int)}
    (hsym : isSym (n + 1) m)
    (hpiv : piv = getEntry m 0 0)
    (hrel : ∀ i < n, ∀ j < n,
      prev * getEntry m' i j =
        getEntry m (i + 1) (j + 1) * piv - getEntry m (i + 1) 0 * getEntry m 0 (j + 1))
    (x : Fin (n + 1) → ℝ) :
    (piv : ℝ) * quadForm (n + 1) m x =
      ((piv : ℝ) * x 0 + ∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 +
      (prev : ℝ) * quadForm n m' (fun j => x j.succ) := by
  have hsym_i0 : ∀ i : Fin n, (getEntry m (i.val + 1) 0 : ℝ) = (getEntry m 0 (i.val + 1) : ℝ) := by
    intro i
    exact_mod_cast (hsym.2 (i.val + 1) (Nat.succ_lt_succ i.isLt)).2 0 (Nat.zero_lt_succ n)
  have hrelR : ∀ i j : Fin n,
      (prev : ℝ) * (getEntry m' i.val j.val : ℝ) =
        (getEntry m (i.val + 1) (j.val + 1) : ℝ) * (piv : ℝ) -
        (getEntry m 0 (i.val + 1) : ℝ) * (getEntry m 0 (j.val + 1) : ℝ) := by
    intro i j
    have h := hrel i.val i.isLt j.val j.isLt
    have hR : (prev : ℝ) * (getEntry m' i.val j.val : ℝ) =
        (getEntry m (i.val + 1) (j.val + 1) : ℝ) * (piv : ℝ) -
        (getEntry m (i.val + 1) 0 : ℝ) * (getEntry m 0 (j.val + 1) : ℝ) := by
      exact_mod_cast h
    rw [hsym_i0 i] at hR
    exact hR
  -- Expand LHS by splitting Fin (n + 1) into 0 and succ
  have hlhs : quadForm (n + 1) m x =
      (piv : ℝ) * x 0 * x 0 +
      2 * x 0 * (∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ) +
      ∑ i : Fin n, ∑ j : Fin n, (getEntry m (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ := by
    unfold quadForm
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    simp only [Fin.val_zero, Fin.val_succ, ← hpiv]
    have hcross : ∑ i : Fin n, (getEntry m (i.val + 1) 0 : ℝ) * x i.succ * x 0 =
                  x 0 * ∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsym_i0 i]; ring
    have hcross0 : ∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x 0 * x j.succ =
                   x 0 * ∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcross, hcross0]
    ring
  -- Expand (∑ j, a_j)^2 as double sum
  have hsq : (∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n,
        (getEntry m 0 (i.val + 1) : ℝ) * (getEntry m 0 (j.val + 1) : ℝ) * x i.succ * x j.succ := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Expand prev * quadForm n m'
  have hprev_qf : (prev : ℝ) * quadForm n m' (fun j => x j.succ) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((getEntry m (i.val + 1) (j.val + 1) : ℝ) * (piv : ℝ) -
         (getEntry m 0 (i.val + 1) : ℝ) * (getEntry m 0 (j.val + 1) : ℝ)) * x i.succ * x j.succ := by
    unfold quadForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hrelR i j
    calc (prev : ℝ) * ((getEntry m' i.val j.val : ℝ) * x i.succ * x j.succ)
        = ((prev : ℝ) * (getEntry m' i.val j.val : ℝ)) * x i.succ * x j.succ := by ring
      _ = _ := by rw [this]
  rw [hlhs, hprev_qf]
  have hcomb :
      (∑ i : Fin n, ∑ j : Fin n,
        (getEntry m 0 (i.val + 1) : ℝ) * (getEntry m 0 (j.val + 1) : ℝ) * x i.succ * x j.succ) +
      (∑ i : Fin n, ∑ j : Fin n,
        ((getEntry m (i.val + 1) (j.val + 1) : ℝ) * (piv : ℝ) -
         (getEntry m 0 (i.val + 1) : ℝ) * (getEntry m 0 (j.val + 1) : ℝ)) * x i.succ * x j.succ) =
      (piv : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (getEntry m (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  set S := ∑ j : Fin n, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ
  have hsq' : ((piv : ℝ) * x 0 + S) ^ 2 =
      (piv : ℝ) ^ 2 * x 0 ^ 2 + 2 * (piv : ℝ) * x 0 * S + S ^ 2 := by ring
  rw [hsq', add_assoc, hsq, add_assoc, hcomb]
  ring

lemma bareissSPD_sound : ∀ (n : ℕ) (prev : Int) (m : List (List Int)),
    0 < prev → isSym n m → bareissSPD n prev m = true →
    ∀ x : Fin n → ℝ, 0 ≤ quadForm n m x ∧ (quadForm n m x = 0 → x = 0) := by
  intro n
  induction n with
  | zero =>
    intro prev m _ _ _ x
    refine ⟨by simp [quadForm], fun _ => Subsingleton.elim x 0⟩
  | succ k ih =>
    intro prev m hprev hsym hspd x
    simp only [bareissSPD] at hspd
    cases hst : bareissStep prev m with
    | none => simp [hst] at hspd
    | some pm =>
      rcases pm with ⟨piv, m'⟩
      simp only [hst] at hspd
      rcases bareissStep_sound hsym hst with ⟨hpiv, hsym', hpiv_eq, hrel⟩
      have hsym_m' : isSym k m' := hsym' hprev
      have hih := ih piv m' hpiv hsym_m' hspd (fun j => x j.succ)
      have hschur := quadForm_schur hsym hpiv_eq hrel x
      have hpivR : (0 : ℝ) < (piv : ℝ) := by exact_mod_cast hpiv
      have hprevR : (0 : ℝ) < (prev : ℝ) := by exact_mod_cast hprev
      have hnonneg : 0 ≤ quadForm (k + 1) m x := by
        have h1 : 0 ≤ (piv : ℝ) * quadForm (k + 1) m x := by
          rw [hschur]
          nlinarith [sq_nonneg ((piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ), hih.1]
        nlinarith
      refine ⟨hnonneg, ?_⟩
      intro hzero
      have hrhs0 : ((piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 +
          (prev : ℝ) * quadForm k m' (fun j => x j.succ) = 0 := by
        rw [← hschur, hzero, mul_zero]
      have hsq0 : ((piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ), hih.1]
      have hqf0 : quadForm k m' (fun j => x j.succ) = 0 := by
        nlinarith [sq_nonneg ((piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ), hih.1]
      have hx_tail : (fun j : Fin k => x j.succ) = 0 := hih.2 hqf0
      have hx_succ : ∀ j : Fin k, x j.succ = 0 := fun j => congrFun hx_tail j
      have hx0 : x 0 = 0 := by
        have hlin0 : (piv : ℝ) * x 0 + ∑ j : Fin k, (getEntry m 0 (j.val + 1) : ℝ) * x j.succ = 0 :=
          sq_eq_zero_iff.mp hsq0
        simp [hx_succ] at hlin0
        exact hlin0.resolve_left (ne_of_gt hpiv)
      funext i
      exact Fin.cases hx0 hx_succ i

end Bareiss


/-! ## Section 4: Rooted Tree Canonicalization -/

inductive RTree : Type
  | mk (ch : List RTree) : RTree

mutual
def RTree.decEq : (a b : RTree) → Decidable (a = b)
  | .mk c1, .mk c2 =>
    match RTree.decEqList c1 c2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)

def RTree.decEqList : (a b : List RTree) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match RTree.decEq x y, RTree.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro h; cases h; exact h2 rfl)
end

instance : DecidableEq RTree := RTree.decEq

abbrev TL : RTree := .mk []
abbrev TN (ch : List RTree) : RTree := .mk ch

def RTree.size : RTree → ℕ
  | .mk ch => 1 + (ch.map RTree.size).sum

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t; simp [RTree.size]

/- DFS preorder parent indices (for a tree of size n, returns length n - 1 list of parent indices).
Pure mutual structural recursion so it reduces directly in `decide`. -/
mutual
def RTree.parentsListAux : RTree → ℕ → ℕ → List ℕ × ℕ
  | .mk ch, myId, nextId => RTree.parentsListChildren ch myId ([], nextId)

def RTree.parentsListChildren : List RTree → ℕ → List ℕ × ℕ → List ℕ × ℕ
  | [], _, st => st
  | c :: cs, myId, (acc, nid) =>
    let (cp, nid') := c.parentsListAux nid (nid + 1)
    RTree.parentsListChildren cs myId (acc ++ myId :: cp, nid')
end

lemma RTree.parentsListChildren_eq_foldl (myId : ℕ) :
    ∀ (ch : List RTree) (st : List ℕ × ℕ),
      RTree.parentsListChildren ch myId st =
        ch.foldl (fun (acc, nid) c =>
          let (cp, nid') := c.parentsListAux nid (nid + 1)
          (acc ++ myId :: cp, nid')) st := by
  intro ch
  induction ch with
  | nil => intro st; rfl
  | cons c cs ih =>
    intro ⟨acc, nid⟩
    simp only [RTree.parentsListChildren, List.foldl_cons]
    exact ih _

lemma RTree.parentsListAux_eq_foldl (ch : List RTree) (myId nextId : ℕ) :
    (RTree.mk ch).parentsListAux myId nextId =
      ch.foldl (fun (acc, nid) c =>
        let (cp, nid') := c.parentsListAux nid (nid + 1)
        (acc ++ myId :: cp, nid')) ([], nextId) :=
  RTree.parentsListChildren_eq_foldl myId ch ([], nextId)

def RTree.parents (t : RTree) : List ℕ :=
  (t.parentsListAux 0 1).1

/-- All non-decreasing k-tuples from L (in order of appearance in L). Pure structural recursion. -/
def chooseNonDecGo {α : Type} (a : α) (tailFn : ℕ → List (List α)) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => (chooseNonDecGo a tailFn k).map (a :: ·) ++ tailFn (k + 1)

def chooseNonDec {α : Type} : List α → ℕ → List (List α)
  | [] => fun k => match k with | 0 => [[]] | _ + 1 => []
  | a :: as => chooseNonDecGo a (chooseNonDec as)

@[simp] lemma chooseNonDec_zero {α : Type} (L : List α) : chooseNonDec L 0 = [[]] := by
  cases L <;> rfl

@[simp] lemma chooseNonDec_nil_succ {α : Type} (k : ℕ) : chooseNonDec ([] : List α) (k + 1) = [] := rfl

lemma chooseNonDec_cons_succ {α : Type} (a : α) (as : List α) (k : ℕ) :
    chooseNonDec (a :: as) (k + 1) =
      (chooseNonDec (a :: as) k).map (a :: ·) ++ chooseNonDec as (k + 1) := rfl

/-- All forests of canonical trees whose sizes sum to `rem`, using sizes ≤ `maxS`. -/
def genForestFn (tbl : ℕ → List RTree) : ℕ → ℕ → List (List RTree)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | s + 1, rem =>
    let maxM := rem / (s + 1)
    (List.range (maxM + 1)).reverse.flatMap fun m =>
      (chooseNonDec (tbl (s + 1)) m).flatMap fun block =>
        (genForestFn tbl s (rem - m * (s + 1))).map fun rest =>
          block ++ rest

def tLit1 : List RTree := [TL]
def tLit2 : List RTree := [TN [TL]]
def tLit3 : List RTree := [TN [TN [TL]],TN [TL,TL]]
def tLit4 : List RTree := [TN [TN [TN [TL]]],TN [TN [TL,TL]],TN [TN [TL],TL],TN [TL,TL,TL]]
def tLit5 : List RTree := [TN [TN [TN [TN [TL]]]],TN [TN [TN [TL,TL]]],TN [TN [TN [TL],TL]],TN [TN [TL,TL,TL]],TN [TN [TN [TL]],TL],TN [TN [TL,TL],TL],TN [TN [TL],TN [TL]],TN [TN [TL],TL,TL],TN [TL,TL,TL,TL]]
def tLit6 : List RTree := [TN [TN [TN [TN [TN [TL]]]]],TN [TN [TN [TN [TL,TL]]]],TN [TN [TN [TN [TL],TL]]],TN [TN [TN [TL,TL,TL]]],TN [TN [TN [TN [TL]],TL]],TN [TN [TN [TL,TL],TL]],TN [TN [TN [TL],TN [TL]]],TN [TN [TN [TL],TL,TL]],TN [TN [TL,TL,TL,TL]],TN [TN [TN [TN [TL]]],TL],TN [TN [TN [TL,TL]],TL],TN [TN [TN [TL],TL],TL],TN [TN [TL,TL,TL],TL],TN [TN [TN [TL]],TN [TL]],TN [TN [TN [TL]],TL,TL],TN [TN [TL,TL],TN [TL]],TN [TN [TL,TL],TL,TL],TN [TN [TL],TN [TL],TL],TN [TN [TL],TL,TL,TL],TN [TL,TL,TL,TL,TL]]
def tLit7 : List RTree := [TN [TN [TN [TN [TN [TN [TL]]]]]],TN [TN [TN [TN [TN [TL,TL]]]]],TN [TN [TN [TN [TN [TL],TL]]]],TN [TN [TN [TN [TL,TL,TL]]]],TN [TN [TN [TN [TN [TL]],TL]]],TN [TN [TN [TN [TL,TL],TL]]],TN [TN [TN [TN [TL],TN [TL]]]],TN [TN [TN [TN [TL],TL,TL]]],TN [TN [TN [TL,TL,TL,TL]]],TN [TN [TN [TN [TN [TL]]],TL]],TN [TN [TN [TN [TL,TL]],TL]],TN [TN [TN [TN [TL],TL],TL]],TN [TN [TN [TL,TL,TL],TL]],TN [TN [TN [TN [TL]],TN [TL]]],TN [TN [TN [TN [TL]],TL,TL]],TN [TN [TN [TL,TL],TN [TL]]],TN [TN [TN [TL,TL],TL,TL]],TN [TN [TN [TL],TN [TL],TL]],TN [TN [TN [TL],TL,TL,TL]],TN [TN [TL,TL,TL,TL,TL]],TN [TN [TN [TN [TN [TL]]]],TL],TN [TN [TN [TN [TL,TL]]],TL],TN [TN [TN [TN [TL],TL]],TL],TN [TN [TN [TL,TL,TL]],TL],TN [TN [TN [TN [TL]],TL],TL],TN [TN [TN [TL,TL],TL],TL],TN [TN [TN [TL],TN [TL]],TL],TN [TN [TN [TL],TL,TL],TL],TN [TN [TL,TL,TL,TL],TL],TN [TN [TN [TN [TL]]],TN [TL]],TN [TN [TN [TN [TL]]],TL,TL],TN [TN [TN [TL,TL]],TN [TL]],TN [TN [TN [TL,TL]],TL,TL],TN [TN [TN [TL],TL],TN [TL]],TN [TN [TN [TL],TL],TL,TL],TN [TN [TL,TL,TL],TN [TL]],TN [TN [TL,TL,TL],TL,TL],TN [TN [TN [TL]],TN [TN [TL]]],TN [TN [TN [TL]],TN [TL,TL]],TN [TN [TL,TL],TN [TL,TL]],TN [TN [TN [TL]],TN [TL],TL],TN [TN [TN [TL]],TL,TL,TL],TN [TN [TL,TL],TN [TL],TL],TN [TN [TL,TL],TL,TL,TL],TN [TN [TL],TN [TL],TN [TL]],TN [TN [TL],TN [TL],TL,TL],TN [TN [TL],TL,TL,TL,TL],TN [TL,TL,TL,TL,TL,TL]]
def tLit8 : List RTree := [TN [TN [TN [TN [TN [TN [TN [TL]]]]]]],TN [TN [TN [TN [TN [TN [TL,TL]]]]]],TN [TN [TN [TN [TN [TN [TL],TL]]]]],TN [TN [TN [TN [TN [TL,TL,TL]]]]],TN [TN [TN [TN [TN [TN [TL]],TL]]]],TN [TN [TN [TN [TN [TL,TL],TL]]]],TN [TN [TN [TN [TN [TL],TN [TL]]]]],TN [TN [TN [TN [TN [TL],TL,TL]]]],TN [TN [TN [TN [TL,TL,TL,TL]]]],TN [TN [TN [TN [TN [TN [TL]]],TL]]],TN [TN [TN [TN [TN [TL,TL]],TL]]],TN [TN [TN [TN [TN [TL],TL],TL]]],TN [TN [TN [TN [TL,TL,TL],TL]]],TN [TN [TN [TN [TN [TL]],TN [TL]]]],TN [TN [TN [TN [TN [TL]],TL,TL]]],TN [TN [TN [TN [TL,TL],TN [TL]]]],TN [TN [TN [TN [TL,TL],TL,TL]]],TN [TN [TN [TN [TL],TN [TL],TL]]],TN [TN [TN [TN [TL],TL,TL,TL]]],TN [TN [TN [TL,TL,TL,TL,TL]]],TN [TN [TN [TN [TN [TN [TL]]]],TL]],TN [TN [TN [TN [TN [TL,TL]]],TL]],TN [TN [TN [TN [TN [TL],TL]],TL]],TN [TN [TN [TN [TL,TL,TL]],TL]],TN [TN [TN [TN [TN [TL]],TL],TL]],TN [TN [TN [TN [TL,TL],TL],TL]],TN [TN [TN [TN [TL],TN [TL]],TL]],TN [TN [TN [TN [TL],TL,TL],TL]],TN [TN [TN [TL,TL,TL,TL],TL]],TN [TN [TN [TN [TN [TL]]],TN [TL]]],TN [TN [TN [TN [TN [TL]]],TL,TL]],TN [TN [TN [TN [TL,TL]],TN [TL]]],TN [TN [TN [TN [TL,TL]],TL,TL]],TN [TN [TN [TN [TL],TL],TN [TL]]],TN [TN [TN [TN [TL],TL],TL,TL]],TN [TN [TN [TL,TL,TL],TN [TL]]],TN [TN [TN [TL,TL,TL],TL,TL]],TN [TN [TN [TN [TL]],TN [TN [TL]]]],TN [TN [TN [TN [TL]],TN [TL,TL]]],TN [TN [TN [TL,TL],TN [TL,TL]]],TN [TN [TN [TN [TL]],TN [TL],TL]],TN [TN [TN [TN [TL]],TL,TL,TL]],TN [TN [TN [TL,TL],TN [TL],TL]],TN [TN [TN [TL,TL],TL,TL,TL]],TN [TN [TN [TL],TN [TL],TN [TL]]],TN [TN [TN [TL],TN [TL],TL,TL]],TN [TN [TN [TL],TL,TL,TL,TL]],TN [TN [TL,TL,TL,TL,TL,TL]],TN [TN [TN [TN [TN [TN [TL]]]]],TL],TN [TN [TN [TN [TN [TL,TL]]]],TL],TN [TN [TN [TN [TN [TL],TL]]],TL],TN [TN [TN [TN [TL,TL,TL]]],TL],TN [TN [TN [TN [TN [TL]],TL]],TL],TN [TN [TN [TN [TL,TL],TL]],TL],TN [TN [TN [TN [TL],TN [TL]]],TL],TN [TN [TN [TN [TL],TL,TL]],TL],TN [TN [TN [TL,TL,TL,TL]],TL],TN [TN [TN [TN [TN [TL]]],TL],TL],TN [TN [TN [TN [TL,TL]],TL],TL],TN [TN [TN [TN [TL],TL],TL],TL],TN [TN [TN [TL,TL,TL],TL],TL],TN [TN [TN [TN [TL]],TN [TL]],TL],TN [TN [TN [TN [TL]],TL,TL],TL],TN [TN [TN [TL,TL],TN [TL]],TL],TN [TN [TN [TL,TL],TL,TL],TL],TN [TN [TN [TL],TN [TL],TL],TL],TN [TN [TN [TL],TL,TL,TL],TL],TN [TN [TL,TL,TL,TL,TL],TL],TN [TN [TN [TN [TN [TL]]]],TN [TL]],TN [TN [TN [TN [TN [TL]]]],TL,TL],TN [TN [TN [TN [TL,TL]]],TN [TL]],TN [TN [TN [TN [TL,TL]]],TL,TL],TN [TN [TN [TN [TL],TL]],TN [TL]],TN [TN [TN [TN [TL],TL]],TL,TL],TN [TN [TN [TL,TL,TL]],TN [TL]],TN [TN [TN [TL,TL,TL]],TL,TL],TN [TN [TN [TN [TL]],TL],TN [TL]],TN [TN [TN [TN [TL]],TL],TL,TL],TN [TN [TN [TL,TL],TL],TN [TL]],TN [TN [TN [TL,TL],TL],TL,TL],TN [TN [TN [TL],TN [TL]],TN [TL]],TN [TN [TN [TL],TN [TL]],TL,TL],TN [TN [TN [TL],TL,TL],TN [TL]],TN [TN [TN [TL],TL,TL],TL,TL],TN [TN [TL,TL,TL,TL],TN [TL]],TN [TN [TL,TL,TL,TL],TL,TL],TN [TN [TN [TN [TL]]],TN [TN [TL]]],TN [TN [TN [TN [TL]]],TN [TL,TL]],TN [TN [TN [TN [TL]]],TN [TL],TL],TN [TN [TN [TN [TL]]],TL,TL,TL],TN [TN [TN [TL,TL]],TN [TN [TL]]],TN [TN [TN [TL,TL]],TN [TL,TL]],TN [TN [TN [TL,TL]],TN [TL],TL],TN [TN [TN [TL,TL]],TL,TL,TL],TN [TN [TN [TL],TL],TN [TN [TL]]],TN [TN [TN [TL],TL],TN [TL,TL]],TN [TN [TN [TL],TL],TN [TL],TL],TN [TN [TN [TL],TL],TL,TL,TL],TN [TN [TL,TL,TL],TN [TN [TL]]],TN [TN [TL,TL,TL],TN [TL,TL]],TN [TN [TL,TL,TL],TN [TL],TL],TN [TN [TL,TL,TL],TL,TL,TL],TN [TN [TN [TL]],TN [TN [TL]],TL],TN [TN [TN [TL]],TN [TL,TL],TL],TN [TN [TL,TL],TN [TL,TL],TL],TN [TN [TN [TL]],TN [TL],TN [TL]],TN [TN [TN [TL]],TN [TL],TL,TL],TN [TN [TN [TL]],TL,TL,TL,TL],TN [TN [TL,TL],TN [TL],TN [TL]],TN [TN [TL,TL],TN [TL],TL,TL],TN [TN [TL,TL],TL,TL,TL,TL],TN [TN [TL],TN [TL],TN [TL],TL],TN [TN [TL],TN [TL],TL,TL,TL],TN [TN [TL],TL,TL,TL,TL,TL],TN [TL,TL,TL,TL,TL,TL,TL]]
def tLit9 : List RTree := [TN [TN [TN [TN [TN [TN [TN [TN [TL]]]]]]]],TN [TN [TN [TN [TN [TN [TN [TL,TL]]]]]]],TN [TN [TN [TN [TN [TN [TN [TL],TL]]]]]],TN [TN [TN [TN [TN [TN [TL,TL,TL]]]]]],TN [TN [TN [TN [TN [TN [TN [TL]],TL]]]]],TN [TN [TN [TN [TN [TN [TL,TL],TL]]]]],TN [TN [TN [TN [TN [TN [TL],TN [TL]]]]]],TN [TN [TN [TN [TN [TN [TL],TL,TL]]]]],TN [TN [TN [TN [TN [TL,TL,TL,TL]]]]],TN [TN [TN [TN [TN [TN [TN [TL]]],TL]]]],TN [TN [TN [TN [TN [TN [TL,TL]],TL]]]],TN [TN [TN [TN [TN [TN [TL],TL],TL]]]],TN [TN [TN [TN [TN [TL,TL,TL],TL]]]],TN [TN [TN [TN [TN [TN [TL]],TN [TL]]]]],TN [TN [TN [TN [TN [TN [TL]],TL,TL]]]],TN [TN [TN [TN [TN [TL,TL],TN [TL]]]]],TN [TN [TN [TN [TN [TL,TL],TL,TL]]]],TN [TN [TN [TN [TN [TL],TN [TL],TL]]]],TN [TN [TN [TN [TN [TL],TL,TL,TL]]]],TN [TN [TN [TN [TL,TL,TL,TL,TL]]]],TN [TN [TN [TN [TN [TN [TN [TL]]]],TL]]],TN [TN [TN [TN [TN [TN [TL,TL]]],TL]]],TN [TN [TN [TN [TN [TN [TL],TL]],TL]]],TN [TN [TN [TN [TN [TL,TL,TL]],TL]]],TN [TN [TN [TN [TN [TN [TL]],TL],TL]]],TN [TN [TN [TN [TN [TL,TL],TL],TL]]],TN [TN [TN [TN [TN [TL],TN [TL]],TL]]],TN [TN [TN [TN [TN [TL],TL,TL],TL]]],TN [TN [TN [TN [TL,TL,TL,TL],TL]]],TN [TN [TN [TN [TN [TN [TL]]],TN [TL]]]],TN [TN [TN [TN [TN [TN [TL]]],TL,TL]]],TN [TN [TN [TN [TN [TL,TL]],TN [TL]]]],TN [TN [TN [TN [TN [TL,TL]],TL,TL]]],TN [TN [TN [TN [TN [TL],TL],TN [TL]]]],TN [TN [TN [TN [TN [TL],TL],TL,TL]]],TN [TN [TN [TN [TL,TL,TL],TN [TL]]]],TN [TN [TN [TN [TL,TL,TL],TL,TL]]],TN [TN [TN [TN [TN [TL]],TN [TN [TL]]]]],TN [TN [TN [TN [TN [TL]],TN [TL,TL]]]],TN [TN [TN [TN [TL,TL],TN [TL,TL]]]],TN [TN [TN [TN [TN [TL]],TN [TL],TL]]],TN [TN [TN [TN [TN [TL]],TL,TL,TL]]],TN [TN [TN [TN [TL,TL],TN [TL],TL]]],TN [TN [TN [TN [TL,TL],TL,TL,TL]]],TN [TN [TN [TN [TL],TN [TL],TN [TL]]]],TN [TN [TN [TN [TL],TN [TL],TL,TL]]],TN [TN [TN [TN [TL],TL,TL,TL,TL]]],TN [TN [TN [TL,TL,TL,TL,TL,TL]]],TN [TN [TN [TN [TN [TN [TN [TL]]]]],TL]],TN [TN [TN [TN [TN [TN [TL,TL]]]],TL]],TN [TN [TN [TN [TN [TN [TL],TL]]],TL]],TN [TN [TN [TN [TN [TL,TL,TL]]],TL]],TN [TN [TN [TN [TN [TN [TL]],TL]],TL]],TN [TN [TN [TN [TN [TL,TL],TL]],TL]],TN [TN [TN [TN [TN [TL],TN [TL]]],TL]],TN [TN [TN [TN [TN [TL],TL,TL]],TL]],TN [TN [TN [TN [TL,TL,TL,TL]],TL]],TN [TN [TN [TN [TN [TN [TL]]],TL],TL]],TN [TN [TN [TN [TN [TL,TL]],TL],TL]],TN [TN [TN [TN [TN [TL],TL],TL],TL]],TN [TN [TN [TN [TL,TL,TL],TL],TL]],TN [TN [TN [TN [TN [TL]],TN [TL]],TL]],TN [TN [TN [TN [TN [TL]],TL,TL],TL]],TN [TN [TN [TN [TL,TL],TN [TL]],TL]],TN [TN [TN [TN [TL,TL],TL,TL],TL]],TN [TN [TN [TN [TL],TN [TL],TL],TL]],TN [TN [TN [TN [TL],TL,TL,TL],TL]],TN [TN [TN [TL,TL,TL,TL,TL],TL]],TN [TN [TN [TN [TN [TN [TL]]]],TN [TL]]],TN [TN [TN [TN [TN [TN [TL]]]],TL,TL]],TN [TN [TN [TN [TN [TL,TL]]],TN [TL]]],TN [TN [TN [TN [TN [TL,TL]]],TL,TL]],TN [TN [TN [TN [TN [TL],TL]],TN [TL]]],TN [TN [TN [TN [TN [TL],TL]],TL,TL]],TN [TN [TN [TN [TL,TL,TL]],TN [TL]]],TN [TN [TN [TN [TL,TL,TL]],TL,TL]],TN [TN [TN [TN [TN [TL]],TL],TN [TL]]],TN [TN [TN [TN [TN [TL]],TL],TL,TL]],TN [TN [TN [TN [TL,TL],TL],TN [TL]]],TN [TN [TN [TN [TL,TL],TL],TL,TL]],TN [TN [TN [TN [TL],TN [TL]],TN [TL]]],TN [TN [TN [TN [TL],TN [TL]],TL,TL]],TN [TN [TN [TN [TL],TL,TL],TN [TL]]],TN [TN [TN [TN [TL],TL,TL],TL,TL]],TN [TN [TN [TL,TL,TL,TL],TN [TL]]],TN [TN [TN [TL,TL,TL,TL],TL,TL]],TN [TN [TN [TN [TN [TL]]],TN [TN [TL]]]],TN [TN [TN [TN [TN [TL]]],TN [TL,TL]]],TN [TN [TN [TN [TN [TL]]],TN [TL],TL]],TN [TN [TN [TN [TN [TL]]],TL,TL,TL]],TN [TN [TN [TN [TL,TL]],TN [TN [TL]]]],TN [TN [TN [TN [TL,TL]],TN [TL,TL]]],TN [TN [TN [TN [TL,TL]],TN [TL],TL]],TN [TN [TN [TN [TL,TL]],TL,TL,TL]],TN [TN [TN [TN [TL],TL],TN [TN [TL]]]],TN [TN [TN [TN [TL],TL],TN [TL,TL]]],TN [TN [TN [TN [TL],TL],TN [TL],TL]],TN [TN [TN [TN [TL],TL],TL,TL,TL]],TN [TN [TN [TL,TL,TL],TN [TN [TL]]]],TN [TN [TN [TL,TL,TL],TN [TL,TL]]],TN [TN [TN [TL,TL,TL],TN [TL],TL]],TN [TN [TN [TL,TL,TL],TL,TL,TL]],TN [TN [TN [TN [TL]],TN [TN [TL]],TL]],TN [TN [TN [TN [TL]],TN [TL,TL],TL]],TN [TN [TN [TL,TL],TN [TL,TL],TL]],TN [TN [TN [TN [TL]],TN [TL],TN [TL]]],TN [TN [TN [TN [TL]],TN [TL],TL,TL]],TN [TN [TN [TN [TL]],TL,TL,TL,TL]],TN [TN [TN [TL,TL],TN [TL],TN [TL]]],TN [TN [TN [TL,TL],TN [TL],TL,TL]],TN [TN [TN [TL,TL],TL,TL,TL,TL]],TN [TN [TN [TL],TN [TL],TN [TL],TL]],TN [TN [TN [TL],TN [TL],TL,TL,TL]],TN [TN [TN [TL],TL,TL,TL,TL,TL]],TN [TN [TL,TL,TL,TL,TL,TL,TL]],TN [TN [TN [TN [TN [TN [TN [TL]]]]]],TL],TN [TN [TN [TN [TN [TN [TL,TL]]]]],TL],TN [TN [TN [TN [TN [TN [TL],TL]]]],TL],TN [TN [TN [TN [TN [TL,TL,TL]]]],TL],TN [TN [TN [TN [TN [TN [TL]],TL]]],TL],TN [TN [TN [TN [TN [TL,TL],TL]]],TL],TN [TN [TN [TN [TN [TL],TN [TL]]]],TL],TN [TN [TN [TN [TN [TL],TL,TL]]],TL],TN [TN [TN [TN [TL,TL,TL,TL]]],TL],TN [TN [TN [TN [TN [TN [TL]]],TL]],TL],TN [TN [TN [TN [TN [TL,TL]],TL]],TL],TN [TN [TN [TN [TN [TL],TL],TL]],TL],TN [TN [TN [TN [TL,TL,TL],TL]],TL],TN [TN [TN [TN [TN [TL]],TN [TL]]],TL],TN [TN [TN [TN [TN [TL]],TL,TL]],TL],TN [TN [TN [TN [TL,TL],TN [TL]]],TL],TN [TN [TN [TN [TL,TL],TL,TL]],TL],TN [TN [TN [TN [TL],TN [TL],TL]],TL],TN [TN [TN [TN [TL],TL,TL,TL]],TL],TN [TN [TN [TL,TL,TL,TL,TL]],TL],TN [TN [TN [TN [TN [TN [TL]]]],TL],TL],TN [TN [TN [TN [TN [TL,TL]]],TL],TL],TN [TN [TN [TN [TN [TL],TL]],TL],TL],TN [TN [TN [TN [TL,TL,TL]],TL],TL],TN [TN [TN [TN [TN [TL]],TL],TL],TL],TN [TN [TN [TN [TL,TL],TL],TL],TL],TN [TN [TN [TN [TL],TN [TL]],TL],TL],TN [TN [TN [TN [TL],TL,TL],TL],TL],TN [TN [TN [TL,TL,TL,TL],TL],TL],TN [TN [TN [TN [TN [TL]]],TN [TL]],TL],TN [TN [TN [TN [TN [TL]]],TL,TL],TL],TN [TN [TN [TN [TL,TL]],TN [TL]],TL],TN [TN [TN [TN [TL,TL]],TL,TL],TL],TN [TN [TN [TN [TL],TL],TN [TL]],TL],TN [TN [TN [TN [TL],TL],TL,TL],TL],TN [TN [TN [TL,TL,TL],TN [TL]],TL],TN [TN [TN [TL,TL,TL],TL,TL],TL],TN [TN [TN [TN [TL]],TN [TN [TL]]],TL],TN [TN [TN [TN [TL]],TN [TL,TL]],TL],TN [TN [TN [TL,TL],TN [TL,TL]],TL],TN [TN [TN [TN [TL]],TN [TL],TL],TL],TN [TN [TN [TN [TL]],TL,TL,TL],TL],TN [TN [TN [TL,TL],TN [TL],TL],TL],TN [TN [TN [TL,TL],TL,TL,TL],TL],TN [TN [TN [TL],TN [TL],TN [TL]],TL],TN [TN [TN [TL],TN [TL],TL,TL],TL],TN [TN [TN [TL],TL,TL,TL,TL],TL],TN [TN [TL,TL,TL,TL,TL,TL],TL],TN [TN [TN [TN [TN [TN [TL]]]]],TN [TL]],TN [TN [TN [TN [TN [TN [TL]]]]],TL,TL],TN [TN [TN [TN [TN [TL,TL]]]],TN [TL]],TN [TN [TN [TN [TN [TL,TL]]]],TL,TL],TN [TN [TN [TN [TN [TL],TL]]],TN [TL]],TN [TN [TN [TN [TN [TL],TL]]],TL,TL],TN [TN [TN [TN [TL,TL,TL]]],TN [TL]],TN [TN [TN [TN [TL,TL,TL]]],TL,TL],TN [TN [TN [TN [TN [TL]],TL]],TN [TL]],TN [TN [TN [TN [TN [TL]],TL]],TL,TL],TN [TN [TN [TN [TL,TL],TL]],TN [TL]],TN [TN [TN [TN [TL,TL],TL]],TL,TL],TN [TN [TN [TN [TL],TN [TL]]],TN [TL]],TN [TN [TN [TN [TL],TN [TL]]],TL,TL],TN [TN [TN [TN [TL],TL,TL]],TN [TL]],TN [TN [TN [TN [TL],TL,TL]],TL,TL],TN [TN [TN [TL,TL,TL,TL]],TN [TL]],TN [TN [TN [TL,TL,TL,TL]],TL,TL],TN [TN [TN [TN [TN [TL]]],TL],TN [TL]],TN [TN [TN [TN [TN [TL]]],TL],TL,TL],TN [TN [TN [TN [TL,TL]],TL],TN [TL]],TN [TN [TN [TN [TL,TL]],TL],TL,TL],TN [TN [TN [TN [TL],TL],TL],TN [TL]],TN [TN [TN [TN [TL],TL],TL],TL,TL],TN [TN [TN [TL,TL,TL],TL],TN [TL]],TN [TN [TN [TL,TL,TL],TL],TL,TL],TN [TN [TN [TN [TL]],TN [TL]],TN [TL]],TN [TN [TN [TN [TL]],TN [TL]],TL,TL],TN [TN [TN [TN [TL]],TL,TL],TN [TL]],TN [TN [TN [TN [TL]],TL,TL],TL,TL],TN [TN [TN [TL,TL],TN [TL]],TN [TL]],TN [TN [TN [TL,TL],TN [TL]],TL,TL],TN [TN [TN [TL,TL],TL,TL],TN [TL]],TN [TN [TN [TL,TL],TL,TL],TL,TL],TN [TN [TN [TL],TN [TL],TL],TN [TL]],TN [TN [TN [TL],TN [TL],TL],TL,TL],TN [TN [TN [TL],TL,TL,TL],TN [TL]],TN [TN [TN [TL],TL,TL,TL],TL,TL],TN [TN [TL,TL,TL,TL,TL],TN [TL]],TN [TN [TL,TL,TL,TL,TL],TL,TL],TN [TN [TN [TN [TN [TL]]]],TN [TN [TL]]],TN [TN [TN [TN [TN [TL]]]],TN [TL,TL]],TN [TN [TN [TN [TN [TL]]]],TN [TL],TL],TN [TN [TN [TN [TN [TL]]]],TL,TL,TL],TN [TN [TN [TN [TL,TL]]],TN [TN [TL]]],TN [TN [TN [TN [TL,TL]]],TN [TL,TL]],TN [TN [TN [TN [TL,TL]]],TN [TL],TL],TN [TN [TN [TN [TL,TL]]],TL,TL,TL],TN [TN [TN [TN [TL],TL]],TN [TN [TL]]],TN [TN [TN [TN [TL],TL]],TN [TL,TL]],TN [TN [TN [TN [TL],TL]],TN [TL],TL],TN [TN [TN [TN [TL],TL]],TL,TL,TL],TN [TN [TN [TL,TL,TL]],TN [TN [TL]]],TN [TN [TN [TL,TL,TL]],TN [TL,TL]],TN [TN [TN [TL,TL,TL]],TN [TL],TL],TN [TN [TN [TL,TL,TL]],TL,TL,TL],TN [TN [TN [TN [TL]],TL],TN [TN [TL]]],TN [TN [TN [TN [TL]],TL],TN [TL,TL]],TN [TN [TN [TN [TL]],TL],TN [TL],TL],TN [TN [TN [TN [TL]],TL],TL,TL,TL],TN [TN [TN [TL,TL],TL],TN [TN [TL]]],TN [TN [TN [TL,TL],TL],TN [TL,TL]],TN [TN [TN [TL,TL],TL],TN [TL],TL],TN [TN [TN [TL,TL],TL],TL,TL,TL],TN [TN [TN [TL],TN [TL]],TN [TN [TL]]],TN [TN [TN [TL],TN [TL]],TN [TL,TL]],TN [TN [TN [TL],TN [TL]],TN [TL],TL],TN [TN [TN [TL],TN [TL]],TL,TL,TL],TN [TN [TN [TL],TL,TL],TN [TN [TL]]],TN [TN [TN [TL],TL,TL],TN [TL,TL]],TN [TN [TN [TL],TL,TL],TN [TL],TL],TN [TN [TN [TL],TL,TL],TL,TL,TL],TN [TN [TL,TL,TL,TL],TN [TN [TL]]],TN [TN [TL,TL,TL,TL],TN [TL,TL]],TN [TN [TL,TL,TL,TL],TN [TL],TL],TN [TN [TL,TL,TL,TL],TL,TL,TL],TN [TN [TN [TN [TL]]],TN [TN [TN [TL]]]],TN [TN [TN [TN [TL]]],TN [TN [TL,TL]]],TN [TN [TN [TN [TL]]],TN [TN [TL],TL]],TN [TN [TN [TN [TL]]],TN [TL,TL,TL]],TN [TN [TN [TL,TL]],TN [TN [TL,TL]]],TN [TN [TN [TL,TL]],TN [TN [TL],TL]],TN [TN [TN [TL,TL]],TN [TL,TL,TL]],TN [TN [TN [TL],TL],TN [TN [TL],TL]],TN [TN [TN [TL],TL],TN [TL,TL,TL]],TN [TN [TL,TL,TL],TN [TL,TL,TL]],TN [TN [TN [TN [TL]]],TN [TN [TL]],TL],TN [TN [TN [TN [TL]]],TN [TL,TL],TL],TN [TN [TN [TN [TL]]],TN [TL],TN [TL]],TN [TN [TN [TN [TL]]],TN [TL],TL,TL],TN [TN [TN [TN [TL]]],TL,TL,TL,TL],TN [TN [TN [TL,TL]],TN [TN [TL]],TL],TN [TN [TN [TL,TL]],TN [TL,TL],TL],TN [TN [TN [TL,TL]],TN [TL],TN [TL]],TN [TN [TN [TL,TL]],TN [TL],TL,TL],TN [TN [TN [TL,TL]],TL,TL,TL,TL],TN [TN [TN [TL],TL],TN [TN [TL]],TL],TN [TN [TN [TL],TL],TN [TL,TL],TL],TN [TN [TN [TL],TL],TN [TL],TN [TL]],TN [TN [TN [TL],TL],TN [TL],TL,TL],TN [TN [TN [TL],TL],TL,TL,TL,TL],TN [TN [TL,TL,TL],TN [TN [TL]],TL],TN [TN [TL,TL,TL],TN [TL,TL],TL],TN [TN [TL,TL,TL],TN [TL],TN [TL]],TN [TN [TL,TL,TL],TN [TL],TL,TL],TN [TN [TL,TL,TL],TL,TL,TL,TL],TN [TN [TN [TL]],TN [TN [TL]],TN [TL]],TN [TN [TN [TL]],TN [TN [TL]],TL,TL],TN [TN [TN [TL]],TN [TL,TL],TN [TL]],TN [TN [TN [TL]],TN [TL,TL],TL,TL],TN [TN [TL,TL],TN [TL,TL],TN [TL]],TN [TN [TL,TL],TN [TL,TL],TL,TL],TN [TN [TN [TL]],TN [TL],TN [TL],TL],TN [TN [TN [TL]],TN [TL],TL,TL,TL],TN [TN [TN [TL]],TL,TL,TL,TL,TL],TN [TN [TL,TL],TN [TL],TN [TL],TL],TN [TN [TL,TL],TN [TL],TL,TL,TL],TN [TN [TL,TL],TL,TL,TL,TL,TL],TN [TN [TL],TN [TL],TN [TL],TN [TL]],TN [TN [TL],TN [TL],TN [TL],TL,TL],TN [TN [TL],TN [TL],TL,TL,TL,TL],TN [TN [TL],TL,TL,TL,TL,TL,TL],TN [TL,TL,TL,TL,TL,TL,TL,TL]]

def tblLit : ℕ → List RTree
  | 1 => tLit1
  | 2 => tLit2
  | 3 => tLit3
  | 4 => tLit4
  | 5 => tLit5
  | 6 => tLit6
  | 7 => tLit7
  | 8 => tLit8
  | 9 => tLit9
  | _ => []

def trees10_partA : List RTree :=
  (tLit9.map fun t => RTree.mk [t])

def trees10_partB : List RTree :=
  (genForestFn tblLit 8 9).map RTree.mk

def allCanonTrees : ℕ → List RTree
  | 10 => trees10_partA ++ trees10_partB
  | n => tblLit n

lemma tLit2_eq : tLit2 = (genForestFn tblLit 1 1).map RTree.mk := by decide
lemma tLit3_eq : tLit3 = (genForestFn tblLit 2 2).map RTree.mk := by decide
lemma tLit4_eq : tLit4 = (genForestFn tblLit 3 3).map RTree.mk := by decide
lemma tLit5_eq : tLit5 = (genForestFn tblLit 4 4).map RTree.mk := by decide
lemma tLit6_eq : tLit6 = (genForestFn tblLit 5 5).map RTree.mk := by decide
lemma tLit7_eq : tLit7 = (genForestFn tblLit 6 6).map RTree.mk := by decide
lemma tLit8_eq : tLit8 = (genForestFn tblLit 7 7).map RTree.mk := by decide
set_option maxRecDepth 2000 in
lemma tLit9_eq : tLit9 = (genForestFn tblLit 8 8).map RTree.mk := by decide

lemma allCanonTrees_10_gen : allCanonTrees 10 = (genForestFn tblLit 9 9).map RTree.mk := by
  unfold allCanonTrees trees10_partA trees10_partB
  conv_rhs =>
    rw [show (9 : ℕ) = 8 + 1 from rfl]
    rw [genForestFn]
  have hdiv : (8 + 1) / (8 + 1) = 1 := by decide
  have hrng : (List.range (1 + 1)).reverse = [1, 0] := by decide
  rw [hdiv, hrng]
  simp only [tblLit, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  have h1 : chooseNonDec tLit9 1 = tLit9.map (fun x => [x]) := by
    clear * -
    induction tLit9 with
    | nil => rfl
    | cons a as ih =>
      rw [chooseNonDec_cons_succ, chooseNonDec_zero, ih]
      rfl
  have h0 : chooseNonDec tLit9 0 = [[]] := chooseNonDec_zero _
  have hgf0 : genForestFn tblLit 8 (8 + 1 - 1 * (8 + 1)) = [[]] := by decide
  have hsub0 : 8 + 1 - 0 * (8 + 1) = 9 := by decide
  rw [h1, h0, hgf0, hsub0]
  simp only [List.flatMap_map, List.map_cons, List.map_nil, List.append_nil, List.flatMap_cons,
    List.flatMap_nil, List.nil_append]
  have hfm : tLit9.flatMap (fun a => [[a]]) = tLit9.map (fun a => [a]) := by
    clear * -
    induction tLit9 with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hfm, List.map_map]
  have hid : (genForestFn tblLit 8 9).map (fun rest => rest) = genForestFn tblLit 8 9 :=
    List.map_id _
  rw [hid]
  rfl

lemma allCanonTrees_eq_gen : ∀ n, 2 ≤ n → n ≤ 10 →
    allCanonTrees n = (genForestFn tblLit (n - 1) (n - 1)).map RTree.mk := by
  intro n h2 h10
  interval_cases n
  · exact tLit2_eq
  · exact tLit3_eq
  · exact tLit4_eq
  · exact tLit5_eq
  · exact tLit6_eq
  · exact tLit7_eq
  · exact tLit8_eq
  · exact tLit9_eq
  · exact allCanonTrees_10_gen

lemma tblLit_eq_allCanonTrees : ∀ s ≤ 9, tblLit s = allCanonTrees s := by
  intro s hs
  interval_cases s <;> rfl

set_option maxRecDepth 2000 in
lemma allCanonTrees_len_lt_1000 : ∀ n ≤ 9, (allCanonTrees n).length < 1000 := by
  decide

def treeKey (t : RTree) : ℕ :=
  1000 * (10 - t.size) + (allCanonTrees t.size).idxOf t

lemma mem_chooseNonDec_aux {α : Type} [DecidableEq α] :
    ∀ (N : ℕ) (L xs : List α),
      L.length + xs.length ≤ N →
      xs.Pairwise (fun a b => L.idxOf a ≤ L.idxOf b) →
      (∀ x ∈ xs, x ∈ L) →
      xs ∈ chooseNonDec L xs.length := by
  intro N
  induction N with
  | zero =>
    intro L xs hN _ _
    have h1 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; simp
  | succ N ih =>
    intro L xs hN hpw hmem
    cases L with
    | nil =>
      cases xs with
      | nil => simp [chooseNonDec]
      | cons x _ => exact absurd (hmem x List.mem_cons_self) (by simp)
    | cons a as =>
      cases xs with
      | nil => simp [chooseNonDec, chooseNonDecGo]
      | cons x xs' =>
        simp only [List.length_cons, chooseNonDec_cons_succ, List.mem_append, List.mem_map]
        by_cases hxa : x = a
        · left
          subst hxa
          refine ⟨xs', ?_, rfl⟩
          exact ih (x :: as) xs' (by simp at hN ⊢; omega)
            (List.pairwise_cons.mp hpw).2
            (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        · right
          have hne_a : ∀ y ∈ x :: xs', y ≠ a := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxa
            · intro hya
              have hle : (a :: as).idxOf x ≤ (a :: as).idxOf y :=
                (List.pairwise_cons.mp hpw).1 y hy'
              rw [hya, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxa)] at hle
              omega
          have hmem_as : ∀ y ∈ x :: xs', y ∈ as := by
            intro y hy
            rcases List.mem_cons.mp (hmem y hy) with hya | h
            · exact absurd hya (hne_a y hy)
            · exact h
          have hpw_as : (x :: xs').Pairwise (fun u v => as.idxOf u ≤ as.idxOf v) := by
            refine List.Pairwise.imp_of_mem ?_ hpw
            intro u v hu hv huv
            have hua := hne_a u hu
            have hva := hne_a v hv
            simp only [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva)] at huv
            omega
          exact ih as (x :: xs') (by simp at hN ⊢; omega) hpw_as hmem_as

lemma mem_chooseNonDec {α : Type} [DecidableEq α] (L xs : List α)
    (hpw : xs.Pairwise (fun a b => L.idxOf a ≤ L.idxOf b))
    (hmem : ∀ x ∈ xs, x ∈ L) :
    xs ∈ chooseNonDec L xs.length :=
  mem_chooseNonDec_aux (L.length + xs.length) L xs (le_refl _) hpw hmem

lemma treeKey_le_imp_size_ge {a b : RTree}
    (ha_le : a.size ≤ 9) (hb_le : b.size ≤ 9)
    (ha_mem : a ∈ allCanonTrees a.size) (hb_mem : b ∈ allCanonTrees b.size)
    (hkey : treeKey a ≤ treeKey b) :
    b.size ≤ a.size ∧ (a.size = b.size → (allCanonTrees a.size).idxOf a ≤ (allCanonTrees a.size).idxOf b) := by
  have ha_idx : (allCanonTrees a.size).idxOf a < 1000 :=
    lt_trans (List.idxOf_lt_length_of_mem ha_mem) (allCanonTrees_len_lt_1000 a.size ha_le)
  have hb_idx : (allCanonTrees b.size).idxOf b < 1000 :=
    lt_trans (List.idxOf_lt_length_of_mem hb_mem) (allCanonTrees_len_lt_1000 b.size hb_le)
  unfold treeKey at hkey
  constructor
  · omega
  · intro heq
    rw [heq] at hkey ⊢
    omega

lemma mem_genForestFn :
    ∀ (maxS rem : ℕ) (ch : List RTree),
      maxS ≤ 9 →
      (ch.map RTree.size).sum = rem →
      (∀ c ∈ ch, c.size ≤ maxS ∧ c ∈ allCanonTrees c.size) →
      ch.Pairwise (fun a b => treeKey a ≤ treeKey b) →
      ch ∈ genForestFn tblLit maxS rem := by
  intro maxS
  induction maxS with
  | zero =>
    intro rem ch _ hsum hmem _
    cases ch with
    | nil =>
      simp at hsum; subst hsum; simp [genForestFn]
    | cons c cs =>
      have hc := (hmem c List.mem_cons_self).1
      have hpos := c.size_pos
      omega
  | succ s ih =>
    intro rem ch hmaxS hsum hmem hpw
    let p : RTree → Bool := fun c => decide (c.size = s + 1)
    let block := ch.takeWhile p
    let rest := ch.dropWhile p
    have hsplit : block ++ rest = ch := List.takeWhile_append_dropWhile
    have hblock_sz : ∀ c ∈ block, c.size = s + 1 := by
      intro c hc
      exact of_decide_eq_true (List.mem_takeWhile_imp (p := p) hc)
    have hblock_sum : (block.map RTree.size).sum = block.length * (s + 1) := by
      have h1 : block.map RTree.size = List.replicate block.length (s + 1) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hblock_sz _ (List.getElem_mem (by simpa using h1))
      rw [h1, List.sum_replicate, smul_eq_mul]
    have hrest_sum : (rest.map RTree.size).sum = rem - block.length * (s + 1) := by
      have htot : (block.map RTree.size).sum + (rest.map RTree.size).sum = rem := by
        rw [← List.sum_append, ← List.map_append, hsplit, hsum]
      omega
    have hbm : block.length * (s + 1) ≤ rem := by
      have htot : (block.map RTree.size).sum + (rest.map RTree.size).sum = rem := by
        rw [← List.sum_append, ← List.map_append, hsplit, hsum]
      omega
    have hrest_sz : ∀ c ∈ rest, c.size ≤ s ∧ c ∈ allCanonTrees c.size := by
      intro c hc
      have hc_ch : c ∈ ch := hsplit ▸ List.mem_append_right block hc
      have hcm := hmem c hc_ch
      refine ⟨?_, hcm.2⟩
      cases hrest_eq : rest with
      | nil => rw [hrest_eq] at hc; simp at hc
      | cons r0 rs =>
        have hr0_ne : r0.size ≠ s + 1 := by
          have hhead := List.head?_dropWhile_not (p := p) (l := ch)
          rw [show ch.dropWhile p = r0 :: rs from hrest_eq] at hhead
          simp [p] at hhead
          exact hhead
        have hr0_ch : r0 ∈ ch := hsplit ▸ List.mem_append_right block (by rw [hrest_eq]; exact List.mem_cons_self)
        have hr0_le : r0.size ≤ s := by
          have := (hmem r0 hr0_ch).1; omega
        rw [hrest_eq] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hr0_le
        · have hpw_rest : (r0 :: rs).Pairwise (fun a b => treeKey a ≤ treeKey b) := by
            rw [← hrest_eq]
            exact (List.pairwise_append.mp (hsplit.symm ▸ hpw)).2.1
          have hkey := (List.pairwise_cons.mp hpw_rest).1 c hc'
          have hsz := (treeKey_le_imp_size_ge (by have := (hmem r0 hr0_ch).1; omega)
            (by have := hcm.1; omega) (hmem r0 hr0_ch).2 hcm.2 hkey).1
          omega
    have hpw_block : block.Pairwise (fun a b => (allCanonTrees (s + 1)).idxOf a ≤ (allCanonTrees (s + 1)).idxOf b) := by
      have hpw_b : block.Pairwise (fun a b => treeKey a ≤ treeKey b) :=
        (List.pairwise_append.mp (hsplit.symm ▸ hpw)).1
      refine List.Pairwise.imp_of_mem ?_ hpw_b
      intro a b ha hb hab
      have hsa := hblock_sz a ha
      have hsb := hblock_sz b hb
      have hma := (hmem a (hsplit ▸ List.mem_append_left rest ha)).2
      have hmb := (hmem b (hsplit ▸ List.mem_append_left rest hb)).2
      have h2 := (treeKey_le_imp_size_ge (by omega) (by omega) hma hmb hab).2 (by omega)
      simpa [hsa] using h2
    have hblock_mem : block ∈ chooseNonDec (tblLit (s + 1)) block.length := by
      rw [tblLit_eq_allCanonTrees (s + 1) hmaxS]
      exact mem_chooseNonDec _ _ hpw_block fun c hc => by
        have hsc := hblock_sz c hc
        simpa [hsc] using (hmem c (hsplit ▸ List.mem_append_left rest hc)).2
    have hrest_mem : rest ∈ genForestFn tblLit s (rem - block.length * (s + 1)) :=
      ih (rem - block.length * (s + 1)) rest (by omega) hrest_sum hrest_sz
        (List.pairwise_append.mp (hsplit.symm ▸ hpw)).2.1
    have hm_le : block.length ≤ rem / (s + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr hbm
    simp only [genForestFn, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
    exact ⟨block.length, Nat.lt_succ_of_le hm_le, block, hblock_mem, rest, hrest_mem, hsplit⟩

lemma mk_mem_allCanonTrees {ch : List RTree} {n : ℕ}
    (hn : 1 ≤ n) (hn10 : n ≤ 10)
    (hsum : (ch.map RTree.size).sum + 1 = n)
    (hmem : ∀ c ∈ ch, c ∈ allCanonTrees c.size)
    (hpw : ch.Pairwise (fun a b => treeKey a ≤ treeKey b)) :
    RTree.mk ch ∈ allCanonTrees n := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      cases ch with
      | nil => simp [allCanonTrees, tblLit, tLit1, TL]
      | cons c cs =>
        have := c.size_pos; simp at hsum; omega
    | succ m =>
      rw [allCanonTrees_eq_gen (m + 2) (by omega) hn10, List.mem_map]
      refine ⟨ch, ?_, rfl⟩
      apply mem_genForestFn (m + 1) (m + 1) ch (by omega) (by omega) _ hpw
      intro c hc
      refine ⟨?_, hmem c hc⟩
      have hle : c.size ≤ (ch.map RTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hc)
      omega

/-! ## Section 5: Labeled Rooted Trees & Matrix Construction -/

inductive LTree : Type
  | mk (v : Fin 10) (ch : List LTree) : LTree

def LTree.root : LTree → Fin 10
  | .mk v _ => v

def LTree.toRTree : LTree → RTree
  | .mk _ ch => .mk (ch.map LTree.toRTree)

def LTree.verts : LTree → List (Fin 10)
  | .mk v ch => v :: ch.flatMap LTree.verts

def LTree.validParents (p : Fin 10 → Fin 10) : LTree → Prop
  | .mk v ch => ∀ c ∈ ch, p c.root = v ∧ c.validParents p

lemma LTree.verts_length_eq_size : ∀ (lt : LTree), lt.verts.length = lt.toRTree.size := by
  intro lt
  cases lt with
  | mk v ch =>
    simp only [LTree.verts, LTree.toRTree, RTree.size, List.length_cons, List.length_flatMap,
      List.map_map]
    have hmap : ch.map (fun c => c.verts.length) = ch.map (RTree.size ∘ LTree.toRTree) := by
      refine List.map_congr_left fun c _ => ?_
      exact LTree.verts_length_eq_size c
    rw [hmap]; omega

lemma LTree.root_mem_verts (lt : LTree) : lt.root ∈ lt.verts := by
  cases lt; simp [LTree.root, LTree.verts]

lemma LTree.verts_head (lt : LTree) : lt.verts = lt.root :: lt.verts.tail := by
  cases lt; simp [LTree.verts, LTree.root]

lemma parentsListAux_spec (p : Fin 10 → Fin 10) (dflt : Fin 10) :
    ∀ (lt : LTree), lt.validParents p →
      ∀ (pre : List (Fin 10)) (myId : ℕ),
        myId < pre.length →
        pre.getD myId dflt = lt.root →
        let res := lt.toRTree.parentsListAux myId pre.length
        let full := pre ++ lt.verts.tail
        res.2 = full.length ∧
        res.1.length = lt.verts.tail.length ∧
        ∀ k < res.1.length,
          res.1.getD k 0 < pre.length + k ∧
          p (full.getD (pre.length + k) dflt) = full.getD (res.1.getD k 0) dflt := by
  intro lt
  induction hsz : lt.toRTree.size using Nat.strong_induction_on generalizing lt with
  | h N ih_lt =>
  intro hval pre myId hmyId hpre_root
  cases lt with
  | mk v ch =>
    simp only [LTree.validParents] at hval
    simp only [LTree.toRTree, RTree.parentsListAux_eq_foldl, LTree.verts, List.tail_cons, LTree.root] at hpre_root ⊢
    have hch_lt : ∀ c ∈ ch, c.toRTree.size < N := by
      intro c hc
      have h1 : c.toRTree.size ≤ (ch.map (fun x => x.toRTree.size)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hc)
      simp only [LTree.toRTree, RTree.size, List.map_map, Function.comp_def] at hsz
      omega
    -- Induct on the list of children ch with generalized accumulator
    suffices hfold : ∀ (cs : List LTree) (acc : List ℕ) (pre' : List (Fin 10)),
        (∀ c ∈ cs, p c.root = v ∧ c.validParents p ∧ c.toRTree.size < N) →
        myId < pre'.length →
        pre'.getD myId dflt = v →
        acc.length ≤ pre'.length →
        (∀ k < acc.length,
          acc.getD k 0 < (pre'.length - acc.length) + k ∧
          p (pre'.getD ((pre'.length - acc.length) + k) dflt) = pre'.getD (acc.getD k 0) dflt) →
        let res := (cs.map LTree.toRTree).foldl (fun (a, nid) c =>
          let (cp, nid') := c.parentsListAux nid (nid + 1)
          (a ++ myId :: cp, nid')) (acc, pre'.length)
        let full := pre' ++ cs.flatMap LTree.verts
        res.2 = full.length ∧
        res.1.length = acc.length + (cs.flatMap LTree.verts).length ∧
        ∀ k < res.1.length,
          res.1.getD k 0 < (pre'.length - acc.length) + k ∧
          p (full.getD ((pre'.length - acc.length) + k) dflt) = full.getD (res.1.getD k 0) dflt by
      have h0 := hfold ch [] pre (fun c hc => ⟨(hval c hc).1, (hval c hc).2, hch_lt c hc⟩) hmyId hpre_root (by simp) (by simp)
      simpa using h0
    intro cs
    induction cs with
    | nil =>
      intro acc pre' _ _ _ _ hacc
      simpa using hacc
    | cons c cs' ih =>
      intro acc pre' hcs hmyId' hpre_v hacc_le hacc
      have hc_val := hcs c List.mem_cons_self
      have hcs'_val : ∀ c' ∈ cs', p c'.root = v ∧ c'.validParents p ∧ c'.toRTree.size < N :=
        fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
      simp only [List.map_cons, List.foldl_cons, List.flatMap_cons]
      set pre1 := pre' ++ [c.root]
      have hpre1_len : pre1.length = pre'.length + 1 := by simp [pre1]
      have hpre1_myId : pre1.getD pre'.length dflt = c.root := by
        simp [pre1, List.getD_eq_getElem?_getD]
      have hspec_c := ih_lt c.toRTree.size hc_val.2.2 c rfl hc_val.2.1 pre1 pre'.length (by omega) hpre1_myId
      rw [hpre1_len] at hspec_c
      set res_c := c.toRTree.parentsListAux pre'.length (pre'.length + 1)
      set pre2 := pre' ++ c.verts
      have hpre2_eq : pre1 ++ c.verts.tail = pre2 := by
        simp only [pre1, pre2, List.append_assoc, List.singleton_append, ← LTree.verts_head]
      rw [hpre2_eq] at hspec_c
      rcases hspec_c with ⟨hres2, hres1_len, hres_k⟩
      have hlen_verts : c.verts.length = 1 + c.verts.tail.length := by
        cases hc_eq : c.verts with
        | nil =>
          have := LTree.root_mem_verts c
          rw [hc_eq] at this; simp at this
        | cons _ _ => simp; omega
      set acc2 := acc ++ myId :: res_c.1
      have hacc2_len : acc2.length = acc.length + c.verts.length := by
        simp only [acc2, List.length_append, List.length_cons, hres1_len]
        omega
      have hpre2_len : pre2.length = pre'.length + c.verts.length := by simp [pre2]
      have hbase_eq : pre2.length - acc2.length = pre'.length - acc.length := by omega
      have hpre2_myId : myId < pre2.length := by omega
      have hpre2_v : pre2.getD myId dflt = v := by
        simp only [pre2, List.getD_eq_getElem?_getD, List.getElem?_append_left hmyId']
        simpa [List.getD_eq_getElem?_getD] using hpre_v
      have hacc2_inv : ∀ k < acc2.length,
          acc2.getD k 0 < (pre2.length - acc2.length) + k ∧
          p (pre2.getD ((pre2.length - acc2.length) + k) dflt) = pre2.getD (acc2.getD k 0) dflt := by
        intro k hk
        rw [hbase_eq]
        by_cases hk1 : k < acc.length
        · have hget : acc2.getD k 0 = acc.getD k 0 := by
            simp only [acc2, List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
          rw [hget]
          rcases hacc k hk1 with ⟨hlt, hp_eq⟩
          refine ⟨hlt, ?_⟩
          have hlt1 : pre'.length - acc.length + k < pre'.length := by omega
          have hlt2 : acc.getD k 0 < pre'.length := by omega
          change p ((pre' ++ c.verts).getD (pre'.length - acc.length + k) dflt) =
                 (pre' ++ c.verts).getD (acc.getD k 0) dflt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
          simpa [List.getD_eq_getElem?_getD] using hp_eq
        · by_cases hk2 : k = acc.length
          · subst hk2
            have hget : acc2.getD acc.length 0 = myId := by
              simp only [acc2, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
              simp
            rw [hget]
            have hidx : pre'.length - acc.length + acc.length = pre'.length := by omega
            rw [hidx]
            refine ⟨hmyId', ?_⟩
            have hc_at : pre2.getD pre'.length dflt = c.root := by
              rw [← hpre2_eq]
              simp only [pre1, List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _)]
              simp
            rw [hc_at, hpre2_v, hc_val.1]
          · set j := k - acc.length - 1
            have hj_lt : j < res_c.1.length := by
              simp only [acc2, List.length_append, List.length_cons] at hk; omega
            have hget : acc2.getD k 0 = res_c.1.getD j 0 := by
              have hge : acc.length ≤ k := by omega
              simp only [acc2, List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
              have hk_sub : k - acc.length = j + 1 := by omega
              rw [hk_sub]; rfl
            rw [hget]
            rcases hres_k j hj_lt with ⟨hlt, hp_eq⟩
            have hidx : pre'.length - acc.length + k = pre'.length + 1 + j := by omega
            rw [hidx]
            exact ⟨hlt, hp_eq⟩
      have hrec := ih acc2 pre2 hcs'_val hpre2_myId hpre2_v (by omega) hacc2_inv
      have hres2' : (c.toRTree.parentsListAux pre'.length (pre'.length + 1)).2 = pre2.length := hres2
      rw [hres2']
      have hfull_eq : pre2 ++ cs'.flatMap LTree.verts = pre' ++ (c.verts ++ cs'.flatMap LTree.verts) := by
        simp [pre2, List.append_assoc]
      rw [hfull_eq, hbase_eq] at hrec
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      rw [hrec.2.1, hacc2_len, List.length_append]; omega

/-- Build a canonical labeled tree rooted at `u` given a parent map `p` with strict Lyapunov `μ`. -/
noncomputable def vRank (μ : Fin 10 → ℝ) (u : Fin 10) : ℕ :=
  (Finset.univ.filter (fun j : Fin 10 => μ j < μ u)).card

lemma vRank_lt {μ : Fin 10 → ℝ} {a b : Fin 10} (h : μ a < μ b) : vRank μ a < vRank μ b := by
  unfold vRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hx h
  · intro heq
    have ha : a ∈ Finset.univ.filter (fun j : Fin 10 => μ j < μ b) := by simp [h]
    rw [← heq] at ha
    simp at ha

noncomputable def buildLTree (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) (u : Fin 10) : LTree :=
  let rawCh := (List.finRange 10).filter (fun c => decide (c ≠ r ∧ p c = u))
  let subtrees : List LTree := rawCh.attach.map fun ⟨c, hc⟩ =>
    have hlt : vRank μ c < vRank μ u := by
      have hmem : c ≠ r ∧ p c = u := by
        have := (List.mem_filter.mp hc).2
        exact of_decide_eq_true this
      exact vRank_lt (hmem.2 ▸ hp c hmem.1)
    buildLTree r p μ hp c
  let sorted := subtrees.mergeSort (fun a b => decide (treeKey a.toRTree ≤ treeKey b.toRTree))
  .mk u sorted
termination_by vRank μ u

lemma buildLTree_root (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) (u : Fin 10) :
    (buildLTree r p μ hp u).root = u := by
  rw [buildLTree]; rfl

lemma buildLTree_validParents (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    ∀ u : Fin 10, (buildLTree r p μ hp u).validParents p := by
  intro u
  induction hru : vRank μ u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rw [buildLTree]
    simp only [LTree.validParents]
    intro c hc
    have hc_sub : c ∈ ((List.finRange 10).filter (fun c => decide (c ≠ r ∧ p c = u))).attach.map
        (fun ⟨x, _⟩ => buildLTree r p μ hp x) :=
      (List.mergeSort_perm _ _).mem_iff.mp hc
    rcases List.mem_map.mp hc_sub with ⟨⟨x, hx⟩, _, rfl⟩
    have hx_prop : x ≠ r ∧ p x = u := of_decide_eq_true (List.mem_filter.mp hx).2
    refine ⟨by rw [buildLTree_root]; exact hx_prop.2, ?_⟩
    exact ih (vRank μ x) (hru ▸ vRank_lt (hx_prop.2 ▸ hp x hx_prop.1)) x rfl

lemma buildLTree_verts_props (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    ∀ u : Fin 10,
      (∀ x ∈ (buildLTree r p μ hp u).verts, x = u ∨ (x ≠ r ∧ μ x < μ u ∧ p x ∈ (buildLTree r p μ hp u).verts)) := by
  intro u
  induction hru : vRank μ u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro x hx
    rw [buildLTree] at hx
    simp only [LTree.verts, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hx_c⟩
    · left; rfl
    · right
      have hc_sub : c ∈ ((List.finRange 10).filter (fun c => decide (c ≠ r ∧ p c = u))).attach.map
          (fun ⟨y, _⟩ => buildLTree r p μ hp y) :=
        (List.mergeSort_perm _ _).mem_iff.mp hc
      rcases List.mem_map.mp hc_sub with ⟨⟨y, hy⟩, _, rfl⟩
      have hy_prop : y ≠ r ∧ p y = u := of_decide_eq_true (List.mem_filter.mp hy).2
      have hμy : μ y < μ u := hy_prop.2 ▸ hp y hy_prop.1
      have hih_y := ih (vRank μ y) (hru ▸ vRank_lt hμy) y rfl x hx_c
      rcases hih_y with rfl | ⟨hxr, hμx, hpx_y⟩
      · refine ⟨hy_prop.1, hμy, ?_⟩
        rw [hy_prop.2, buildLTree]; simp [LTree.verts]
      · refine ⟨hxr, lt_trans hμx hμy, ?_⟩
        rw [buildLTree]
        simp only [LTree.verts, List.mem_cons, List.mem_flatMap]
        right
        exact ⟨buildLTree r p μ hp y, hc, hpx_y⟩

lemma buildLTree_child_mem (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) (u x c : Fin 10)
    (hx : x ∈ (buildLTree r p μ hp u).verts) (hcr : c ≠ r) (hpc : p c = x) :
    c ∈ (buildLTree r p μ hp u).verts := by
  induction hru : vRank μ u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rw [buildLTree] at hx ⊢
    simp only [LTree.verts, List.mem_cons, List.mem_flatMap] at hx ⊢
    rcases hx with hxu | ⟨st, hst, hx_st⟩
    · right
      refine ⟨buildLTree r p μ hp c, ?_, ?_⟩
      · rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
        have hc_filt : c ∈ (List.finRange 10).filter (fun z => decide (z ≠ r ∧ p z = u)) := by
          simp [List.mem_filter, hcr, hpc, hxu]
        exact ⟨⟨c, hc_filt⟩, List.mem_attach _ _, rfl⟩
      · simpa [buildLTree_root] using LTree.root_mem_verts (buildLTree r p μ hp c)
    · right
      have hst_sub : st ∈ ((List.finRange 10).filter (fun z => decide (z ≠ r ∧ p z = u))).attach.map
          (fun ⟨y, _⟩ => buildLTree r p μ hp y) :=
        (List.mergeSort_perm _ _).mem_iff.mp hst
      rcases List.mem_map.mp hst_sub with ⟨⟨y, hy⟩, _, rfl⟩
      have hy_prop : y ≠ r ∧ p y = u := of_decide_eq_true (List.mem_filter.mp hy).2
      have hμy : μ y < μ u := hy_prop.2 ▸ hp y hy_prop.1
      exact ⟨buildLTree r p μ hp y, hst, ih (vRank μ y) (hru ▸ vRank_lt hμy) y hx_st rfl⟩

lemma buildLTree_all_mem (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    ∀ x : Fin 10, x ∈ (buildLTree r p μ hp r).verts := by
  intro x
  let above (z : Fin 10) : ℕ := (Finset.univ.filter (fun j : Fin 10 => μ z < μ j)).card
  induction ha : above x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hxr : x = r
    · rw [hxr]; simpa [buildLTree_root] using LTree.root_mem_verts (buildLTree r p μ hp r)
    · have hμ : μ x < μ (p x) := hp x hxr
      have habove : above (p x) < above x := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_trans hμ hj
        · intro heq
          have hpx : p x ∈ Finset.univ.filter (fun j : Fin 10 => μ x < μ j) := by simp [hμ]
          rw [← heq] at hpx; simp at hpx
      have hpx_mem : p x ∈ (buildLTree r p μ hp r).verts := ih (above (p x)) (ha ▸ habove) (p x) rfl
      exact buildLTree_child_mem r p μ hp r (p x) x hpx_mem hxr rfl

lemma buildLTree_disjoint_children (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) (u c1 c2 : Fin 10)
    (hc1r : c1 ≠ r) (hc2r : c2 ≠ r) (hpc1 : p c1 = u) (hpc2 : p c2 = u) (hne : c1 ≠ c2) :
    ∀ x, x ∈ (buildLTree r p μ hp c1).verts → x ∉ (buildLTree r p μ hp c2).verts := by
  intro x
  let above (z : Fin 10) : ℕ := (Finset.univ.filter (fun j : Fin 10 => μ z < μ j)).card
  induction ha : above x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro hx1 hx2
    have h1 := buildLTree_verts_props r p μ hp c1 x hx1
    have h2 := buildLTree_verts_props r p μ hp c2 x hx2
    rcases h1 with rfl | ⟨hxr, _, hpx1⟩
    · rcases h2 with hce | ⟨_, _, hpx2⟩
      · exact hne hce
      · rw [hpc1] at hpx2
        rcases buildLTree_verts_props r p μ hp c2 u hpx2 with huc2 | ⟨_, hμu, _⟩
        · have := hpc2 ▸ hp c2 hc2r; rw [huc2] at this; exact lt_irrefl _ this
        · have := hpc2 ▸ hp c2 hc2r; exact lt_asymm hμu this
    · rcases h2 with rfl | ⟨_, _, hpx2⟩
      · rw [hpc2] at hpx1
        rcases buildLTree_verts_props r p μ hp c1 u hpx1 with huc1 | ⟨_, hμu, _⟩
        · have := hpc1 ▸ hp c1 hc1r; rw [huc1] at this; exact lt_irrefl _ this
        · have := hpc1 ▸ hp c1 hc1r; exact lt_asymm hμu this
      · have hμ : μ x < μ (p x) := hp x hxr
        have habove : above (p x) < above x := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            exact lt_trans hμ hj
          · intro heq
            have hpx : p x ∈ Finset.univ.filter (fun j : Fin 10 => μ x < μ j) := by simp [hμ]
            rw [← heq] at hpx; simp at hpx
        exact ih (above (p x)) (ha ▸ habove) (p x) rfl hpx1 hpx2

lemma buildLTree_nodup (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    ∀ u : Fin 10, (buildLTree r p μ hp u).verts.Nodup := by
  intro u
  induction hru : vRank μ u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rw [buildLTree]
    simp only [LTree.verts, List.nodup_cons]
    set rawCh := (List.finRange 10).filter (fun c => decide (c ≠ r ∧ p c = u))
    set subtrees := rawCh.attach.map fun ⟨c, hc⟩ => buildLTree r p μ hp c
    set sorted := subtrees.mergeSort (fun a b => decide (treeKey a.toRTree ≤ treeKey b.toRTree))
    have hperm : sorted.Perm subtrees := List.mergeSort_perm _ _
    have hu_not_mem : u ∉ sorted.flatMap LTree.verts := by
      intro hmem
      rcases List.mem_flatMap.mp hmem with ⟨st, hst, hu_st⟩
      rcases List.mem_map.mp (hperm.mem_iff.mp hst) with ⟨⟨c, hc⟩, _, rfl⟩
      have hc_prop : c ≠ r ∧ p c = u := of_decide_eq_true (List.mem_filter.mp hc).2
      have hμc : μ c < μ u := hc_prop.2 ▸ hp c hc_prop.1
      rcases buildLTree_verts_props r p μ hp c u hu_st with huc | ⟨_, hμu, _⟩
      · rw [huc] at hμc; exact lt_irrefl _ hμc
      · exact lt_asymm hμc hμu
    refine ⟨hu_not_mem, ?_⟩
    -- Nodup of sorted.flatMap LTree.verts ↔ Nodup of subtrees.flatMap LTree.verts
    have hflat_perm : (sorted.flatMap LTree.verts).Perm (subtrees.flatMap LTree.verts) := by
      have aux : ∀ {l1 l2 : List LTree}, l1.Perm l2 → (l1.flatMap LTree.verts).Perm (l2.flatMap LTree.verts) := by
        intro l1 l2 hp
        induction hp with
        | nil => exact List.Perm.nil
        | cons x _ ihp => exact List.Perm.append_left _ ihp
        | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.Perm.append_right _ List.perm_append_comm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact aux hperm
    rw [hflat_perm.nodup_iff]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro st hst
      rcases List.mem_map.mp hst with ⟨⟨c, hc⟩, _, rfl⟩
      have hc_prop : c ≠ r ∧ p c = u := of_decide_eq_true (List.mem_filter.mp hc).2
      exact ih (vRank μ c) (hru ▸ vRank_lt (hc_prop.2 ▸ hp c hc_prop.1)) c rfl
    · have hraw_nd : rawCh.Nodup := (List.nodup_finRange 10).filter _
      have hattach_nd : rawCh.attach.Nodup := List.nodup_attach.mpr hraw_nd
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hattach_nd)
      intro a b _ _ hab x hx1 hx2
      have hne : a.1 ≠ b.1 := fun heq => hab (Subtype.ext heq)
      have ha_prop : a.1 ≠ r ∧ p a.1 = u := of_decide_eq_true (List.mem_filter.mp a.2).2
      have hb_prop : b.1 ≠ r ∧ p b.1 = u := of_decide_eq_true (List.mem_filter.mp b.2).2
      exact buildLTree_disjoint_children r p μ hp u a.1 b.1 ha_prop.1 hb_prop.1 ha_prop.2 hb_prop.2 hne x hx1 hx2

lemma buildLTree_size_le_10 (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) (u : Fin 10) :
    (buildLTree r p μ hp u).toRTree.size ≤ 10 := by
  rw [← LTree.verts_length_eq_size]
  have hnd := buildLTree_nodup r p μ hp u
  have hcard : (buildLTree r p μ hp u).verts.length = (buildLTree r p μ hp u).verts.toFinset.card :=
    (List.toFinset_card_of_nodup hnd).symm
  rw [hcard]
  have hle := Finset.card_le_univ (buildLTree r p μ hp u).verts.toFinset
  simpa using hle

lemma buildLTree_mem_allCanonTrees (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    ∀ u : Fin 10, (buildLTree r p μ hp u).toRTree ∈ allCanonTrees (buildLTree r p μ hp u).toRTree.size := by
  intro u
  induction hru : vRank μ u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    have hsz_le := buildLTree_size_le_10 r p μ hp u
    have hsz_pos := (buildLTree r p μ hp u).toRTree.size_pos
    set rawCh := (List.finRange 10).filter (fun c => decide (c ≠ r ∧ p c = u))
    set subtrees := rawCh.attach.map fun ⟨c, hc⟩ => buildLTree r p μ hp c
    set sorted := subtrees.mergeSort (fun a b => decide (treeKey a.toRTree ≤ treeKey b.toRTree))
    have hlt_eq : buildLTree r p μ hp u = LTree.mk u sorted := by
      rw [buildLTree]
    rw [hlt_eq] at hsz_le hsz_pos ⊢
    simp only [LTree.toRTree] at hsz_le hsz_pos ⊢
    apply mk_mem_allCanonTrees hsz_pos hsz_le (by rw [RTree.size]; omega)
    · intro c hc
      rcases List.mem_map.mp hc with ⟨st, hst, rfl⟩
      rcases List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hst) with ⟨⟨x, hx⟩, _, rfl⟩
      have hx_prop : x ≠ r ∧ p x = u := of_decide_eq_true (List.mem_filter.mp hx).2
      exact ih (vRank μ x) (hru ▸ vRank_lt (hx_prop.2 ▸ hp x hx_prop.1)) x rfl
    · rw [List.pairwise_map]
      have hpw := List.pairwise_mergeSort (le := fun a b : LTree => decide (treeKey a.toRTree ≤ treeKey b.toRTree))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        subtrees
      exact hpw.imp (by intro a b h; simpa using h)

lemma buildLTree_root_verts_length (r : Fin 10) (p : Fin 10 → Fin 10) (μ : Fin 10 → ℝ)
    (hp : ∀ i, i ≠ r → μ i < μ (p i)) :
    (buildLTree r p μ hp r).verts.length = 10 := by
  have hle : (buildLTree r p μ hp r).verts.length ≤ 10 := by
    rw [LTree.verts_length_eq_size]
    exact buildLTree_size_le_10 r p μ hp r
  have hge : 10 ≤ (buildLTree r p μ hp r).verts.length := by
    have hnd := buildLTree_nodup r p μ hp r
    have hcard : (buildLTree r p μ hp r).verts.length = (buildLTree r p μ hp r).verts.toFinset.card :=
      (List.toFinset_card_of_nodup hnd).symm
    have huniv : (buildLTree r p μ hp r).verts.toFinset = Finset.univ := by
      ext x
      simp [buildLTree_all_mem r p μ hp x]
    rw [hcard, huniv]
    simp
  omega

/-! ## Section 6: Matrix Construction & Main Theorem Bridge -/

def buildMatrix (par α : List ℕ) : List (List Int) :=
  let pa := List.zip par α
  (List.zipIdx pa).map fun ((pr, ar), r) =>
    let ari : Int := ar
    (List.zipIdx pa).map fun ((pc, ac), c) =>
      let aci : Int := ac
      (if r == c then 2 * ari else 0) +
      (if pr == 0 then ari else 0) +
      (if pc == 0 then aci else 0) -
      (if pr == c + 1 then ari else 0) -
      (if pc == r + 1 then aci else 0)

lemma buildMatrix_getEntry {par α : List ℕ} (hpar : par.length = 9) (hα : α.length = 9)
    {r c : ℕ} (hr : r < 9) (hc : c < 9) :
    getEntry (buildMatrix par α) r c =
      (if r = c then 2 * (α.getD r 0 : Int) else 0) +
      (if par.getD r 0 = 0 then (α.getD r 0 : Int) else 0) +
      (if par.getD c 0 = 0 then (α.getD c 0 : Int) else 0) -
      (if par.getD r 0 = c + 1 then (α.getD r 0 : Int) else 0) -
      (if par.getD c 0 = r + 1 then (α.getD c 0 : Int) else 0) := by
  have hzip_len : (List.zip par α).length = 9 := by simp [hpar, hα]
  have hzi_len : (List.zipIdx (List.zip par α)).length = 9 := by simp [hzip_len]
  have hzi_get : ∀ i (hi : i < 9),
      (List.zipIdx (List.zip par α))[i]'(by omega) = ((par.getD i 0, α.getD i 0), i) := by
    intro i hi
    simp [List.getElem_zipIdx, List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < par.length),
      List.getElem?_eq_getElem (by omega : i < α.length)]
  have hlen_outer : (buildMatrix par α).length = 9 := by simp [buildMatrix, hzi_len]
  have hrow : (buildMatrix par α).getD r [] =
      (List.zipIdx (List.zip par α)).map fun ((pc, ac), c) =>
        let ari : Int := α.getD r 0
        let aci : Int := ac
        (if r == c then 2 * ari else 0) +
        (if par.getD r 0 == 0 then ari else 0) +
        (if pc == 0 then aci else 0) -
        (if par.getD r 0 == c + 1 then ari else 0) -
        (if pc == r + 1 then aci else 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [buildMatrix, List.getElem_map, hzi_get r hr]
  unfold getEntry
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hzi_len, hc]),
    Option.getD_some, List.getElem_map, hzi_get c hc]
  simp only [beq_iff_eq]

lemma buildMatrix_isSym {par α : List ℕ} (hpar : par.length = 9) (hα : α.length = 9) :
    isSym 9 (buildMatrix par α) := by
  have hzip_len : (List.zip par α).length = 9 := by simp [hpar, hα]
  refine ⟨by simp [buildMatrix, hzip_len], ?_⟩
  intro r hr
  refine ⟨?_, ?_⟩
  · have hlen_outer : (buildMatrix par α).length = 9 := by simp [buildMatrix, hzip_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp [buildMatrix, hzip_len]
  · intro c hc
    rw [buildMatrix_getEntry hpar hα hr hc, buildMatrix_getEntry hpar hα hc hr]
    by_cases hrc : r = c
    · subst hrc; ring
    · have hcr : c ≠ r := Ne.symm hrc
      simp only [hrc, hcr, ↓reduceIte]
      ring

lemma buildMatrix_quadForm {par α : List ℕ}
    (hpar : par.length = 9) (hα : α.length = 9)
    (hpar_lt : ∀ k < 9, par.getD k 0 < 10)
    (y : Fin 10 → ℝ) (hy_sum : ∑ i : Fin 10, y i = 0) :
    quadForm 9 (buildMatrix par α) (fun k => y k.succ) =
      2 * ∑ k : Fin 9, (α.getD k.val 0 : ℝ) *
        (y k.succ ^ 2 - y k.succ * y ⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩) := by
  have hy0 : ∑ c : Fin 9, y c.succ = -y 0 := by
    rw [Fin.sum_univ_succ] at hy_sum
    linarith
  unfold quadForm
  have hterm : ∀ r c : Fin 9,
      (getEntry (buildMatrix par α) r.val c.val : ℝ) * y r.succ * y c.succ =
      (if r = c then 2 * (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) +
      (if par.getD r.val 0 = 0 then (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) +
      (if par.getD c.val 0 = 0 then (α.getD c.val 0 : ℝ) * y r.succ * y c.succ else 0) -
      (if par.getD r.val 0 = c.val + 1 then (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) -
      (if par.getD c.val 0 = r.val + 1 then (α.getD c.val 0 : ℝ) * y r.succ * y c.succ else 0) := by
    intro r c
    rw [buildMatrix_getEntry hpar hα r.isLt c.isLt]
    have hrc : (r.val = c.val) ↔ (r = c) := Fin.ext_iff.symm
    simp only [hrc, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Int.cast_zero]
    split_ifs <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Term 1: diagonal
  have h1 : ∑ r : Fin 9, ∑ c : Fin 9, (if r = c then 2 * (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) =
      ∑ r : Fin 9, 2 * (α.getD r.val 0 : ℝ) * y r.succ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq Finset.univ r]
    simp [sq, mul_assoc]
  -- Term 2: pr = 0
  have h2 : ∑ r : Fin 9, ∑ c : Fin 9, (if par.getD r.val 0 = 0 then (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) =
      ∑ r : Fin 9, if par.getD r.val 0 = 0 then -(α.getD r.val 0 : ℝ) * y r.succ * y 0 else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp0 : par.getD r.val 0 = 0
    · simp only [hp0, ↓reduceIte]
      rw [← Finset.mul_sum, hy0]; ring
    · simp only [hp0, ↓reduceIte, Finset.sum_const_zero]
  -- Term 3: pc = 0 (swap sums)
  have h3 : ∑ r : Fin 9, ∑ c : Fin 9, (if par.getD c.val 0 = 0 then (α.getD c.val 0 : ℝ) * y r.succ * y c.succ else 0) =
      ∑ c : Fin 9, if par.getD c.val 0 = 0 then -(α.getD c.val 0 : ℝ) * y c.succ * y 0 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp0 : par.getD c.val 0 = 0
    · simp only [hp0, ↓reduceIte]
      have hpull : ∑ r : Fin 9, (α.getD c.val 0 : ℝ) * y r.succ * y c.succ =
          ((α.getD c.val 0 : ℝ) * y c.succ) * ∑ r : Fin 9, y r.succ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hpull, hy0]; ring
    · simp only [hp0, ↓reduceIte, Finset.sum_const_zero]
  -- Term 4: pr = c + 1
  have h4 : ∑ r : Fin 9, ∑ c : Fin 9, (if par.getD r.val 0 = c.val + 1 then (α.getD r.val 0 : ℝ) * y r.succ * y c.succ else 0) =
      ∑ r : Fin 9, if par.getD r.val 0 = 0 then 0 else (α.getD r.val 0 : ℝ) * y r.succ * y ⟨par.getD r.val 0, hpar_lt r.val r.isLt⟩ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hp0 : par.getD r.val 0 = 0
    · simp only [hp0, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => by simp
    · simp only [hp0, ↓reduceIte]
      have hlt9 : par.getD r.val 0 - 1 < 9 := by have := hpar_lt r.val r.isLt; omega
      let c0 : Fin 9 := ⟨par.getD r.val 0 - 1, hlt9⟩
      have hcond : ∀ c : Fin 9, (par.getD r.val 0 = c.val + 1) ↔ (c = c0) := by
        intro c; simp only [Fin.ext_iff, c0]; omega
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' Finset.univ c0]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hc0_succ : c0.succ = ⟨par.getD r.val 0, hpar_lt r.val r.isLt⟩ := by
        ext; change (par.getD r.val 0 - 1) + 1 = par.getD r.val 0; omega
      rw [hc0_succ]
  -- Term 5: pc = r + 1 (swap sums)
  have h5 : ∑ r : Fin 9, ∑ c : Fin 9, (if par.getD c.val 0 = r.val + 1 then (α.getD c.val 0 : ℝ) * y r.succ * y c.succ else 0) =
      ∑ c : Fin 9, if par.getD c.val 0 = 0 then 0 else (α.getD c.val 0 : ℝ) * y c.succ * y ⟨par.getD c.val 0, hpar_lt c.val c.isLt⟩ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hp0 : par.getD c.val 0 = 0
    · simp only [hp0, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => by simp
    · simp only [hp0, ↓reduceIte]
      have hlt9 : par.getD c.val 0 - 1 < 9 := by have := hpar_lt c.val c.isLt; omega
      let r0 : Fin 9 := ⟨par.getD c.val 0 - 1, hlt9⟩
      have hcond : ∀ r : Fin 9, (par.getD c.val 0 = r.val + 1) ↔ (r = r0) := by
        intro r; simp only [Fin.ext_iff, r0]; omega
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' Finset.univ r0]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hr0_succ : r0.succ = ⟨par.getD c.val 0, hpar_lt c.val c.isLt⟩ := by
        ext; change (par.getD c.val 0 - 1) + 1 = par.getD c.val 0; omega
      rw [hr0_succ]; ring
  rw [h1, h2, h3, h4, h5]
  rw [Finset.mul_sum]
  have hcombine : ∀ k : Fin 9,
      2 * ((α.getD k.val 0 : ℝ) * (y k.succ ^ 2 - y k.succ * y ⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩)) =
      2 * (α.getD k.val 0 : ℝ) * y k.succ ^ 2 +
      (if par.getD k.val 0 = 0 then -(α.getD k.val 0 : ℝ) * y k.succ * y 0 else 0) +
      (if par.getD k.val 0 = 0 then -(α.getD k.val 0 : ℝ) * y k.succ * y 0 else 0) -
      (if par.getD k.val 0 = 0 then 0 else (α.getD k.val 0 : ℝ) * y k.succ * y ⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩) -
      (if par.getD k.val 0 = 0 then 0 else (α.getD k.val 0 : ℝ) * y k.succ * y ⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩) := by
    intro k
    by_cases hp0 : par.getD k.val 0 = 0
    · have hz : (⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩ : Fin 10) = 0 := by ext; exact hp0
      rw [hz]; simp only [hp0, ↓reduceIte]; ring
    · simp only [hp0, ↓reduceIte]; ring
  simp_rw [hcombine, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem no_monostable_of_all_trees_certified
    (hcerts : ∀ t ∈ allCanonTrees 10, ∃ α : List ℕ, α.length = 9 ∧ bareissSPD 9 1 (buildMatrix t.parents α) = true) :
    ¬ ∃ s : Simplex 9, IsMonostable s.1 := by
  rintro ⟨s, ⟨r, _, huniq⟩⟩
  rcases dual_vecs_of_simplex (by omega) s with ⟨w, hw_sum, hw_ne0, _, hunstable⟩
  -- For every i ≠ r, i is unstable, so pick parent p i with ‖w i‖^2 ≤ inner (w i) (w (p i)) and ‖w i‖ < ‖w (p i)‖
  have hex_p : ∀ i : Fin 10, ∃ j : Fin 10, i ≠ r → ‖w i‖ ^ 2 ≤ inner ℝ (w i) (w j) ∧ ‖w i‖ < ‖w j‖ := by
    intro i
    by_cases hir : i = r
    · exact ⟨r, fun h => absurd hir h⟩
    · have hnot : ¬ IsStableFacet s.1 i := fun hs => hir (huniq i hs)
      rcases hunstable i hnot with ⟨j, _, hge, hlt⟩
      exact ⟨j, fun _ => ⟨hge, hlt⟩⟩
  choose p hp_spec using hex_p
  let μ : Fin 10 → ℝ := fun i => ‖w i‖
  have hp_lt : ∀ i, i ≠ r → μ i < μ (p i) := fun i hi => (hp_spec i hi).2
  have hp_ge : ∀ i, i ≠ r → ‖w i‖ ^ 2 ≤ inner ℝ (w i) (w (p i)) := fun i hi => (hp_spec i hi).1
  -- Build the canonical labeled tree at r
  let lt := buildLTree r p μ hp_lt r
  have hlt_len : lt.verts.length = 10 := buildLTree_root_verts_length r p μ hp_lt
  have hlt_sz : lt.toRTree.size = 10 := by rw [← LTree.verts_length_eq_size, hlt_len]
  have hlt_mem : lt.toRTree ∈ allCanonTrees 10 := by
    have := buildLTree_mem_allCanonTrees r p μ hp_lt r
    rwa [hlt_sz] at this
  rcases hcerts lt.toRTree hlt_mem with ⟨α, hα_len, hspd⟩
  -- Extract parent-index correspondence for lt.verts
  have hpspec := parentsListAux_spec p r lt (buildLTree_validParents r p μ hp_lt r) [r] 0
    (by simp) (by simp [lt, buildLTree_root])
  have hfull_eq : [r] ++ lt.verts.tail = lt.verts := by
    have hroot : lt.root = r := buildLTree_root r p μ hp_lt r
    conv_rhs => rw [LTree.verts_head lt, hroot]
    rfl
  rw [hfull_eq] at hpspec
  set par := lt.toRTree.parents
  have htail_len : lt.verts.tail.length = 9 := by rw [List.length_tail, hlt_len]
  have hpar_eq_aux : par = (lt.toRTree.parentsListAux 0 1).1 := rfl
  have hpar_len : par.length = 9 := by
    rw [hpar_eq_aux]
    exact hpspec.2.1.trans htail_len
  have hpar_lt : ∀ k < 9, par.getD k 0 < 10 := by
    intro k hk
    have hlt_len' : k < (lt.toRTree.parentsListAux 0 1).1.length := by
      rw [← hpar_eq_aux, hpar_len]; exact hk
    have h1 := (hpspec.2.2 k hlt_len').1
    simp only [List.length_singleton] at h1
    rw [← hpar_eq_aux] at h1
    omega
  -- Define the bijection σ : Fin 10 → Fin 10 given by lt.verts
  let σ : Fin 10 → Fin 10 := fun i => lt.verts.getD i.val r
  have hσ_bij : Function.Bijective σ := by
    have hinj : Function.Injective σ := by
      intro a b hab
      have hnd := buildLTree_nodup r p μ hp_lt r
      have ha : a.val < lt.verts.length := by omega
      have hb : b.val < lt.verts.length := by omega
      have hab' : lt.verts[a.val]'ha = lt.verts[b.val]'hb := by
        simpa [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab')
    exact Finite.injective_iff_bijective.mp hinj
  have hσ_sum : ∑ i : Fin 10, w (σ i) = 0 := by
    have h1 := Equiv.sum_comp (Equiv.ofBijective σ hσ_bij) w
    simpa [Equiv.ofBijective_apply] using h1.trans hw_sum
  have hσ_ne_r : ∀ k : Fin 9, σ k.succ ≠ r := by
    intro k hk
    have h0 : σ 0 = r := by
      have hroot : lt.root = r := buildLTree_root r p μ hp_lt r
      have hhd : lt.verts = r :: lt.verts.tail := by rw [← hroot]; exact LTree.verts_head lt
      change lt.verts.getD 0 r = r
      rw [hhd]; rfl
    exact Fin.succ_ne_zero k (hσ_bij.1 (hk.trans h0.symm))
  have hσ_par : ∀ k : Fin 9, p (σ k.succ) = σ ⟨par.getD k.val 0, hpar_lt k.val k.isLt⟩ := by
    intro k
    have hlt_len' : k.val < (lt.toRTree.parentsListAux 0 1).1.length := by
      rw [← hpar_eq_aux, hpar_len]; exact k.isLt
    have h1 := (hpspec.2.2 k.val hlt_len').2
    simp only [List.length_singleton] at h1
    rw [← hpar_eq_aux] at h1
    have hadd : 1 + k.val = k.val + 1 := by omega
    rw [hadd] at h1
    exact h1
  -- Apply bareissSPD_sound coordinate-wise across coord : Fin 9
  have hsym := buildMatrix_isSym hpar_len hα_len
  have hcoord_nonneg : ∀ coord : Fin 9,
      0 ≤ quadForm 9 (buildMatrix par α) (fun k => (w (σ k.succ)).ofLp coord) :=
    fun coord => (bareissSPD_sound 9 1 _ (by omega) hsym hspd _).1
  -- Since w (σ 1) ≠ 0, some coordinate is nonzero, so the sum of quadForms is strictly positive!
  have hne0_1 : w (σ (1 : Fin 10)) ≠ 0 := hw_ne0 _
  have hex_coord : ∃ coord : Fin 9, (w (σ (1 : Fin 10))).ofLp coord ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne0_1
    ext coord
    exact hall coord
  rcases hex_coord with ⟨c0, hc0⟩
  have hpos_c0 : 0 < quadForm 9 (buildMatrix par α) (fun k => (w (σ k.succ)).ofLp c0) := by
    rcases lt_or_eq_of_le (hcoord_nonneg c0) with h | heq
    · exact h
    · exfalso
      have hzero := (bareissSPD_sound 9 1 _ (by omega) hsym hspd _).2 heq.symm
      have h0 := congrFun hzero 0
      exact hc0 h0
  have hsum_pos : 0 < ∑ coord : Fin 9, quadForm 9 (buildMatrix par α) (fun k => (w (σ k.succ)).ofLp coord) :=
    Finset.sum_pos' (fun c _ => hcoord_nonneg c) ⟨c0, Finset.mem_univ c0, hpos_c0⟩
  -- On the other hand, summing buildMatrix_quadForm over coord : Fin 9 gives ≤ 0!
  have hcoord_sum : ∀ coord : Fin 9, ∑ i : Fin 10, (w (σ i)).ofLp coord = 0 := by
    intro coord
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 9) => u.ofLp coord) hσ_sum
    simpa using h1
  have hsum_eq :
      ∑ coord : Fin 9, quadForm 9 (buildMatrix par α) (fun k => (w (σ k.succ)).ofLp coord) =
      2 * ∑ k : Fin 9, (α.getD k.val 0 : ℝ) *
        (‖w (σ k.succ)‖ ^ 2 - inner ℝ (w (σ k.succ)) (w (p (σ k.succ)))) := by
    have hstep : ∀ coord : Fin 9,
        quadForm 9 (buildMatrix par α) (fun k => (w (σ k.succ)).ofLp coord) =
        2 * ∑ k : Fin 9, (α.getD k.val 0 : ℝ) *
          ((w (σ k.succ)).ofLp coord ^ 2 -
           (w (σ k.succ)).ofLp coord * (w (p (σ k.succ))).ofLp coord) := by
      intro coord
      rw [buildMatrix_quadForm hpar_len hα_len hpar_lt (fun i => (w (σ i)).ofLp coord) (hcoord_sum coord)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hσ_par k]
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have hnorm : ∑ coord : Fin 9, (w (σ k.succ)).ofLp coord ^ 2 = ‖w (σ k.succ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun c _ => by rw [Real.norm_eq_abs, sq_abs]
    have hinner : ∑ coord : Fin 9, (w (σ k.succ)).ofLp coord * (w (p (σ k.succ))).ofLp coord =
        inner ℝ (w (σ k.succ)) (w (p (σ k.succ))) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hnorm, hinner]
  have hsum_le :
      2 * ∑ k : Fin 9, (α.getD k.val 0 : ℝ) *
        (‖w (σ k.succ)‖ ^ 2 - inner ℝ (w (σ k.succ)) (w (p (σ k.succ)))) ≤ 0 := by
    have hterm_le : ∀ k : Fin 9,
        (α.getD k.val 0 : ℝ) * (‖w (σ k.succ)‖ ^ 2 - inner ℝ (w (σ k.succ)) (w (p (σ k.succ)))) ≤ 0 := by
      intro k
      have hα_nn : (0 : ℝ) ≤ (α.getD k.val 0 : ℝ) := Nat.cast_nonneg _
      have hdiff_le : ‖w (σ k.succ)‖ ^ 2 - inner ℝ (w (σ k.succ)) (w (p (σ k.succ))) ≤ 0 :=
        sub_nonpos.mpr (hp_ge (σ k.succ) (hσ_ne_r k))
      exact mul_nonpos_of_nonneg_of_nonpos hα_nn hdiff_le
    linarith [Finset.sum_nonpos (s := Finset.univ) (fun k _ => hterm_le k)]
  linarith


/-! ## Section 7: Exhaustive Bareiss Certificates for All 719 Rooted Trees on 10 Vertices -/

def checkCert (c : List ℕ × List ℕ) : Bool :=
  c.2.length == 9 && bareissSPD 9 1 (buildMatrix c.1 c.2)

def certsA_0 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 5, 9, 11, 10, 9, 8, 6, 5]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 7], [1, 5, 10, 11, 11, 10, 9, 4, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 6], [1, 4, 8, 9, 9, 8, 5, 4, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 6], [2, 9, 16, 19, 18, 17, 6, 6, 6]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 5], [2, 9, 16, 19, 18, 12, 10, 8, 7]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 5], [1, 5, 8, 10, 10, 6, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 8], [1, 5, 8, 10, 10, 5, 4, 5, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 5], [1, 5, 9, 10, 10, 5, 4, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 5], [1, 4, 8, 9, 9, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 4], [1, 5, 9, 10, 7, 6, 5, 4, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 4], [1, 5, 9, 10, 8, 7, 3, 3, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 4], [1, 4, 8, 9, 6, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 4], [1, 5, 8, 9, 7, 3, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 8], [1, 5, 9, 11, 6, 5, 4, 5, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 4], [1, 5, 8, 9, 5, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 4, 8], [1, 5, 8, 9, 5, 3, 3, 4, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 4, 4], [1, 5, 8, 10, 5, 3, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 7, 4], [1, 5, 8, 9, 4, 3, 4, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 4, 4], [1, 4, 7, 8, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 4, 4, 4], [1, 4, 7, 8, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 3], [1, 5, 9, 8, 7, 6, 5, 4, 4]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 3], [1, 4, 8, 7, 6, 5, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 3], [1, 5, 8, 7, 7, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 3], [1, 5, 9, 7, 7, 3, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 3], [1, 5, 9, 8, 5, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 4, 3], [1, 5, 9, 8, 5, 3, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 7, 3], [1, 5, 9, 8, 4, 3, 4, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 4, 3], [1, 6, 10, 8, 4, 3, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 4, 4, 4, 3], [1, 5, 8, 7, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 3, 8], [1, 5, 8, 6, 5, 4, 3, 4, 3])
]
lemma certsA_0_ok : certsA_0.all checkCert = true := by decide

def certsA_1 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 6, 3, 3], [1, 5, 9, 6, 5, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 3, 8], [1, 5, 9, 6, 6, 3, 3, 4, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 3, 3], [1, 4, 7, 5, 4, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 3, 8], [1, 4, 7, 5, 3, 2, 2, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 3, 3], [1, 5, 8, 5, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 4, 3, 8], [1, 6, 10, 7, 3, 3, 3, 4, 3]),
  ([0, 1, 2, 3, 4, 4, 4, 3, 3], [1, 4, 7, 5, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 8], [1, 4, 7, 4, 3, 2, 4, 3, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 7], [1, 4, 7, 4, 3, 2, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 7, 7], [1, 6, 10, 6, 3, 3, 6, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 3], [1, 5, 8, 4, 3, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 3, 3], [1, 4, 7, 3, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 7, 3], [1, 4, 7, 4, 2, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 3, 3], [1, 5, 7, 4, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 3, 8], [1, 4, 7, 3, 2, 3, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 3, 3], [1, 5, 7, 3, 2, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 3, 3], [1, 5, 8, 3, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 5, 8, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 2], [1, 5, 6, 7, 6, 5, 4, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 2], [1, 5, 7, 7, 7, 6, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 2], [1, 5, 7, 8, 7, 4, 3, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 2], [1, 4, 6, 6, 6, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 2], [1, 4, 6, 6, 4, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 5, 4, 2], [1, 4, 6, 6, 4, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 7, 2], [1, 4, 6, 6, 3, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 4, 2], [1, 5, 6, 7, 3, 2, 2, 2, 3]),
  ([0, 1, 2, 3, 4, 4, 4, 4, 2], [1, 4, 6, 6, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 3, 2], [1, 5, 6, 5, 4, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 5, 3, 2], [1, 5, 6, 5, 4, 2, 2, 2, 3]),
  ([0, 1, 2, 3, 4, 5, 4, 3, 2], [1, 5, 7, 5, 3, 2, 2, 2, 3])
]
lemma certsA_1_ok : certsA_1.all checkCert = true := by decide

def certsA_2 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 4, 4, 3, 2], [1, 5, 6, 5, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 2], [1, 5, 7, 4, 3, 2, 3, 2, 3]),
  ([0, 1, 2, 3, 4, 5, 3, 3, 2], [1, 5, 6, 3, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 7, 2], [1, 5, 6, 4, 2, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 3, 2], [1, 5, 6, 4, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 3, 2], [1, 5, 6, 3, 2, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 3, 2], [1, 5, 7, 3, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 3, 3, 2], [1, 6, 7, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 2, 8], [1, 5, 5, 5, 4, 3, 2, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 2, 2], [1, 5, 5, 5, 4, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 5, 2, 8], [1, 5, 5, 5, 4, 2, 2, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 5, 2, 2], [1, 5, 5, 5, 4, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 2, 8], [1, 4, 5, 5, 3, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 2, 2], [1, 5, 5, 5, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 4, 2, 8], [1, 5, 5, 5, 2, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 4, 4, 2, 2], [1, 5, 5, 5, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 2, 8], [1, 5, 5, 3, 3, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 2, 2], [1, 5, 5, 3, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 2, 8], [1, 5, 5, 4, 2, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 2, 2], [1, 6, 5, 4, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 2, 8], [1, 5, 5, 3, 2, 3, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 2, 2], [1, 6, 5, 3, 2, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 2, 8], [1, 6, 6, 3, 2, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 2, 2], [1, 5, 5, 2, 1, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 3, 2, 8], [1, 6, 6, 2, 2, 2, 2, 3, 2]),
  ([0, 1, 2, 3, 3, 3, 3, 2, 2], [1, 5, 5, 1, 1, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 2, 7, 8], [1, 5, 5, 4, 3, 2, 4, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 2, 7, 7], [1, 5, 4, 3, 3, 2, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 2, 7, 2], [1, 5, 4, 4, 3, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 2, 2, 2], [1, 5, 3, 3, 2, 1, 2, 2, 2])
]
lemma certsA_2_ok : certsA_2.all checkCert = true := by decide

def certsA_3 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 4, 2, 7, 8], [1, 5, 4, 4, 2, 2, 3, 3, 2]),
  ([0, 1, 2, 3, 4, 4, 2, 7, 7], [1, 5, 4, 4, 2, 2, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 2, 7, 2], [1, 6, 4, 4, 2, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 2, 2, 2], [1, 5, 4, 3, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 7, 8], [1, 5, 4, 3, 2, 2, 3, 3, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 7, 7], [1, 4, 4, 2, 1, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 7, 2], [1, 5, 4, 2, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 2, 2], [1, 5, 4, 2, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 7, 8], [1, 6, 5, 2, 2, 2, 3, 3, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 7, 7], [1, 6, 5, 2, 2, 2, 4, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 7, 2], [1, 5, 4, 1, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 2, 2], [1, 6, 4, 1, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 7, 2], [1, 4, 3, 2, 2, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 6, 2], [1, 5, 3, 2, 2, 3, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 6, 2], [1, 7, 4, 2, 2, 4, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 2, 8], [1, 5, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 2, 2], [1, 6, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 2, 2, 2], [1, 6, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 2, 8], [1, 5, 3, 1, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 2, 2], [1, 6, 3, 1, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 2, 2, 2], [1, 5, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 7, 2], [1, 6, 2, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 2, 5, 2, 2, 2], [1, 5, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 2, 2], [1, 6, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 2, 2], [1, 5, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 1], [1, 5, 7, 7, 7, 5, 4, 3, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 1], [1, 4, 6, 6, 5, 4, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 1], [1, 4, 6, 6, 5, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 1], [1, 4, 6, 6, 6, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 1], [1, 4, 6, 6, 4, 3, 2, 2, 1])
]
lemma certsA_3_ok : certsA_3.all checkCert = true := by decide

def certsA_4 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 5, 4, 1], [1, 4, 6, 6, 4, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 7, 1], [1, 4, 6, 6, 3, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 4, 1], [1, 4, 6, 6, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 4, 1], [1, 4, 6, 6, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 3, 1], [1, 4, 7, 5, 4, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 3, 1], [1, 4, 6, 4, 4, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 3, 1], [1, 4, 6, 5, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 3, 1], [1, 5, 7, 5, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 1], [1, 4, 6, 4, 3, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 3, 1], [1, 5, 7, 4, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 7, 1], [1, 5, 6, 4, 2, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 3, 1], [1, 5, 7, 4, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 3, 1], [1, 5, 7, 3, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 3, 1], [1, 5, 7, 3, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 3, 3, 1], [1, 6, 8, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 6, 2, 1], [1, 3, 4, 4, 3, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 2, 1], [1, 4, 5, 5, 4, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 2, 1], [1, 5, 5, 5, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 2, 1], [1, 4, 4, 4, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 2, 1], [1, 4, 4, 3, 2, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 2, 1], [1, 4, 5, 3, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 2, 1], [1, 4, 5, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 2, 1], [1, 5, 5, 2, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 2, 1], [1, 6, 7, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 2, 7, 1], [1, 4, 4, 3, 2, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 2, 2, 1], [1, 5, 4, 3, 2, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 7, 1], [1, 4, 4, 3, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 2, 1], [1, 4, 3, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 7, 1], [1, 5, 4, 2, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 2, 1], [1, 4, 3, 2, 1, 1, 1, 1, 1])
]
lemma certsA_4_ok : certsA_4.all checkCert = true := by decide

def certsA_5 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 3, 2, 7, 1], [1, 6, 5, 2, 2, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 2, 1], [1, 7, 5, 2, 2, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 7, 1], [1, 4, 3, 2, 1, 3, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 6, 1], [1, 6, 4, 3, 2, 4, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 6, 1], [1, 4, 3, 1, 1, 3, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 2, 1], [1, 5, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 2, 2, 1], [1, 6, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 2, 1], [1, 5, 3, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 2, 1], [1, 4, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 7, 1], [1, 5, 2, 1, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 2, 1], [1, 5, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 2, 1], [1, 6, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 2, 1], [1, 5, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 1, 8], [1, 4, 6, 5, 4, 3, 2, 2, 3]),
  ([0, 1, 2, 3, 4, 5, 6, 1, 1], [1, 3, 4, 4, 3, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 1, 8], [1, 4, 5, 5, 4, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 5, 1, 1], [1, 3, 4, 4, 3, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 1, 8], [1, 3, 4, 4, 2, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 4, 1, 1], [1, 4, 5, 4, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 1, 8], [1, 3, 4, 4, 1, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 4, 1, 1], [1, 4, 5, 4, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 1, 8], [1, 4, 6, 4, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 3, 1, 1], [1, 4, 5, 3, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 1, 8], [1, 4, 5, 3, 1, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 3, 1, 1], [1, 3, 4, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 1, 8], [1, 4, 5, 2, 1, 2, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 6, 1, 1], [1, 3, 4, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 1, 8], [1, 3, 4, 2, 1, 1, 1, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 1, 1], [1, 4, 4, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 1, 8], [1, 6, 7, 2, 2, 2, 2, 3, 2])
]
lemma certsA_5_ok : certsA_5.all checkCert = true := by decide

def certsA_6 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 3, 3, 1, 1], [1, 4, 4, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 2, 1, 8], [1, 4, 4, 3, 2, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 2, 1, 1], [1, 4, 4, 3, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 1, 8], [1, 4, 4, 3, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 2, 1, 1], [1, 4, 3, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 1, 8], [1, 5, 4, 2, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 1, 1], [1, 4, 3, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 2, 1, 8], [1, 5, 4, 1, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 1, 1], [1, 3, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 1, 8], [1, 5, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 1, 1], [1, 4, 3, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 2, 1, 8], [1, 5, 3, 2, 1, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 2, 1, 1], [1, 5, 3, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 1, 8], [1, 4, 3, 1, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 1, 1], [1, 4, 3, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 1, 8], [1, 5, 3, 1, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 1, 1], [1, 4, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 1, 8], [1, 5, 2, 1, 2, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 1, 1], [1, 5, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 1, 8], [1, 5, 2, 1, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 1, 1], [1, 4, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 1, 8], [1, 4, 1, 1, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 1, 1], [1, 3, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 1, 7, 8], [1, 3, 4, 3, 2, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 1, 7, 7], [1, 3, 4, 3, 2, 1, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 1, 7, 1], [1, 4, 4, 3, 2, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 5, 1, 1, 1], [1, 3, 3, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 1, 7, 8], [1, 3, 4, 3, 1, 1, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 1, 7, 7], [1, 4, 4, 3, 1, 1, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 1, 7, 1], [1, 3, 3, 3, 1, 1, 2, 1, 1])
]
lemma certsA_6_ok : certsA_6.all checkCert = true := by decide

def certsA_7 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 4, 1, 1, 1], [1, 3, 3, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 7, 8], [1, 5, 5, 3, 2, 2, 3, 3, 2]),
  ([0, 1, 2, 3, 4, 3, 1, 7, 7], [1, 3, 3, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 7, 1], [1, 3, 3, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 1, 1], [1, 3, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 7, 8], [1, 5, 5, 2, 2, 2, 3, 3, 2]),
  ([0, 1, 2, 3, 3, 3, 1, 7, 7], [1, 3, 3, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 7, 1], [1, 3, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 1, 1], [1, 3, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 7, 8], [1, 4, 3, 2, 1, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 1, 7, 7], [1, 4, 3, 2, 1, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 1, 7, 1], [1, 4, 3, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 1, 1], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 7, 8], [1, 4, 3, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 7, 7], [1, 3, 2, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 7, 1], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 1, 1], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 7, 8], [1, 4, 2, 1, 2, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 7, 7], [1, 4, 2, 1, 2, 1, 3, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 7, 1], [1, 4, 2, 1, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 1, 1], [1, 3, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 7, 8], [1, 4, 2, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 7, 7], [1, 4, 2, 1, 1, 1, 3, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 7, 1], [1, 3, 2, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 7, 8], [1, 4, 1, 1, 1, 1, 3, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 7, 7], [1, 3, 1, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 7, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 1, 1], [1, 3, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 7, 8], [1, 4, 4, 3, 2, 4, 4, 3, 2])
]
lemma certsA_7_ok : certsA_7.all checkCert = true := by decide

def certsA_8 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 1, 6, 7, 7], [1, 3, 3, 2, 1, 3, 3, 2, 2]),
  ([0, 1, 2, 3, 4, 1, 6, 7, 6], [1, 3, 3, 2, 1, 4, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 1, 6, 6, 6], [1, 3, 3, 2, 1, 4, 2, 2, 2]),
  ([0, 1, 2, 3, 3, 1, 6, 7, 7], [1, 3, 3, 1, 1, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 7, 6], [1, 3, 3, 1, 1, 3, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 6, 6], [1, 2, 2, 1, 1, 3, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 7, 6], [1, 3, 2, 1, 1, 3, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 6, 6], [1, 3, 2, 1, 1, 4, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 6, 6], [1, 3, 1, 1, 1, 3, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 7, 1], [1, 3, 3, 2, 1, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 6, 1], [1, 3, 3, 2, 1, 3, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 1, 8], [1, 3, 3, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 1, 1], [1, 2, 2, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 1, 1, 1], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 7, 1], [1, 3, 3, 1, 1, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 6, 1], [1, 2, 2, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 1, 8], [1, 2, 2, 1, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 1, 1], [1, 3, 2, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 1, 1, 1], [1, 2, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 7, 1], [1, 3, 2, 1, 1, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 6, 1], [1, 3, 2, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 1, 8], [1, 3, 2, 1, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 7, 1], [1, 3, 1, 1, 1, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 6, 1], [1, 2, 1, 1, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 1, 8], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 6, 1, 8], [1, 2, 2, 1, 2, 2, 1, 2, 1])
]
lemma certsA_8_ok : certsA_8.all checkCert = true := by decide

def certsA_9 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 1, 5, 6, 1, 1], [1, 2, 2, 1, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 5, 1, 8], [1, 2, 2, 1, 2, 1, 1, 2, 1]),
  ([0, 1, 2, 3, 1, 5, 5, 1, 1], [1, 1, 1, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 5, 1, 8], [1, 2, 1, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 5, 1, 1], [1, 2, 1, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 7, 1], [1, 2, 2, 1, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 7, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 1, 1, 1], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 6, 1, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 6, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1])
]
lemma certsA_9_ok : certsA_9.all checkCert = true := by decide

def certsB_0 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 6, 7, 0], [3, 11, 17, 19, 17, 14, 11, 7, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 6, 0], [2, 8, 12, 13, 12, 10, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 5, 0], [2, 8, 13, 14, 12, 7, 5, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 5, 0], [2, 9, 13, 14, 13, 4, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 4, 0], [2, 8, 13, 14, 9, 7, 5, 5, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 4, 0], [3, 11, 17, 19, 13, 5, 5, 6, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 7, 0], [3, 11, 17, 19, 9, 6, 9, 6, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 4, 0], [3, 12, 19, 20, 9, 6, 6, 6, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 4, 0], [2, 8, 12, 13, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 3, 0], [3, 11, 18, 14, 12, 9, 6, 6, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 3, 0], [2, 8, 12, 9, 8, 3, 3, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 3, 0], [2, 8, 12, 10, 6, 4, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 3, 0], [2, 9, 13, 11, 3, 3, 3, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 7, 0], [2, 8, 12, 8, 6, 4, 6, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 3, 0], [2, 9, 13, 8, 6, 4, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 7, 0], [2, 9, 13, 8, 4, 4, 6, 4, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 3, 0], [2, 9, 14, 9, 4, 4, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 3, 0], [2, 9, 14, 6, 4, 6, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 3, 0], [2, 8, 12, 5, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 3, 0], [2, 9, 13, 3, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 2, 0], [2, 8, 9, 9, 8, 6, 3, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 2, 0], [2, 8, 10, 10, 8, 3, 3, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 2, 0], [2, 7, 9, 9, 5, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 2, 0], [2, 8, 9, 9, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 2, 0], [2, 8, 9, 7, 5, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 2, 0], [2, 8, 10, 7, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 2, 0], [2, 8, 10, 5, 3, 5, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 2, 0], [2, 9, 11, 5, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 2, 0], [2, 7, 9, 2, 2, 2, 2, 3, 1]),
  ([0, 1, 2, 3, 4, 5, 2, 7, 0], [2, 8, 7, 7, 5, 3, 5, 4, 1])
]
lemma certsB_0_ok : certsB_0.all checkCert = true := by decide

def certsB_1 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 2, 2, 0], [2, 8, 8, 7, 5, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 7, 0], [2, 8, 8, 7, 3, 3, 5, 4, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 2, 0], [2, 9, 8, 7, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 7, 0], [2, 9, 9, 5, 3, 3, 5, 4, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 2, 0], [2, 7, 7, 4, 2, 2, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 3, 2, 7, 0], [2, 10, 9, 3, 3, 3, 5, 4, 1]),
  ([0, 1, 2, 3, 3, 3, 2, 2, 0], [2, 8, 7, 2, 2, 2, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 7, 0], [2, 8, 6, 5, 3, 6, 5, 3, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 6, 0], [2, 9, 7, 5, 3, 7, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 6, 0], [2, 10, 7, 3, 3, 7, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 2, 0], [2, 10, 7, 5, 3, 5, 4, 3, 1]),
  ([0, 1, 2, 3, 4, 2, 2, 2, 0], [2, 8, 5, 4, 2, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 2, 0], [2, 8, 6, 2, 2, 4, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 2, 0], [2, 9, 6, 2, 2, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 7, 0], [2, 8, 4, 3, 4, 3, 4, 3, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 2, 0], [2, 9, 4, 3, 4, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 2, 0], [2, 10, 4, 3, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 2, 0], [2, 9, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 1, 0], [2, 6, 8, 8, 6, 5, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 1, 0], [2, 6, 9, 9, 7, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 1, 0], [2, 7, 9, 9, 5, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 1, 0], [2, 7, 10, 10, 3, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 1, 0], [2, 7, 10, 7, 5, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 1, 0], [2, 8, 11, 8, 3, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 1, 0], [2, 8, 11, 5, 3, 5, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 1, 0], [2, 6, 9, 4, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 1, 0], [2, 7, 9, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 2, 1, 0], [2, 8, 8, 7, 5, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 1, 0], [2, 7, 7, 6, 2, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 1, 0], [2, 7, 7, 4, 2, 2, 3, 2, 1])
]
lemma certsB_1_ok : certsB_1.all checkCert = true := by decide

def certsB_2 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 3, 2, 1, 0], [2, 8, 8, 2, 2, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 1, 0], [2, 7, 6, 4, 2, 4, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 2, 2, 1, 0], [2, 8, 6, 4, 2, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 1, 0], [2, 8, 6, 2, 2, 4, 3, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 1, 0], [2, 9, 6, 2, 2, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 1, 0], [2, 9, 4, 3, 4, 3, 3, 2, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 1, 0], [2, 10, 5, 3, 3, 3, 3, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 1, 0], [2, 9, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 1, 7, 0], [2, 7, 8, 7, 5, 3, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 5, 1, 1, 0], [2, 7, 9, 8, 5, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 4, 1, 7, 0], [2, 7, 9, 8, 3, 3, 4, 4, 1]),
  ([0, 1, 2, 3, 4, 4, 1, 1, 0], [2, 6, 7, 6, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 7, 0], [2, 6, 7, 4, 2, 2, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 1, 0], [2, 7, 8, 4, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 7, 0], [2, 6, 8, 2, 2, 2, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 1, 0], [2, 7, 8, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 7, 0], [2, 7, 6, 4, 2, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 1, 0], [2, 7, 6, 4, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 7, 0], [2, 7, 6, 2, 2, 3, 4, 3, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 1, 0], [2, 8, 7, 2, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 7, 0], [2, 7, 4, 2, 4, 2, 4, 3, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 1, 0], [2, 8, 5, 3, 5, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 7, 0], [2, 8, 5, 2, 3, 3, 4, 3, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 1, 0], [2, 7, 4, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 7, 0], [2, 8, 2, 2, 2, 2, 3, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 1, 0], [2, 8, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 7, 0], [2, 7, 7, 6, 3, 5, 6, 4, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 6, 0], [2, 5, 6, 4, 2, 5, 3, 3, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 1, 0], [2, 6, 6, 4, 2, 4, 3, 2, 1]),
  ([0, 1, 2, 3, 4, 1, 1, 1, 0], [2, 7, 6, 4, 2, 3, 3, 3, 1])
]
lemma certsB_2_ok : certsB_2.all checkCert = true := by decide

def certsB_3 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 1, 6, 7, 0], [2, 5, 6, 2, 2, 4, 4, 3, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 6, 0], [2, 6, 6, 2, 2, 5, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 1, 0], [2, 7, 7, 2, 2, 4, 3, 3, 1]),
  ([0, 1, 2, 3, 3, 1, 1, 1, 0], [2, 7, 7, 2, 2, 3, 3, 3, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 7, 0], [2, 6, 4, 3, 3, 5, 5, 3, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 6, 0], [2, 7, 5, 3, 3, 5, 3, 3, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 1, 0], [2, 7, 5, 2, 3, 4, 3, 3, 1]),
  ([0, 1, 2, 3, 2, 1, 1, 1, 0], [2, 7, 4, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 7, 0], [2, 7, 3, 3, 3, 5, 5, 3, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 6, 0], [2, 6, 2, 2, 2, 5, 2, 2, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 1, 0], [2, 7, 2, 2, 2, 4, 2, 2, 1]),
  ([0, 1, 2, 2, 2, 1, 1, 1, 0], [2, 8, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 1, 5, 6, 1, 0], [2, 5, 5, 3, 5, 5, 3, 3, 1]),
  ([0, 1, 2, 3, 1, 5, 5, 1, 0], [2, 6, 5, 3, 6, 3, 3, 3, 1]),
  ([0, 1, 2, 2, 1, 5, 5, 1, 0], [2, 5, 2, 2, 5, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 7, 0], [2, 6, 5, 3, 4, 3, 4, 3, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 1, 0], [2, 5, 4, 2, 4, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 1, 1, 1, 1, 0], [2, 6, 4, 2, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 7, 0], [2, 5, 2, 2, 4, 2, 4, 2, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 1, 0], [2, 6, 2, 2, 4, 2, 3, 3, 1]),
  ([0, 1, 2, 2, 1, 1, 1, 1, 0], [3, 6, 2, 2, 3, 3, 3, 3, 1]),
  ([0, 1, 2, 1, 4, 1, 6, 1, 0], [2, 4, 2, 4, 2, 4, 2, 3, 1]),
  ([0, 1, 2, 1, 4, 1, 1, 1, 0], [3, 4, 2, 4, 2, 3, 3, 3, 1]),
  ([0, 1, 2, 1, 1, 1, 1, 1, 0], [3, 5, 3, 3, 3, 3, 3, 3, 1]),
  ([0, 1, 1, 1, 1, 1, 1, 1, 0], [3, 2, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 6, 0, 8], [7, 23, 32, 32, 26, 19, 11, 4, 6]),
  ([0, 1, 2, 3, 4, 5, 6, 0, 0], [3, 10, 14, 13, 11, 8, 4, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 5, 0, 8], [2, 6, 9, 9, 7, 3, 3, 1, 2]),
  ([0, 1, 2, 3, 4, 5, 5, 0, 0], [3, 10, 15, 14, 12, 4, 4, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 4, 0, 8], [2, 6, 9, 9, 5, 3, 3, 1, 2])
]
lemma certsB_3_ok : certsB_3.all checkCert = true := by decide

def certsB_4 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 4, 5, 4, 0, 0], [2, 7, 10, 9, 5, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 4, 0, 8], [5, 17, 25, 24, 7, 7, 7, 3, 4]),
  ([0, 1, 2, 3, 4, 4, 4, 0, 0], [2, 7, 10, 10, 3, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 3, 0, 8], [3, 11, 16, 11, 8, 5, 5, 2, 3]),
  ([0, 1, 2, 3, 4, 5, 3, 0, 0], [2, 7, 10, 7, 5, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 3, 0, 8], [5, 18, 27, 19, 7, 7, 8, 3, 5]),
  ([0, 1, 2, 3, 4, 4, 3, 0, 0], [2, 8, 11, 8, 3, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 6, 0, 8], [5, 18, 26, 13, 8, 13, 8, 3, 4]),
  ([0, 1, 2, 3, 4, 3, 6, 0, 0], [2, 8, 11, 5, 3, 5, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 3, 0, 8], [3, 10, 14, 7, 4, 4, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 3, 0, 0], [2, 7, 9, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 3, 0, 8], [3, 11, 16, 4, 4, 4, 4, 2, 3]),
  ([0, 1, 2, 3, 3, 3, 3, 0, 0], [2, 7, 10, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 2, 0, 8], [5, 19, 21, 19, 13, 7, 8, 3, 5]),
  ([0, 1, 2, 3, 4, 5, 2, 0, 0], [2, 8, 9, 8, 5, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 2, 0, 8], [3, 10, 11, 10, 4, 4, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 4, 2, 0, 0], [2, 7, 7, 6, 2, 2, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 2, 0, 8], [3, 11, 12, 7, 4, 4, 4, 2, 2]),
  ([0, 1, 2, 3, 4, 3, 2, 0, 0], [2, 7, 8, 4, 2, 2, 3, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 2, 0, 8], [2, 7, 8, 3, 3, 3, 3, 1, 2]),
  ([0, 1, 2, 3, 3, 3, 2, 0, 0], [2, 7, 7, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 6, 0, 8], [3, 11, 9, 7, 4, 7, 5, 2, 2]),
  ([0, 1, 2, 3, 4, 2, 6, 0, 0], [2, 7, 6, 4, 2, 4, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 2, 0, 8], [2, 7, 6, 5, 2, 3, 3, 1, 2]),
  ([0, 1, 2, 3, 4, 2, 2, 0, 0], [2, 7, 5, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 6, 0, 8], [2, 7, 6, 3, 3, 4, 3, 1, 2]),
  ([0, 1, 2, 3, 3, 2, 6, 0, 0], [2, 7, 5, 2, 2, 4, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 2, 0, 8], [2, 8, 6, 3, 3, 3, 3, 1, 2]),
  ([0, 1, 2, 3, 3, 2, 2, 0, 0], [2, 7, 6, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 2, 0, 8], [2, 7, 4, 2, 4, 2, 2, 1, 1])
]
lemma certsB_4_ok : certsB_4.all checkCert = true := by decide

def certsB_5 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 2, 5, 2, 0, 0], [2, 7, 4, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 0, 8], [2, 7, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 2, 0, 0], [2, 8, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 0, 8], [2, 7, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 2, 0, 0], [2, 7, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 1, 0, 8], [2, 5, 7, 6, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 1, 0, 0], [2, 6, 7, 6, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 1, 0, 8], [2, 6, 7, 6, 2, 2, 2, 1, 2]),
  ([0, 1, 2, 3, 4, 4, 1, 0, 0], [2, 5, 6, 5, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 0, 8], [2, 5, 7, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 1, 0, 0], [2, 6, 7, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 0, 8], [2, 6, 7, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 1, 0, 0], [2, 6, 7, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 0, 8], [2, 6, 5, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 1, 0, 0], [2, 6, 5, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 0, 8], [2, 5, 5, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 1, 0, 0], [2, 7, 6, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 0, 8], [2, 6, 4, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 1, 0, 0], [2, 7, 4, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 0, 8], [2, 6, 3, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 1, 0, 0], [2, 6, 3, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 0, 8], [2, 6, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 1, 0, 0], [2, 7, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 0, 8], [2, 5, 5, 4, 2, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 6, 0, 0], [2, 5, 5, 4, 2, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 1, 0, 8], [2, 4, 4, 3, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 1, 0, 0], [2, 6, 6, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 0, 8], [2, 5, 6, 2, 2, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 6, 0, 0], [2, 6, 6, 2, 2, 3, 3, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 1, 0, 8], [2, 5, 5, 2, 2, 2, 2, 1, 1])
]
lemma certsB_5_ok : certsB_5.all checkCert = true := by decide

def certsB_6 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 1, 1, 0, 0], [2, 5, 5, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 0, 8], [2, 5, 3, 2, 2, 3, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 6, 0, 0], [2, 6, 4, 2, 2, 4, 3, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 1, 0, 8], [2, 5, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 1, 0, 0], [2, 6, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 0, 8], [2, 5, 2, 2, 2, 3, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 6, 0, 0], [2, 6, 2, 2, 2, 3, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 1, 0, 8], [2, 5, 2, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 1, 0, 0], [2, 6, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 6, 0, 8], [2, 4, 4, 2, 4, 4, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 6, 0, 0], [2, 4, 4, 2, 4, 4, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 5, 0, 8], [2, 3, 3, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 5, 0, 0], [2, 5, 4, 2, 5, 3, 3, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 5, 0, 8], [2, 4, 2, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 5, 0, 0], [2, 4, 2, 2, 4, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 0, 8], [2, 4, 4, 2, 3, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 1, 0, 0], [2, 4, 4, 2, 3, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 1, 1, 0, 8], [2, 3, 3, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 1, 1, 0, 0], [2, 5, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 0, 8], [2, 4, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 1, 0, 0], [2, 5, 2, 2, 3, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 1, 0, 8], [2, 4, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 1, 0, 0], [2, 5, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 6, 0, 8], [2, 2, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 6, 0, 0], [2, 3, 2, 3, 2, 3, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 1, 0, 8], [2, 3, 2, 3, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 1, 0, 0], [2, 4, 2, 4, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 1, 1, 1, 1, 0, 8], [2, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 1, 1, 0, 0], [3, 4, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 1, 1, 1, 1, 1, 0, 8], [2, 1, 1, 1, 1, 1, 1, 1, 1])
]
lemma certsB_6_ok : certsB_6.all checkCert = true := by decide

def certsB_7 : List (List ℕ × List ℕ) := [
  ([0, 1, 1, 1, 1, 1, 1, 0, 0], [2, 2, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 5, 0, 7, 8], [5, 16, 20, 18, 13, 7, 4, 8, 7]),
  ([0, 1, 2, 3, 4, 5, 0, 7, 7], [3, 8, 11, 10, 7, 4, 2, 3, 3]),
  ([0, 1, 2, 3, 4, 5, 0, 7, 0], [2, 5, 7, 6, 4, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 5, 0, 0, 0], [2, 5, 6, 5, 4, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 4, 0, 7, 8], [6, 17, 22, 20, 8, 8, 4, 9, 7]),
  ([0, 1, 2, 3, 4, 4, 0, 7, 7], [4, 12, 15, 14, 5, 5, 3, 4, 4]),
  ([0, 1, 2, 3, 4, 4, 0, 7, 0], [2, 5, 6, 5, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 4, 0, 0, 0], [2, 5, 7, 6, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 3, 0, 7, 8], [4, 12, 16, 9, 5, 5, 3, 6, 5]),
  ([0, 1, 2, 3, 4, 3, 0, 7, 7], [5, 16, 20, 12, 7, 7, 4, 5, 5]),
  ([0, 1, 2, 3, 4, 3, 0, 7, 0], [2, 5, 7, 4, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 3, 0, 0, 0], [2, 6, 7, 4, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 3, 0, 7, 8], [4, 13, 17, 5, 5, 5, 3, 6, 5]),
  ([0, 1, 2, 3, 3, 3, 0, 7, 7], [6, 17, 22, 7, 7, 7, 4, 5, 5]),
  ([0, 1, 2, 3, 3, 3, 0, 7, 0], [2, 6, 7, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 3, 0, 0, 0], [2, 5, 6, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 0, 7, 8], [4, 13, 12, 10, 5, 6, 3, 6, 5]),
  ([0, 1, 2, 3, 4, 2, 0, 7, 7], [1, 4, 3, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 2, 0, 7, 0], [2, 6, 5, 4, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 4, 2, 0, 0, 0], [2, 5, 5, 3, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 0, 7, 8], [3, 9, 9, 3, 3, 4, 2, 4, 3]),
  ([0, 1, 2, 3, 3, 2, 0, 7, 7], [4, 12, 11, 5, 5, 5, 3, 3, 3]),
  ([0, 1, 2, 3, 3, 2, 0, 7, 0], [2, 5, 5, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 2, 0, 0, 0], [2, 6, 5, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 5, 0, 7, 8], [3, 9, 6, 4, 6, 4, 2, 4, 3]),
  ([0, 1, 2, 3, 2, 5, 0, 7, 7], [4, 12, 8, 5, 8, 5, 3, 3, 3]),
  ([0, 1, 2, 3, 2, 5, 0, 7, 0], [2, 7, 4, 2, 4, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 5, 0, 0, 0], [2, 6, 3, 2, 3, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 2, 0, 7, 8], [3, 10, 6, 4, 4, 4, 2, 4, 3])
]
lemma certsB_7_ok : certsB_7.all checkCert = true := by decide

def certsB_8 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 2, 2, 0, 7, 7], [4, 13, 8, 5, 5, 5, 3, 3, 3]),
  ([0, 1, 2, 3, 2, 2, 0, 7, 0], [2, 6, 4, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 2, 0, 0, 0], [2, 7, 4, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 0, 7, 8], [4, 14, 5, 5, 5, 5, 3, 6, 4]),
  ([0, 1, 2, 2, 2, 2, 0, 7, 7], [1, 4, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 2, 0, 7, 0], [2, 7, 2, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 2, 2, 2, 0, 0, 0], [2, 6, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 0, 7, 8], [3, 7, 8, 6, 3, 3, 2, 4, 3]),
  ([0, 1, 2, 3, 4, 1, 0, 7, 7], [2, 6, 7, 5, 3, 2, 2, 2, 2]),
  ([0, 1, 2, 3, 4, 1, 0, 7, 0], [2, 4, 5, 3, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 1, 0, 0, 0], [2, 5, 5, 4, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 0, 7, 8], [3, 8, 9, 4, 4, 3, 2, 4, 3]),
  ([0, 1, 2, 3, 3, 1, 0, 7, 7], [1, 3, 3, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 1, 0, 7, 0], [2, 5, 5, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 3, 1, 0, 0, 0], [2, 5, 5, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 0, 7, 8], [4, 11, 8, 5, 5, 4, 3, 6, 4]),
  ([0, 1, 2, 3, 2, 1, 0, 7, 7], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 1, 0, 7, 0], [2, 5, 4, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 2, 1, 0, 0, 0], [2, 6, 4, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 0, 7, 8], [3, 8, 3, 3, 3, 2, 2, 4, 3]),
  ([0, 1, 2, 2, 2, 1, 0, 7, 7], [1, 3, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 0, 7, 0], [2, 5, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 1, 0, 0, 0], [2, 5, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 0, 7, 8], [3, 7, 7, 4, 5, 4, 2, 5, 3]),
  ([0, 1, 2, 3, 1, 5, 0, 7, 7], [1, 2, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 5, 0, 7, 0], [2, 4, 4, 2, 3, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 1, 5, 0, 0, 0], [2, 5, 4, 2, 3, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 1, 0, 7, 8], [3, 6, 5, 3, 2, 2, 2, 4, 3]),
  ([0, 1, 2, 3, 1, 1, 0, 7, 7], [1, 2, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 1, 0, 7, 0], [2, 5, 4, 2, 2, 2, 1, 2, 1])
]
lemma certsB_8_ok : certsB_8.all checkCert = true := by decide

def certsB_9 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 1, 1, 0, 0, 0], [2, 4, 3, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 0, 7, 8], [3, 6, 3, 3, 4, 3, 2, 4, 3]),
  ([0, 1, 2, 2, 1, 5, 0, 7, 7], [1, 3, 1, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 5, 0, 7, 0], [2, 5, 2, 2, 3, 2, 1, 2, 1]),
  ([0, 1, 2, 2, 1, 5, 0, 0, 0], [2, 4, 2, 2, 3, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 0, 7, 8], [2, 3, 2, 2, 1, 1, 1, 2, 1]),
  ([0, 1, 2, 2, 1, 1, 0, 7, 7], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 0, 7, 0], [2, 4, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 1, 0, 0, 0], [2, 5, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 0, 7, 8], [2, 2, 2, 2, 2, 1, 1, 2, 1]),
  ([0, 1, 2, 1, 4, 1, 0, 7, 7], [1, 2, 1, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 1, 0, 7, 0], [2, 3, 2, 3, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 1, 4, 1, 0, 0, 0], [2, 3, 2, 3, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 1, 0, 7, 8], [2, 3, 2, 2, 2, 2, 1, 2, 2]),
  ([0, 1, 2, 1, 1, 1, 0, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 1, 0, 7, 0], [2, 3, 2, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 1, 1, 1, 0, 0, 0], [2, 4, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 1, 0, 7, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 1, 0, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 1, 0, 7, 0], [2, 2, 2, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 1, 1, 1, 1, 0, 0, 0], [3, 2, 2, 2, 2, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 0, 6, 7, 8], [6, 15, 18, 14, 8, 5, 13, 13, 8]),
  ([0, 1, 2, 3, 4, 0, 6, 7, 7], [3, 8, 9, 7, 4, 3, 7, 4, 4]),
  ([0, 1, 2, 3, 4, 0, 6, 7, 6], [1, 3, 3, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 0, 6, 6, 6], [1, 3, 3, 3, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 4, 0, 6, 7, 0], [2, 6, 6, 5, 2, 2, 4, 3, 1]),
  ([0, 1, 2, 3, 4, 0, 6, 6, 0], [2, 6, 7, 5, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 4, 0, 6, 0, 8], [2, 5, 5, 4, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 3, 4, 0, 6, 0, 0], [2, 5, 5, 3, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 4, 0, 0, 0, 0], [2, 5, 5, 4, 2, 1, 1, 1, 1])
]
lemma certsB_9_ok : certsB_9.all checkCert = true := by decide

def certsB_10 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 3, 0, 6, 7, 8], [4, 11, 13, 5, 5, 4, 9, 9, 6]),
  ([0, 1, 2, 3, 3, 0, 6, 7, 7], [7, 18, 21, 9, 9, 6, 15, 8, 8]),
  ([0, 1, 2, 3, 3, 0, 6, 7, 6], [2, 5, 6, 2, 2, 2, 3, 2, 2]),
  ([0, 1, 2, 3, 3, 0, 6, 6, 6], [1, 3, 4, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 3, 0, 6, 7, 0], [2, 6, 7, 3, 3, 2, 4, 3, 1]),
  ([0, 1, 2, 3, 3, 0, 6, 6, 0], [2, 6, 6, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 3, 0, 6, 0, 8], [2, 4, 5, 2, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 3, 3, 0, 6, 0, 0], [2, 5, 5, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 3, 0, 0, 0, 0], [2, 6, 6, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 0, 6, 7, 8], [2, 6, 4, 3, 3, 2, 4, 4, 3]),
  ([0, 1, 2, 3, 2, 0, 6, 7, 7], [4, 10, 8, 5, 4, 3, 8, 4, 4]),
  ([0, 1, 2, 3, 2, 0, 6, 7, 6], [1, 3, 2, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 0, 6, 6, 6], [1, 3, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 2, 0, 6, 7, 0], [2, 6, 4, 2, 2, 2, 3, 2, 1]),
  ([0, 1, 2, 3, 2, 0, 6, 6, 0], [2, 6, 5, 3, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 2, 0, 6, 0, 8], [2, 5, 4, 2, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 3, 2, 0, 6, 0, 0], [2, 6, 4, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 2, 0, 0, 0, 0], [2, 5, 3, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 0, 6, 7, 8], [4, 10, 4, 4, 4, 3, 8, 7, 4]),
  ([0, 1, 2, 2, 2, 0, 6, 7, 7], [3, 9, 4, 4, 4, 3, 7, 4, 4]),
  ([0, 1, 2, 2, 2, 0, 6, 7, 6], [1, 3, 1, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 0, 6, 6, 6], [1, 3, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 2, 0, 6, 7, 0], [2, 7, 3, 3, 3, 2, 4, 2, 1]),
  ([0, 1, 2, 2, 2, 0, 6, 6, 0], [2, 7, 3, 3, 3, 2, 2, 2, 1]),
  ([0, 1, 2, 2, 2, 0, 6, 0, 8], [2, 6, 2, 2, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 2, 2, 0, 6, 0, 0], [2, 5, 2, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 2, 2, 0, 0, 0, 0], [2, 6, 2, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 7, 8], [1, 3, 3, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 7, 7], [1, 2, 2, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 7, 6], [1, 2, 2, 1, 1, 1, 2, 1, 1])
]
lemma certsB_10_ok : certsB_10.all checkCert = true := by decide

def certsB_11 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 3, 1, 0, 6, 6, 6], [1, 2, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 7, 0], [2, 5, 5, 3, 2, 2, 4, 2, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 6, 0], [2, 6, 5, 3, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 3, 1, 0, 6, 0, 8], [2, 3, 3, 2, 1, 1, 2, 1, 2]),
  ([0, 1, 2, 3, 1, 0, 6, 0, 0], [2, 4, 3, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 3, 1, 0, 0, 0, 0], [2, 4, 4, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 7, 8], [1, 2, 1, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 7, 7], [1, 2, 1, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 7, 6], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 6, 6], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 7, 0], [2, 6, 3, 3, 2, 2, 4, 3, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 6, 0], [2, 5, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 2, 1, 0, 6, 0, 8], [2, 4, 2, 2, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 2, 1, 0, 6, 0, 0], [2, 4, 2, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 2, 1, 0, 0, 0, 0], [2, 5, 2, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 7, 8], [1, 2, 1, 2, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 7, 7], [1, 2, 1, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 7, 6], [1, 2, 1, 2, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 6, 6], [1, 2, 1, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 7, 0], [2, 3, 2, 3, 2, 1, 2, 2, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 6, 0], [2, 4, 2, 4, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 1, 4, 0, 6, 0, 8], [2, 3, 2, 3, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 1, 4, 0, 6, 0, 0], [2, 3, 2, 3, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 1, 4, 0, 0, 0, 0], [2, 4, 2, 4, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 7, 8], [1, 2, 1, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 7, 7], [1, 2, 1, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 7, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 6, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 7, 0], [2, 3, 2, 2, 2, 1, 3, 2, 1]),
  ([0, 1, 2, 1, 1, 0, 6, 6, 0], [2, 4, 2, 2, 2, 2, 2, 2, 1])
]
lemma certsB_11_ok : certsB_11.all checkCert = true := by decide

def certsB_12 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 1, 1, 0, 6, 0, 8], [2, 3, 2, 2, 2, 1, 2, 1, 2]),
  ([0, 1, 2, 1, 1, 0, 6, 0, 0], [2, 4, 2, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 1, 1, 0, 0, 0, 0], [2, 3, 2, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 7, 8], [1, 1, 1, 1, 1, 1, 2, 2, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 7, 7], [1, 1, 1, 1, 1, 1, 2, 1, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 7, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 6, 6], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 7, 0], [2, 2, 2, 2, 2, 1, 3, 2, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 6, 0], [3, 2, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 1, 1, 1, 0, 6, 0, 8], [2, 1, 1, 1, 1, 1, 2, 1, 2]),
  ([0, 1, 1, 1, 1, 0, 6, 0, 0], [2, 2, 2, 2, 2, 1, 2, 1, 1]),
  ([0, 1, 1, 1, 1, 0, 0, 0, 0], [2, 2, 2, 2, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 0, 5, 6, 7, 0], [2, 4, 4, 2, 2, 4, 4, 2, 1]),
  ([0, 1, 2, 3, 0, 5, 6, 6, 0], [2, 5, 4, 2, 2, 5, 2, 2, 1]),
  ([0, 1, 2, 3, 0, 5, 6, 5, 0], [2, 4, 4, 2, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 3, 0, 5, 5, 5, 0], [2, 4, 4, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 2, 0, 5, 6, 6, 0], [2, 4, 2, 2, 2, 4, 2, 2, 1]),
  ([0, 1, 2, 2, 0, 5, 6, 5, 0], [2, 4, 2, 2, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 2, 0, 5, 5, 5, 0], [2, 5, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 2, 1, 0, 5, 6, 5, 0], [2, 3, 2, 2, 2, 3, 2, 2, 1]),
  ([0, 1, 2, 1, 0, 5, 5, 5, 0], [2, 3, 2, 2, 2, 2, 2, 2, 1]),
  ([0, 1, 1, 1, 0, 5, 5, 5, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 0, 5, 6, 0, 8], [1, 3, 3, 1, 1, 2, 2, 1, 2]),
  ([0, 1, 2, 3, 0, 5, 6, 0, 0], [2, 5, 5, 3, 2, 4, 3, 1, 1]),
  ([0, 1, 2, 3, 0, 5, 5, 0, 8], [1, 2, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 3, 0, 5, 5, 0, 0], [2, 5, 4, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 3, 0, 5, 0, 7, 0], [2, 5, 4, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 3, 0, 5, 0, 0, 0], [2, 4, 4, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 3, 0, 0, 0, 0, 0], [2, 5, 4, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 2, 0, 5, 6, 0, 8], [1, 3, 1, 1, 1, 2, 1, 1, 2])
]
lemma certsB_12_ok : certsB_12.all checkCert = true := by decide

def certsB_13 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 2, 0, 5, 6, 0, 0], [2, 5, 2, 2, 2, 3, 2, 1, 1]),
  ([0, 1, 2, 2, 0, 5, 5, 0, 8], [1, 3, 1, 1, 1, 1, 1, 1, 2]),
  ([0, 1, 2, 2, 0, 5, 5, 0, 0], [2, 5, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 2, 0, 5, 0, 7, 0], [2, 4, 2, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 2, 0, 5, 0, 0, 0], [2, 5, 2, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 2, 0, 0, 0, 0, 0], [2, 4, 2, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 1, 0, 5, 6, 0, 8], [1, 2, 1, 1, 1, 2, 1, 1, 2]),
  ([0, 1, 2, 1, 0, 5, 6, 0, 0], [2, 3, 2, 2, 1, 3, 2, 1, 1]),
  ([0, 1, 2, 1, 0, 5, 5, 0, 8], [1, 2, 1, 1, 1, 1, 1, 1, 2]),
  ([0, 1, 2, 1, 0, 5, 5, 0, 0], [2, 3, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 2, 1, 0, 5, 0, 7, 0], [2, 3, 2, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 2, 1, 0, 5, 0, 0, 0], [2, 3, 2, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 2, 1, 0, 0, 0, 0, 0], [2, 3, 2, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 0, 5, 6, 0, 8], [1, 1, 1, 1, 1, 2, 1, 1, 2]),
  ([0, 1, 1, 1, 0, 5, 6, 0, 0], [1, 1, 1, 1, 1, 2, 2, 1, 1]),
  ([0, 1, 1, 1, 0, 5, 5, 0, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 1, 0, 5, 5, 0, 0], [2, 2, 2, 2, 2, 2, 2, 1, 1]),
  ([0, 1, 1, 1, 0, 5, 0, 7, 0], [2, 2, 2, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 1, 1, 0, 5, 0, 0, 0], [2, 2, 2, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 1, 1, 0, 0, 0, 0, 0], [2, 2, 2, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 0, 4, 5, 0, 7, 8], [1, 2, 1, 1, 2, 1, 1, 2, 1]),
  ([0, 1, 2, 0, 4, 5, 0, 7, 7], [1, 2, 1, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 0, 4, 4, 0, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 0, 4, 4, 0, 7, 7], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 0, 4, 5, 0, 7, 0], [1, 3, 2, 1, 3, 2, 1, 2, 1]),
  ([0, 1, 2, 0, 4, 5, 0, 0, 0], [1, 3, 2, 1, 3, 2, 1, 1, 1]),
  ([0, 1, 2, 0, 4, 4, 0, 7, 0], [1, 3, 2, 1, 2, 2, 1, 2, 1]),
  ([0, 1, 2, 0, 4, 4, 0, 0, 0], [1, 3, 2, 1, 2, 2, 1, 1, 1]),
  ([0, 1, 1, 0, 4, 4, 0, 7, 0], [2, 2, 2, 2, 2, 2, 1, 2, 1]),
  ([0, 1, 1, 0, 4, 4, 0, 0, 0], [2, 2, 2, 2, 2, 2, 1, 1, 1])
]
lemma certsB_13_ok : certsB_13.all checkCert = true := by decide

def certsB_14 : List (List ℕ × List ℕ) := [
  ([0, 1, 2, 0, 4, 0, 6, 0, 8], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 2, 0, 4, 0, 6, 0, 0], [1, 3, 2, 1, 2, 1, 2, 1, 1]),
  ([0, 1, 2, 0, 4, 0, 0, 0, 0], [1, 3, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 2, 0, 0, 0, 0, 0, 0], [2, 4, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 0, 4, 0, 6, 0, 8], [1, 1, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 1, 0, 4, 0, 6, 0, 0], [1, 2, 2, 1, 2, 1, 2, 1, 1]),
  ([0, 1, 1, 0, 4, 0, 0, 0, 0], [2, 2, 2, 1, 2, 1, 1, 1, 1]),
  ([0, 1, 1, 0, 0, 0, 0, 0, 0], [1, 2, 2, 1, 1, 1, 1, 1, 1]),
  ([0, 1, 0, 3, 0, 5, 0, 7, 0], [1, 2, 1, 2, 1, 2, 1, 2, 1]),
  ([0, 1, 0, 3, 0, 5, 0, 0, 0], [1, 2, 1, 2, 1, 2, 1, 1, 1]),
  ([0, 1, 0, 3, 0, 0, 0, 0, 0], [1, 2, 1, 2, 1, 1, 1, 1, 1]),
  ([0, 1, 0, 0, 0, 0, 0, 0, 0], [1, 2, 1, 1, 1, 1, 1, 1, 1]),
  ([0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1])
]
lemma certsB_14_ok : certsB_14.all checkCert = true := by decide

def allCertsA : List (List ℕ × List ℕ) := certsA_0 ++ certsA_1 ++ certsA_2 ++ certsA_3 ++ certsA_4 ++ certsA_5 ++ certsA_6 ++ certsA_7 ++ certsA_8 ++ certsA_9
def allCertsB : List (List ℕ × List ℕ) := certsB_0 ++ certsB_1 ++ certsB_2 ++ certsB_3 ++ certsB_4 ++ certsB_5 ++ certsB_6 ++ certsB_7 ++ certsB_8 ++ certsB_9 ++ certsB_10 ++ certsB_11 ++ certsB_12 ++ certsB_13 ++ certsB_14

set_option maxRecDepth 2000 in
lemma partA_parents_eq : trees10_partA.map RTree.parents = allCertsA.map Prod.fst := by
  decide

set_option maxRecDepth 2000 in
lemma partB_parents_eq : trees10_partB.map RTree.parents = allCertsB.map Prod.fst := by
  decide

lemma allCertsA_ok : ∀ c ∈ allCertsA, checkCert c = true := by
  apply List.all_eq_true.mp
  simp only [allCertsA, List.all_append, certsA_0_ok, certsA_1_ok, certsA_2_ok, certsA_3_ok,
    certsA_4_ok, certsA_5_ok, certsA_6_ok, certsA_7_ok, certsA_8_ok, certsA_9_ok, Bool.and_self]

lemma allCertsB_ok : ∀ c ∈ allCertsB, checkCert c = true := by
  apply List.all_eq_true.mp
  simp only [allCertsB, List.all_append, certsB_0_ok, certsB_1_ok, certsB_2_ok, certsB_3_ok,
    certsB_4_ok, certsB_5_ok, certsB_6_ok, certsB_7_ok, certsB_8_ok, certsB_9_ok, certsB_10_ok,
    certsB_11_ok, certsB_12_ok, certsB_13_ok, certsB_14_ok, Bool.and_self]

lemma all_719_trees_certified :
    ∀ t ∈ allCanonTrees 10,
      ∃ α : List ℕ, α.length = 9 ∧ bareissSPD 9 1 (buildMatrix t.parents α) = true := by
  intro t ht
  simp only [allCanonTrees, List.mem_append] at ht
  rcases ht with hA | hB
  · have hm : t.parents ∈ allCertsA.map Prod.fst := by
      rw [← partA_parents_eq]
      exact List.mem_map_of_mem hA
    rcases List.mem_map.mp hm with ⟨c, hc_mem, hc_eq⟩
    have hok := allCertsA_ok c hc_mem
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨c.2, hok.1, hc_eq ▸ hok.2⟩
  · have hm : t.parents ∈ allCertsB.map Prod.fst := by
      rw [← partB_parents_eq]
      exact List.mem_map_of_mem hB
    rcases List.mem_map.mp hm with ⟨c, hc_mem, hc_eq⟩
    have hok := allCertsB_ok c hc_mem
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨c.2, hok.1, hc_eq ▸ hok.2⟩

/-- Main theorem: No monostable homogeneous 9-simplex exists in $\mathbb{R}^9$. -/
theorem main : ¬ ∃ s : Simplex 9, IsMonostable s.1 :=
  no_monostable_of_all_trees_certified all_719_trees_certified

/-- Stronger two-stable-facet theorem: every nondegenerate homogeneous 9-simplex in $\mathbb{R}^9$
has at least two distinct stable facets. -/
theorem exists_two_stable_facets (s : Simplex 9) :
    ∃ i j : Fin 10, i ≠ j ∧ IsStableFacet s.1 i ∧ IsStableFacet s.1 j := by
  rcases dual_vecs_of_simplex (by omega) s with ⟨w, _, _, _, hunstable⟩
  obtain ⟨i, _, himax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 10)) (fun k => ‖w k‖) Finset.univ_nonempty
  have hi : IsStableFacet s.1 i := by
    by_contra hnot
    rcases hunstable i hnot with ⟨j, _, _, hlt⟩
    exact not_lt_of_ge (himax j (Finset.mem_univ j)) hlt
  have hnot_mono : ¬ IsMonostable s.1 := fun hm => main ⟨s, hm⟩
  by_contra hno_two
  push Not at hno_two
  apply hnot_mono
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  exact hno_two i j (Ne.symm hji) hi hj

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
