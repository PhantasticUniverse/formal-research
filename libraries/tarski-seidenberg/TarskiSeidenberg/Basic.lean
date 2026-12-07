import Mathlib

/-!
# Tarski–Seidenberg Quantifier Elimination over `ℝ`

This file provides a self-contained, Mathlib-compatible formalization of **semantic Tarski–Seidenberg
quantifier elimination** over `ℝ` via the Cohen–Hörmander sign-table method, together with full
Boolean algebra closure of semialgebraic sets and 1D o-minimality (interval dichotomy).

## Main Definitions & Results

- `TarskiSeidenberg.Semialgebraic`: A subset `S ⊆ (Fin k → ℝ)` is semialgebraic if membership is
  determined by the sign vector of finitely many multivariate polynomials `L : List (MvPolynomial (Fin k) ℝ)`.
- Boolean algebra closure: `Semialgebraic.empty`, `Semialgebraic.univ`, `Semialgebraic.eq_zero`,
  `Semialgebraic.pos`, `Semialgebraic.inter`, `Semialgebraic.sInter_finset`, `Semialgebraic.union`,
  `Semialgebraic.biUnion`, `Semialgebraic.compl`, `Semialgebraic.sdiff`.
- Quantifier elimination: `Semialgebraic.exists_proj`, `Semialgebraic.exists_proj_many`,
  `Semialgebraic.forall_proj`, `Semialgebraic.forall_proj_many`.
- 1D o-minimality: `semialgebraic_1d_interval_of_infinite`.
-/

namespace TarskiSeidenberg

open Polynomial

/-! ## Section 1: `sgn`, `Semialgebraic`, and 1D Interval Dichotomy -/

noncomputable def sgn (x : ℝ) : ℤ :=
  if x < 0 then -1 else if 0 < x then 1 else 0

lemma sgn_neg_of_lt {x : ℝ} (h : x < 0) : sgn x = -1 := by simp [sgn, h]
lemma sgn_pos_of_gt {x : ℝ} (h : 0 < x) : sgn x = 1 := by
  simp [sgn, not_lt.mpr h.le, h]
lemma sgn_zero : sgn 0 = 0 := by simp [sgn]

lemma sgn_eq_zero_iff {x : ℝ} : sgn x = 0 ↔ x = 0 := by
  unfold sgn
  split_ifs with h1 h2
  · constructor <;> intro h <;> [norm_num at h; linarith]
  · constructor <;> intro h <;> [norm_num at h; linarith]
  · constructor <;> intro _ <;> [linarith; rfl]

lemma sgn_eq_one_iff {x : ℝ} : sgn x = 1 ↔ 0 < x := by
  unfold sgn
  split_ifs with h1 h2
  · constructor <;> intro h <;> [norm_num at h; linarith]
  · simp [h2]
  · constructor <;> intro h <;> [norm_num at h; linarith]

lemma sgn_eq_neg_one_iff {x : ℝ} : sgn x = -1 ↔ x < 0 := by
  unfold sgn
  split_ifs with h1 h2
  · simp [h1]
  · constructor <;> intro h <;> [norm_num at h; linarith]
  · constructor <;> intro h <;> [norm_num at h; linarith]

lemma sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [sgn_neg_of_lt hx, sgn_neg_of_lt hy, sgn_pos_of_gt (mul_pos_of_neg_of_neg hx hy)]; norm_num
  · simp [sgn_zero]
  · rw [sgn_neg_of_lt hx, sgn_pos_of_gt hy, sgn_neg_of_lt (mul_neg_of_neg_of_pos hx hy)]; norm_num
  · simp [sgn_zero]
  · simp [sgn_zero]
  · simp [sgn_zero]
  · rw [sgn_pos_of_gt hx, sgn_neg_of_lt hy, sgn_neg_of_lt (mul_neg_of_pos_of_neg hx hy)]; norm_num
  · simp [sgn_zero]
  · rw [sgn_pos_of_gt hx, sgn_pos_of_gt hy, sgn_pos_of_gt (mul_pos hx hy)]; norm_num

lemma sgn_pow (x : ℝ) (n : ℕ) : sgn (x ^ n) = (sgn x) ^ n := by
  induction n with
  | zero => simp [sgn_pos_of_gt one_pos]
  | succ n ih => rw [pow_succ, pow_succ, sgn_mul, ih]

lemma sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  have := sgn_mul (-1) x
  rw [neg_one_mul, sgn_neg_of_lt (by norm_num : (-1 : ℝ) < 0)] at this
  linarith

/-- A subset `S ⊆ ℝ^k` is semialgebraic if membership is determined by the signs of finitely
many multivariate polynomials. -/
def Semialgebraic (k : ℕ) (S : Set (Fin k → ℝ)) : Prop :=
  ∃ L : List (MvPolynomial (Fin k) ℝ),
    ∀ a b : Fin k → ℝ,
      (∀ p ∈ L, sgn (MvPolynomial.eval a p) = sgn (MvPolynomial.eval b p)) →
      (a ∈ S ↔ b ∈ S)

lemma Semialgebraic.eq_zero {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialgebraic k {a | MvPolynomial.eval a p = 0} :=
  ⟨[p], fun a b h => by
    have hp := h p (by simp)
    simp only [Set.mem_ofPred_eq, ← sgn_eq_zero_iff, hp]⟩

lemma Semialgebraic.pos {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Semialgebraic k {a | 0 < MvPolynomial.eval a p} :=
  ⟨[p], fun a b h => by
    have hp := h p (by simp)
    simp only [Set.mem_ofPred_eq, ← sgn_eq_one_iff, hp]⟩

lemma Semialgebraic.inter {k : ℕ} {S T : Set (Fin k → ℝ)}
    (hS : Semialgebraic k S) (hT : Semialgebraic k T) :
    Semialgebraic k (S ∩ T) := by
  obtain ⟨L₁, hL₁⟩ := hS
  obtain ⟨L₂, hL₂⟩ := hT
  refine ⟨L₁ ++ L₂, fun a b h => ?_⟩
  have h1 := hL₁ a b (fun p hp => h p (List.mem_append_left L₂ hp))
  have h2 := hL₂ a b (fun p hp => h p (List.mem_append_right L₁ hp))
  simp only [Set.mem_inter_iff, h1, h2]

lemma Semialgebraic.univ {k : ℕ} : Semialgebraic k Set.univ :=
  ⟨[], fun _ _ _ => Iff.rfl⟩

lemma Semialgebraic.sInter_finset {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → ℝ)) (hF : ∀ i ∈ s, Semialgebraic k (F i)) :
    Semialgebraic k (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using Semialgebraic.univ (k := k)
  | insert i s hi ih =>
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have heq : (⋂ j ∈ insert i s, F j) = F i ∩ ⋂ j ∈ s, F j := by
      ext x; simp
    rw [heq]
    exact h1.inter h2

lemma Semialgebraic.empty {k : ℕ} : Semialgebraic k (∅ : Set (Fin k → ℝ)) :=
  ⟨[], fun _ _ _ => Iff.rfl⟩

lemma Semialgebraic.compl {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : Semialgebraic k S) :
    Semialgebraic k Sᶜ := by
  obtain ⟨L, hL⟩ := hS
  exact ⟨L, fun a b h => not_congr (hL a b h)⟩

lemma Semialgebraic.union {k : ℕ} {S T : Set (Fin k → ℝ)}
    (hS : Semialgebraic k S) (hT : Semialgebraic k T) :
    Semialgebraic k (S ∪ T) := by
  obtain ⟨L₁, hL₁⟩ := hS
  obtain ⟨L₂, hL₂⟩ := hT
  refine ⟨L₁ ++ L₂, fun a b h => ?_⟩
  have h1 := hL₁ a b (fun p hp => h p (List.mem_append_left L₂ hp))
  have h2 := hL₂ a b (fun p hp => h p (List.mem_append_right L₁ hp))
  simp only [Set.mem_union, h1, h2]

lemma Semialgebraic.sdiff {k : ℕ} {S T : Set (Fin k → ℝ)}
    (hS : Semialgebraic k S) (hT : Semialgebraic k T) :
    Semialgebraic k (S \ T) :=
  hS.inter hT.compl

lemma Semialgebraic.biUnion {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → ℝ)) (hF : ∀ i ∈ s, Semialgebraic k (F i)) :
    Semialgebraic k (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using Semialgebraic.empty (k := k)
  | insert i s _ ih =>
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have heq : (⋃ j ∈ insert i s, F j) = F i ∪ ⋃ j ∈ s, F j := by
      ext x; simp
    rw [heq]
    exact h1.union h2


/-- If a univariate polynomial `p` has no root in `[a, b]` (`a ≤ b`), then `sgn (p.eval a) = sgn (p.eval b)`. -/
lemma sgn_eval_eq_of_no_root_Icc (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ t ∈ Set.Icc a b, p.eval t ≠ 0) :
    sgn (p.eval a) = sgn (p.eval b) := by
  have hcont : ContinuousOn (fun t => p.eval t) (Set.Icc a b) := p.continuous.continuousOn
  have ha0 : p.eval a ≠ 0 := hno a ⟨le_rfl, hab⟩
  have hb0 : p.eval b ≠ 0 := hno b ⟨hab, le_rfl⟩
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · rw [sgn_neg_of_lt ha, sgn_neg_of_lt hb]
  · exfalso
    have h0 : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hab hcont h0
    exact hno c hc hce
  · exfalso
    have h0 : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hab hcont h0
    exact hno c hc hce
  · rw [sgn_pos_of_gt ha, sgn_pos_of_gt hb]

/-- **1D Semialgebraic Interval Dichotomy:** Every infinite 1D semialgebraic set contains a
nonempty open interval. -/
theorem semialgebraic_1d_interval_of_infinite {S : Set ℝ}
    (hS : Semialgebraic 1 {a | a 0 ∈ S}) (hinf : S.Infinite) :
    ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ S := by
  classical
  obtain ⟨L, hL⟩ := hS
  let lift : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hlift : ∀ (p : MvPolynomial (Fin 1) ℝ) (t : ℝ),
      (lift p).eval t = MvPolynomial.eval (fun _ => t) p := by
    intro p t
    induction p using MvPolynomial.induction_on with
    | C r => simp [lift]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.eval_mul, hp]
      simp [lift]
  let P : List (Polynomial ℝ) := L.map lift
  let R : Finset ℝ := P.foldr (fun p acc => if p = 0 then acc else p.roots.toFinset ∪ acc) ∅
  have hR_mem : ∀ p ∈ P, p ≠ 0 → ∀ t : ℝ, p.eval t = 0 → t ∈ R := by
    have haux : ∀ (M : List (Polynomial ℝ)) (p : Polynomial ℝ), p ∈ M → p ≠ 0 →
        ∀ t, p.eval t = 0 →
          t ∈ M.foldr (fun q acc => if q = 0 then acc else q.roots.toFinset ∪ acc) (∅ : Finset ℝ) := by
      intro M p hp hp0 t ht
      induction M with
      | nil => simp at hp
      | cons q rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hp with rfl | hrest
        · rw [if_neg hp0]
          exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr ht))
        · split_ifs
          · exact ih hrest
          · exact Finset.mem_union_right _ (ih hrest)
    exact haux P
  -- Since `S` is infinite and `R` is finite, there exists `t₀ ∈ S \ R`!
  have hne : (S \ (R : Set ℝ)).Nonempty := (hinf.sdiff R.finite_toSet).nonempty
  obtain ⟨t₀, ht₀S, ht₀R⟩ := hne
  have hopen : IsOpen ((R : Set ℝ)ᶜ) := R.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀R
  refine ⟨t₀ - ε / 2, t₀ + ε / 2, by linarith, ?_⟩
  intro t ht
  have hmem : ∀ u ∈ Set.Icc (min t₀ t) (max t₀ t), u ∉ (R : Set ℝ) := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : t₀ - ε / 2 < t := ht.1
    have h2 : t < t₀ + ε / 2 := ht.2
    have h3 : min t₀ t ≤ u := hu.1
    have h4 : u ≤ max t₀ t := hu.2
    have hlo : t₀ - ε / 2 ≤ min t₀ t := le_min (by linarith) h1.le
    have hhi : max t₀ t ≤ t₀ + ε / 2 := max_le (by linarith) h2.le
    constructor <;> linarith
  have hsgn : ∀ p ∈ L, sgn (MvPolynomial.eval (fun _ => t₀) p) = sgn (MvPolynomial.eval (fun _ => t) p) := by
    intro p hp
    rw [← hlift p t₀, ← hlift p t]
    by_cases hp0 : lift p = 0
    · simp [hp0]
    · have hno : ∀ u ∈ Set.Icc (min t₀ t) (max t₀ t), (lift p).eval u ≠ 0 := by
        intro u hu hev
        exact hmem u hu (hR_mem (lift p) (List.mem_map_of_mem hp) hp0 u hev)
      rcases le_total t₀ t with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hno
        exact sgn_eval_eq_of_no_root_Icc (lift p) hle hno
      · rw [min_eq_right hle, max_eq_left hle] at hno
        exact (sgn_eval_eq_of_no_root_Icc (lift p) hle hno).symm
  exact (hL (fun _ => t₀) (fun _ => t) hsgn).mp ht₀S

/-! ## Section 2: `rootSet`, `sortedRoots`, `samplePoints`, and `signTable` -/

noncomputable def rootSet (P : List (Polynomial ℝ)) : Finset ℝ := by
  classical
  exact P.foldr (fun p acc => if p = 0 then acc else p.roots.toFinset ∪ acc) ∅

lemma mem_rootSet_iff (P : List (Polynomial ℝ)) (r : ℝ) :
    r ∈ rootSet P ↔ ∃ p ∈ P, p ≠ 0 ∧ p.eval r = 0 := by
  classical
  induction P with
  | nil => simp [rootSet]
  | cons q rest ih =>
    simp only [rootSet, List.foldr_cons]
    by_cases hq : q = 0
    · rw [if_pos hq]
      change r ∈ rootSet rest ↔ _
      rw [ih]
      constructor
      · rintro ⟨p, hp, hp0, hr⟩; exact ⟨p, List.mem_cons_of_mem q hp, hp0, hr⟩
      · rintro ⟨p, hp, hp0, hr⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd hq hp0
        · exact ⟨p, hp', hp0, hr⟩
    · rw [if_neg hq, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hq]
      change q.eval r = 0 ∨ r ∈ rootSet rest ↔ _
      rw [ih]
      constructor
      · rintro (hr | ⟨p, hp, hp0, hr⟩)
        · exact ⟨q, List.mem_cons_self, hq, hr⟩
        · exact ⟨p, List.mem_cons_of_mem q hp, hp0, hr⟩
      · rintro ⟨p, hp, hp0, hr⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl hr
        · exact Or.inr ⟨p, hp', hp0, hr⟩

noncomputable def sortedRoots (P : List (Polynomial ℝ)) : List ℝ :=
  (rootSet P).sort (· ≤ ·)

lemma sortedRoots_nodup (P : List (Polynomial ℝ)) : (sortedRoots P).Nodup :=
  Finset.sort_nodup _ _

lemma sortedRoots_strictMono (P : List (Polynomial ℝ)) {i j : ℕ}
    (hi : i < (sortedRoots P).length) (hj : j < (sortedRoots P).length) (hij : i < j) :
    (sortedRoots P)[i] < (sortedRoots P)[j] := by
  have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort (rootSet P) (· ≤ ·)) i j hi hj hij
  have hne : (sortedRoots P)[i] ≠ (sortedRoots P)[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp (sortedRoots_nodup P)) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this
    omega
  exact lt_of_le_of_ne hle hne

lemma mem_sortedRoots_iff (P : List (Polynomial ℝ)) (r : ℝ) :
    r ∈ sortedRoots P ↔ r ∈ rootSet P :=
  Finset.mem_sort (· ≤ ·)

/-- Interleave roots with midpoints and endpoints: for `rs = [r_0, ..., r_{m-1}]`, produces
`[r_0 - 1, r_0, (r_0+r_1)/2, r_1, ..., r_{m-1}, r_{m-1} + 1]` (or `[0]` if `rs = []`). -/
noncomputable def interleaveRoots : List ℝ → List ℝ
  | [] => []
  | [r] => [r, r + 1]
  | r₁ :: r₂ :: rest => r₁ :: ((r₁ + r₂) / 2) :: interleaveRoots (r₂ :: rest)

noncomputable def samplePoints : List ℝ → List ℝ
  | [] => [0]
  | r :: rest => (r - 1) :: interleaveRoots (r :: rest)

lemma interleaveRoots_length (rs : List ℝ) (hne : rs ≠ []) :
    (interleaveRoots rs).length = 2 * rs.length := by
  match rs with
  | [] => exact absurd rfl hne
  | [r] => simp [interleaveRoots]
  | r₁ :: r₂ :: rest =>
    simp only [interleaveRoots, List.length_cons]
    have ih := interleaveRoots_length (r₂ :: rest) (by simp)
    simp only [List.length_cons] at ih ⊢
    omega

lemma samplePoints_length (rs : List ℝ) :
    (samplePoints rs).length = 2 * rs.length + 1 := by
  cases rs with
  | nil => simp [samplePoints]
  | cons r rest =>
    simp only [samplePoints, List.length_cons, interleaveRoots_length (r :: rest) (by simp)]

lemma interleaveRoots_getElem_even (rs : List ℝ) (hne : rs ≠ []) (i : ℕ) (hi : i < rs.length) :
    (interleaveRoots rs)[2 * i]'(by rw [interleaveRoots_length rs hne]; omega) = rs[i] := by
  match rs, i with
  | [], _ => exact absurd rfl hne
  | [r], 0 => simp [interleaveRoots]
  | [r], i + 1 => simp at hi
  | r₁ :: r₂ :: rest, 0 => simp [interleaveRoots]
  | r₁ :: r₂ :: rest, i + 1 =>
    have ih := interleaveRoots_getElem_even (r₂ :: rest) (by simp) i (by simp at hi ⊢; omega)
    simpa [interleaveRoots, Nat.mul_add] using ih

lemma samplePoints_getElem_odd (rs : List ℝ) (i : ℕ) (hi : i < rs.length) :
    (samplePoints rs)[2 * i + 1]'(by rw [samplePoints_length]; omega) = rs[i] := by
  cases rs with
  | nil => simp at hi
  | cons r rest =>
    simpa [samplePoints] using interleaveRoots_getElem_even (r :: rest) (by simp) i hi

lemma interleaveRoots_getElem_odd_lt (rs : List ℝ) (hne : rs ≠ [])
    (hmono : ∀ i j (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i] < rs[j])
    (i : ℕ) (hi : i < rs.length) :
    rs[i] < (interleaveRoots rs)[2 * i + 1]'(by rw [interleaveRoots_length rs hne]; omega) ∧
    (∀ (hi1 : i + 1 < rs.length),
      (interleaveRoots rs)[2 * i + 1]'(by rw [interleaveRoots_length rs hne]; omega) < rs[i + 1]) := by
  match rs, i with
  | [], _ => exact absurd rfl hne
  | [r], 0 =>
    simp only [interleaveRoots, Nat.mul_zero, List.getElem_cons_zero, List.getElem_cons_succ, List.length_singleton]
    exact ⟨by linarith, fun h => by omega⟩
  | [r], i + 1 => simp at hi
  | r₁ :: r₂ :: rest, 0 =>
    have h12 : r₁ < r₂ := hmono 0 1 (by simp) (by simp) (by omega)
    simp only [interleaveRoots, Nat.mul_zero, List.getElem_cons_zero, List.getElem_cons_succ]
    exact ⟨by linarith, fun _ => by linarith⟩
  | r₁ :: r₂ :: rest, i + 1 =>
    have hmono' : ∀ a b (ha : a < (r₂ :: rest).length) (hb : b < (r₂ :: rest).length),
        a < b → (r₂ :: rest)[a] < (r₂ :: rest)[b] := fun a b ha hb hab =>
      hmono (a + 1) (b + 1) (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) (by omega)
    have ih := interleaveRoots_getElem_odd_lt (r₂ :: rest) (by simp) hmono' i (by simp at hi ⊢; omega)
    simpa [interleaveRoots, Nat.mul_add] using ih

lemma samplePoints_even_bounds (rs : List ℝ)
    (hmono : ∀ i j (hi : i < rs.length) (hj : j < rs.length), i < j → rs[i] < rs[j])
    (i : ℕ) (hi : i ≤ rs.length) :
    (∀ (hpos : 0 < i), rs[i - 1]'(by omega) < (samplePoints rs)[2 * i]'(by rw [samplePoints_length]; omega)) ∧
    (∀ (hlt : i < rs.length), (samplePoints rs)[2 * i]'(by rw [samplePoints_length]; omega) < rs[i]) := by
  cases rs with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this
    exact ⟨fun h => by omega, fun h => by simp at h⟩
  | cons r rest =>
    cases i with
    | zero =>
      simp only [samplePoints, Nat.mul_zero, List.getElem_cons_zero]
      exact ⟨fun h => by omega, fun _ => by linarith⟩
    | succ k =>
      have hk : k < (r :: rest).length := by simp at hi ⊢; omega
      have h1 := interleaveRoots_getElem_odd_lt (r :: rest) (by simp) hmono k hk
      constructor
      · intro _
        simpa [samplePoints, Nat.mul_add] using h1.1
      · intro hlt
        simpa [samplePoints, Nat.mul_add] using h1.2 hlt

/-- Sign vector of a list of univariate polynomials at `t : ℝ`. -/
noncomputable def signVec (P : List (Polynomial ℝ)) (t : ℝ) : List ℤ :=
  P.map (fun p => sgn (p.eval t))

/-- Full ordered sign table of `P` at all sample points and roots of `P`. -/
noncomputable def signTable (P : List (Polynomial ℝ)) : List (List ℤ) :=
  (samplePoints (sortedRoots P)).map (signVec P)

lemma signTable_length (P : List (Polynomial ℝ)) :
    (signTable P).length = 2 * (sortedRoots P).length + 1 := by
  simp [signTable, samplePoints_length]

/-- Every `t : ℝ` lying in the `i`-th open interval of `sortedRoots P` has the same `signVec P`
as `(samplePoints (sortedRoots P))[2 * i]`. -/
lemma signVec_eq_sample_of_interval (P : List (Polynomial ℝ)) (i : ℕ)
    (hi : i ≤ (sortedRoots P).length) (t : ℝ)
    (hlo : ∀ (hpos : 0 < i), (sortedRoots P)[i - 1]'(by omega) < t)
    (hhi : ∀ (hlt : i < (sortedRoots P).length), t < (sortedRoots P)[i]) :
    signVec P t = signVec P ((samplePoints (sortedRoots P))[2 * i]'(by rw [samplePoints_length]; omega)) := by
  set rs := sortedRoots P
  set s := (samplePoints rs)[2 * i]'(by rw [samplePoints_length]; omega)
  have hs := samplePoints_even_bounds rs (fun a b ha hb hab => sortedRoots_strictMono P ha hb hab) i hi
  -- Show no root of `P` lies in `[min t s, max t s]`!
  have hno : ∀ u ∈ Set.Icc (min t s) (max t s), u ∉ rootSet P := by
    intro u hu hmem
    have hmem' : u ∈ rs := (mem_sortedRoots_iff P u).mpr hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
    by_cases hji : j < i
    · have hpos : 0 < i := by omega
      have hle : rs[j] ≤ rs[i - 1]'(by omega) := by
        by_cases heq : j = i - 1
        · subst heq; exact le_rfl
        · exact (sortedRoots_strictMono P hj (by omega) (by omega)).le
      have hlt_t : rs[j] < t := lt_of_le_of_lt hle (hlo hpos)
      have hlt_s : rs[j] < s := lt_of_le_of_lt hle (hs.1 hpos)
      have : rs[j] < min t s := lt_min hlt_t hlt_s
      linarith [hu.1]
    · have hi_lt : i < rs.length := by omega
      have hle : rs[i]'hi_lt ≤ rs[j] := by
        by_cases heq : i = j
        · subst heq; exact le_rfl
        · exact (sortedRoots_strictMono P hi_lt hj (by omega)).le
      have ht_lt : t < rs[j] := lt_of_lt_of_le (hhi hi_lt) hle
      have hs_lt : s < rs[j] := lt_of_lt_of_le (hs.2 hi_lt) hle
      have : max t s < rs[j] := max_lt ht_lt hs_lt
      linarith [hu.2]
  simp only [signVec]
  apply List.map_congr_left
  intro p hp
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hno_p : ∀ u ∈ Set.Icc (min t s) (max t s), p.eval u ≠ 0 := fun u hu hev =>
      hno u hu ((mem_rootSet_iff P u).mpr ⟨p, hp, hp0, hev⟩)
    rcases le_total t s with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hno_p
      exact sgn_eval_eq_of_no_root_Icc p hle hno_p
    · rw [min_eq_right hle, max_eq_left hle] at hno_p
      exact (sgn_eval_eq_of_no_root_Icc p hle hno_p).symm

/-- For every `t : ℝ`, `signVec P t ∈ signTable P`. -/
lemma signVec_mem_signTable (P : List (Polynomial ℝ)) (t : ℝ) :
    signVec P t ∈ signTable P := by
  set rs := sortedRoots P
  by_cases hmem : t ∈ rs
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hsp := samplePoints_getElem_odd rs i hi
    rw [← hsp]
    exact List.mem_map_of_mem (List.getElem_mem _)
  · -- Find the smallest index `i` with `t < rs[i]` (or `rs.length` if all `rs[j] < t`)!
    have hdec : ∃ (i : ℕ) (hi : i ≤ rs.length),
        (∀ (hpos : 0 < i), rs[i - 1]'(by omega) < t) ∧
        (∀ (hlt : i < rs.length), t < rs[i]) := by
      -- Induct on `rs`? Even simpler: let `i = (rs.filter (· < t)).length`!
      -- Actually prove by strong induction on `rs.length` or direct `Nat.find`!
      classical
      let S : Set ℕ := {j | j = rs.length ∨ ∃ hj : j < rs.length, t < rs[j]}
      have hSne : S.Nonempty := ⟨rs.length, Or.inl rfl⟩
      have hi_spec : Nat.find hSne ∈ S := Nat.find_spec hSne
      have hi_min : ∀ m < Nat.find hSne, m ∉ S := fun m hm => Nat.find_min hSne hm
      generalize Nat.find hSne = i at hi_spec hi_min
      have hi_le : i ≤ rs.length := by
        rcases hi_spec with heq | ⟨hlt, _⟩ <;> omega
      refine ⟨i, hi_le, ?_, ?_⟩
      · intro hpos
        have hlt_len : i - 1 < rs.length := by omega
        have hnot : i - 1 ∉ S := hi_min (i - 1) (by omega)
        have hnot_lt : ¬ t < rs[i - 1]'hlt_len := fun h => hnot (Or.inr ⟨hlt_len, h⟩)
        have hne : rs[i - 1]'hlt_len ≠ t := fun h => hmem (h ▸ List.getElem_mem hlt_len)
        exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne
      · intro hlt
        rcases hi_spec with heq | ⟨_, ht⟩
        · omega
        · exact ht
    obtain ⟨i, hi, hlo, hhi⟩ := hdec
    rw [signVec_eq_sample_of_interval P i hi t hlo hhi]
    exact List.mem_map_of_mem (List.getElem_mem _)

/-- Equal `signTable` implies equal sets of realizable sign vectors over `ℝ`! -/
lemma signVec_exists_iff_of_signTable_eq {P₁ P₂ : List (Polynomial ℝ)}
    (h : signTable P₁ = signTable P₂) (v : List ℤ) :
    (∃ t : ℝ, signVec P₁ t = v) ↔ (∃ t : ℝ, signVec P₂ t = v) := by
  constructor
  · rintro ⟨t, rfl⟩
    have hm : signVec P₁ t ∈ signTable P₂ := h ▸ signVec_mem_signTable P₁ t
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    exact ⟨s, hs⟩
  · rintro ⟨t, rfl⟩
    have hm : signVec P₂ t ∈ signTable P₁ := h.symm ▸ signVec_mem_signTable P₂ t
    obtain ⟨s, _, hs⟩ := List.mem_map.mp hm
    exact ⟨s, hs⟩

/-! ## Section 3: Univariate Hörmander Step Lemma -/

/-- Sign of a nonconstant polynomial at `-∞` and `+∞`. -/
lemma eval_sgn_pos_infty (f : Polynomial ℝ) (hd : 1 ≤ f.natDegree) :
    ∃ M : ℝ, ∀ t : ℝ, M < t → sgn (f.eval t) = sgn f.leadingCoeff := by
  have hne : f ≠ 0 := by intro h; simp [h] at hd
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hdpos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · have htend : Filter.Tendsto (fun t => f.eval t) Filter.atTop Filter.atBot :=
      Polynomial.tendsto_atBot_of_leadingCoeff_nonpos f hdpos hneg.le
    rw [Filter.tendsto_atTop_atBot] at htend
    obtain ⟨M, hM⟩ := htend (-1)
    refine ⟨M, fun t ht => ?_⟩
    have hlt : f.eval t < 0 := lt_of_le_of_lt (hM t ht.le) (by norm_num)
    rw [sgn_neg_of_lt hlt, sgn_neg_of_lt hneg]
  · have htend : Filter.Tendsto (fun t => f.eval t) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg f hdpos hpos.le
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨M, hM⟩ := htend 1
    refine ⟨M, fun t ht => ?_⟩
    have hgt : 0 < f.eval t := lt_of_lt_of_le (by norm_num) (hM t ht.le)
    rw [sgn_pos_of_gt hgt, sgn_pos_of_gt hpos]

lemma eval_sgn_neg_infty (f : Polynomial ℝ) (hd : 1 ≤ f.natDegree) :
    ∃ M : ℝ, ∀ t : ℝ, t < M → sgn (f.eval t) = (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff := by
  let g := f.comp (-Polynomial.X)
  have hgd : g.natDegree = f.natDegree := by
    simp [g, Polynomial.natDegree_comp]
  have hglc : g.leadingCoeff = (-1 : ℝ) ^ f.natDegree * f.leadingCoeff := by
    simp [g, Polynomial.leadingCoeff_comp, mul_comm]
  obtain ⟨M, hM⟩ := eval_sgn_pos_infty g (by omega)
  refine ⟨-M, fun t ht => ?_⟩
  have hgt : M < -t := by linarith
  have h1 := hM (-t) hgt
  have hev : g.eval (-t) = f.eval t := by simp [g]
  rw [hev, hglc, sgn_mul, sgn_pow, sgn_neg_of_lt (by norm_num : (-1 : ℝ) < 0)] at h1
  exact h1

/-- If `f'` has no root on `(a, b)`, then `f` has at most one root in `(a, b)`, and any root in
`(a, b)` forces `f` to have opposite nonzero signs on `(a, r)` and `(r, b)`. -/
lemma root_unique_of_deriv_ne_zero (f : Polynomial ℝ) {a b : ℝ}
    (hderiv : ∀ t ∈ Set.Ioo a b, (Polynomial.derivative f).eval t ≠ 0) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f.eval x = f.eval y → x = y := by
  intro x hx y hy hxy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this y hy x hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc x y) := f.continuous.continuousOn
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_zero hlt hcont hxy
  have hderiv_eq : deriv (fun t => f.eval t) c = (Polynomial.derivative f).eval c :=
    (Polynomial.hasDerivAt f c).deriv
  rw [hderiv_eq] at hce
  exact hderiv c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hy.2⟩ hce

/-- If `f'` has no root on `(a, b)` and `r ∈ (a, b)` with `f.eval r = 0`, then for any `u ∈ (a, r)`
and `v ∈ (r, b)`, `sgn (f.eval u) * sgn (f.eval v) = -1`. -/
lemma opposite_signs_across_root (f : Polynomial ℝ) {a b r u v : ℝ}
    (hderiv : ∀ t ∈ Set.Ioo a b, (Polynomial.derivative f).eval t ≠ 0)
    (hr : r ∈ Set.Ioo a b) (hfr : f.eval r = 0)
    (hu : u ∈ Set.Ioo a r) (hv : v ∈ Set.Ioo r b) :
    sgn (f.eval u) * sgn (f.eval v) = -1 := by
  have hdrv_r : (Polynomial.derivative f).eval r ≠ 0 := hderiv r hr
  have hhd := Polynomial.hasDerivAt f r
  -- No other roots in `(a, b)`:
  have huniq := root_unique_of_deriv_ne_zero f hderiv
  have hno_l : ∀ t ∈ Set.Ioo a r, f.eval t ≠ 0 := fun t ht hev =>
    ne_of_lt ht.2 (huniq t ⟨ht.1, lt_trans ht.2 hr.2⟩ r hr (hev.trans hfr.symm))
  have hno_r : ∀ t ∈ Set.Ioo r b, f.eval t ≠ 0 := fun t ht hev =>
    ne_of_gt ht.1 (huniq t ⟨lt_trans hr.1 ht.1, ht.2⟩ r hr (hev.trans hfr.symm))
  -- Since `deriv f r ≠ 0`, `f` is locally strictly increasing (if `> 0`) or strictly decreasing (if `< 0`) at `r`!
  rcases lt_or_gt_of_ne hdrv_r with hneg | hpos
  · -- `f'(r) < 0`: near `r`, `f(t) > 0` for `t < r` and `f(t) < 0` for `t > r`!
    have hlt_slope := hhd.tendsto_slope_zero
    have hneg_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, h⁻¹ * (f.eval (r + h) - f.eval r) < 0 :=
      hlt_slope (Iio_mem_nhds hneg)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hneg_ev
    obtain ⟨δ, hδ, hδ_prop⟩ := hneg_ev
    let ε := min (δ / 2) (min (r - u) (v - r))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hu.2]) (by linarith [hv.1]))
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]; exact hε_lt) (by simp; linarith)
    have h2 := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε_lt) (by simp; linarith)
    rw [hfr, sub_zero] at h1 h2
    have hpos_l : 0 < f.eval (r - ε) := by
      have hinv : (-ε)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have : f.eval (r + -ε) > 0 := by nlinarith
      simpa [sub_eq_add_neg] using this
    have hneg_r : f.eval (r + ε) < 0 := by
      have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
      nlinarith
    have hu_le : u ≤ r - ε := by linarith [min_le_right (δ / 2) (min (r - u) (v - r)), min_le_left (r - u) (v - r)]
    have hv_ge : r + ε ≤ v := by linarith [min_le_right (δ / 2) (min (r - u) (v - r)), min_le_right (r - u) (v - r)]
    have hsgn_u : sgn (f.eval u) = 1 := by
      rw [sgn_eval_eq_of_no_root_Icc f hu_le (fun t ht => hno_l t ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)]
      exact sgn_pos_of_gt hpos_l
    have hsgn_v : sgn (f.eval v) = -1 := by
      rw [← sgn_eval_eq_of_no_root_Icc f hv_ge (fun t ht => hno_r t ⟨lt_of_lt_of_le (by linarith) ht.1, lt_of_le_of_lt ht.2 hv.2⟩)]
      exact sgn_neg_of_lt hneg_r
    rw [hsgn_u, hsgn_v]; norm_num
  · -- `f'(r) > 0`: near `r`, `f(t) < 0` for `t < r` and `f(t) > 0` for `t > r`!
    have hgt_slope := hhd.tendsto_slope_zero
    have hpos_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < h⁻¹ * (f.eval (r + h) - f.eval r) :=
      hgt_slope (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
    obtain ⟨δ, hδ, hδ_prop⟩ := hpos_ev
    let ε := min (δ / 2) (min (r - u) (v - r))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith [hu.2]) (by linarith [hv.1]))
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]; exact hε_lt) (by simp; linarith)
    have h2 := hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε_lt) (by simp; linarith)
    rw [hfr, sub_zero] at h1 h2
    have hneg_l : f.eval (r - ε) < 0 := by
      have hinv : (-ε)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have : f.eval (r + -ε) < 0 := by nlinarith
      simpa [sub_eq_add_neg] using this
    have hpos_r : 0 < f.eval (r + ε) := by
      have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
      nlinarith
    have hu_le : u ≤ r - ε := by linarith [min_le_right (δ / 2) (min (r - u) (v - r)), min_le_left (r - u) (v - r)]
    have hv_ge : r + ε ≤ v := by linarith [min_le_right (δ / 2) (min (r - u) (v - r)), min_le_right (r - u) (v - r)]
    have hsgn_u : sgn (f.eval u) = -1 := by
      rw [sgn_eval_eq_of_no_root_Icc f hu_le (fun t ht => hno_l t ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)]
      exact sgn_neg_of_lt hneg_l
    have hsgn_v : sgn (f.eval v) = 1 := by
      rw [← sgn_eval_eq_of_no_root_Icc f hv_ge (fun t ht => hno_r t ⟨lt_of_lt_of_le (by linarith) ht.1, lt_of_le_of_lt ht.2 hv.2⟩)]
      exact sgn_pos_of_gt hpos_r
    rw [hsgn_u, hsgn_v]; norm_num

/-! ## Section 3b: `restrictSignTable`, `signTable_perm`, and `extendSignTable` -/

/-- Extract `signTable A` from `signTable (A ++ B)` using only `A.length` and `A`'s zero-mask. -/
def isZeroInMask (mask : List Bool) (row : List ℤ) : Bool :=
  (mask.zip row).any (fun p => !p.1 && p.2 == 0)

def restrictPairs (n : ℕ) (mask : List Bool) : List (List ℤ) → List (List ℤ)
  | r :: iv :: rest =>
      (if isZeroInMask mask (r.take n) then [r.take n, iv.take n] else []) ++
        restrictPairs n mask rest
  | _ => []

def restrictSignTable (n : ℕ) (mask : List Bool) : List (List ℤ) → List (List ℤ)
  | [] => []
  | r0 :: rest => (r0.take n) :: restrictPairs n mask rest

lemma rootSet_append (A B : List (Polynomial ℝ)) :
    rootSet (A ++ B) = rootSet A ∪ rootSet B := by
  ext r
  simp only [Finset.mem_union, mem_rootSet_iff, List.mem_append]
  constructor
  · rintro ⟨p, hp | hp, hp0, hr⟩
    · exact Or.inl ⟨p, hp, hp0, hr⟩
    · exact Or.inr ⟨p, hp, hp0, hr⟩
  · rintro (⟨p, hp, hp0, hr⟩ | ⟨p, hp, hp0, hr⟩)
    · exact ⟨p, Or.inl hp, hp0, hr⟩
    · exact ⟨p, Or.inr hp, hp0, hr⟩

lemma isZeroInMask_signVec (A : List (Polynomial ℝ)) (r : ℝ) :
    isZeroInMask (A.map (fun p => decide (p = 0))) (signVec A r) = true ↔ r ∈ rootSet A := by
  classical
  induction A with
  | nil => simp [isZeroInMask, signVec, rootSet]
  | cons p rest ih =>
    simp only [List.map_cons, signVec, isZeroInMask, List.zip_cons_cons, List.any_cons,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
      sgn_eq_zero_iff]
    change (p ≠ 0 ∧ p.eval r = 0) ∨ isZeroInMask (rest.map (fun q => decide (q = 0))) (signVec rest r) = true ↔ _
    rw [ih, mem_rootSet_iff, mem_rootSet_iff]
    constructor
    · rintro (⟨hp0, hpr⟩ | ⟨q, hq, hq0, hqr⟩)
      · exact ⟨p, List.mem_cons_self, hp0, hpr⟩
      · exact ⟨q, List.mem_cons_of_mem p hq, hq0, hqr⟩
    · rintro ⟨q, hq, hq0, hqr⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl ⟨hq0, hqr⟩
      · exact Or.inr ⟨q, hq', hq0, hqr⟩

/-- Helper: `signVec (A ++ B) t` taken to `A.length` is `signVec A t`. -/
lemma signVec_append_take (A B : List (Polynomial ℝ)) (t : ℝ) :
    (signVec (A ++ B) t).take A.length = signVec A t := by
  simp [signVec, List.map_append]

/-- Helper: if `rs` is a strictly increasing list of reals containing `rootSet A` as a subset
(i.e. `∀ r ∈ rootSet A, r ∈ rs`), and `rsA = sortedRoots A`, then `restrictPairs` on the
interleaved sample points of `rs` reproduces the tail of `signTable A`! -/
lemma signTable_append_restrict (A B : List (Polynomial ℝ)) :
    signTable A =
      restrictSignTable A.length (A.map (fun p => decide (p = 0))) (signTable (A ++ B)) := by
  classical
  set mask := A.map (fun p => decide (p = 0))
  have hsub : ∀ r, r ∈ sortedRoots A → r ∈ sortedRoots (A ++ B) := by
    intro r hr
    rw [mem_sortedRoots_iff] at hr ⊢
    rw [rootSet_append]
    exact Finset.mem_union_left _ hr
  have hfilter_eq : (sortedRoots (A ++ B)).filter (fun r => decide (r ∈ rootSet A)) = sortedRoots A := by
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    · exact (Finset.pairwise_sort (rootSet (A ++ B)) (· ≤ ·)).filter _
    · exact Finset.pairwise_sort (rootSet A) (· ≤ ·)
    · rw [List.perm_ext_iff_of_nodup ((sortedRoots_nodup (A ++ B)).filter _) (sortedRoots_nodup A)]
      intro r
      simp only [List.mem_filter, decide_eq_true_eq, mem_sortedRoots_iff, rootSet_append,
        Finset.mem_union]
      tauto
  cases hrsAB : sortedRoots (A ++ B) with
  | nil =>
    have hrsA : sortedRoots A = [] := by
      rw [← hfilter_eq, hrsAB]; rfl
    simp only [signTable, hrsAB, hrsA, samplePoints, List.map_cons, List.map_nil,
      restrictSignTable, restrictPairs, signVec_append_take]
  | cons r0 rest =>
    have hrow0 : (signVec (A ++ B) (r0 - 1)).take A.length =
        signVec A ((samplePoints (sortedRoots A))[0]'(by rw [samplePoints_length]; omega)) := by
      rw [signVec_append_take]
      apply signVec_eq_sample_of_interval A 0 (Nat.zero_le _) (r0 - 1)
      · intro h; omega
      · intro hlt
        have hm : (sortedRoots A)[0]'hlt ∈ sortedRoots (A ++ B) := hsub _ (List.getElem_mem hlt)
        rw [hrsAB] at hm
        rcases List.mem_cons.mp hm with heq | hm'
        · linarith
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm'
          have hlt0 : (sortedRoots (A ++ B))[0]'(by rw [hrsAB]; simp) <
              (sortedRoots (A ++ B))[j + 1]'(by rw [hrsAB]; simp; omega) :=
            sortedRoots_strictMono (A ++ B) (by rw [hrsAB]; simp) (by rw [hrsAB]; simp; omega) (by omega)
          simp only [hrsAB, List.getElem_cons_zero, List.getElem_cons_succ] at hlt0
          linarith
    have hpair_eq : ∀ (j : ℕ) (hj : j < (sortedRoots (A ++ B)).length),
        let r := (sortedRoots (A ++ B))[j]'hj
        let u := (samplePoints (sortedRoots (A ++ B)))[2 * j + 2]'(by rw [samplePoints_length]; omega)
        r ∈ rootSet A →
        ∃ (a : ℕ) (ha : a < (sortedRoots A).length),
          (sortedRoots A)[a]'ha = r ∧
          signVec A u = signVec A ((samplePoints (sortedRoots A))[2 * (a + 1)]'(by rw [samplePoints_length]; omega)) := by
      intro j hj r u hrA
      have hr_mem : r ∈ sortedRoots A := (mem_sortedRoots_iff A r).mpr hrA
      obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp hr_mem
      refine ⟨a, ha, ha_eq, ?_⟩
      apply signVec_eq_sample_of_interval A (a + 1) (by omega) u
      · intro _
        have hb := samplePoints_even_bounds (sortedRoots (A ++ B))
          (fun p q hp hq hpq => sortedRoots_strictMono (A ++ B) hp hq hpq) (j + 1) (by omega)
        have h1 := hb.1 (by omega)
        simpa [ha_eq, r, u, Nat.mul_add] using h1
      · intro ha1
        have hnext_mem : (sortedRoots A)[a + 1]'ha1 ∈ sortedRoots (A ++ B) := hsub _ (List.getElem_mem ha1)
        obtain ⟨j', hj', hj'_eq⟩ := List.mem_iff_getElem.mp hnext_mem
        have hlt_a : (sortedRoots A)[a]'ha < (sortedRoots A)[a + 1]'ha1 := sortedRoots_strictMono A ha ha1 (by omega)
        have hj_lt : j < j' := by
          by_contra hge
          have hle : j' ≤ j := by omega
          rcases lt_or_eq_of_le hle with hlt' | rfl
          · have := sortedRoots_strictMono (A ++ B) hj' hj hlt'
            linarith
          · linarith
        have hb := samplePoints_even_bounds (sortedRoots (A ++ B))
          (fun p q hp hq hpq => sortedRoots_strictMono (A ++ B) hp hq hpq) (j + 1) (by omega)
        have h2 := hb.2 (by omega)
        have hle_j' : (sortedRoots (A ++ B))[j + 1]'(by omega) ≤ (sortedRoots (A ++ B))[j']'hj' := by
          by_cases heq : j + 1 = j'
          · subst heq; exact le_rfl
          · exact (sortedRoots_strictMono (A ++ B) (by omega) hj' (by omega)).le
        have hu_lt : u < (sortedRoots (A ++ B))[j + 1]'(by omega) := by simpa [u, Nat.mul_add] using h2
        linarith
    have hdrop : ∀ (m : ℕ) (hm : m ≤ (sortedRoots (A ++ B)).length),
        restrictPairs A.length mask ((signTable (A ++ B)).drop (2 * ((sortedRoots (A ++ B)).length - m) + 1)) =
          (signTable A).drop (2 * (((sortedRoots (A ++ B)).take ((sortedRoots (A ++ B)).length - m)).filter
            (fun r => decide (r ∈ rootSet A))).length + 1) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        have hc : (((sortedRoots (A ++ B)).take (sortedRoots (A ++ B)).length).filter
            (fun r => decide (r ∈ rootSet A))).length = (sortedRoots A).length := by
          rw [List.take_length, hfilter_eq]
        rw [hc]
        have hd1 : (signTable (A ++ B)).drop (2 * (sortedRoots (A ++ B)).length + 1) = [] := by
          rw [List.drop_eq_nil_iff, signTable_length]
        have hd2 : (signTable A).drop (2 * (sortedRoots A).length + 1) = [] := by
          rw [List.drop_eq_nil_iff, signTable_length]
        rw [hd1, hd2]; rfl
      | succ m ih =>
        intro hm
        have hk_lt : (sortedRoots (A ++ B)).length - (m + 1) < (sortedRoots (A ++ B)).length := by omega
        have hk1 : (sortedRoots (A ++ B)).length - m = ((sortedRoots (A ++ B)).length - (m + 1)) + 1 := by omega
        have ih' := ih (by omega)
        rw [hk1] at ih'
        generalize (sortedRoots (A ++ B)).length - (m + 1) = k at hk_lt ih' ⊢
        have hlen_ab : 2 * k + 2 < (signTable (A ++ B)).length := by
          rw [signTable_length]; omega
        have hdrop_step : (signTable (A ++ B)).drop (2 * k + 1) =
            (signTable (A ++ B))[2 * k + 1]'(by omega) ::
            (signTable (A ++ B))[2 * k + 2]'hlen_ab ::
            (signTable (A ++ B)).drop (2 * (k + 1) + 1) := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlen_ab]
          rfl
        rw [hdrop_step, restrictPairs, ih']
        have htake_succ : (sortedRoots (A ++ B)).take (k + 1) =
            (sortedRoots (A ++ B)).take k ++ [(sortedRoots (A ++ B))[k]'hk_lt] :=
          List.take_succ_eq_append_getElem hk_lt
        have hrow_r : (signTable (A ++ B))[2 * k + 1]'(by omega) =
            signVec (A ++ B) ((sortedRoots (A ++ B))[k]'hk_lt) := by
          simp only [signTable, List.getElem_map]
          rw [samplePoints_getElem_odd]
        have hrow_u : (signTable (A ++ B))[2 * k + 2]'hlen_ab =
            signVec (A ++ B) ((samplePoints (sortedRoots (A ++ B)))[2 * k + 2]'(by rw [samplePoints_length]; omega)) := by
          simp only [signTable, List.getElem_map]
        rw [hrow_r, hrow_u, signVec_append_take, signVec_append_take]
        by_cases hrA : (sortedRoots (A ++ B))[k]'hk_lt ∈ rootSet A
        · have hisz : isZeroInMask mask (signVec A ((sortedRoots (A ++ B))[k]'hk_lt)) = true :=
            (isZeroInMask_signVec A ((sortedRoots (A ++ B))[k]'hk_lt)).mpr hrA
          rw [if_pos hisz]
          obtain ⟨a, ha, ha_eq, hu_eq⟩ := hpair_eq k hk_lt hrA
          have ha_cnt : (((sortedRoots (A ++ B)).take k).filter (fun r => decide (r ∈ rootSet A))).length = a := by
            have hperm : (((sortedRoots (A ++ B)).take k).filter (fun r => decide (r ∈ rootSet A))).Perm
                ((sortedRoots A).take a) := by
              rw [List.perm_ext_iff_of_nodup (((sortedRoots_nodup (A ++ B)).take).filter _)
                ((sortedRoots_nodup A).take)]
              intro z
              simp only [List.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨hz_take, hzA⟩
                have hz_rsA : z ∈ sortedRoots A := (mem_sortedRoots_iff A z).mpr hzA
                obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hz_rsA
                obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hz_take
                have hj_lt : j < k := by simp [List.length_take] at hj; omega
                have hlt_z : (sortedRoots (A ++ B))[j]'(by omega) < (sortedRoots (A ++ B))[k]'hk_lt :=
                  sortedRoots_strictMono (A ++ B) (by omega) hk_lt hj_lt
                simp only [List.getElem_take] at hj_eq
                have hlt_ba : (sortedRoots A)[b]'hb < (sortedRoots A)[a]'ha := by linarith
                have hb_lt : b < a := by
                  by_contra hge
                  rcases lt_or_eq_of_le (show a ≤ b by omega) with hlt' | rfl
                  · have := sortedRoots_strictMono A ha hb hlt'; linarith
                  · linarith
                rw [List.mem_iff_getElem]
                exact ⟨b, by simp [List.length_take]; omega, by simp⟩
              · intro hz_take
                obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hz_take
                have hb_lt : b < a := by simp [List.length_take] at hb; omega
                have hb_len : b < (sortedRoots A).length := by omega
                have hzA : (sortedRoots A)[b]'hb_len ∈ rootSet A :=
                  (mem_sortedRoots_iff A _).mp (List.getElem_mem hb_len)
                refine ⟨?_, by simp [hzA]⟩
                have hz_rsAB : (sortedRoots A)[b]'hb_len ∈ sortedRoots (A ++ B) :=
                  hsub _ (List.getElem_mem hb_len)
                obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hz_rsAB
                have hlt_ba : (sortedRoots A)[b]'hb_len < (sortedRoots A)[a]'ha :=
                  sortedRoots_strictMono A hb_len ha hb_lt
                have hj_lt : j < k := by
                  by_contra hge
                  rcases lt_or_eq_of_le (show k ≤ j by omega) with hlt' | rfl
                  · have := sortedRoots_strictMono (A ++ B) hk_lt hj hlt'; linarith
                  · linarith
                rw [List.mem_iff_getElem]
                exact ⟨j, by simp [List.length_take]; omega, by simp [hj_eq]⟩
            rw [hperm.length_eq, List.length_take, Nat.min_eq_left (by omega)]
          have hc_succ : (((sortedRoots (A ++ B)).take (k + 1)).filter
              (fun r => decide (r ∈ rootSet A))).length = a + 1 := by
            rw [htake_succ, List.filter_append, List.length_append, ha_cnt]
            simp [hrA]
          rw [ha_cnt, hc_succ]
          have hlen_a : 2 * a + 2 < (signTable A).length := by rw [signTable_length]; omega
          have hdrop_a : (signTable A).drop (2 * a + 1) =
              (signTable A)[2 * a + 1]'(by omega) ::
              (signTable A)[2 * a + 2]'hlen_a ::
              (signTable A).drop (2 * (a + 1) + 1) := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlen_a]
            rfl
          rw [hdrop_a]
          simp only [List.cons_append, List.nil_append, signTable, List.getElem_map, List.cons.injEq, and_true]
          refine ⟨?_, by simpa [Nat.mul_add] using hu_eq⟩
          rw [samplePoints_getElem_odd (sortedRoots A) a ha, ha_eq]
        · have hisz : isZeroInMask mask (signVec A ((sortedRoots (A ++ B))[k]'hk_lt)) = false := by
            cases h : isZeroInMask mask (signVec A ((sortedRoots (A ++ B))[k]'hk_lt))
            · rfl
            · exact absurd ((isZeroInMask_signVec A ((sortedRoots (A ++ B))[k]'hk_lt)).mp h) hrA
          rw [if_neg (by simp [hisz]), List.nil_append]
          have hc_eq : (((sortedRoots (A ++ B)).take (k + 1)).filter
              (fun r => decide (r ∈ rootSet A))).length =
              (((sortedRoots (A ++ B)).take k).filter (fun r => decide (r ∈ rootSet A))).length := by
            rw [htake_succ, List.filter_append, List.length_append]
            simp [hrA]
          rw [hc_eq]
    have hdrop0 := hdrop (sortedRoots (A ++ B)).length (le_rfl)
    simp only [Nat.sub_self, List.take_zero, List.filter_nil, List.length_nil, Nat.mul_zero,
      Nat.zero_add] at hdrop0
    have htab_ab : signTable (A ++ B) =
        signVec (A ++ B) (r0 - 1) :: (signTable (A ++ B)).drop 1 := by
      simp [signTable, hrsAB, samplePoints]
    have htab_a : signTable A =
        signVec A ((samplePoints (sortedRoots A))[0]'(by rw [samplePoints_length]; omega)) ::
          (signTable A).drop 1 := by
      have hlen : 0 < (signTable A).length := by rw [signTable_length]; omega
      rw [← List.drop_zero (l := signTable A), List.drop_eq_getElem_cons hlen]
      simp [signTable]
    rw [htab_ab, restrictSignTable, hrow0, hdrop0, ← htab_a]

/-- Moving an element from the middle of a list to the front preserves `signTable` equality. -/
lemma signTable_split_eq_of_cons_eq {L₁ L₂ M₁ M₂ : List (Polynomial ℝ)} {f g : Polynomial ℝ}
    (hL : L₁.length = M₁.length)
    (h : signTable (f :: (L₁ ++ L₂)) = signTable (g :: (M₁ ++ M₂))) :
    signTable (L₁ ++ f :: L₂) = signTable (M₁ ++ g :: M₂) := by
  have hroot : ∀ (A B : List (Polynomial ℝ)) (p : Polynomial ℝ),
      rootSet (A ++ p :: B) = rootSet (p :: (A ++ B)) := by
    intro A B p; ext r; simp only [mem_rootSet_iff, List.mem_append, List.mem_cons]
    constructor <;> rintro ⟨q, hq, hq0, hqr⟩ <;> exact ⟨q, by tauto, hq0, hqr⟩
  let moveRow (k : ℕ) (row : List ℤ) : List ℤ :=
    match row with
    | [] => []
    | a :: rest => rest.take k ++ a :: rest.drop k
  have hmap : ∀ (A B : List (Polynomial ℝ)) (p : Polynomial ℝ),
      signTable (A ++ p :: B) = (signTable (p :: (A ++ B))).map (moveRow A.length) := by
    intro A B p
    simp only [signTable, sortedRoots, hroot, List.map_map]
    apply List.map_congr_left
    intro t _
    simp [Function.comp, moveRow, signVec, List.map_append]
  rw [hmap L₁ L₂ f, hmap M₁ M₂ g, hL, h]

/-! ## Section 3c: `extendSignTable` and the Univariate Hörmander Step Lemma -/

def extendInterval (σL σR : ℤ) (ivRow : List ℤ) : List (List ℤ) :=
  if σL * σR = -1 then [σL :: ivRow, 0 :: ivRow, σR :: ivRow]
  else [(if σL ≠ 0 then σL else σR) :: ivRow]

def extendSignTable (d : ℕ) (sgnLC : ℤ) (sTab : List (List ℤ)) (fAtRoots : List ℤ) : List (List ℤ) :=
  let m := fAtRoots.length
  let σL (i : ℕ) : ℤ := if 0 < i then fAtRoots.getD (i - 1) 0 else (-1 : ℤ) ^ d * sgnLC
  let σR (i : ℕ) : ℤ := if i < m then fAtRoots.getD i 0 else sgnLC
  (List.range (m + 1)).flatMap (fun i =>
    extendInterval (σL i) (σR i) (sTab.getD (2 * i) []) ++
    if i < m then [fAtRoots.getD i 0 :: sTab.getD (2 * i + 1) []] else [])

/-- Membership in the `i`-th open interval of a strictly increasing list `rs`. -/
def InInterval (rs : List ℝ) (i : ℕ) (t : ℝ) : Prop :=
  (∀ (_ : 0 < i) (hi : i - 1 < rs.length), rs[i - 1]'hi < t) ∧
  (∀ (h : i < rs.length), t < rs[i]'h)

lemma inInterval_convex {rs : List ℝ} {i : ℕ} {u v t : ℝ}
    (hu : InInterval rs i u) (hv : InInterval rs i v) (h1 : u ≤ t) (h2 : t ≤ v) :
    InInterval rs i t :=
  ⟨fun h hi => lt_of_lt_of_le (hu.1 h hi) h1, fun h => lt_of_le_of_lt h2 (hv.2 h)⟩

/-- Core interval behavior of `f` (with `1 ≤ f.natDegree`) on the `i`-th open interval of
`S = Q ++ [f']`:
1. `f` has at most one root in `InInterval (sortedRoots S) i`.
2. `f` has a root in `InInterval (sortedRoots S) i` iff `σL * σR = -1`.
3. If `r` is that root, `f` has sign `σL` on `{u < r}` and `σR` on `{v > r}` in the interval.
4. If `σL * σR ≠ -1`, `f` has constant sign `if σL ≠ 0 then σL else σR` on the interval. -/
lemma interval_behavior (f : Polynomial ℝ) (S : List (Polynomial ℝ)) (hd : 1 ≤ f.natDegree)
    (hderiv_mem : Polynomial.derivative f ∈ S)
    (i : ℕ) (hi : i ≤ (sortedRoots S).length) :
    let σL : ℤ := if h : 0 < i then sgn (f.eval ((sortedRoots S)[i - 1]'(by omega)))
                  else (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff
    let σR : ℤ := if h : i < (sortedRoots S).length then sgn (f.eval ((sortedRoots S)[i]'h))
                  else sgn f.leadingCoeff
    (∀ x y, InInterval (sortedRoots S) i x →
      InInterval (sortedRoots S) i y → f.eval x = 0 → f.eval y = 0 → x = y) ∧
    ((∃ r, InInterval (sortedRoots S) i r ∧ f.eval r = 0) ↔ σL * σR = -1) ∧
    (∀ r, InInterval (sortedRoots S) i r → f.eval r = 0 →
      (∀ u, InInterval (sortedRoots S) i u → u < r → sgn (f.eval u) = σL) ∧
      (∀ v, InInterval (sortedRoots S) i v → r < v → sgn (f.eval v) = σR)) ∧
    (σL * σR ≠ -1 → ∀ u, InInterval (sortedRoots S) i u →
      sgn (f.eval u) = if σL ≠ 0 then σL else σR) := by
  intro σL σR
  have hf_ne : f ≠ 0 := by intro h; simp [h] at hd
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hderiv_ne : Polynomial.derivative f ≠ 0 := by
    intro h
    have hnd := (Polynomial.derivative_eq_zero).mp h
    omega
  -- No root of `f'` lies in `InInterval (sortedRoots S) i`:
  have hno_deriv : ∀ t, InInterval (sortedRoots S) i t → (Polynomial.derivative f).eval t ≠ 0 := by
    intro t ht hev
    have hmem : t ∈ sortedRoots S := (mem_sortedRoots_iff S t).mpr
      ((mem_rootSet_iff S t).mpr ⟨Polynomial.derivative f, hderiv_mem, hderiv_ne, hev⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
    by_cases hji : j < i
    · have hlt := ht.1 (by omega) (by omega)
      have hle : (sortedRoots S)[j]'hj ≤ (sortedRoots S)[i - 1]'(by omega) := by
        by_cases heq : j = i - 1
        · subst heq; exact le_rfl
        · exact (sortedRoots_strictMono S hj (by omega) (by omega)).le
      linarith
    · have hlt := ht.2 (by omega)
      have hle : (sortedRoots S)[i]'(by omega) ≤ (sortedRoots S)[j]'hj := by
        by_cases heq : i = j
        · subst heq; exact le_rfl
        · exact (sortedRoots_strictMono S (by omega) hj (by omega)).le
      linarith
  have huniq : ∀ x y, InInterval (sortedRoots S) i x → InInterval (sortedRoots S) i y →
      f.eval x = 0 → f.eval y = 0 → x = y := by
    intro x y hx hy hfx hfy
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this y x hy hx hfy hfx (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hcont : ContinuousOn (fun t => f.eval t) (Set.Icc x y) := f.continuous.continuousOn
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_zero hlt hcont (hfx.trans hfy.symm)
    have hderiv_eq : deriv (fun t => f.eval t) c = (Polynomial.derivative f).eval c :=
      (Polynomial.hasDerivAt f c).deriv
    rw [hderiv_eq] at hce
    exact hno_deriv c (inInterval_convex hx hy hc.1.le hc.2.le) hce
  have hleft_const : ∀ u, InInterval (sortedRoots S) i u →
      (∀ t, InInterval (sortedRoots S) i t → t ≤ u → f.eval t ≠ 0) →
      σL ≠ 0 → sgn (f.eval u) = σL := by
    intro u hu hno hσL
    by_cases hpos : 0 < i
    · have hσL_eq : σL = sgn (f.eval ((sortedRoots S)[i - 1]'(by omega))) := by simp [σL, hpos]
      rw [hσL_eq] at hσL ⊢
      have hlt : (sortedRoots S)[i - 1]'(by omega) < u := hu.1 hpos (by omega)
      have hno_icc : ∀ t ∈ Set.Icc ((sortedRoots S)[i - 1]'(by omega)) u, f.eval t ≠ 0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact mt sgn_eq_zero_iff.mpr hσL
        · exact hno t ⟨fun _ _ => hgt, fun h => lt_of_le_of_lt ht.2 (hu.2 h)⟩ ht.2
      exact (sgn_eval_eq_of_no_root_Icc f hlt.le hno_icc).symm
    · have hσL_eq : σL = (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff := by simp [σL, hpos]
      rw [hσL_eq]
      obtain ⟨M, hM⟩ := eval_sgn_neg_infty f hd
      let t₀ := min u (M - 1)
      have ht₀_lt_M : t₀ < M := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have ht₀_le_u : t₀ ≤ u := min_le_left _ _
      have ht₀_in : InInterval (sortedRoots S) i t₀ :=
        ⟨fun h => by omega, fun h => lt_of_le_of_lt ht₀_le_u (hu.2 h)⟩
      have hno_icc : ∀ t ∈ Set.Icc t₀ u, f.eval t ≠ 0 := fun t ht =>
        hno t (inInterval_convex ht₀_in hu ht.1 ht.2) ht.2
      rw [← sgn_eval_eq_of_no_root_Icc f ht₀_le_u hno_icc, hM t₀ ht₀_lt_M]
  have hright_const : ∀ v, InInterval (sortedRoots S) i v →
      (∀ t, InInterval (sortedRoots S) i t → v ≤ t → f.eval t ≠ 0) →
      σR ≠ 0 → sgn (f.eval v) = σR := by
    intro v hv hno hσR
    by_cases hlt_m : i < (sortedRoots S).length
    · have hσR_eq : σR = sgn (f.eval ((sortedRoots S)[i]'hlt_m)) := by simp [σR, hlt_m]
      rw [hσR_eq] at hσR ⊢
      have hlt : v < (sortedRoots S)[i]'hlt_m := hv.2 hlt_m
      have hno_icc : ∀ t ∈ Set.Icc v ((sortedRoots S)[i]'hlt_m), f.eval t ≠ 0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt'
        · exact mt sgn_eq_zero_iff.mpr hσR
        · exact hno t ⟨fun h hi' => lt_of_lt_of_le (hv.1 h hi') ht.1, fun _ => hlt'⟩ ht.1
      exact sgn_eval_eq_of_no_root_Icc f hlt.le hno_icc
    · have hσR_eq : σR = sgn f.leadingCoeff := by simp [σR, hlt_m]
      rw [hσR_eq]
      obtain ⟨M, hM⟩ := eval_sgn_pos_infty f hd
      let t₀ := max v (M + 1)
      have hM_lt_t₀ : M < t₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hv_le_t₀ : v ≤ t₀ := le_max_left _ _
      have ht₀_in : InInterval (sortedRoots S) i t₀ :=
        ⟨fun h hi' => lt_of_lt_of_le (hv.1 h hi') hv_le_t₀, fun h => absurd h hlt_m⟩
      have hno_icc : ∀ t ∈ Set.Icc v t₀, f.eval t ≠ 0 := fun t ht =>
        hno t (inInterval_convex hv ht₀_in ht.1 ht.2) ht.1
      rw [sgn_eval_eq_of_no_root_Icc f hv_le_t₀ hno_icc, hM t₀ hM_lt_t₀]
  have hnot_both_zero : ¬ (σL = 0 ∧ σR = 0) := by
    rintro ⟨hL0, hR0⟩
    have hpos : 0 < i := by
      by_contra h0
      have : σL = (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff := by simp [σL, h0]
      rw [this] at hL0
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mt sgn_eq_zero_iff.mp hlc_ne) hL0
    have hlt_m : i < (sortedRoots S).length := by
      by_contra hm
      have : σR = sgn f.leadingCoeff := by simp [σR, hm]
      rw [this] at hR0
      exact mt sgn_eq_zero_iff.mp hlc_ne hR0
    have hfL : f.eval ((sortedRoots S)[i - 1]'(by omega)) = 0 := by
      rw [← sgn_eq_zero_iff]; simpa [σL, hpos] using hL0
    have hfR : f.eval ((sortedRoots S)[i]'hlt_m) = 0 := by
      rw [← sgn_eq_zero_iff]; simpa [σR, hlt_m] using hR0
    have hlt_ep : (sortedRoots S)[i - 1]'(by omega) < (sortedRoots S)[i]'hlt_m :=
      sortedRoots_strictMono S (by omega) hlt_m (by omega)
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_zero hlt_ep f.continuous.continuousOn (hfL.trans hfR.symm)
    have hderiv_eq : deriv (fun t => f.eval t) c = (Polynomial.derivative f).eval c :=
      (Polynomial.hasDerivAt f c).deriv
    rw [hderiv_eq] at hce
    exact hno_deriv c ⟨fun _ _ => hc.1, fun _ => hc.2⟩ hce
  have hroot_ep_ne_zero : ∀ r, InInterval (sortedRoots S) i r → f.eval r = 0 → σL ≠ 0 ∧ σR ≠ 0 := by
    intro r hr hfr
    constructor
    · intro hL0
      have hpos : 0 < i := by
        by_contra h0
        have : σL = (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff := by simp [σL, h0]
        rw [this] at hL0
        exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (mt sgn_eq_zero_iff.mp hlc_ne) hL0
      have hfL : f.eval ((sortedRoots S)[i - 1]'(by omega)) = 0 := by
        rw [← sgn_eq_zero_iff]; simpa [σL, hpos] using hL0
      have hlt_ep : (sortedRoots S)[i - 1]'(by omega) < r := hr.1 hpos (by omega)
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_zero hlt_ep f.continuous.continuousOn (hfL.trans hfr.symm)
      have hderiv_eq : deriv (fun t => f.eval t) c = (Polynomial.derivative f).eval c :=
        (Polynomial.hasDerivAt f c).deriv
      rw [hderiv_eq] at hce
      exact hno_deriv c ⟨fun _ _ => hc.1, fun h => lt_trans hc.2 (hr.2 h)⟩ hce
    · intro hR0
      have hlt_m : i < (sortedRoots S).length := by
        by_contra hm
        have : σR = sgn f.leadingCoeff := by simp [σR, hm]
        rw [this] at hR0
        exact mt sgn_eq_zero_iff.mp hlc_ne hR0
      have hfR : f.eval ((sortedRoots S)[i]'hlt_m) = 0 := by
        rw [← sgn_eq_zero_iff]; simpa [σR, hlt_m] using hR0
      have hlt_ep : r < (sortedRoots S)[i]'hlt_m := hr.2 hlt_m
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_zero hlt_ep f.continuous.continuousOn (hfr.trans hfR.symm)
      have hderiv_eq : deriv (fun t => f.eval t) c = (Polynomial.derivative f).eval c :=
        (Polynomial.hasDerivAt f c).deriv
      rw [hderiv_eq] at hce
      exact hno_deriv c ⟨fun h hi' => lt_trans (hr.1 h hi') hc.1, fun _ => hc.2⟩ hce
  have hpart3 : ∀ r, InInterval (sortedRoots S) i r → f.eval r = 0 →
      (∀ u, InInterval (sortedRoots S) i u → u < r → sgn (f.eval u) = σL) ∧
      (∀ v, InInterval (sortedRoots S) i v → r < v → sgn (f.eval v) = σR) := by
    intro r hr hfr
    obtain ⟨hσL, hσR⟩ := hroot_ep_ne_zero r hr hfr
    constructor
    · intro u hu hur
      apply hleft_const u hu _ hσL
      intro t ht htu hev
      have := huniq t r ht hr hev hfr
      linarith
    · intro v hv hrv
      apply hright_const v hv _ hσR
      intro t ht hvt hev
      have := huniq t r ht hr hev hfr
      linarith
  have hpart2 : (∃ r, InInterval (sortedRoots S) i r ∧ f.eval r = 0) ↔ σL * σR = -1 := by
    constructor
    · rintro ⟨r, hr, hfr⟩
      have hu_ex : ∃ u, InInterval (sortedRoots S) i u ∧ u < r := by
        by_cases hpos : 0 < i
        · refine ⟨((sortedRoots S)[i - 1]'(by omega) + r) / 2, ⟨fun _ _ => ?_, fun h => ?_⟩, ?_⟩
          · linarith [hr.1 hpos (by omega)]
          · linarith [hr.1 hpos (by omega), hr.2 h]
          · linarith [hr.1 hpos (by omega)]
        · refine ⟨r - 1, ⟨fun h => by omega, fun h => by linarith [hr.2 h]⟩, by linarith⟩
      have hv_ex : ∃ v, InInterval (sortedRoots S) i v ∧ r < v := by
        by_cases hlt_m : i < (sortedRoots S).length
        · refine ⟨(r + (sortedRoots S)[i]'hlt_m) / 2, ⟨fun h hi' => ?_, fun _ => ?_⟩, ?_⟩
          · linarith [hr.1 h hi', hr.2 hlt_m]
          · linarith [hr.2 hlt_m]
          · linarith [hr.2 hlt_m]
        · refine ⟨r + 1, ⟨fun h hi' => by linarith [hr.1 h hi'], fun h => absurd h hlt_m⟩, by linarith⟩
      obtain ⟨u, hu, hur⟩ := hu_ex
      obtain ⟨v, hv, hrv⟩ := hv_ex
      have h3 := hpart3 r hr hfr
      rw [← h3.1 u hu hur, ← h3.2 v hv hrv]
      have hderiv_uv : ∀ t ∈ Set.Ioo u v, (Polynomial.derivative f).eval t ≠ 0 := fun t ht =>
        hno_deriv t (inInterval_convex hu hv ht.1.le ht.2.le)
      have hu' : (u + r) / 2 ∈ Set.Ioo u r := ⟨by linarith, by linarith⟩
      have hv' : (r + v) / 2 ∈ Set.Ioo r v := ⟨by linarith, by linarith⟩
      have h_opp := opposite_signs_across_root f hderiv_uv ⟨hur, hrv⟩ hfr hu' hv'
      have hu'_eq : sgn (f.eval ((u + r) / 2)) = sgn (f.eval u) := by
        rw [h3.1 ((u + r) / 2) (inInterval_convex hu hr (by linarith) (by linarith)) (by linarith),
            h3.1 u hu hur]
      have hv'_eq : sgn (f.eval ((r + v) / 2)) = sgn (f.eval v) := by
        rw [h3.2 ((r + v) / 2) (inInterval_convex hr hv (by linarith) (by linarith)) (by linarith),
            h3.2 v hv hrv]
      rw [← hu'_eq, ← hv'_eq]
      exact h_opp
    · intro hopp
      have hσL_ne : σL ≠ 0 := by intro h; rw [h] at hopp; norm_num at hopp
      have hσR_ne : σR ≠ 0 := by intro h; rw [h] at hopp; norm_num at hopp
      have ha_ex : ∃ a, (∀ (h : 0 < i) (hi' : i - 1 < (sortedRoots S).length), (sortedRoots S)[i - 1]'hi' ≤ a) ∧
          (∀ (h : i < (sortedRoots S).length), a < (sortedRoots S)[i]'h) ∧ sgn (f.eval a) = σL := by
        by_cases hpos : 0 < i
        · refine ⟨(sortedRoots S)[i - 1]'(by omega), fun _ _ => le_rfl,
            fun h => sortedRoots_strictMono S (by omega) h (by omega), by simp [σL, hpos]⟩
        · obtain ⟨M, hM⟩ := eval_sgn_neg_infty f hd
          by_cases hlt_m : i < (sortedRoots S).length
          · refine ⟨min (M - 1) ((sortedRoots S)[i]'hlt_m - 1), fun h => by omega,
              fun _ => lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
            rw [hM _ (lt_of_le_of_lt (min_le_left _ _) (by linarith))]; simp [σL, hpos]
          · refine ⟨M - 1, fun h => by omega, fun h => absurd h hlt_m, ?_⟩
            rw [hM _ (by linarith)]; simp [σL, hpos]
      obtain ⟨a, ha_lo, ha_hi, ha_sgn⟩ := ha_ex
      have hb_ex : ∃ b, a < b ∧ (∀ (h : i < (sortedRoots S).length), b ≤ (sortedRoots S)[i]'h) ∧
          sgn (f.eval b) = σR := by
        by_cases hlt_m : i < (sortedRoots S).length
        · exact ⟨(sortedRoots S)[i]'hlt_m, ha_hi hlt_m, fun _ => le_rfl, by simp [σR, hlt_m]⟩
        · obtain ⟨M, hM⟩ := eval_sgn_pos_infty f hd
          refine ⟨max (a + 1) (M + 1), lt_of_lt_of_le (by linarith) (le_max_left _ _),
            fun h => absurd h hlt_m, ?_⟩
          rw [hM _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))]; simp [σR, hlt_m]
      obtain ⟨b, hab, hb_hi, hb_sgn⟩ := hb_ex
      have hroot_ab : ∃ r ∈ Set.Icc a b, f.eval r = 0 := by
        have hcases : (σL = -1 ∧ σR = 1) ∨ (σL = 1 ∧ σR = -1) := by
          have h1 : σL = -1 ∨ σL = 1 := by
            rw [← ha_sgn]; unfold sgn; split_ifs <;> [left; right; exfalso] <;>
              first | rfl | (rw [← ha_sgn] at hσL_ne; simp [sgn, *] at hσL_ne)
          rcases h1 with hL | hL
          · left; rw [hL] at hopp; exact ⟨hL, by omega⟩
          · right; rw [hL] at hopp; exact ⟨hL, by omega⟩
        rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
        · have hfa : f.eval a < 0 := sgn_eq_neg_one_iff.mp (ha_sgn.trans hL)
          have hfb : 0 < f.eval b := sgn_eq_one_iff.mp (hb_sgn.trans hR)
          exact intermediate_value_Icc hab.le f.continuous.continuousOn ⟨hfa.le, hfb.le⟩
        · have hfa : 0 < f.eval a := sgn_eq_one_iff.mp (ha_sgn.trans hL)
          have hfb : f.eval b < 0 := sgn_eq_neg_one_iff.mp (hb_sgn.trans hR)
          exact intermediate_value_Icc' hab.le f.continuous.continuousOn ⟨hfb.le, hfa.le⟩
      obtain ⟨r, hr_icc, hfr⟩ := hroot_ab
      have hra : a < r := lt_of_le_of_ne hr_icc.1
        (by intro h; subst h; rw [hfr, sgn_zero] at ha_sgn; exact hσL_ne ha_sgn.symm)
      have hrb : r < b := lt_of_le_of_ne hr_icc.2
        (by intro h; subst h; rw [hfr, sgn_zero] at hb_sgn; exact hσR_ne hb_sgn.symm)
      exact ⟨r, ⟨fun h hi' => lt_of_le_of_lt (ha_lo h hi') hra, fun h => lt_of_lt_of_le hrb (hb_hi h)⟩, hfr⟩
  have hpart4 : σL * σR ≠ -1 → ∀ u, InInterval (sortedRoots S) i u →
      sgn (f.eval u) = if σL ≠ 0 then σL else σR := by
    intro hne u hu
    have hno : ∀ t, InInterval (sortedRoots S) i t → f.eval t ≠ 0 := fun t ht hev => hne (hpart2.mp ⟨t, ht, hev⟩)
    by_cases hσL : σL ≠ 0
    · rw [if_pos hσL]
      exact hleft_const u hu (fun t ht _ => hno t ht) hσL
    · rw [if_neg hσL]
      have hσR : σR ≠ 0 := fun h => hnot_both_zero ⟨not_not.mp hσL, h⟩
      exact hright_const u hu (fun t ht _ => hno t ht) hσR
  exact ⟨huniq, hpart2, hpart3, hpart4⟩

/-- **Univariate Hörmander Step Theorem:** `signTable (f :: (Q ++ [f']))` is uniquely determined
by `f.natDegree`, `sgn f.leadingCoeff`, `signTable (Q ++ [f'])`, and the signs of `f` at the
roots of `Q ++ [f']`! -/
theorem signTable_cons_eq_extend (f : Polynomial ℝ) (Q : List (Polynomial ℝ)) (hd : 1 ≤ f.natDegree) :
    let S := Q ++ [Polynomial.derivative f]
    signTable (f :: S) =
      extendSignTable f.natDegree (sgn f.leadingCoeff) (signTable S)
        ((sortedRoots S).map (fun r => sgn (f.eval r))) := by
  classical
  intro S
  let rs := sortedRoots S
  let fAt := rs.map (fun r => sgn (f.eval r))
  -- For each `i ≤ rs.length`, define `σL i`, `σR i`, and the optional root `rOpt i : List ℝ`:
  let σL (i : ℕ) : ℤ := if 0 < i then fAt.getD (i - 1) 0 else (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff
  let σR (i : ℕ) : ℤ := if i < rs.length then fAt.getD i 0 else sgn f.leadingCoeff
  have hσL_eq : ∀ (i : ℕ) (hi : i ≤ rs.length),
      σL i = if h : 0 < i then sgn (f.eval (rs[i - 1]'(by omega)))
             else (-1 : ℤ) ^ f.natDegree * sgn f.leadingCoeff := by
    intro i hi
    by_cases h : 0 < i
    · simp [σL, h, fAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - 1 < rs.length by omega)]
    · simp [σL, h]
  have hσR_eq : ∀ (i : ℕ) (hi : i ≤ rs.length),
      σR i = if h : i < rs.length then sgn (f.eval (rs[i]'h)) else sgn f.leadingCoeff := by
    intro i hi
    by_cases h : i < rs.length
    · simp [σR, h, fAt, List.getD_eq_getElem?_getD]
    · simp [σR, h]
  -- Define the explicit list of roots of `f :: S` interval by interval:
  let fRoot (i : ℕ) : List ℝ :=
    if h : ∃ r, InInterval rs i r ∧ f.eval r = 0 then [Classical.choose h] else []
  let allRoots : List ℝ :=
    (List.range (rs.length + 1)).flatMap (fun i =>
      fRoot i ++ if h : i < rs.length then [rs[i]'h] else [])
  have hf_ne : f ≠ 0 := by intro h; simp [h] at hd
  -- Show `allRoots = sortedRoots (f :: S)`!
  have hallRoots_eq : allRoots = sortedRoots (f :: S) := by
    -- Helper: every element of `fRoot i` lies in `InInterval rs i` and is a root of `f`.
    have hfRoot_spec : ∀ i r, r ∈ fRoot i → InInterval rs i r ∧ f.eval r = 0 := by
      intro i r hr
      simp only [fRoot] at hr
      split_ifs at hr with hex
      · simp only [List.mem_singleton] at hr
        subst hr
        exact Classical.choose_spec hex
      · simp at hr
    -- First show `allRoots` is strictly increasing (`Pairwise (· < ·)`):
    -- Prove that for any `k ≤ rs.length + 1`, the prefix `List.range k` is `Pairwise (· < ·)` and all elements `< rs[k]` (if `k < rs.length`)!
    have hpw : ∀ (k : ℕ) (hk : k ≤ rs.length + 1),
        let pref := (List.range k).flatMap (fun i => fRoot i ++ if h : i < rs.length then [rs[i]'h] else [])
        pref.Pairwise (· < ·) ∧
        (∀ x ∈ pref, ∀ (hlt : k ≤ rs.length) (hpos : 0 < k), x ≤ rs[k - 1]'(by omega)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨List.Pairwise.nil, fun x hx => by simp at hx⟩
      | succ k ih =>
        intro hk
        obtain ⟨ih_pw, ih_le⟩ := ih (by omega)
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        set pref := (List.range k).flatMap (fun i => fRoot i ++ if h : i < rs.length then [rs[i]'h] else [])
        set tail := fRoot k ++ if h : k < rs.length then [rs[k]'h] else []
        have hlt_pt : ∀ x ∈ pref, ∀ y ∈ tail, x < y := by
          intro x hx y hy
          have hk_pos : 0 < k := by
            cases k with
            | zero => simp [pref] at hx
            | succ _ => omega
          have hxk : x ≤ rs[k - 1]'(by omega) := ih_le x hx (by omega) hk_pos
          simp only [tail, List.mem_append] at hy
          rcases hy with hyf | hys
          · exact lt_of_le_of_lt hxk ((hfRoot_spec k y hyf).1.1 hk_pos (by omega))
          · split_ifs at hys with hlt
            · simp only [List.mem_singleton] at hys; subst hys
              have hlt_S : k < (sortedRoots S).length := hlt
              exact lt_of_le_of_lt hxk (sortedRoots_strictMono S (by omega) hlt_S (by omega))
            · simp at hys
        have htail_pw : tail.Pairwise (· < ·) := by
          simp only [tail, List.pairwise_append]
          refine ⟨?_, ?_, ?_⟩
          · simp only [fRoot]; split_ifs <;> simp
          · split_ifs <;> simp
          · intro x hx y hy
            split_ifs at hy with hlt
            · simp only [List.mem_singleton] at hy; subst hy
              exact (hfRoot_spec k x hx).1.2 hlt
            · simp at hy
        refine ⟨List.pairwise_append.mpr ⟨ih_pw, htail_pw, hlt_pt⟩, ?_⟩
        intro x hx hle _
        simp only [List.mem_append] at hx
        rcases hx with hxp | hxt
        · have hk_pos : 0 < k := by
            cases k with
            | zero => simp [pref] at hxp
            | succ _ => omega
          have hxk : x ≤ rs[k - 1]'(by omega) := ih_le x hxp (by omega) hk_pos
          have hlt_k : rs[k - 1]'(by omega) < rs[k]'(by omega) :=
            sortedRoots_strictMono S (Nat.lt_of_lt_of_le (by omega : k - 1 < k + 1) hle)
              (Nat.lt_of_lt_of_le (by omega : k < k + 1) hle) (by omega)
          exact (lt_of_le_of_lt hxk hlt_k).le
        · simp only [tail, List.mem_append] at hxt
          rcases hxt with hxf | hxs
          · exact ((hfRoot_spec k x hxf).1.2 (by omega)).le
          · rw [dif_pos (show k < rs.length by omega)] at hxs
            simp only [List.mem_singleton] at hxs
            simp [hxs]
    have hall_pw : allRoots.Pairwise (· < ·) := (hpw (rs.length + 1) le_rfl).1
    have hall_le : allRoots.Pairwise (· ≤ ·) := hall_pw.imp (fun h => h.le)
    have hall_nd : allRoots.Nodup := hall_pw.imp (fun h => ne_of_lt h)
    have hall_perm : allRoots.Perm (sortedRoots (f :: S)) := by
      rw [List.perm_ext_iff_of_nodup hall_nd (sortedRoots_nodup (f :: S))]
      intro r
      rw [mem_sortedRoots_iff, mem_rootSet_iff]
      simp only [allRoots, List.mem_flatMap, List.mem_range, List.mem_append]
      constructor
      · rintro ⟨i, hi, hrf | hrs⟩
        · obtain ⟨_, hfr⟩ := hfRoot_spec i r hrf
          exact ⟨f, List.mem_cons_self, hf_ne, hfr⟩
        · split_ifs at hrs with hlt
          · simp only [List.mem_singleton] at hrs; subst hrs
            have hm : rs[i]'hlt ∈ rootSet S := (mem_sortedRoots_iff S _).mp (List.getElem_mem hlt)
            obtain ⟨p, hp, hp0, hpr⟩ := (mem_rootSet_iff S _).mp hm
            exact ⟨p, List.mem_cons_of_mem f hp, hp0, hpr⟩
          · simp at hrs
      · rintro ⟨p, hp, hp0, hpr⟩
        rcases List.mem_cons.mp hp with hp_eq | hpS
        · subst p
          by_cases hmemS : r ∈ rs
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmemS
            exact ⟨i, by omega, Or.inr (by rw [dif_pos hi]; simp)⟩
          · -- `r` is a root of `f` not in `rs`: find the unique interval `i ≤ rs.length` containing `r`!
            let T : Set ℕ := {j | j = rs.length ∨ ∃ hj : j < rs.length, r < rs[j]'hj}
            have hTne : T.Nonempty := ⟨rs.length, Or.inl rfl⟩
            have hi_spec : Nat.find hTne ∈ T := Nat.find_spec hTne
            have hi_min : ∀ m < Nat.find hTne, m ∉ T := fun m hm => Nat.find_min hTne hm
            generalize Nat.find hTne = i at hi_spec hi_min
            have hi_le : i ≤ rs.length := by rcases hi_spec with heq | ⟨hlt, _⟩ <;> omega
            have hr_in : InInterval rs i r := by
              constructor
              · intro hpos hi'
                have hnot : i - 1 ∉ T := hi_min (i - 1) (by omega)
                have hnot_lt : ¬ r < rs[i - 1]'hi' := fun h => hnot (Or.inr ⟨hi', h⟩)
                have hne : rs[i - 1]'hi' ≠ r := fun h => hmemS (h ▸ List.getElem_mem hi')
                exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne
              · intro hlt
                rcases hi_spec with heq | ⟨_, hrlt⟩
                · omega
                · exact hrlt
            refine ⟨i, by omega, Or.inl ?_⟩
            have hex : ∃ r', InInterval rs i r' ∧ f.eval r' = 0 := ⟨r, hr_in, hpr⟩
            simp only [fRoot, dif_pos hex, List.mem_singleton]
            have huniq := (interval_behavior f S hd (by simp [S]) i hi_le).1
            exact huniq r (Classical.choose hex) hr_in (Classical.choose_spec hex).1 hpr (Classical.choose_spec hex).2
        · have hmemS : r ∈ rs := (mem_sortedRoots_iff S r).mpr ((mem_rootSet_iff S r).mpr ⟨p, hpS, hp0, hpr⟩)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmemS
          exact ⟨i, by omega, Or.inr (by rw [dif_pos hi]; simp)⟩
    exact hall_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hall_le
      (Finset.pairwise_sort (rootSet (f :: S)) (· ≤ ·))
  -- Now compare `signTable (f :: S)` with `extendSignTable` by showing `samplePoints` matches each interval!
  -- Actually, even simpler: prove directly that for ANY `k ≤ rs.length + 1`, the prefix of `signTable (f :: S)`
  -- up to the `k`-th block of `allRoots` equals the `List.range k` prefix of `extendSignTable`!
  -- Let `cnt k := ((List.range k).flatMap (fun i => fRoot i ++ if h : i < rs.length then [rs[i]'h] else [])).length`.
  -- For `k = 0 .. rs.length`:
  -- - before block `i` (i.e. at `cnt i`), if `i < rs.length`:
  --   - if `fRoot i = [r*]`: the next 4 rows of `signTable (f :: S)` (starting at `2 * cnt i`) are
  --     `[σL i :: iv_i, 0 :: iv_i, σR i :: iv_i, fAt[i] :: root_i]`, and `cnt (i+1) = cnt i + 2`!
  --   - if `fRoot i = []`: the next 2 rows of `signTable (f :: S)` (starting at `2 * cnt i`) are
  --     `[(if σL i ≠ 0 then σL i else σR i) :: iv_i, fAt[i] :: root_i]`, and `cnt (i+1) = cnt i + 1`!
  -- - at `i = rs.length`:
  --   - if `fRoot rs.length = [r*]`: the remaining 3 rows are `[σL m :: iv_m, 0 :: iv_m, σR m :: iv_m]`!
  --   - if `fRoot rs.length = []`: the remaining 1 row is `[(if σL m ≠ 0 then σL m else σR m) :: iv_m]`!
  let blockRoots (i : ℕ) : List ℝ := fRoot i ++ if h : i < rs.length then [rs[i]'h] else []
  let cnt (k : ℕ) : ℕ := ((List.range k).flatMap blockRoots).length
  have hcnt_all : cnt (rs.length + 1) = (sortedRoots (f :: S)).length := by
    simp [cnt, blockRoots, ← hallRoots_eq, allRoots]
  -- Helper: for any `i ≤ rs.length`, `allRoots` at index `cnt i` (and `cnt i + 1` when `fRoot i ≠ []`):
  have hall_slice : ∀ (i : ℕ) (hi : i ≤ rs.length),
      (sortedRoots (f :: S)).drop (cnt i) =
        blockRoots i ++ (sortedRoots (f :: S)).drop (cnt (i + 1)) := by
    intro i hi
    rw [← hallRoots_eq]
    have hr : List.range (rs.length + 1) = List.range i ++ i :: (List.range (rs.length - i)).map (· + (i + 1)) := by
      have h1 : rs.length + 1 = i + (1 + (rs.length - i)) := by omega
      rw [h1, List.range_add, List.range_add, List.range_one]
      simp only [List.singleton_append, List.map_cons, Nat.add_zero, List.map_map]
      congr 1; congr 1
      apply List.map_congr_left
      intro x _; simp only [Function.comp_apply]; omega
    have hcnt_succ : cnt (i + 1) = cnt i + (blockRoots i).length := by
      simp [cnt, List.range_succ]
    simp only [allRoots]
    conv_lhs => rw [hr, List.flatMap_append, List.flatMap_cons]
    conv_rhs => rw [hr, List.flatMap_append, List.flatMap_cons]
    have hlen_l : ((List.range i).flatMap blockRoots).length = cnt i := rfl
    have hlen_r : ((List.range i).flatMap blockRoots ++ blockRoots i).length = cnt (i + 1) := by
      rw [List.length_append, hlen_l, hcnt_succ]
    rw [List.drop_left' hlen_l, ← List.append_assoc, List.drop_left' hlen_r]
  -- Helper: sample point `t` of `sortedRoots (f :: S)` at even index `2 * pos` where `pos ∈ [cnt i, cnt i + (fRoot i).length]` lies in `InInterval rs i`!
  have hsample_in_iv : ∀ (i : ℕ) (hi : i ≤ rs.length) (pos : ℕ)
      (hpos_ge : cnt i ≤ pos) (hpos_le : pos ≤ cnt i + (fRoot i).length)
      (hpos_all : pos ≤ (sortedRoots (f :: S)).length),
      InInterval rs i ((samplePoints (sortedRoots (f :: S)))[2 * pos]'(by rw [samplePoints_length]; omega)) := by
    intro i hi pos hpos_ge hpos_le hpos_all
    set t := (samplePoints (sortedRoots (f :: S)))[2 * pos]'(by rw [samplePoints_length]; omega)
    have hcnt_le_all : cnt (i + 1) ≤ (sortedRoots (f :: S)).length := by
      rw [← hcnt_all]
      have h1 : rs.length + 1 = (i + 1) + (rs.length - i) := by omega
      simp only [cnt, h1, List.range_add, List.flatMap_append, List.length_append]
      omega
    have hcs : cnt (i + 1) = cnt i + (blockRoots i).length := by
      simp [cnt, List.range_succ]
    have hbr : (fRoot i).length ≤ (blockRoots i).length := by simp [blockRoots]
    have hpos_le_len : pos ≤ (sortedRoots (f :: S)).length := hpos_all
    have hb := samplePoints_even_bounds (sortedRoots (f :: S))
      (fun a b ha hb hab => sortedRoots_strictMono (f :: S) ha hb hab) pos hpos_le_len
    constructor
    · intro hi_pos hi'
      -- `rs[i - 1]` is at index `cnt i - 1 < pos` in `sortedRoots (f :: S)`!
      have hsl := hall_slice (i - 1) (by omega)
      have hci_eq : cnt i = cnt (i - 1) + (fRoot (i - 1)).length + 1 := by
        have h1 : i - 1 + 1 = i := by omega
        have h2 : cnt (i - 1 + 1) = cnt (i - 1) + (blockRoots (i - 1)).length := by
          simp [cnt, List.range_succ]
        rw [h1] at h2
        rw [h2]
        simp [blockRoots, dif_pos (show i - 1 < rs.length by omega), Nat.add_assoc]
      have hidx_lt : cnt i - 1 < (sortedRoots (f :: S)).length := by omega
      have hget_prev : (sortedRoots (f :: S))[cnt i - 1]'hidx_lt = rs[i - 1]'hi' := by
        have h1 := congrArg (fun l => l[(fRoot (i - 1)).length]?) hsl
        rw [List.getElem?_drop, show cnt (i - 1) + (fRoot (i - 1)).length = cnt i - 1 by omega,
            List.getElem?_eq_getElem hidx_lt] at h1
        have h2 : (blockRoots (i - 1) ++ (sortedRoots (f :: S)).drop (cnt (i - 1 + 1)))[(fRoot (i - 1)).length]? =
            some (rs[i - 1]'hi') := by
          simp [blockRoots, dif_pos (show i - 1 < rs.length by omega), List.append_assoc]
        rw [h2] at h1
        exact Option.some.inj h1
      have hlt_t := hb.1 (by omega)
      have hle_prev : (sortedRoots (f :: S))[cnt i - 1]'hidx_lt ≤ (sortedRoots (f :: S))[pos - 1]'(by omega) := by
        by_cases heq : cnt i - 1 = pos - 1
        · simp [heq]
        · exact (sortedRoots_strictMono (f :: S) hidx_lt (by omega) (by omega)).le
      linarith
    · intro hi_lt
      -- `rs[i]` is at index `cnt i + (fRoot i).length ≥ pos` in `sortedRoots (f :: S)`!
      have hsl := hall_slice i hi
      have hidx_lt : cnt i + (fRoot i).length < (sortedRoots (f :: S)).length := by
        have : (blockRoots i).length = (fRoot i).length + 1 := by simp [blockRoots, dif_pos hi_lt]
        omega
      have hget_next : (sortedRoots (f :: S))[cnt i + (fRoot i).length]'hidx_lt = rs[i]'hi_lt := by
        have h1 := congrArg (fun l => l[(fRoot i).length]?) hsl
        rw [List.getElem?_drop, List.getElem?_eq_getElem hidx_lt] at h1
        have h2 : (blockRoots i ++ (sortedRoots (f :: S)).drop (cnt (i + 1)))[(fRoot i).length]? =
            some (rs[i]'hi_lt) := by
          simp [blockRoots, dif_pos hi_lt, List.append_assoc]
        rw [h2] at h1
        exact Option.some.inj h1
      have hlt_t := hb.2 (by omega)
      have hle_next : (sortedRoots (f :: S))[pos]'(by omega) ≤
          (sortedRoots (f :: S))[cnt i + (fRoot i).length]'hidx_lt := by
        by_cases heq : pos = cnt i + (fRoot i).length
        · subst heq; exact le_rfl
        · exact (sortedRoots_strictMono (f :: S) (by omega) hidx_lt (by omega)).le
      linarith
  -- Helper: for any `i ≤ rs.length`, `signVec S t = (signTable S).getD (2 * i) []` whenever `InInterval rs i t`!
  have hiv_row : ∀ (i : ℕ) (hi : i ≤ rs.length) (t : ℝ), InInterval rs i t →
      signVec S t = (signTable S).getD (2 * i) [] := by
    intro i hi t ht
    have hlt : 2 * i < (signTable S).length := by rw [signTable_length]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, signTable, List.getElem_map]
    exact signVec_eq_sample_of_interval S i hi t (fun h => ht.1 h (by omega)) (fun h => ht.2 h)
  -- Helper: for any `i < rs.length`, `fAt.getD i 0 :: (signTable S).getD (2 * i + 1) [] = signVec (f :: S) rs[i]`!
  have hroot_row : ∀ (i : ℕ) (hi : i < rs.length),
      fAt.getD i 0 :: (signTable S).getD (2 * i + 1) [] = signVec (f :: S) (rs[i]'hi) := by
    intro i hi
    have hlt1 : i < fAt.length := by simp [fAt, hi]
    have hlt2 : 2 * i + 1 < (signTable S).length := by rw [signTable_length]; exact Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hi (by omega))
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]
    simp only [Option.getD_some, fAt, signTable, List.getElem_map, signVec]
    congr 1
    rw [samplePoints_getElem_odd rs i hi]
  -- Helper: for any `i ≤ rs.length`, `extendInterval` matches the `2 * (fRoot i).length + 1` rows starting at `2 * cnt i`!
  -- Specifically:
  -- Case `i = rs.length` (`m = 0`): `(signTable (f :: S)).drop (2 * cnt rs.length) = extendInterval ...`
  -- Case `i < rs.length`: `(signTable (f :: S)).drop (2 * cnt i) = extendInterval ... ++ [root_i] ++ drop (2 * cnt (i + 1))`
  have hblock_step : ∀ (i : ℕ) (hi : i ≤ rs.length),
      (signTable (f :: S)).drop (2 * cnt i) =
        extendInterval (σL i) (σR i) ((signTable S).getD (2 * i) []) ++
        if i < rs.length then
          [fAt.getD i 0 :: (signTable S).getD (2 * i + 1) []] ++ (signTable (f :: S)).drop (2 * cnt (i + 1))
        else [] := by
    intro i hi
    have hbeh := interval_behavior f S hd (by simp [S]) i hi
    have hσL_i := hσL_eq i hi
    have hσR_i := hσR_eq i hi
    have hcs : cnt (i + 1) = cnt i + (blockRoots i).length := by
      simp [cnt, List.range_succ]
    have hcnt_le_all : cnt (i + 1) ≤ (sortedRoots (f :: S)).length := by
      rw [← hcnt_all]
      have h1 : rs.length + 1 = (i + 1) + (rs.length - i) := by omega
      simp only [cnt, h1, List.range_add, List.flatMap_append, List.length_append]
      omega
    have hsl := hall_slice i hi
    -- Split on whether `f` has a root in `InInterval rs i`!
    by_cases hex : ∃ r, InInterval rs i r ∧ f.eval r = 0
    · have hopp : σL i * σR i = -1 := by rw [hσL_i, hσR_i]; exact hbeh.2.1.mp hex
      have hfr_eq : fRoot i = [Classical.choose hex] := by simp [fRoot, dif_pos hex]
      set rstar := Classical.choose hex
      have hrstar_spec : InInterval rs i rstar ∧ f.eval rstar = 0 := Classical.choose_spec hex
      have hget_rstar : (sortedRoots (f :: S))[cnt i]'(by
          have : (fRoot i).length = 1 := by simp [hfr_eq]
          have : (fRoot i).length ≤ (blockRoots i).length := by simp [blockRoots]
          omega) = rstar := by
        have h1 := congrArg (fun l => l[0]?) hsl
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by
          have : (fRoot i).length = 1 := by simp [hfr_eq]
          have : (fRoot i).length ≤ (blockRoots i).length := by simp [blockRoots]
          omega)] at h1
        have h2 : (blockRoots i ++ (sortedRoots (f :: S)).drop (cnt (i + 1)))[0]? = some rstar := by
          simp [blockRoots, hfr_eq]
        rw [h2] at h1
        exact Option.some.inj h1
      -- The 3 sample points at `2 * cnt i`, `2 * cnt i + 1`, `2 * cnt i + 2`:
      have hlen2 : 2 * cnt i + 2 < (signTable (f :: S)).length := by
        rw [signTable_length]
        have : (fRoot i).length = 1 := by simp [hfr_eq]
        have : (fRoot i).length ≤ (blockRoots i).length := by simp [blockRoots]
        omega
      let t0 := (samplePoints (sortedRoots (f :: S)))[2 * cnt i]'(by rw [samplePoints_length]; rw [signTable_length] at hlen2; omega)
      let t2 := (samplePoints (sortedRoots (f :: S)))[2 * (cnt i + 1)]'(by rw [samplePoints_length]; rw [signTable_length] at hlen2; omega)
      have ht0_in : InInterval rs i t0 := hsample_in_iv i hi (cnt i) le_rfl (by simp [hfr_eq]) (by rw [signTable_length] at hlen2; omega)
      have ht2_in : InInterval rs i t2 := hsample_in_iv i hi (cnt i + 1) (by omega) (by simp [hfr_eq]) (by rw [signTable_length] at hlen2; omega)
      have ht0_lt : t0 < rstar := by
        have hb := samplePoints_even_bounds (sortedRoots (f :: S))
          (fun a b ha hb hab => sortedRoots_strictMono (f :: S) ha hb hab) (cnt i) (by rw [signTable_length] at hlen2; omega)
        rw [← hget_rstar]
        exact hb.2 (by rw [signTable_length] at hlen2; omega)
      have hrstar_lt : rstar < t2 := by
        have hb := samplePoints_even_bounds (sortedRoots (f :: S))
          (fun a b ha hb hab => sortedRoots_strictMono (f :: S) ha hb hab) (cnt i + 1) (by rw [signTable_length] at hlen2; omega)
        rw [← hget_rstar]
        simpa using hb.1 (by omega)
      have hs0 : signVec (f :: S) t0 = σL i :: (signTable S).getD (2 * i) [] := by
        simp only [signVec, List.map_cons, List.cons.injEq]
        refine ⟨?_, hiv_row i hi t0 ht0_in⟩
        rw [hσL_i]; exact (hbeh.2.2.1 rstar hrstar_spec.1 hrstar_spec.2).1 t0 ht0_in ht0_lt
      have hs1 : signVec (f :: S) rstar = 0 :: (signTable S).getD (2 * i) [] := by
        simp only [signVec, List.map_cons, List.cons.injEq, hrstar_spec.2, sgn_zero, true_and]
        exact hiv_row i hi rstar hrstar_spec.1
      have hs2 : signVec (f :: S) t2 = σR i :: (signTable S).getD (2 * i) [] := by
        simp only [signVec, List.map_cons, List.cons.injEq]
        refine ⟨?_, hiv_row i hi t2 ht2_in⟩
        rw [hσR_i]; exact (hbeh.2.2.1 rstar hrstar_spec.1 hrstar_spec.2).2 t2 ht2_in hrstar_lt
      simp only [extendInterval, if_pos hopp]
      by_cases hilt : i < rs.length
      · rw [if_pos hilt]
        have hci1 : cnt (i + 1) = cnt i + 2 := by simp [hcs, blockRoots, hfr_eq, dif_pos hilt]
        have hlen3 : 2 * cnt i + 3 < (signTable (f :: S)).length := by rw [signTable_length]; omega
        have hget_rsi : (sortedRoots (f :: S))[cnt i + 1]'(by rw [signTable_length] at hlen3; omega) = rs[i]'hilt := by
          have h1 := congrArg (fun l => l[1]?) hsl
          rw [List.getElem?_drop, List.getElem?_eq_getElem (by rw [signTable_length] at hlen3; omega)] at h1
          have h2 : (blockRoots i ++ (sortedRoots (f :: S)).drop (cnt (i + 1)))[1]? = some (rs[i]'hilt) := by
            simp [blockRoots, hfr_eq, dif_pos hilt]
          rw [h2] at h1
          exact Option.some.inj h1
        rw [List.drop_eq_getElem_cons (by omega : 2 * cnt i < (signTable (f :: S)).length),
            List.drop_eq_getElem_cons (by omega : 2 * cnt i + 1 < (signTable (f :: S)).length),
            List.drop_eq_getElem_cons hlen2,
            List.drop_eq_getElem_cons hlen3]
        have heq_drop : 2 * cnt i + 4 = 2 * cnt (i + 1) := by omega
        rw [heq_drop]
        simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [signTable, t0] using hs0
        · simp only [signTable, List.getElem_map]
          rw [samplePoints_getElem_odd _ (cnt i) (by rw [signTable_length] at hlen2; omega), hget_rstar]
          exact hs1
        · simpa [signTable, t2, Nat.mul_add] using hs2
        · simp only [signTable, List.getElem_map]
          have hsp3 : (samplePoints (sortedRoots (f :: S)))[2 * cnt i + 3]'(by rw [samplePoints_length]; rw [signTable_length] at hlen3; omega) =
              (sortedRoots (f :: S))[cnt i + 1]'(by rw [signTable_length] at hlen3; omega) := by
            simpa [Nat.mul_add] using samplePoints_getElem_odd (sortedRoots (f :: S)) (cnt i + 1) (by rw [signTable_length] at hlen3; omega)
          rw [hsp3, hget_rsi]
          exact (hroot_row i hilt).symm
      · rw [if_neg hilt, List.append_nil]
        have hi_eq : i = rs.length := by omega
        have hci1 : cnt (i + 1) = cnt i + 1 := by simp [hcs, blockRoots, hfr_eq, dif_neg hilt]
        have hlen_eq : (sortedRoots (f :: S)).length = cnt i + 1 := by rw [← hcnt_all, ← hi_eq, hci1]
        rw [List.drop_eq_getElem_cons (by omega : 2 * cnt i < (signTable (f :: S)).length),
            List.drop_eq_getElem_cons (by omega : 2 * cnt i + 1 < (signTable (f :: S)).length),
            List.drop_eq_getElem_cons hlen2]
        have hnil : (signTable (f :: S)).drop (2 * cnt i + 3) = [] := by
          rw [List.drop_eq_nil_iff, signTable_length]; omega
        rw [hnil]
        simp only [List.cons.injEq, and_true]
        refine ⟨?_, ?_, ?_⟩
        · simpa [signTable, t0] using hs0
        · simp only [signTable, List.getElem_map]
          rw [samplePoints_getElem_odd _ (cnt i) (by omega), hget_rstar]
          exact hs1
        · simpa [signTable, t2, Nat.mul_add] using hs2
    · have hne : σL i * σR i ≠ -1 := fun h => hex (hbeh.2.1.mpr (by rw [← hσL_i, ← hσR_i]; exact h))
      have hfr_eq : fRoot i = [] := by simp [fRoot, dif_neg hex]
      have hlen0 : 2 * cnt i < (signTable (f :: S)).length := by rw [signTable_length]; omega
      let t0 := (samplePoints (sortedRoots (f :: S)))[2 * cnt i]'(by rw [samplePoints_length]; rw [signTable_length] at hlen0; omega)
      have ht0_in : InInterval rs i t0 := hsample_in_iv i hi (cnt i) le_rfl (by simp [hfr_eq]) (by rw [signTable_length] at hlen0; omega)
      have hs0 : signVec (f :: S) t0 = (if σL i ≠ 0 then σL i else σR i) :: (signTable S).getD (2 * i) [] := by
        simp only [signVec, List.map_cons, List.cons.injEq]
        refine ⟨?_, hiv_row i hi t0 ht0_in⟩
        rw [hσL_i, hσR_i]; exact hbeh.2.2.2 (by rw [← hσL_i, ← hσR_i]; exact hne) t0 ht0_in
      simp only [extendInterval, if_neg hne]
      by_cases hilt : i < rs.length
      · rw [if_pos hilt]
        have hci1 : cnt (i + 1) = cnt i + 1 := by simp [hcs, blockRoots, hfr_eq, dif_pos hilt]
        have hlen1 : 2 * cnt i + 1 < (signTable (f :: S)).length := by rw [signTable_length]; omega
        have hget_rsi : (sortedRoots (f :: S))[cnt i]'(by rw [signTable_length] at hlen1; omega) = rs[i]'hilt := by
          have h1 := congrArg (fun l => l[0]?) hsl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by rw [signTable_length] at hlen1; omega)] at h1
          have h2 : (blockRoots i ++ (sortedRoots (f :: S)).drop (cnt (i + 1)))[0]? = some (rs[i]'hilt) := by
            simp [blockRoots, hfr_eq, dif_pos hilt]
          rw [h2] at h1
          exact Option.some.inj h1
        rw [List.drop_eq_getElem_cons hlen0, List.drop_eq_getElem_cons hlen1]
        have heq_drop : 2 * cnt i + 2 = 2 * cnt (i + 1) := by omega
        rw [heq_drop]
        simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · simpa [signTable, t0] using hs0
        · simp only [signTable, List.getElem_map]
          rw [samplePoints_getElem_odd _ (cnt i) (by rw [signTable_length] at hlen1; omega), hget_rsi]
          exact (hroot_row i hilt).symm
      · rw [if_neg hilt, List.append_nil]
        have hi_eq : i = rs.length := by omega
        have hci1 : cnt (i + 1) = cnt i := by simp [hcs, blockRoots, hfr_eq, dif_neg hilt]
        have hlen_eq : (sortedRoots (f :: S)).length = cnt i := by rw [← hcnt_all, ← hi_eq, hci1]
        rw [List.drop_eq_getElem_cons hlen0]
        have hnil : (signTable (f :: S)).drop (2 * cnt i + 1) = [] := by
          rw [List.drop_eq_nil_iff, signTable_length]; omega
        rw [hnil]
        simp only [List.cons.injEq, and_true]
        simpa [signTable, t0] using hs0
  -- Combine `hblock_step` by induction on `m ≤ rs.length`!
  have hmain : ∀ (m : ℕ) (hm : m ≤ rs.length),
      (signTable (f :: S)).drop (2 * cnt (rs.length - m)) =
        ((List.range (m + 1)).map (· + (rs.length - m))).flatMap (fun i =>
          extendInterval (σL i) (σR i) ((signTable S).getD (2 * i) []) ++
          if i < rs.length then [fAt.getD i 0 :: (signTable S).getD (2 * i + 1) []] else []) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, List.range_one, List.map_singleton, Nat.zero_add, List.flatMap_singleton,
        lt_self_iff_false, ↓reduceIte, List.append_nil]
      have hb := hblock_step rs.length le_rfl
      simp only [lt_self_iff_false, ↓reduceIte, List.append_nil] at hb
      exact hb
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hk_lt : rs.length - (m + 1) < rs.length := by omega
      have hk1 : rs.length - m = (rs.length - (m + 1)) + 1 := by omega
      rw [hk1] at ih'
      generalize rs.length - (m + 1) = k at hk_lt ih' ⊢
      have hrange : (List.range (m + 2)).map (· + k) = k :: (List.range (m + 1)).map (· + (k + 1)) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, Nat.zero_add, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x _; simp only [Function.comp_apply]; omega
      rw [hrange, List.flatMap_cons, ← ih', hblock_step k hk_lt.le, if_pos hk_lt, if_pos hk_lt, List.append_assoc]
  have h0 := hmain rs.length le_rfl
  have hcnt0 : cnt 0 = 0 := by simp [cnt]
  simp only [Nat.sub_self, hcnt0, Nat.mul_zero, List.drop_zero, Nat.add_zero, List.map_id'] at h0
  rw [h0]
  dsimp only [extendSignTable]
  simp only [fAt, List.length_map]
  rfl

/-! ## Section 4: Truncation and Pseudo-Remainder over `Polynomial R` -/

section PseudoRem

variable {R : Type*} [CommRing R]

noncomputable def trunc (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (p.coeff j)

lemma coeff_trunc (d : ℕ) (p : Polynomial R) (j : ℕ) :
    (trunc d p).coeff j = if j ≤ d then p.coeff j else 0 := by
  simp only [trunc, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ d
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj, Finset.sum_eq_zero]
    intro b hb
    have hbd : b ≤ d := by have := Finset.mem_range.mp hb; omega
    have hbj : b ≠ j := by omega
    simp [hbj]

lemma natDegree_trunc_le (d : ℕ) (p : Polynomial R) : (trunc d p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_trunc, if_neg (by omega)]

lemma map_trunc_eq (φ : R →+* ℝ) (d : ℕ) (p : Polynomial R) (hd : (p.map φ).natDegree ≤ d) :
    (trunc d p).map φ = p.map φ := by
  ext j
  rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_trunc]
  split_ifs with hj
  · rfl
  · rw [map_zero, ← Polynomial.coeff_map]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (p.map φ).natDegree < j)).symm

/-- Single-step pseudo-division loop eliminating degrees `k - 1` down to `dg`. -/
noncomputable def pseudoRemStep (g : Polynomial R) (dg : ℕ) : ℕ → Polynomial R → Polynomial R
  | 0, f => f
  | k + 1, f =>
    if k < dg then f
    else
      let f' := Polynomial.C (g.coeff dg) * f - Polynomial.C (f.coeff k) * Polynomial.X ^ (k - dg) * g
      pseudoRemStep g dg k f'

noncomputable def pseudoRem (f g : Polynomial R) (df dg : ℕ) : Polynomial R :=
  pseudoRemStep g dg (df + 1) (trunc df f)

lemma pseudoRemStep_spec (φ : R →+* ℝ) (g : Polynomial R) (dg : ℕ)
    (hg_deg : (g.map φ).natDegree = dg) :
    ∀ (k : ℕ) (f : Polynomial R),
      (∀ j, k ≤ j → (f.map φ).coeff j = 0) →
      (∀ j, dg ≤ j → ((pseudoRemStep g dg k f).map φ).coeff j = 0) ∧
      ∃ q : Polynomial ℝ,
        Polynomial.C ((φ (g.coeff dg)) ^ (k - dg)) * (f.map φ) =
          q * (g.map φ) + (pseudoRemStep g dg k f).map φ := by
  intro k
  induction k with
  | zero =>
    intro f hf
    refine ⟨fun j _ => hf j (Nat.zero_le j), ⟨0, by simp [pseudoRemStep]⟩⟩
  | succ k ih =>
    intro f hf
    simp only [pseudoRemStep]
    by_cases hlt : k < dg
    · rw [if_pos hlt]
      refine ⟨fun j hj => hf j (by omega), ⟨0, ?_⟩⟩
      have hsub : k + 1 - dg = 0 := by omega
      rw [hsub]; simp
    · rw [if_neg hlt]
      let f' := Polynomial.C (g.coeff dg) * f - Polynomial.C (f.coeff k) * Polynomial.X ^ (k - dg) * g
      have hf'_map : f'.map φ =
          Polynomial.C (φ (g.coeff dg)) * (f.map φ) -
            Polynomial.C (φ (f.coeff k)) * Polynomial.X ^ (k - dg) * (g.map φ) := by
        simp [f', Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
      have hf'_zero : ∀ j, k ≤ j → (f'.map φ).coeff j = 0 := by
        intro j hj
        rw [hf'_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_mul']
        by_cases hjk : j = k
        · subst j
          have hge : k - dg ≤ k := by omega
          rw [if_pos hge, show k - (k - dg) = dg by omega, Polynomial.coeff_map, Polynomial.coeff_map]
          ring
        · have hgt : k + 1 ≤ j := by omega
          have hfj : (f.map φ).coeff j = 0 := hf j hgt
          have hgj : (g.map φ).coeff (j - (k - dg)) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hfj, mul_zero, zero_sub]
          split_ifs <;> simp [hgj]
      obtain ⟨hzero, q, hq⟩ := ih f' hf'_zero
      refine ⟨hzero, ?_⟩
      have hexp : k + 1 - dg = (k - dg) + 1 := by omega
      refine ⟨Polynomial.C ((φ (g.coeff dg)) ^ (k - dg) * φ (f.coeff k)) * Polynomial.X ^ (k - dg) + q, ?_⟩
      rw [hexp, pow_succ, Polynomial.C_mul, mul_assoc]
      have hsub_eq : Polynomial.C (φ (g.coeff dg)) * (f.map φ) =
          f'.map φ + Polynomial.C (φ (f.coeff k)) * Polynomial.X ^ (k - dg) * (g.map φ) := by
        rw [hf'_map]; ring
      rw [hsub_eq, mul_add, hq]
      simp only [Polynomial.C_mul]
      ring

lemma pseudoRem_spec (φ : R →+* ℝ) (f g : Polynomial R) (df dg : ℕ)
    (hf_deg : (f.map φ).natDegree ≤ df) (hg_deg : (g.map φ).natDegree = dg) :
    (∀ j, dg ≤ j → ((pseudoRem f g df dg).map φ).coeff j = 0) ∧
    ∃ q : Polynomial ℝ,
      Polynomial.C ((φ (g.coeff dg)) ^ (df + 1 - dg)) * (f.map φ) =
        q * (g.map φ) + (pseudoRem f g df dg).map φ := by
  have hf_zero : ∀ j, df + 1 ≤ j → ((trunc df f).map φ).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_map, coeff_trunc, if_neg (by omega), map_zero]
  have h := pseudoRemStep_spec φ g dg hg_deg (df + 1) (trunc df f) hf_zero
  rw [map_trunc_eq φ df f hf_deg] at h
  exact h

lemma sgn_eval_of_root_pseudoRem (φ : R →+* ℝ) (f g : Polynomial R) (df dg : ℕ) (r : ℝ)
    (hf_deg : (f.map φ).natDegree ≤ df) (hg_deg : (g.map φ).natDegree = dg)
    (hg_ne : g.map φ ≠ 0) (hr : (g.map φ).eval r = 0) :
    sgn ((f.map φ).eval r) =
      (sgn (φ (g.coeff dg))) ^ (df + 1 - dg) * sgn (((pseudoRem f g df dg).map φ).eval r) := by
  obtain ⟨_, q, hq⟩ := pseudoRem_spec φ f g df dg hf_deg hg_deg
  have hev := congrArg (Polynomial.eval r) hq
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, hr, mul_zero, zero_add] at hev
  have hs := congrArg sgn hev
  rw [sgn_mul, sgn_pow] at hs
  have hlc_ne : φ (g.coeff dg) ≠ 0 := by
    rw [← Polynomial.coeff_map, ← hg_deg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hsgn_sq : (sgn (φ (g.coeff dg))) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hlc_ne with h | h
    · rw [sgn_neg_of_lt h]; norm_num
    · rw [sgn_pos_of_gt h]; norm_num
  have hpow_sq : ((sgn (φ (g.coeff dg))) ^ (df + 1 - dg)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hsgn_sq, one_pow]
  calc sgn ((f.map φ).eval r)
      = ((sgn (φ (g.coeff dg))) ^ (df + 1 - dg)) ^ 2 * sgn ((f.map φ).eval r) := by rw [hpow_sq, one_mul]
    _ = (sgn (φ (g.coeff dg))) ^ (df + 1 - dg) *
          ((sgn (φ (g.coeff dg))) ^ (df + 1 - dg) * sgn ((f.map φ).eval r)) := by ring
    _ = (sgn (φ (g.coeff dg))) ^ (df + 1 - dg) * sgn (((pseudoRem f g df dg).map φ).eval r) := by rw [hs]

end PseudoRem

/-! ## Section 5: Hörmander Quantifier Elimination and Projection Theorem -/

section HormanderQE

/-- Evaluate a polynomial with `MvPolynomial (Fin k) ℝ` coefficients at `a : Fin k → ℝ`. -/
noncomputable def evalPoly {k : ℕ} (a : Fin k → ℝ) (p : Polynomial (MvPolynomial (Fin k) ℝ)) : Polynomial ℝ :=
  p.map (MvPolynomial.eval a)

/-- Degree profile of a univariate polynomial: `none` if `0`, `some natDegree` if nonzero. -/
noncomputable def degProf (p : Polynomial ℝ) : Option ℕ :=
  by classical exact if p = 0 then none else some p.natDegree

/-- `a` matches a static list of `(poly, expected_profile)` pairs. -/
def MatchesProfile {k : ℕ} (a : Fin k → ℝ)
    (L : List (Polynomial (MvPolynomial (Fin k) ℝ) × Option ℕ)) : Prop :=
  ∀ x ∈ L, degProf (evalPoly a x.1) = x.2

/-- All lists of length `len` whose entries are `none` or `some e` with `e < bound`. -/
def allOptionsBelow (bound : ℕ) : List (Option ℕ) :=
  none :: (List.range bound).map some

def allProfilesBelow (bound : ℕ) : ℕ → List (List (Option ℕ))
  | 0 => [[]]
  | n + 1 => (allOptionsBelow bound).flatMap (fun o => (allProfilesBelow bound n).map (o :: ·))

lemma mem_allOptionsBelow {bound : ℕ} {o : Option ℕ}
    (ho : ∀ d, o = some d → d < bound) : o ∈ allOptionsBelow bound := by
  cases o with
  | none => simp [allOptionsBelow]
  | some d =>
    simp only [allOptionsBelow, List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr ⟨d, ho d rfl, rfl⟩

lemma mem_allProfilesBelow {bound : ℕ} (l : List (Option ℕ))
    (hl : ∀ o ∈ l, ∀ d, o = some d → d < bound) :
    l ∈ allProfilesBelow bound l.length := by
  induction l with
  | nil => simp [allProfilesBelow]
  | cons o rest ih =>
    simp only [List.length_cons, allProfilesBelow, List.mem_flatMap, List.mem_map]
    exact ⟨o, mem_allOptionsBelow (hl o List.mem_cons_self), rest,
      ih (fun x hx => hl x (List.mem_cons_of_mem o hx)), rfl⟩

/-- Measure `(maxD L, cntMax L)` for well-founded induction in Hörmander's QE. -/
def maxD {α : Type*} (L : List (α × Option ℕ)) : ℕ :=
  L.foldr (fun x acc => max (x.2.getD 0) acc) 0

def cntMax {α : Type*} (L : List (α × Option ℕ)) : ℕ :=
  (L.filter (fun x => x.2 == some (maxD L))).length

lemma le_maxD_of_mem {α : Type*} {L : List (α × Option ℕ)} {x : α × Option ℕ} (hx : x ∈ L) :
    x.2.getD 0 ≤ maxD L := by
  induction L with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [maxD, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (ih hrest) (le_max_right _ _)

lemma maxD_le_iff {α : Type*} {L : List (α × Option ℕ)} {d : ℕ} :
    maxD L ≤ d ↔ ∀ x ∈ L, x.2.getD 0 ≤ d := by
  induction L with
  | nil => simp [maxD]
  | cons y rest ih =>
    simp only [maxD, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

lemma exists_mem_maxD_of_pos {α : Type*} {L : List (α × Option ℕ)} (hpos : 0 < maxD L) :
    ∃ L₁ x L₂, L = L₁ ++ (x, some (maxD L)) :: L₂ := by
  induction L with
  | nil => simp [maxD] at hpos
  | cons y rest ih =>
    rcases y with ⟨y1, y2⟩
    have hfold : maxD ((y1, y2) :: rest) = max (y2.getD 0) (maxD rest) := rfl
    rw [hfold] at hpos ⊢
    by_cases h : maxD rest ≤ y2.getD 0
    · have hmax : max (y2.getD 0) (maxD rest) = y2.getD 0 := max_eq_left h
      rw [hmax] at hpos ⊢
      cases y2 with
      | none => simp at hpos
      | some d => exact ⟨[], y1, rest, rfl⟩
    · have hlt : y2.getD 0 < maxD rest := not_le.mp h
      have hmax : max (y2.getD 0) (maxD rest) = maxD rest := max_eq_right hlt.le
      rw [hmax] at hpos ⊢
      obtain ⟨L₁, x, L₂, heq⟩ := ih hpos
      refine ⟨(y1, y2) :: L₁, x, L₂, ?_⟩
      rw [List.cons_append, ← heq]

/-- Coefficients `p.coeff j` for `j ≤ bound`. -/
noncomputable def coeffsUpTo {k : ℕ} (bound : ℕ) (p : Polynomial (MvPolynomial (Fin k) ℝ)) :
    List (MvPolynomial (Fin k) ℝ) :=
  (List.range (bound + 1)).map (fun j => p.coeff j)

lemma degProf_eq_of_coeffs_sgn_eq {k : ℕ} {a b : Fin k → ℝ}
    (p : Polynomial (MvPolynomial (Fin k) ℝ)) (bound : ℕ)
    (ha : (evalPoly a p).natDegree ≤ bound) (hb : (evalPoly b p).natDegree ≤ bound)
    (hsgn : ∀ c ∈ coeffsUpTo bound p, sgn (MvPolynomial.eval a c) = sgn (MvPolynomial.eval b c)) :
    degProf (evalPoly a p) = degProf (evalPoly b p) := by
  classical
  have hzero_iff : ∀ j, (evalPoly a p).coeff j = 0 ↔ (evalPoly b p).coeff j = 0 := by
    intro j
    by_cases hj : j ≤ bound
    · have hc : p.coeff j ∈ coeffsUpTo bound p := by
        simp only [coeffsUpTo, List.mem_map, List.mem_range]
        exact ⟨j, by omega, rfl⟩
      have h1 := hsgn (p.coeff j) hc
      simp only [evalPoly, Polynomial.coeff_map, ← sgn_eq_zero_iff, h1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (evalPoly a p).natDegree < j),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (evalPoly b p).natDegree < j)]
  have hp0_iff : evalPoly a p = 0 ↔ evalPoly b p = 0 := by
    simp only [Polynomial.ext_iff, Polynomial.coeff_zero]
    exact forall_congr' hzero_iff
  simp only [degProf]
  by_cases ha0 : evalPoly a p = 0
  · rw [if_pos ha0, if_pos (hp0_iff.mp ha0)]
  · rw [if_neg ha0, if_neg (mt hp0_iff.mpr ha0)]
    congr 1
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact (hzero_iff j).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hj)
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact (hzero_iff j).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hj)

/-- Helper for Hörmander's inductive step: if `signTable (S_a ++ T_a) = signTable (S_b ++ T_b)`
with matching lengths and zero-masks on `S_a, S_b`, then the `idx`-th root of `S_a` and the
`idx`-th root of `S_b` appear at the exact same index `k` in `sortedRoots (S_a ++ T_a)` and
`sortedRoots (S_b ++ T_b)`! -/
lemma root_index_match_of_signTable_eq {S_a T_a S_b T_b : List (Polynomial ℝ)}
    (hlen_S : S_a.length = S_b.length)
    (hS_mask : S_a.map (fun p => decide (p = 0)) = S_b.map (fun p => decide (p = 0)))
    (hR_tab : signTable (S_a ++ T_a) = signTable (S_b ++ T_b))
    (idx : ℕ) (h1 : idx < (sortedRoots S_a).length) (h2 : idx < (sortedRoots S_b).length) :
    ∃ (k : ℕ) (hka : k < (sortedRoots (S_a ++ T_a)).length)
      (hkb : k < (sortedRoots (S_b ++ T_b)).length),
      (sortedRoots (S_a ++ T_a))[k]'hka = (sortedRoots S_a)[idx]'h1 ∧
      (sortedRoots (S_b ++ T_b))[k]'hkb = (sortedRoots S_b)[idx]'h2 := by
  classical
  let R_a := S_a ++ T_a
  let R_b := S_b ++ T_b
  have hlen_R : (sortedRoots R_a).length = (sortedRoots R_b).length := by
    have h1' : (signTable R_a).length = (signTable R_b).length := congrArg List.length hR_tab
    simp only [signTable_length] at h1'; omega
  have hra_mem : (sortedRoots S_a)[idx]'h1 ∈ rootSet S_a :=
    (mem_sortedRoots_iff S_a _).mp (List.getElem_mem h1)
  have hmem_Ra : (sortedRoots S_a)[idx]'h1 ∈ sortedRoots R_a := by
    rw [mem_sortedRoots_iff, rootSet_append]
    exact Finset.mem_union_left _ hra_mem
  obtain ⟨k, hka, hka_eq⟩ := List.mem_iff_getElem.mp hmem_Ra
  have hkb : k < (sortedRoots R_b).length := hlen_R ▸ hka
  refine ⟨k, hka, hkb, hka_eq, ?_⟩
  have hmem_iff_m : ∀ (m : ℕ) (hma : m < (sortedRoots R_a).length),
      (sortedRoots R_a)[m]'hma ∈ rootSet S_a ↔ (sortedRoots R_b)[m]'(hlen_R ▸ hma) ∈ rootSet S_b := by
    intro m hma
    rw [← isZeroInMask_signVec S_a, ← isZeroInMask_signVec S_b]
    have hrow_m : (signTable R_a)[2 * m + 1]'(by rw [signTable_length]; omega) =
        (signTable R_b)[2 * m + 1]'(by rw [signTable_length]; omega) := by congr 1
    simp only [signTable, List.getElem_map] at hrow_m
    rw [samplePoints_getElem_odd _ m hma, samplePoints_getElem_odd _ m (hlen_R ▸ hma)] at hrow_m
    have htake_m : (signVec R_a ((sortedRoots R_a)[m]'hma)).take S_a.length =
        (signVec R_b ((sortedRoots R_b)[m]'(hlen_R ▸ hma))).take S_b.length := by
      rw [hrow_m, hlen_S]
    rw [signVec_append_take S_a T_a, signVec_append_take S_b T_b] at htake_m
    rw [hS_mask, htake_m]
  have hrb_mem : (sortedRoots R_b)[k]'hkb ∈ rootSet S_b := (hmem_iff_m k hka).mp (hka_eq ▸ hra_mem)
  obtain ⟨idx', hidx', hidx'_eq⟩ := List.mem_iff_getElem.mp ((mem_sortedRoots_iff S_b _).mpr hrb_mem)
  have hcnt_eq : ∀ (Sc Tc : List (Polynomial ℝ))
      (kk : ℕ) (hkk : kk < (sortedRoots (Sc ++ Tc)).length) (ii : ℕ) (hii : ii < (sortedRoots Sc).length)
      (heq : (sortedRoots (Sc ++ Tc))[kk]'hkk = (sortedRoots Sc)[ii]'hii),
      ((List.range kk).filter (fun m => decide (∃ hm : m < (sortedRoots (Sc ++ Tc)).length,
        (sortedRoots (Sc ++ Tc))[m]'hm ∈ rootSet Sc))).length = ii := by
    intro Sc Tc kk hkk ii hii heq
    have hsub : ∀ r, r ∈ sortedRoots Sc → r ∈ sortedRoots (Sc ++ Tc) := fun r hr => by
      rw [mem_sortedRoots_iff] at hr ⊢; rw [rootSet_append]; exact Finset.mem_union_left _ hr
    have hbij : ((List.range kk).filter (fun m => decide (∃ hm : m < (sortedRoots (Sc ++ Tc)).length,
        (sortedRoots (Sc ++ Tc))[m]'hm ∈ rootSet Sc))).length =
        (((sortedRoots (Sc ++ Tc)).take kk).filter (fun r => decide (r ∈ rootSet Sc))).length := by
      have hmap : ((List.range kk).map (fun m => if hm : m < (sortedRoots (Sc ++ Tc)).length then
          (sortedRoots (Sc ++ Tc))[m]'hm else 0)) = (sortedRoots (Sc ++ Tc)).take kk := by
        apply List.ext_getElem (by simp [List.length_take]; omega)
        intro m hm1 hm2
        simp only [List.length_map, List.length_range] at hm1
        simp only [List.getElem_map, List.getElem_range, List.getElem_take,
          dif_pos (show m < (sortedRoots (Sc ++ Tc)).length by omega)]
      rw [← hmap, List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro m hm
      have hm_lt : m < (sortedRoots (Sc ++ Tc)).length := by have := List.mem_range.mp hm; omega
      simp only [Function.comp_apply, dif_pos hm_lt, decide_eq_decide]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm_lt, h⟩⟩
    rw [hbij]
    have hperm : (((sortedRoots (Sc ++ Tc)).take kk).filter (fun r => decide (r ∈ rootSet Sc))).Perm
        ((sortedRoots Sc).take ii) := by
      rw [List.perm_ext_iff_of_nodup (((sortedRoots_nodup (Sc ++ Tc)).take).filter _) ((sortedRoots_nodup Sc).take)]
      intro z
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hz_t, hzS⟩
        obtain ⟨b', hb', rfl⟩ := List.mem_iff_getElem.mp ((mem_sortedRoots_iff Sc z).mpr hzS)
        obtain ⟨j', hj', hj'_eq⟩ := List.mem_iff_getElem.mp hz_t
        have hj'_lt : j' < kk := by simp [List.length_take] at hj'; omega
        simp only [List.getElem_take] at hj'_eq
        have hlt_z : (sortedRoots Sc)[b']'hb' < (sortedRoots Sc)[ii]'hii := by
          rw [← heq, ← hj'_eq]; exact sortedRoots_strictMono (Sc ++ Tc) (by omega) hkk hj'_lt
        have hb'_lt : b' < ii := by
          by_contra hge
          rcases lt_or_eq_of_le (show ii ≤ b' by omega) with hlt' | rfl
          · have := sortedRoots_strictMono Sc hii hb' hlt'; linarith
          · linarith
        rw [List.mem_iff_getElem]
        exact ⟨b', by simp [List.length_take]; omega, by simp⟩
      · intro hz_t
        obtain ⟨b', hb', rfl⟩ := List.mem_iff_getElem.mp hz_t
        have hb'_lt : b' < ii := by simp [List.length_take] at hb'; omega
        have hb'_len : b' < (sortedRoots Sc).length := by omega
        have hzS : (sortedRoots Sc)[b']'hb'_len ∈ rootSet Sc :=
          (mem_sortedRoots_iff Sc _).mp (List.getElem_mem hb'_len)
        refine ⟨?_, by simpa [List.getElem_take] using hzS⟩
        obtain ⟨j', hj', hj'_eq⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem hb'_len))
        have hlt_z : (sortedRoots (Sc ++ Tc))[j']'hj' < (sortedRoots (Sc ++ Tc))[kk]'hkk := by
          rw [hj'_eq, heq]; exact sortedRoots_strictMono Sc hb'_len hii hb'_lt
        have hj'_lt : j' < kk := by
          by_contra hge
          rcases lt_or_eq_of_le (show kk ≤ j' by omega) with hlt' | rfl
          · have := sortedRoots_strictMono (Sc ++ Tc) hkk hj' hlt'; linarith
          · linarith
        rw [List.mem_iff_getElem]
        exact ⟨j', by simp [List.length_take]; omega, by simp [hj'_eq]⟩
    rw [hperm.length_eq, List.length_take, Nat.min_eq_left (by omega)]
  have hidx_eq : idx' = idx := by
    have ha_c := hcnt_eq S_a T_a k hka idx h1 hka_eq
    have hb_c := hcnt_eq S_b T_b k hkb idx' hidx' hidx'_eq.symm
    rw [← hb_c, ← ha_c]
    congr 1
    apply List.filter_congr
    intro m hm
    have hm_lt : m < (sortedRoots R_a).length := by have := List.mem_range.mp hm; omega
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨_, h⟩; exact ⟨hm_lt, (hmem_iff_m m hm_lt).mpr h⟩
    · rintro ⟨_, h⟩; exact ⟨hlen_R ▸ hm_lt, (hmem_iff_m m hm_lt).mp h⟩
  subst hidx_eq
  exact hidx'_eq.symm

/-- **Hörmander Static-Profile Sign-Table Theorem:** For any list `L` of polynomials in
`(MvPolynomial (Fin k) ℝ)[X]` with fixed degree profiles, there is a finite list `C` of
polynomials in `MvPolynomial (Fin k) ℝ` whose signs determine `signTable (L_a)` on all `a`
matching `L`. -/
theorem hormander_profile {k : ℕ} :
    ∀ (m : ℕ × ℕ) (L : List (Polynomial (MvPolynomial (Fin k) ℝ) × Option ℕ)),
      (maxD L, cntMax L) = m →
      ∃ C : List (MvPolynomial (Fin k) ℝ),
        ∀ a b : Fin k → ℝ,
          MatchesProfile a L → MatchesProfile b L →
          (∀ c ∈ C, sgn (MvPolynomial.eval a c) = sgn (MvPolynomial.eval b c)) →
          signTable (L.map (fun x => evalPoly a x.1)) =
            signTable (L.map (fun x => evalPoly b x.1)) := by
  classical
  intro m
  induction m using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
  | h m ih =>
    intro L hm
    rcases Nat.eq_zero_or_pos (maxD L) with hd0 | hd_pos
    · -- Base case: `maxD L = 0`, every polynomial in `L` has degree 0 (constant or zero)!
      refine ⟨L.map (fun x => x.1.coeff 0), fun a b ha hb hsgn => ?_⟩
      have hroot_empty : ∀ c : Fin k → ℝ, MatchesProfile c L →
          rootSet (L.map (fun x => evalPoly c x.1)) = ∅ := by
        intro c hc
        ext r
        simp only [Finset.notMem_empty, iff_false, mem_rootSet_iff, List.mem_map]
        rintro ⟨_, ⟨x, hx, rfl⟩, hp0, hpr⟩
        have hprof := hc x hx
        simp only [degProf, if_neg hp0] at hprof
        have hle0 : (evalPoly c x.1).natDegree ≤ 0 := by
          have := le_maxD_of_mem hx
          rw [← hprof, hd0] at this
          simpa using this
        have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hle0)
        rw [hconst, Polynomial.eval_C] at hpr
        rw [hconst, hpr, Polynomial.C_0] at hp0
        exact hp0 rfl
      have hsr_a : sortedRoots (L.map (fun x => evalPoly a x.1)) = [] := by
        simp [sortedRoots, hroot_empty a ha]
      have hsr_b : sortedRoots (L.map (fun x => evalPoly b x.1)) = [] := by
        simp [sortedRoots, hroot_empty b hb]
      simp only [signTable, hsr_a, hsr_b, samplePoints, List.map_singleton, List.cons.injEq, and_true,
        signVec, List.map_map]
      apply List.map_congr_left
      intro x hx
      have heval0 : ∀ c : Fin k → ℝ, MatchesProfile c L →
          (evalPoly c x.1).eval 0 = MvPolynomial.eval c (x.1.coeff 0) := by
        intro c _
        rw [evalPoly, Polynomial.eval_map, Polynomial.eval₂_at_zero]
      simp only [Function.comp_apply, heval0 a ha, heval0 b hb]
      exact hsgn (x.1.coeff 0) (List.mem_map_of_mem hx)
    · -- Inductive step: `d = maxD L ≥ 1`!
      set d := maxD L
      obtain ⟨L₁, f, L₂, hL_eq⟩ := exists_mem_maxD_of_pos hd_pos
      let Q := L₁ ++ L₂
      let f_tr := trunc d f
      let f' := Polynomial.derivative f_tr
      let S_list := Q ++ [(f', some (d - 1))]
      -- Pseudo-remainders of `f_tr` against every `(g, some dg) ∈ S_list` with `1 ≤ dg`:
      let rems : List (Polynomial (MvPolynomial (Fin k) ℝ)) :=
        S_list.filterMap (fun x => match x.2 with
          | some dg => if 1 ≤ dg then some (pseudoRem f_tr (trunc dg x.1) d dg) else none
          | none => none)
      -- For every profile `pr ∈ allProfilesBelow d rems.length`, `(S_list ++ rems.zip pr)` has strictly smaller measure!
      have hmeasure_lt : ∀ pr ∈ allProfilesBelow d rems.length,
          Prod.Lex (· < ·) (· < ·) (maxD (S_list ++ rems.zip pr), cntMax (S_list ++ rems.zip pr)) m := by
        intro pr hpr
        rw [← hm]
        -- Helper: every element of `rems.zip pr` has profile `< d`!
        have hpr_lt : ∀ o ∈ pr, ∀ e, o = some e → e < d := by
          have haux : ∀ (n : ℕ) (l : List (Option ℕ)), l ∈ allProfilesBelow d n →
              ∀ o ∈ l, ∀ e, o = some e → e < d := by
            intro n
            induction n with
            | zero => intro l hl; simp [allProfilesBelow] at hl; subst hl; simp
            | succ n ih_n =>
              intro l hl o ho e he
              simp only [allProfilesBelow, List.mem_flatMap, List.mem_map] at hl
              obtain ⟨o0, ho0, rest, hrest, rfl⟩ := hl
              rcases List.mem_cons.mp ho with rfl | hmem_rest
              · simp only [allOptionsBelow, List.mem_cons, List.mem_map, List.mem_range] at ho0
                rcases ho0 with rfl | ⟨e', he', heq⟩
                · simp at he
                · simp [he] at heq; omega
              · exact ih_n rest hrest o hmem_rest e he
          exact haux rems.length pr hpr
        -- Show `maxD (S_list ++ rems.zip pr) ≤ d`!
        have hmax_le : maxD (S_list ++ rems.zip pr) ≤ d := by
          rw [maxD_le_iff]
          intro x hx
          simp only [S_list, Q, List.mem_append, List.mem_singleton] at hx
          rcases hx with ((hx1 | hx2) | rfl) | hxrem
          · exact le_maxD_of_mem (by rw [hL_eq]; simp [hx1])
          · exact le_maxD_of_mem (by rw [hL_eq]; simp [hx2])
          · simp
          · have hmem_pr : x.2 ∈ pr := (List.of_mem_zip hxrem).2
            cases hx2 : x.2 with
            | none => simp
            | some e =>
              have := hpr_lt (some e) (hx2 ▸ hmem_pr) e rfl
              simp; omega
        rcases lt_or_eq_of_le hmax_le with hlt | heq
        · exact Prod.Lex.left _ _ hlt
        · rw [heq]
          apply Prod.Lex.right
          -- When `maxD (S_list ++ rems.zip pr) = d`, count of `some d` in `S_list ++ rems.zip pr`
          -- equals count of `some d` in `Q`, which is `cntMax L - 1 < cntMax L`!
          have hcnt_rem : ((rems.zip pr).filter (fun x => x.2 == some d)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx
            simp only [beq_iff_eq]
            intro hxd
            have := hpr_lt (some d) (hxd ▸ (List.of_mem_zip hx).2) d rfl
            omega
          have hcnt_f' : ([(f', some (d - 1))].filter (fun x => x.2 == some d)).length = 0 := by
            simp only [List.filter_cons, beq_iff_eq, Option.some.injEq]
            have : d - 1 ≠ d := by omega
            simp [this]
          have hcnt_S : cntMax (S_list ++ rems.zip pr) = (Q.filter (fun x => x.2 == some d)).length := by
            simp only [cntMax, heq, S_list, List.filter_append, List.length_append, hcnt_rem, hcnt_f', add_zero]
          have hcnt_L : cntMax L = (Q.filter (fun x => x.2 == some d)).length + 1 := by
            change (L.filter (fun x => x.2 == some d)).length = _
            conv_lhs => rw [hL_eq]
            simp only [Q, List.filter_append, List.filter_cons, show (some (maxD L) == some d) = true from beq_self_eq_true _,
              ↓reduceIte, List.length_append, List.length_cons]
            omega
          omega
      -- Collect `C` from IH on every `pr ∈ allProfilesBelow d rems.length`, plus leading coeffs and remainder coeffs!
      let C_ih (pr : List (Option ℕ)) : List (MvPolynomial (Fin k) ℝ) :=
        if hpr : pr ∈ allProfilesBelow d rems.length then
          Classical.choose (ih _ (hmeasure_lt pr hpr) (S_list ++ rems.zip pr) rfl)
        else []
      let C_lc : List (MvPolynomial (Fin k) ℝ) :=
        f.coeff d :: S_list.filterMap (fun x => x.2.map (fun dg => x.1.coeff dg))
      let C_rems : List (MvPolynomial (Fin k) ℝ) :=
        rems.flatMap (fun r => coeffsUpTo d r)
      let C_all : List (MvPolynomial (Fin k) ℝ) :=
        C_lc ++ C_rems ++ (allProfilesBelow d rems.length).flatMap C_ih
      refine ⟨C_all, fun a b ha hb hsgn => ?_⟩
      -- Helper: for any `c ∈ {a, b}` matching `L`:
      -- (1) `evalPoly c f` has `natDegree = d` and `≠ 0`;
      -- (2) `evalPoly c f_tr = evalPoly c f` and `evalPoly c f' = Polynomial.derivative (evalPoly c f)` with `degProf = some (d - 1)`;
      -- (3) `c` matches `S_list`;
      -- (4) every `r ∈ rems` has `(evalPoly c r).natDegree < d`!
      have hf_prof : ∀ c : Fin k → ℝ, MatchesProfile c L →
          evalPoly c f ≠ 0 ∧ (evalPoly c f).natDegree = d ∧
          evalPoly c f_tr = evalPoly c f ∧
          evalPoly c f' = Polynomial.derivative (evalPoly c f) ∧
          degProf (evalPoly c f') = some (d - 1) := by
        intro c hc
        have hp := hc (f, some d) (by rw [hL_eq]; simp [d])
        simp only [degProf] at hp
        have hne : evalPoly c f ≠ 0 := by intro h; simp [h] at hp
        rw [if_neg hne] at hp
        have hdeg : (evalPoly c f).natDegree = d := Option.some.inj hp
        have htr : evalPoly c f_tr = evalPoly c f := map_trunc_eq (MvPolynomial.eval c) d f hdeg.le
        have hder : evalPoly c f' = Polynomial.derivative (evalPoly c f) := by
          rw [← htr]
          simp [evalPoly, f', Polynomial.derivative_map]
        have hder_ne : evalPoly c f' ≠ 0 := by
          rw [hder]
          intro h
          have := (Polynomial.derivative_eq_zero).mp h
          omega
        have hder_deg : (evalPoly c f').natDegree = d - 1 := by
          rw [hder, Polynomial.natDegree_derivative, hdeg]
        exact ⟨hne, hdeg, htr, hder, by simp [degProf, if_neg hder_ne, hder_deg]⟩
      have hS_match : ∀ c : Fin k → ℝ, MatchesProfile c L → MatchesProfile c S_list := by
        intro c hc x hx
        simp only [S_list, Q, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx1 | hx2) | rfl
        · exact hc x (by rw [hL_eq]; simp [hx1])
        · exact hc x (by rw [hL_eq]; simp [hx2])
        · exact (hf_prof c hc).2.2.2.2
      have hrems_deg : ∀ c : Fin k → ℝ, MatchesProfile c L → ∀ r ∈ rems,
          ∀ e, degProf (evalPoly c r) = some e → e < d := by
        intro c hc r hr e he
        simp only [rems, List.mem_filterMap] at hr
        obtain ⟨x, hxS, hx_eq⟩ := hr
        cases hx2 : x.2 with
        | none => simp [hx2] at hx_eq
        | some dg =>
          simp only [hx2] at hx_eq
          split_ifs at hx_eq with hdg
          · simp only [Option.some.injEq] at hx_eq
            subst hx_eq
            have hxm := hS_match c hc x hxS
            rw [hx2] at hxm
            simp only [degProf] at hxm
            have hgne : evalPoly c x.1 ≠ 0 := by intro h; simp [h] at hxm
            rw [if_neg hgne] at hxm
            have hgdeg : (evalPoly c x.1).natDegree = dg := Option.some.inj hxm
            have hdg_le : dg ≤ d := by
              simp only [S_list, Q, List.mem_append, List.mem_singleton] at hxS
              rcases hxS with (h1 | h2) | rfl
              · have := le_maxD_of_mem (show x ∈ L by rw [hL_eq]; simp [h1]); rw [hx2] at this; simpa using this
              · have := le_maxD_of_mem (show x ∈ L by rw [hL_eq]; simp [h2]); rw [hx2] at this; simpa using this
              · simp at hx2; omega
            have htr_g : evalPoly c (trunc dg x.1) = evalPoly c x.1 :=
              map_trunc_eq (MvPolynomial.eval c) dg x.1 hgdeg.le
            have htr_f_deg : (evalPoly c f_tr).natDegree ≤ d := by
              rw [(hf_prof c hc).2.2.1]; exact (hf_prof c hc).2.1.le
            have hspec := (pseudoRem_spec (MvPolynomial.eval c) f_tr (trunc dg x.1) d dg
              htr_f_deg (by change (evalPoly c (trunc dg x.1)).natDegree = dg; rw [htr_g]; exact hgdeg)).1
            simp only [degProf] at he
            have hrne : evalPoly c (pseudoRem f_tr (trunc dg x.1) d dg) ≠ 0 := by
              intro h; simp [h] at he
            rw [if_neg hrne] at he
            have hrdeg : (evalPoly c (pseudoRem f_tr (trunc dg x.1) d dg)).natDegree = e :=
              Option.some.inj he
            by_contra hge
            have h0 : (evalPoly c (pseudoRem f_tr (trunc dg x.1) d dg)).coeff e = 0 := hspec e (by omega)
            rw [← hrdeg, Polynomial.coeff_natDegree] at h0
            exact Polynomial.leadingCoeff_ne_zero.mpr hrne h0
      -- `a` and `b` induce the SAME profile `pr` on `rems`!
      let pr : List (Option ℕ) := rems.map (fun r => degProf (evalPoly a r))
      have hpr_mem : pr ∈ allProfilesBelow d rems.length := by
        have hlen : pr.length = rems.length := List.length_map _
        rw [← hlen]
        apply mem_allProfilesBelow
        intro o ho e he
        simp only [pr, List.mem_map] at ho
        obtain ⟨r, hr, rfl⟩ := ho
        exact hrems_deg a ha r hr e he
      have hpr_b : rems.map (fun r => degProf (evalPoly b r)) = pr := by
        simp only [pr]
        apply List.map_congr_left
        intro r hr
        have hdeg_le : ∀ c : Fin k → ℝ, MatchesProfile c L → (evalPoly c r).natDegree ≤ d := by
          intro c hc
          cases h : degProf (evalPoly c r) with
          | none =>
            have : evalPoly c r = 0 := by
              by_contra hne; simp [degProf, if_neg hne] at h
            simp [this]
          | some e =>
            have he_lt := hrems_deg c hc r hr e h
            simp only [degProf] at h
            by_cases h0 : evalPoly c r = 0
            · simp [h0] at h
            · rw [if_neg h0] at h
              have := Option.some.inj h; omega
        exact (degProf_eq_of_coeffs_sgn_eq r d (hdeg_le a ha) (hdeg_le b hb) (fun c hc =>
          hsgn c (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hc⟩))))).symm
      -- Both `a` and `b` match `S_list ++ rems.zip pr`!
      have hR_match : ∀ c : Fin k → ℝ, MatchesProfile c L →
          rems.map (fun r => degProf (evalPoly c r)) = pr →
          MatchesProfile c (S_list ++ rems.zip pr) := by
        intro c hc hpr_c x hx
        simp only [List.mem_append] at hx
        rcases hx with hxS | hxzip
        · exact hS_match c hc x hxS
        · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxzip
          simp only [List.length_zip, List.length_map, pr, min_self] at hidx
          simp only [List.getElem_zip] at hget
          have h1 := congrArg (fun l => l[idx]?) hpr_c
          simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some] at h1
          rw [List.getElem?_eq_getElem (by simp [pr, hidx])] at h1
          have h2 : pr[idx]'(by simp [pr, hidx]) = degProf (evalPoly c rems[idx]) := (Option.some.inj h1).symm
          rw [← hget]; exact h2.symm
      have hR_a := hR_match a ha rfl
      have hR_b := hR_match b hb hpr_b
      -- By IH, `signTable (R_a) = signTable (R_b)`!
      have hR_tab : signTable ((S_list ++ rems.zip pr).map (fun x => evalPoly a x.1)) =
          signTable ((S_list ++ rems.zip pr).map (fun x => evalPoly b x.1)) := by
        have hih := Classical.choose_spec (ih _ (hmeasure_lt pr hpr_mem) (S_list ++ rems.zip pr) rfl)
        apply hih a b hR_a hR_b
        intro c hc
        apply hsgn c
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr_mem, by simpa [C_ih, dif_pos hpr_mem] using hc⟩)
      -- Restrict `R` to `S_list`: `signTable (S_a) = signTable (S_b)`!
      let S_a := S_list.map (fun x => evalPoly a x.1)
      let S_b := S_list.map (fun x => evalPoly b x.1)
      have hS_mask : S_a.map (fun p => decide (p = 0)) = S_b.map (fun p => decide (p = 0)) := by
        simp only [S_a, S_b, List.map_map]
        apply List.map_congr_left
        intro x hx
        have h1 := hS_match a ha x hx
        have h2 := hS_match b hb x hx
        simp only [Function.comp_apply, decide_eq_decide]
        have hiff : evalPoly a x.1 = 0 ↔ evalPoly b x.1 = 0 := by
          have := h1.trans h2.symm
          simp only [degProf] at this
          by_cases ha0 : evalPoly a x.1 = 0 <;> by_cases hb0 : evalPoly b x.1 = 0 <;> simp [ha0, hb0] at this ⊢
        exact hiff
      have hS_tab : signTable S_a = signTable S_b := by
        rw [signTable_append_restrict S_a ((rems.zip pr).map (fun x => evalPoly a x.1)),
            signTable_append_restrict S_b ((rems.zip pr).map (fun x => evalPoly b x.1))]
        have hlen_S : S_a.length = S_b.length := by simp [S_a, S_b]
        rw [hlen_S, hS_mask]
        simpa [S_a, S_b, List.map_append] using congrArg (restrictSignTable S_b.length (S_b.map (fun p => decide (p = 0)))) hR_tab
      -- At every root of `S_a` (and corresponding root of `S_b`), `sgn ((evalPoly a f).eval r) = sgn ((evalPoly b f).eval r')`!
      have hfAt_eq : (sortedRoots S_a).map (fun r => sgn ((evalPoly a f).eval r)) =
          (sortedRoots S_b).map (fun r => sgn ((evalPoly b f).eval r)) := by
        have hlen_sr : (sortedRoots S_a).length = (sortedRoots S_b).length := by
          have := congrArg List.length hS_tab
          simp only [signTable_length] at this
          omega
        apply List.ext_getElem (by simp [hlen_sr])
        intro idx h1 h2
        simp only [List.length_map] at h1 h2
        simp only [List.getElem_map]
        set ra := (sortedRoots S_a)[idx]'h1
        set rb := (sortedRoots S_b)[idx]'h2
        -- `ra ∈ rootSet S_a`, so some `j < S_list.length` has `S_a[j] ≠ 0` and `S_a[j].eval ra = 0`!
        have hra_mem : ra ∈ rootSet S_a := (mem_sortedRoots_iff S_a ra).mp (List.getElem_mem h1)
        obtain ⟨pa, hpa_mem, hpa_ne, hpa_ev⟩ := (mem_rootSet_iff S_a ra).mp hra_mem
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hpa_mem
        simp only [S_a, List.length_map] at hj
        simp only [S_a, List.getElem_map] at hj_eq
        set x := S_list[j]'hj
        have hxa_ne : evalPoly a x.1 ≠ 0 := hj_eq ▸ hpa_ne
        have hxa_ev : (evalPoly a x.1).eval ra = 0 := hj_eq ▸ hpa_ev
        -- `x.2 = some dg` with `1 ≤ dg` (since `evalPoly a x.1` is nonzero and has a root `ra`!)
        have hxm_a := hS_match a ha x (List.getElem_mem hj)
        have hxm_b := hS_match b hb x (List.getElem_mem hj)
        simp only [degProf, if_neg hxa_ne] at hxm_a
        set dg := (evalPoly a x.1).natDegree
        have hx2 : x.2 = some dg := hxm_a.symm
        have hdg_pos : 1 ≤ dg := by
          by_contra h0
          have hdeg0 : (evalPoly a x.1).natDegree = 0 := by omega
          have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          rw [hc, Polynomial.eval_C] at hxa_ev
          rw [hc, hxa_ev, Polynomial.C_0] at hxa_ne
          exact hxa_ne rfl
        have hxb_ne : evalPoly b x.1 ≠ 0 := by
          intro h; simp [degProf, h, hx2] at hxm_b
        have hxb_deg : (evalPoly b x.1).natDegree = dg := by
          simp only [degProf, if_neg hxb_ne, hx2, Option.some.injEq] at hxm_b
          exact hxm_b
        -- Since `signTable S_a = signTable S_b`, `S_b[j].eval rb = 0` as well!
        have hxb_ev : (evalPoly b x.1).eval rb = 0 := by
          have hrow_eq : (signTable S_a)[2 * idx + 1]'(by rw [signTable_length]; omega) =
              (signTable S_b)[2 * idx + 1]'(by rw [signTable_length]; omega) := by
            congr 1
          simp only [signTable, List.getElem_map] at hrow_eq
          rw [samplePoints_getElem_odd _ idx h1, samplePoints_getElem_odd _ idx h2] at hrow_eq
          have hcol := congrArg (fun l => l[j]?) hrow_eq
          simp only [signVec, S_a, S_b, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at hcol
          have hsgn_eq : sgn ((evalPoly a x.1).eval ra) = sgn ((evalPoly b x.1).eval rb) := Option.some.inj hcol
          rw [hxa_ev, sgn_zero] at hsgn_eq
          exact sgn_eq_zero_iff.mp hsgn_eq.symm
        -- Let `rem_x := pseudoRem f_tr (trunc dg x.1) d dg ∈ rems`!
        let rem_x := pseudoRem f_tr (trunc dg x.1) d dg
        have hrem_mem : rem_x ∈ rems := by
          simp only [rems, List.mem_filterMap]
          exact ⟨x, List.getElem_mem hj, by simp [hx2, hdg_pos, rem_x]⟩
        obtain ⟨ridx, hridx, hridx_eq⟩ := List.mem_iff_getElem.mp hrem_mem
        -- Find the corresponding odd row in `signTable R_a = signTable R_b` for `ra` and `rb`!
        -- Wait: `ra ∈ sortedRoots S_a ⊆ sortedRoots R_a`, and the index of `ra` in `sortedRoots R_a`
        -- equals the index of `rb` in `sortedRoots R_b` because `ra` is the `idx`-th root of `S_a` in `R_a`!
        let T_a := (rems.zip pr).map (fun y => evalPoly a y.1)
        let T_b := (rems.zip pr).map (fun y => evalPoly b y.1)
        have hR_tab' : signTable (S_a ++ T_a) = signTable (S_b ++ T_b) := by
          simpa [S_a, S_b, T_a, T_b, List.map_append] using hR_tab
        obtain ⟨k, hka, hkb, hka_eq, hkb_eq⟩ :=
          root_index_match_of_signTable_eq (by simp [S_a, S_b]) hS_mask hR_tab' idx h1 h2
        -- From `signTable (S_a ++ T_a) = signTable (S_b ++ T_b)` at row `2 * k + 1` and column `S_list.length + ridx`,
        -- `sgn ((evalPoly a rem_x).eval ra) = sgn ((evalPoly b rem_x).eval rb)`!
        have hrem_sgn : sgn ((evalPoly a rem_x).eval ra) = sgn ((evalPoly b rem_x).eval rb) := by
          have hrow_k : (signTable (S_a ++ T_a))[2 * k + 1]'(by rw [signTable_length]; omega) =
              (signTable (S_b ++ T_b))[2 * k + 1]'(by rw [signTable_length]; omega) := by congr 1
          simp only [signTable, List.getElem_map] at hrow_k
          rw [samplePoints_getElem_odd _ k hka, samplePoints_getElem_odd _ k hkb, hka_eq, hkb_eq] at hrow_k
          have hcol := congrArg (fun l => l[S_list.length + ridx]?) hrow_k
          have hzip_lt : ridx < (rems.zip pr).length := by simp [pr, hridx]
          have hR_idx : S_list.length + ridx < (S_list ++ rems.zip pr).length :=
            (@List.length_append _ S_list (rems.zip pr)).symm ▸ Nat.add_lt_add_left hzip_lt S_list.length
          have hSaTa : S_a ++ T_a = (S_list ++ rems.zip pr).map (fun y => evalPoly a y.1) := by
            simp [S_a, T_a, List.map_append]
          have hSbTb : S_b ++ T_b = (S_list ++ rems.zip pr).map (fun y => evalPoly b y.1) := by
            simp [S_b, T_b, List.map_append]
          rw [hSaTa, hSbTb] at hcol
          simp only [signVec, List.getElem?_map, List.getElem?_eq_getElem hR_idx,
            Option.map_some, List.getElem_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.getElem_zip, hridx_eq] at hcol
          exact Option.some.inj hcol
        -- Now apply `sgn_eval_of_root_pseudoRem` to both `a` and `b`!
        have hlc_x_sgn : sgn (MvPolynomial.eval a ((trunc dg x.1).coeff dg)) =
            sgn (MvPolynomial.eval b ((trunc dg x.1).coeff dg)) := by
          rw [coeff_trunc, if_pos le_rfl]
          apply hsgn (x.1.coeff dg)
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ ?_))
          simp only [List.mem_filterMap]
          exact ⟨x, List.getElem_mem hj, by simp [hx2]⟩
        have hfa_sgn := sgn_eval_of_root_pseudoRem (MvPolynomial.eval a) f_tr (trunc dg x.1) d dg ra
          (by change (evalPoly a f_tr).natDegree ≤ d; rw [(hf_prof a ha).2.2.1]; exact (hf_prof a ha).2.1.le)
          (by rw [map_trunc_eq _ dg x.1 le_rfl]; rfl)
          (by rw [map_trunc_eq _ dg x.1 le_rfl]; exact hxa_ne)
          (by rw [map_trunc_eq _ dg x.1 le_rfl]; exact hxa_ev)
        have hfb_sgn := sgn_eval_of_root_pseudoRem (MvPolynomial.eval b) f_tr (trunc dg x.1) d dg rb
          (by change (evalPoly b f_tr).natDegree ≤ d; rw [(hf_prof b hb).2.2.1]; exact (hf_prof b hb).2.1.le)
          (by rw [map_trunc_eq _ dg x.1 hxb_deg.le]; exact hxb_deg)
          (by rw [map_trunc_eq _ dg x.1 hxb_deg.le]; exact hxb_ne)
          (by rw [map_trunc_eq _ dg x.1 hxb_deg.le]; exact hxb_ev)
        rw [← (hf_prof a ha).2.2.1, ← (hf_prof b hb).2.2.1]
        change sgn ((f_tr.map (MvPolynomial.eval a)).eval ra) = sgn ((f_tr.map (MvPolynomial.eval b)).eval rb)
        rw [hfa_sgn, hfb_sgn, hlc_x_sgn]
        exact congrArg _ hrem_sgn
      -- Apply `signTable_cons_eq_extend` to `f :: S`!
      have hlc_f_sgn : sgn (evalPoly a f).leadingCoeff = sgn (evalPoly b f).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, (hf_prof a ha).2.1, evalPoly, Polynomial.coeff_map,
            ← Polynomial.coeff_natDegree, (hf_prof b hb).2.1, evalPoly, Polynomial.coeff_map]
        exact hsgn (f.coeff d) (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
      have hcons_S : signTable (evalPoly a f :: S_a) = signTable (evalPoly b f :: S_b) := by
        have hSa_eq : S_a = Q.map (fun x => evalPoly a x.1) ++ [Polynomial.derivative (evalPoly a f)] := by
          simp [S_a, S_list, (hf_prof a ha).2.2.2.1]
        have hSb_eq : S_b = Q.map (fun x => evalPoly b x.1) ++ [Polynomial.derivative (evalPoly b f)] := by
          simp [S_b, S_list, (hf_prof b hb).2.2.2.1]
        rw [hSa_eq, signTable_cons_eq_extend (evalPoly a f) _ (by rw [(hf_prof a ha).2.1]; omega),
            hSb_eq, signTable_cons_eq_extend (evalPoly b f) _ (by rw [(hf_prof b hb).2.1]; omega),
            ← hSa_eq, ← hSb_eq, (hf_prof a ha).2.1, (hf_prof b hb).2.1, hlc_f_sgn, hS_tab, hfAt_eq]
      -- Restrict `evalPoly _ f :: S` back to `evalPoly _ f :: Q` (dropping trailing `[f']`):
      have hcons_Q : signTable (evalPoly a f :: Q.map (fun x => evalPoly a x.1)) =
          signTable (evalPoly b f :: Q.map (fun x => evalPoly b x.1)) := by
        have hA_eq : ∀ c : Fin k → ℝ,
            evalPoly c f :: S_list.map (fun x => evalPoly c x.1) =
              (evalPoly c f :: Q.map (fun x => evalPoly c x.1)) ++ [evalPoly c f'] := by
          intro c; simp [S_list]
        rw [signTable_append_restrict (evalPoly a f :: Q.map (fun x => evalPoly a x.1)) [evalPoly a f'],
            signTable_append_restrict (evalPoly b f :: Q.map (fun x => evalPoly b x.1)) [evalPoly b f']]
        have hlen_fQ : (evalPoly a f :: Q.map (fun x => evalPoly a x.1)).length =
            (evalPoly b f :: Q.map (fun x => evalPoly b x.1)).length := by simp
        have hmask_fQ : (evalPoly a f :: Q.map (fun x => evalPoly a x.1)).map (fun p => decide (p = 0)) =
            (evalPoly b f :: Q.map (fun x => evalPoly b x.1)).map (fun p => decide (p = 0)) := by
          simp only [List.map_cons, decide_eq_false (hf_prof a ha).1, decide_eq_false (hf_prof b hb).1,
            List.cons.injEq, true_and, List.map_map]
          apply List.map_congr_left
          intro x hx
          have h1 := ha x (by rw [hL_eq]; simp only [Q, List.mem_append] at hx; rcases hx with h | h <;> simp [h])
          have h2 := hb x (by rw [hL_eq]; simp only [Q, List.mem_append] at hx; rcases hx with h | h <;> simp [h])
          simp only [Function.comp_apply, decide_eq_decide]
          have := h1.trans h2.symm
          simp only [degProf] at this
          by_cases ha0 : evalPoly a x.1 = 0 <;> by_cases hb0 : evalPoly b x.1 = 0 <;> simp [ha0, hb0] at this ⊢
        rw [hlen_fQ, hmask_fQ, ← hA_eq a, ← hA_eq b]
        exact congrArg _ hcons_S
      -- Move `f` back from the front to its position between `L₁` and `L₂`!
      rw [hL_eq]
      simp only [List.map_append, List.map_cons]
      exact signTable_split_eq_of_cons_eq (by simp) (by simpa [Q, List.map_append] using hcons_Q)

/-- **Unconditional Hörmander Sign-Table Theorem** for any list of polynomials in
`(MvPolynomial (Fin k) ℝ)[X]`. -/
theorem hormander_signTable {k : ℕ} (L : List (Polynomial (MvPolynomial (Fin k) ℝ))) :
    ∃ C : List (MvPolynomial (Fin k) ℝ),
      ∀ a b : Fin k → ℝ,
        (∀ c ∈ C, sgn (MvPolynomial.eval a c) = sgn (MvPolynomial.eval b c)) →
        signTable (L.map (evalPoly a)) = signTable (L.map (evalPoly b)) := by
  classical
  let D : ℕ := L.foldr (fun p acc => max p.natDegree acc) 0
  have hdeg_le : ∀ p ∈ L, p.natDegree ≤ D := by
    have haux : ∀ (M : List (Polynomial (MvPolynomial (Fin k) ℝ))) p, p ∈ M →
        p.natDegree ≤ M.foldr (fun q acc => max q.natDegree acc) 0 := by
      intro M p hp
      induction M with
      | nil => simp at hp
      | cons q rest ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact le_max_left _ _
        · exact le_trans (ih hrest) (le_max_right _ _)
    exact haux L
  let C_coeffs : List (MvPolynomial (Fin k) ℝ) := L.flatMap (fun p => coeffsUpTo D p)
  let C_prof (pr : List (Option ℕ)) : List (MvPolynomial (Fin k) ℝ) :=
    Classical.choose (hormander_profile (maxD (L.zip pr), cntMax (L.zip pr)) (L.zip pr) rfl)
  refine ⟨C_coeffs ++ (allProfilesBelow (D + 1) L.length).flatMap C_prof, fun a b hsgn => ?_⟩
  let pr : List (Option ℕ) := L.map (fun p => degProf (evalPoly a p))
  have hpr_mem : pr ∈ allProfilesBelow (D + 1) L.length := by
    have hlen : pr.length = L.length := List.length_map _
    rw [← hlen]
    apply mem_allProfilesBelow
    intro o ho e he
    simp only [pr, List.mem_map] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    simp only [degProf] at he
    by_cases h0 : evalPoly a p = 0
    · simp [h0] at he
    · rw [if_neg h0] at he
      have := Option.some.inj he
      have h1 : (evalPoly a p).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
      have h2 := hdeg_le p hp
      omega
  have hpr_b : L.map (fun p => degProf (evalPoly b p)) = pr := by
    simp only [pr]
    apply List.map_congr_left
    intro p hp
    have ha_le : (evalPoly a p).natDegree ≤ D := le_trans Polynomial.natDegree_map_le (hdeg_le p hp)
    have hb_le : (evalPoly b p).natDegree ≤ D := le_trans Polynomial.natDegree_map_le (hdeg_le p hp)
    exact (degProf_eq_of_coeffs_sgn_eq p D ha_le hb_le (fun c hc =>
      hsgn c (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hc⟩)))).symm
  have hmatch : ∀ c : Fin k → ℝ, L.map (fun p => degProf (evalPoly c p)) = pr →
      MatchesProfile c (L.zip pr) := by
    intro c hpc x hx
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zip, List.length_map, pr, min_self] at hidx
    simp only [List.getElem_zip] at hget
    have h1 := congrArg (fun l => l[idx]?) hpc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some] at h1
    rw [List.getElem?_eq_getElem (by simp [pr, hidx])] at h1
    have h2 : pr[idx]'(by simp [pr, hidx]) = degProf (evalPoly c L[idx]) := (Option.some.inj h1).symm
    rw [← hget]; exact h2.symm
  have htab := Classical.choose_spec (hormander_profile (maxD (L.zip pr), cntMax (L.zip pr)) (L.zip pr) rfl)
    a b (hmatch a rfl) (hmatch b hpr_b) (fun c hc =>
      hsgn c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨pr, hpr_mem, hc⟩)))
  have hzip_map : ∀ c : Fin k → ℝ, (L.zip pr).map (fun x => evalPoly c x.1) = L.map (evalPoly c) := by
    intro c
    change (L.zip pr).map (evalPoly c ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip (by simp [pr])]
  simpa [hzip_map] using htab

/-- Ring hom converting `MvPolynomial (Fin (k + 1)) ℝ` into `(MvPolynomial (Fin k) ℝ)[X]`
with `Fin.last k ↦ X` and `i.castSucc ↦ C (X i)`. -/
noncomputable def splitLastVar (k : ℕ) :
    MvPolynomial (Fin (k + 1)) ℝ →+* Polynomial (MvPolynomial (Fin k) ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.lastCases Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i)))

lemma eval_splitLastVar {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ) (a : Fin k → ℝ) (t : ℝ) :
    (evalPoly a (splitLastVar k p)).eval t = MvPolynomial.eval (Fin.snoc a t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [splitLastVar, evalPoly]
  | add p q hp hq =>
    rw [map_add, evalPoly, Polynomial.map_add, Polynomial.eval_add, ← evalPoly, ← evalPoly, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, evalPoly, Polynomial.map_mul, Polynomial.eval_mul, ← evalPoly, hp, map_mul]
    congr 1
    refine Fin.lastCases ?_ ?_ i
    · simp [splitLastVar]
    · intro j
      simp [splitLastVar, Fin.snoc_castSucc]

/-- **Tarski–Seidenberg 1-Variable Projection Theorem:** The projection of a semialgebraic set
in `ℝ^(k+1)` onto `ℝ^k` is semialgebraic! -/
theorem Semialgebraic.exists_proj {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : Semialgebraic (k + 1) S) :
    Semialgebraic k {a | ∃ t : ℝ, Fin.snoc a t ∈ S} := by
  obtain ⟨L, hL⟩ := hS
  obtain ⟨C, hC⟩ := hormander_signTable (L.map (splitLastVar k))
  refine ⟨C, fun a b hsgn => ?_⟩
  have htab := hC a b hsgn
  have hev_vec : ∀ (c : Fin k → ℝ) (t : ℝ),
      signVec ((L.map (splitLastVar k)).map (evalPoly c)) t =
        L.map (fun p => sgn (MvPolynomial.eval (Fin.snoc c t) p)) := by
    intro c t
    simp only [signVec, List.map_map]
    apply List.map_congr_left
    intro p _
    simp [Function.comp, eval_splitLastVar]
  constructor
  · rintro ⟨t, ht⟩
    have hex := (signVec_exists_iff_of_signTable_eq htab
      (L.map (fun p => sgn (MvPolynomial.eval (Fin.snoc a t) p)))).mp ⟨t, hev_vec a t⟩
    obtain ⟨t', ht'⟩ := hex
    rw [hev_vec b t'] at ht'
    refine ⟨t', (hL (Fin.snoc a t) (Fin.snoc b t') ?_).mp ht⟩
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    have h1 := congrArg (fun l => l[idx]?) ht'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some] at h1
    exact (Option.some.inj h1).symm
  · rintro ⟨t, ht⟩
    have hex := (signVec_exists_iff_of_signTable_eq htab
      (L.map (fun p => sgn (MvPolynomial.eval (Fin.snoc b t) p)))).mpr ⟨t, hev_vec b t⟩
    obtain ⟨t', ht'⟩ := hex
    rw [hev_vec a t'] at ht'
    refine ⟨t', (hL (Fin.snoc a t') (Fin.snoc b t) ?_).mpr ht⟩
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    have h1 := congrArg (fun l => l[idx]?) ht'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some] at h1
    exact Option.some.inj h1

/-- **Multi-Variable Projection Theorem:** Eliminating `m` existential real variables at once. -/
theorem Semialgebraic.exists_proj_many {k m : ℕ} {S : Set (Fin (k + m) → ℝ)}
    (hS : Semialgebraic (k + m) S) :
    Semialgebraic k {a | ∃ v : Fin m → ℝ, Fin.append a v ∈ S} := by
  induction m with
  | zero =>
    obtain ⟨L, hL⟩ := hS
    refine ⟨L, fun a b hsgn => ?_⟩
    have happ : ∀ c : Fin k → ℝ, Fin.append c (Fin.elim0 : Fin 0 → ℝ) = c := by
      intro c; ext i; exact Fin.append_left c Fin.elim0 i
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv⟩
      have hv0 : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      rw [hv0, happ a] at hv
      exact ⟨Fin.elim0, by rw [happ b]; exact (hL a b hsgn).mp hv⟩
    · rintro ⟨v, hv⟩
      have hv0 : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      rw [hv0, happ b] at hv
      exact ⟨Fin.elim0, by rw [happ a]; exact (hL a b hsgn).mpr hv⟩
  | succ m ih =>
    have h1 : Semialgebraic (k + m) {w | ∃ t : ℝ, Fin.snoc w t ∈ S} := hS.exists_proj
    have h2 : Semialgebraic k {a | ∃ v : Fin m → ℝ, Fin.append a v ∈ {w | ∃ t : ℝ, Fin.snoc w t ∈ S}} :=
      ih h1
    have heq : {a : Fin k → ℝ | ∃ v : Fin (m + 1) → ℝ, Fin.append a v ∈ S} =
        {a : Fin k → ℝ | ∃ v : Fin m → ℝ, Fin.append a v ∈ {w | ∃ t : ℝ, Fin.snoc w t ∈ S}} := by
      ext a
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨Fin.init v, v (Fin.last m), ?_⟩
        have hsnoc : Fin.snoc (Fin.append a (Fin.init v)) (v (Fin.last m)) = Fin.append a v := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            have : Fin.last (k.add m) = Fin.natAdd k (Fin.last m) := by ext; simp [Nat.add_eq]
            rw [this, Fin.append_right]
          · intro j
            rw [Fin.snoc_castSucc]
            refine Fin.addCases ?_ ?_ j
            · intro i₁
              rw [Fin.append_left]
              have : (Fin.castAdd m i₁).castSucc = Fin.castAdd (m + 1) i₁ := by ext; simp
              rw [this, Fin.append_left]
            · intro i₂
              rw [Fin.append_right]
              have : (Fin.natAdd k i₂).castSucc = Fin.natAdd k i₂.castSucc := by ext; simp
              rw [this, Fin.append_right]
              rfl
        rw [hsnoc]; exact hv
      · rintro ⟨v, t, hv⟩
        refine ⟨Fin.snoc v t, ?_⟩
        have hsnoc : Fin.append a (Fin.snoc v t) = Fin.snoc (Fin.append a v) t := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            have : Fin.last (k.add m) = Fin.natAdd k (Fin.last m) := by ext; simp [Nat.add_eq]
            rw [this, Fin.append_right, Fin.snoc_last]
          · intro j
            rw [Fin.snoc_castSucc]
            refine Fin.addCases ?_ ?_ j
            · intro i₁
              rw [Fin.append_left]
              have : (Fin.castAdd m i₁).castSucc = Fin.castAdd (m + 1) i₁ := by ext; simp
              rw [this, Fin.append_left]
            · intro i₂
              rw [Fin.append_right]
              have : (Fin.natAdd k i₂).castSucc = Fin.natAdd k i₂.castSucc := by ext; simp
              rw [this, Fin.append_right, Fin.snoc_castSucc]
        rw [hsnoc]; exact hv
    rw [heq]; exact h2


/-- **Universal 1-Variable Quantifier Elimination:** If `S ⊆ ℝ^{k+1}` is semialgebraic, then
`{a ∈ ℝ^k | ∀ t ∈ ℝ, (a, t) ∈ S}` is semialgebraic. -/
theorem Semialgebraic.forall_proj {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : Semialgebraic (k + 1) S) :
    Semialgebraic k {a | ∀ t : ℝ, Fin.snoc a t ∈ S} := by
  have h1 : Semialgebraic k {a | ∃ t : ℝ, Fin.snoc a t ∈ Sᶜ} := hS.compl.exists_proj
  have h2 : Semialgebraic k ({a | ∃ t : ℝ, Fin.snoc a t ∈ Sᶜ}ᶜ) := h1.compl
  have heq : {a : Fin k → ℝ | ∀ t : ℝ, Fin.snoc a t ∈ S} =
      {a : Fin k → ℝ | ∃ t : ℝ, Fin.snoc a t ∈ Sᶜ}ᶜ := by
    ext a; simp
  rw [heq]
  exact h2

/-- **Universal Multi-Variable Quantifier Elimination:** If `S ⊆ ℝ^{k+m}` is semialgebraic, then
`{a ∈ ℝ^k | ∀ v ∈ ℝ^m, (a, v) ∈ S}` is semialgebraic. -/
theorem Semialgebraic.forall_proj_many {k m : ℕ} {S : Set (Fin (k + m) → ℝ)}
    (hS : Semialgebraic (k + m) S) :
    Semialgebraic k {a | ∀ v : Fin m → ℝ, Fin.append a v ∈ S} := by
  have h1 : Semialgebraic k {a | ∃ v : Fin m → ℝ, Fin.append a v ∈ Sᶜ} :=
    hS.compl.exists_proj_many
  have h2 : Semialgebraic k ({a | ∃ v : Fin m → ℝ, Fin.append a v ∈ Sᶜ}ᶜ) := h1.compl
  have heq : {a : Fin k → ℝ | ∀ v : Fin m → ℝ, Fin.append a v ∈ S} =
      {a : Fin k → ℝ | ∃ v : Fin m → ℝ, Fin.append a v ∈ Sᶜ}ᶜ := by
    ext a; simp
  rw [heq]
  exact h2

end HormanderQE

end TarskiSeidenberg

#print axioms TarskiSeidenberg.Semialgebraic.empty
#print axioms TarskiSeidenberg.Semialgebraic.univ
#print axioms TarskiSeidenberg.Semialgebraic.eq_zero
#print axioms TarskiSeidenberg.Semialgebraic.pos
#print axioms TarskiSeidenberg.Semialgebraic.inter
#print axioms TarskiSeidenberg.Semialgebraic.sInter_finset
#print axioms TarskiSeidenberg.Semialgebraic.union
#print axioms TarskiSeidenberg.Semialgebraic.biUnion
#print axioms TarskiSeidenberg.Semialgebraic.compl
#print axioms TarskiSeidenberg.Semialgebraic.sdiff
#print axioms TarskiSeidenberg.semialgebraic_1d_interval_of_infinite
#print axioms TarskiSeidenberg.Semialgebraic.exists_proj
#print axioms TarskiSeidenberg.Semialgebraic.exists_proj_many
#print axioms TarskiSeidenberg.Semialgebraic.forall_proj
#print axioms TarskiSeidenberg.Semialgebraic.forall_proj_many
