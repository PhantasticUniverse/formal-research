import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of the physics problem sharp-quantum-bell-setting-bound:
Is the Bell locality setting bound sharp for quantum correlations?
https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound
-/

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped BigOperators ComplexOrder Matrix Kronecker

/-- The Bob setting bound $K = A^X - X(A - 1)$. -/
def settingBound (X A : ℕ) : ℕ :=
  A ^ X - X * (A - 1)

/-- A bipartite behavior $p(a, b \mid x, y)$ with $X$ Alice settings, $A$ Alice outcomes,
$Y$ Bob settings, and $B$ Bob outcomes. -/
abbrev Behavior (X A Y B : ℕ) :=
  Fin A → Fin B → Fin X → Fin Y → ℝ

/-- A density matrix is a positive semidefinite complex matrix of trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM on $\mathbb{C}^d$ with $O$ outcomes: positive semidefinite matrices summing to $I_d$. -/
def IsPOVM {d O : ℕ} (E : Fin O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ ∑ o : Fin O, E o = 1

/-- A behavior $p(a, b \mid x, y)$ is finite-dimensional quantum. -/
def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

/-- Locality of `p` restricted to a subset `S` of Bob's settings. -/
def IsLocalOn {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      p a b x y.1 =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

/-! ## Section 1: Nonsignalling, Convexity of `IsQuantum`, and Affine-Span Locality -/

section Framework

/-- Deterministic behavior for Alice strategy `f` and Bob strategy `g`. -/
def detBehavior {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) : Behavior X A Y B :=
  fun a b x y => (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

/-- Nonsignalling condition for a behavior `p`. -/
def IsNonsignalling {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  (∀ x y, ∑ a : Fin A, ∑ b : Fin B, p a b x y = 1) ∧
  (∀ a x y₁ y₂, ∑ b : Fin B, p a b x y₁ = ∑ b : Fin B, p a b x y₂) ∧
  (∀ b y x₁ x₂, ∑ a : Fin A, p a b x₁ y = ∑ a : Fin A, p a b x₂ y)

lemma isNonsignalling_detBehavior {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    IsNonsignalling (detBehavior f g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; simp [detBehavior]
  · intro a x y₁ y₂; simp [detBehavior]
  · intro b y x₁ x₂; simp [detBehavior]

lemma isNonsignalling_affine_sum {X A Y B : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∑ i : ι, c i = 1) (P : ι → Behavior X A Y B)
    (hP : ∀ i, IsNonsignalling (P i)) :
    IsNonsignalling (fun a b x y => ∑ i : ι, c i * P i a b x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    calc
      ∑ a : Fin A, ∑ b : Fin B, ∑ i : ι, c i * P i a b x y
        = ∑ i : ι, c i * ∑ a : Fin A, ∑ b : Fin B, P i a b x y := by
          simp_rw [Finset.mul_sum]
          calc
            ∑ a : Fin A, ∑ b : Fin B, ∑ i : ι, c i * P i a b x y
              = ∑ a : Fin A, ∑ i : ι, ∑ b : Fin B, c i * P i a b x y := by
                apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
            _ = ∑ i : ι, ∑ a : Fin A, ∑ b : Fin B, c i * P i a b x y := Finset.sum_comm
      _ = ∑ i : ι, c i * 1 := by
          apply Finset.sum_congr rfl; intro i _; rw [(hP i).1 x y]
      _ = 1 := by simp [hc]
  · intro a x y₁ y₂
    dsimp only
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, ← Finset.mul_sum, (hP i).2.1 a x y₁ y₂]
  · intro b y x₁ x₂
    dsimp only
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, ← Finset.mul_sum, (hP i).2.2 b y x₁ x₂]

lemma kronecker_sum_right {ι m n : Type*} (s : Finset ι)
    (A : Matrix m m ℂ) (B : ι → Matrix n n ℂ) :
    ∑ i ∈ s, (A ⊗ₖ B i) = A ⊗ₖ (∑ i ∈ s, B i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap, Matrix.sum_apply, Finset.mul_sum]

lemma kronecker_sum_left {ι m n : Type*} (s : Finset ι)
    (A : ι → Matrix m m ℂ) (B : Matrix n n ℂ) :
    ∑ i ∈ s, (A i ⊗ₖ B) = (∑ i ∈ s, A i) ⊗ₖ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kroneckerMap, Matrix.sum_apply, Finset.sum_mul]

/-- Every finite-dimensional quantum behavior is nonsignalling. -/
lemma isNonsignalling_of_isQuantum {X A Y B : ℕ} {p : Behavior X A Y B}
    (hp : IsQuantum p) : IsNonsignalling p := by
  rcases hp with ⟨dA, dB, _, _, ρ, M, N, hρ, hM, hN, htr⟩
  have hsumB : ∀ a x y, (∑ b : Fin B, (p a b x y : ℂ)) =
      (ρ * (M x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))).trace := by
    intro a x y
    simp_rw [htr, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_right, (hN y).2]
  have hsumA : ∀ b x y, (∑ a : Fin A, (p a b x y : ℂ)) =
      (ρ * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ N y b)).trace := by
    intro b x y
    simp_rw [htr, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_left, (hM x).2]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hsumB, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_left, (hM x).2]
    rw [Matrix.one_kronecker_one, mul_one, hρ.2]
  · intro a x y₁ y₂
    apply Complex.ofReal_injective
    push_cast
    rw [hsumB a x y₁, hsumB a x y₂]
  · intro b y x₁ x₂
    apply Complex.ofReal_injective
    push_cast
    rw [hsumA b x₁ y, hsumA b x₂ y]

/-- Every deterministic behavior is finite-dimensional quantum (with $d_A = d_B = 1$). -/
lemma isQuantum_detBehavior {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    IsQuantum (detBehavior f g) := by
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos,
    (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ),
    fun x a => if f x = a then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0,
    fun y b => if g y = b then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨Matrix.PosSemidef.one, ?_⟩
    simp [Matrix.trace]
  · intro x
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp
  · intro y
    refine ⟨fun b => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.PosSemidef.one
      · exact Matrix.PosSemidef.zero
    · simp
  · intro a b x y
    simp only [detBehavior]
    split_ifs <;> simp [Matrix.trace, Matrix.kroneckerMap]

/-- Block-diagonal embedding of two matrices on `Fin d₁` and `Fin d₂` into `Fin (d₁ + d₂)`. -/
def blockDiagFin {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ :=
  fun i j => match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₁, Sum.inl j₁ => A i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => B i₂ j₂
    | _, _ => 0

lemma blockDiagFin_posSemidef {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (blockDiagFin A B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  let e := finSumFinEquiv (m := d₁) (n := d₂)
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, blockDiagFin]
    cases hi : e.symm i <;> cases hj : e.symm j <;> simp
    · exact Matrix.IsHermitian.apply hA.isHermitian _ _
    · exact Matrix.IsHermitian.apply hB.isHermitian _ _
  · intro x
    let x₁ : Fin d₁ → ℂ := fun i => x (e (Sum.inl i))
    let x₂ : Fin d₂ → ℂ := fun i => x (e (Sum.inr i))
    have hdot : star x ⬝ᵥ (blockDiagFin A B).mulVec x =
        star x₁ ⬝ᵥ A.mulVec x₁ + star x₂ ⬝ᵥ B.mulVec x₂ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      congr 1
      · apply Finset.sum_congr rfl; intro i₁ _
        congr 1
        rw [← e.sum_comp, Fintype.sum_sum_type]
        have hz : ∀ j₂ : Fin d₂, blockDiagFin A B (e (Sum.inl i₁)) (e (Sum.inr j₂)) * x (e (Sum.inr j₂)) = 0 := by
          intro j₂; simp [blockDiagFin, e]
        simp only [hz, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl; intro j₁ _
        simp [blockDiagFin, e, x₁]
      · apply Finset.sum_congr rfl; intro i₂ _
        congr 1
        rw [← e.sum_comp, Fintype.sum_sum_type]
        have hz : ∀ j₁ : Fin d₁, blockDiagFin A B (e (Sum.inr i₂)) (e (Sum.inl j₁)) * x (e (Sum.inl j₁)) = 0 := by
          intro j₁; simp [blockDiagFin, e]
        simp only [hz, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro j₂ _
        simp [blockDiagFin, e, x₂]
    rw [hdot]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 x₁)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 x₂)

lemma blockDiagFin_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι)
    (A : ι → Matrix (Fin d₁) (Fin d₁) ℂ) (B : ι → Matrix (Fin d₂) (Fin d₂) ℂ) :
    ∑ i ∈ s, blockDiagFin (A i) (B i) = blockDiagFin (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  ext i j
  simp only [blockDiagFin, Matrix.sum_apply]
  cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j <;> simp

lemma blockDiagFin_one {d₁ d₂ : ℕ} :
    blockDiagFin (1 : Matrix (Fin d₁) (Fin d₁) ℂ) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) = 1 := by
  ext i j
  simp only [blockDiagFin, Matrix.one_apply]
  cases h1 : finSumFinEquiv.symm i with
  | inl i₁ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      have hij : i = j ↔ i₁ = j₁ := by
        constructor
        · intro h; subst h; rw [h1] at h2; exact Sum.inl.inj h2
        · intro h; apply finSumFinEquiv.symm.injective; rw [h1, h2, h]
      simp [hij]
    | inr j₂ =>
      have hij : i ≠ j := by intro h; subst h; rw [h1] at h2; exact Sum.inl_ne_inr h2
      simp [hij]
  | inr i₂ =>
    cases h2 : finSumFinEquiv.symm j with
    | inl j₁ =>
      have hij : i ≠ j := by intro h; subst h; rw [h1] at h2; exact Sum.inr_ne_inl h2
      simp [hij]
    | inr j₂ =>
      have hij : i = j ↔ i₂ = j₂ := by
        constructor
        · intro h; subst h; rw [h1] at h2; exact Sum.inr.inj h2
        · intro h; apply finSumFinEquiv.symm.injective; rw [h1, h2, h]
      simp [hij]

/-- Convex combinations of finite-dimensional quantum behaviors are finite-dimensional quantum. -/
lemma isQuantum_convex_combo {X A Y B : ℕ} {p₁ p₂ : Behavior X A Y B} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp₁ : IsQuantum p₁) (hp₂ : IsQuantum p₂) :
    IsQuantum (fun a b x y => (1 - t) * p₁ a b x y + t * p₂ a b x y) := by
  rcases hp₁ with ⟨dA₁, dB₁, hdA₁, hdB₁, ρ₁, M₁, N₁, hρ₁, hM₁, hN₁, htr₁⟩
  rcases hp₂ with ⟨dA₂, dB₂, hdA₂, hdB₂, ρ₂, M₂, N₂, hρ₂, hM₂, hN₂, htr₂⟩
  let eA := finSumFinEquiv (m := dA₁) (n := dA₂)
  let eB := finSumFinEquiv (m := dB₁) (n := dB₂)
  let emb₁ : Matrix (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) ℂ :=
    fun p q => match eA.symm p.1, eB.symm p.2, eA.symm q.1, eB.symm q.2 with
      | Sum.inl i₁, Sum.inl j₁, Sum.inl k₁, Sum.inl l₁ => ρ₁ (i₁, j₁) (k₁, l₁)
      | _, _, _, _ => 0
  let emb₂ : Matrix (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) ℂ :=
    fun p q => match eA.symm p.1, eB.symm p.2, eA.symm q.1, eB.symm q.2 with
      | Sum.inr i₂, Sum.inr j₂, Sum.inr k₂, Sum.inr l₂ => ρ₂ (i₂, j₂) (k₂, l₂)
      | _, _, _, _ => 0
  let ρ : Matrix (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) (Fin (dA₁ + dA₂) × Fin (dB₁ + dB₂)) ℂ :=
    (1 - t : ℝ) • emb₁ + t • emb₂
  have hemb₁_psd : emb₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext p q
      rw [Matrix.conjTranspose_apply]
      dsimp only [emb₁]
      cases h1 : eA.symm p.1 <;> cases h2 : eB.symm p.2 <;>
        cases h3 : eA.symm q.1 <;> cases h4 : eB.symm q.2 <;> simp
      exact Matrix.IsHermitian.apply hρ₁.1.isHermitian _ _
    · intro x
      let x₁ : Fin dA₁ × Fin dB₁ → ℂ := fun p => x (eA (Sum.inl p.1), eB (Sum.inl p.2))
      have hdot : star x ⬝ᵥ emb₁.mulVec x = star x₁ ⬝ᵥ ρ₁.mulVec x₁ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
        have hz1 : ∀ i₂ : Fin dA₂, ∑ j : Fin (dB₁ + dB₂), star (x (eA (Sum.inr i₂), j)) *
            ∑ q, emb₁ (eA (Sum.inr i₂), j) q * x q = 0 := by
          intro i₂; apply Finset.sum_eq_zero; intro j _
          rw [Finset.sum_eq_zero]; · simp
          intro q _; simp [emb₁]
        simp only [hz1, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl; intro i₁ _
        rw [← eB.sum_comp, Fintype.sum_sum_type]
        have hz2 : ∀ j₂ : Fin dB₂, star (x (eA (Sum.inl i₁), eB (Sum.inr j₂))) *
            ∑ q, emb₁ (eA (Sum.inl i₁), eB (Sum.inr j₂)) q * x q = 0 := by
          intro j₂; rw [Finset.sum_eq_zero]; · simp
          intro q _; simp [emb₁]
        simp only [hz2, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl; intro j₁ _
        congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
        have hz3 : ∀ k₂ : Fin dA₂, ∑ l : Fin (dB₁ + dB₂),
            emb₁ (eA (Sum.inl i₁), eB (Sum.inl j₁)) (eA (Sum.inr k₂), l) * x (eA (Sum.inr k₂), l) = 0 := by
          intro k₂; apply Finset.sum_eq_zero; intro l _; simp [emb₁]
        simp only [hz3, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl; intro k₁ _
        rw [← eB.sum_comp, Fintype.sum_sum_type]
        have hz4 : ∀ l₂ : Fin dB₂,
            emb₁ (eA (Sum.inl i₁), eB (Sum.inl j₁)) (eA (Sum.inl k₁), eB (Sum.inr l₂)) *
              x (eA (Sum.inl k₁), eB (Sum.inr l₂)) = 0 := by
          intro l₂; simp [emb₁]
        simp only [hz4, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr rfl; intro l₁ _
        simp [emb₁, x₁]
      rw [hdot]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ₁.1).2 x₁
  have hemb₂_psd : emb₂.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext p q
      rw [Matrix.conjTranspose_apply]
      dsimp only [emb₂]
      cases h1 : eA.symm p.1 <;> cases h2 : eB.symm p.2 <;>
        cases h3 : eA.symm q.1 <;> cases h4 : eB.symm q.2 <;> simp
      exact Matrix.IsHermitian.apply hρ₂.1.isHermitian _ _
    · intro x
      let x₂ : Fin dA₂ × Fin dB₂ → ℂ := fun p => x (eA (Sum.inr p.1), eB (Sum.inr p.2))
      have hdot : star x ⬝ᵥ emb₂.mulVec x = star x₂ ⬝ᵥ ρ₂.mulVec x₂ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
        have hz1 : ∀ i₁ : Fin dA₁, ∑ j : Fin (dB₁ + dB₂), star (x (eA (Sum.inl i₁), j)) *
            ∑ q, emb₂ (eA (Sum.inl i₁), j) q * x q = 0 := by
          intro i₁; apply Finset.sum_eq_zero; intro j _
          rw [Finset.sum_eq_zero]; · simp
          intro q _; simp [emb₂]
        simp only [hz1, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro i₂ _
        rw [← eB.sum_comp, Fintype.sum_sum_type]
        have hz2 : ∀ j₁ : Fin dB₁, star (x (eA (Sum.inr i₂), eB (Sum.inl j₁))) *
            ∑ q, emb₂ (eA (Sum.inr i₂), eB (Sum.inl j₁)) q * x q = 0 := by
          intro j₁; rw [Finset.sum_eq_zero]; · simp
          intro q _; simp [emb₂]
        simp only [hz2, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro j₂ _
        congr 1
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
        have hz3 : ∀ k₁ : Fin dA₁, ∑ l : Fin (dB₁ + dB₂),
            emb₂ (eA (Sum.inr i₂), eB (Sum.inr j₂)) (eA (Sum.inl k₁), l) * x (eA (Sum.inl k₁), l) = 0 := by
          intro k₁; apply Finset.sum_eq_zero; intro l _; simp [emb₂]
        simp only [hz3, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro k₂ _
        rw [← eB.sum_comp, Fintype.sum_sum_type]
        have hz4 : ∀ l₁ : Fin dB₁,
            emb₂ (eA (Sum.inr i₂), eB (Sum.inr j₂)) (eA (Sum.inr k₂), eB (Sum.inl l₁)) *
              x (eA (Sum.inr k₂), eB (Sum.inl l₁)) = 0 := by
          intro l₁; simp [emb₂]
        simp only [hz4, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro l₂ _
        simp [emb₂, x₂]
      rw [hdot]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ₂.1).2 x₂
  have htr_emb₁ : ∀ (A₁ : Matrix (Fin dA₁) (Fin dA₁) ℂ) (A₂ : Matrix (Fin dA₂) (Fin dA₂) ℂ)
      (B₁ : Matrix (Fin dB₁) (Fin dB₁) ℂ) (B₂ : Matrix (Fin dB₂) (Fin dB₂) ℂ),
      (emb₁ * (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂)).trace = (ρ₁ * (A₁ ⊗ₖ B₁)).trace := by
    intro A₁ A₂ B₁ B₂
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
    have hz1 : ∀ i₂ : Fin dA₂, ∑ j : Fin (dB₁ + dB₂), ∑ q,
        emb₁ (eA (Sum.inr i₂), j) q * (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) q (eA (Sum.inr i₂), j) = 0 := by
      intro i₂; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro q _; simp [emb₁]
    simp only [hz1, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro i₁ _
    rw [← eB.sum_comp, Fintype.sum_sum_type]
    have hz2 : ∀ j₂ : Fin dB₂, ∑ q,
        emb₁ (eA (Sum.inl i₁), eB (Sum.inr j₂)) q *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) q (eA (Sum.inl i₁), eB (Sum.inr j₂)) = 0 := by
      intro j₂; apply Finset.sum_eq_zero; intro q _; simp [emb₁]
    simp only [hz2, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro j₁ _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
    have hz3 : ∀ k₂ : Fin dA₂, ∑ l : Fin (dB₁ + dB₂),
        emb₁ (eA (Sum.inl i₁), eB (Sum.inl j₁)) (eA (Sum.inr k₂), l) *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) (eA (Sum.inr k₂), l) (eA (Sum.inl i₁), eB (Sum.inl j₁)) = 0 := by
      intro k₂; apply Finset.sum_eq_zero; intro l _; simp [emb₁]
    simp only [hz3, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro k₁ _
    rw [← eB.sum_comp, Fintype.sum_sum_type]
    have hz4 : ∀ l₂ : Fin dB₂,
        emb₁ (eA (Sum.inl i₁), eB (Sum.inl j₁)) (eA (Sum.inl k₁), eB (Sum.inr l₂)) *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) (eA (Sum.inl k₁), eB (Sum.inr l₂)) (eA (Sum.inl i₁), eB (Sum.inl j₁)) = 0 := by
      intro l₂; simp [emb₁]
    simp only [hz4, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr rfl; intro l₁ _
    simp [emb₁, blockDiagFin, Matrix.kroneckerMap, eA, eB]
  have htr_emb₂ : ∀ (A₁ : Matrix (Fin dA₁) (Fin dA₁) ℂ) (A₂ : Matrix (Fin dA₂) (Fin dA₂) ℂ)
      (B₁ : Matrix (Fin dB₁) (Fin dB₁) ℂ) (B₂ : Matrix (Fin dB₂) (Fin dB₂) ℂ),
      (emb₂ * (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂)).trace = (ρ₂ * (A₂ ⊗ₖ B₂)).trace := by
    intro A₁ A₂ B₁ B₂
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
    have hz1 : ∀ i₁ : Fin dA₁, ∑ j : Fin (dB₁ + dB₂), ∑ q,
        emb₂ (eA (Sum.inl i₁), j) q * (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) q (eA (Sum.inl i₁), j) = 0 := by
      intro i₁; apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro q _; simp [emb₂]
    simp only [hz1, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl; intro i₂ _
    rw [← eB.sum_comp, Fintype.sum_sum_type]
    have hz2 : ∀ j₁ : Fin dB₁, ∑ q,
        emb₂ (eA (Sum.inr i₂), eB (Sum.inl j₁)) q *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) q (eA (Sum.inr i₂), eB (Sum.inl j₁)) = 0 := by
      intro j₁; apply Finset.sum_eq_zero; intro q _; simp [emb₂]
    simp only [hz2, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl; intro j₂ _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← eA.sum_comp, Fintype.sum_sum_type]
    have hz3 : ∀ k₁ : Fin dA₁, ∑ l : Fin (dB₁ + dB₂),
        emb₂ (eA (Sum.inr i₂), eB (Sum.inr j₂)) (eA (Sum.inl k₁), l) *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) (eA (Sum.inl k₁), l) (eA (Sum.inr i₂), eB (Sum.inr j₂)) = 0 := by
      intro k₁; apply Finset.sum_eq_zero; intro l _; simp [emb₂]
    simp only [hz3, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl; intro k₂ _
    rw [← eB.sum_comp, Fintype.sum_sum_type]
    have hz4 : ∀ l₁ : Fin dB₁,
        emb₂ (eA (Sum.inr i₂), eB (Sum.inr j₂)) (eA (Sum.inr k₂), eB (Sum.inl l₁)) *
          (blockDiagFin A₁ A₂ ⊗ₖ blockDiagFin B₁ B₂) (eA (Sum.inr k₂), eB (Sum.inl l₁)) (eA (Sum.inr i₂), eB (Sum.inr j₂)) = 0 := by
      intro l₁; simp [emb₂]
    simp only [hz4, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl; intro l₂ _
    simp [emb₂, blockDiagFin, Matrix.kroneckerMap, eA, eB]
  refine ⟨dA₁ + dA₂, dB₁ + dB₂, Nat.add_pos_left hdA₁ _, Nat.add_pos_left hdB₁ _,
    ρ,
    fun x a => blockDiagFin (M₁ x a) (M₂ x a),
    fun y b => blockDiagFin (N₁ y b) (N₂ y b),
    ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact (hemb₁_psd.smul (by linarith : (0 : ℝ) ≤ 1 - t)).add (hemb₂_psd.smul ht0)
    · have h1 := htr_emb₁ 1 1 1 1
      have h2 := htr_emb₂ 1 1 1 1
      simp only [blockDiagFin_one, Matrix.one_kronecker_one, mul_one] at h1 h2
      simp only [ρ, Matrix.trace_add, Matrix.trace_smul, Complex.real_smul, h1, h2, hρ₁.2, hρ₂.2]
      push_cast; ring
  · intro x
    refine ⟨fun a => blockDiagFin_posSemidef ((hM₁ x).1 a) ((hM₂ x).1 a), ?_⟩
    rw [blockDiagFin_sum, (hM₁ x).2, (hM₂ x).2, blockDiagFin_one]
  · intro y
    refine ⟨fun b => blockDiagFin_posSemidef ((hN₁ y).1 b) ((hN₂ y).1 b), ?_⟩
    rw [blockDiagFin_sum, (hN₁ y).2, (hN₂ y).2, blockDiagFin_one]
  · intro a b x y
    simp only [ρ, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.real_smul, htr_emb₁, htr_emb₂, ← htr₁, ← htr₂]
    push_cast; ring

/-- Any finite uniform average of quantum behaviors is quantum. -/
lemma isQuantum_finset_avg {X A Y B : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (P : ι → Behavior X A Y B) (hP : ∀ i ∈ s, IsQuantum (P i)) :
    IsQuantum (fun a b x y => (1 / (s.card : ℝ)) * ∑ i ∈ s, P i a b x y) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert i s hi ih =>
    by_cases hse : s.Nonempty
    · have hih := ih hse (fun j hj => hP j (Finset.mem_insert_of_mem hj))
      have hPi := hP i (Finset.mem_insert_self i s)
      let t : ℝ := 1 / ((s.card : ℝ) + 1)
      have hsc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hse.card_pos
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hconv := isQuantum_convex_combo ht0 ht1 hih hPi
      convert hconv using 1
      ext a b x y
      rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi]
      push_cast
      have hne1 : (s.card : ℝ) + 1 ≠ 0 := by linarith
      have hne2 : (s.card : ℝ) ≠ 0 := by linarith
      dsimp [t]
      field_simp [hne1, hne2]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hse
      subst hse
      simpa using hP i (Finset.mem_insert_self i ∅)

/-! ### Finite-Dimensional Affine Span Lemma & Collins–Gisin Coordinates -/

/-- If every affine functional `(c₀, λ)` vanishing on `{v i | i : ι}` is identically zero,
then every vector `w : κ → ℝ` is an affine combination of `{v i}`. -/
lemma exists_affine_combo_of_forall_dual_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (v : ι → (κ → ℝ)) (w : κ → ℝ)
    (huniq : ∀ (c₀ : ℝ) (lam : κ → ℝ),
      (∀ i : ι, c₀ + ∑ k : κ, lam k * v i k = 0) → c₀ = 0 ∧ lam = 0) :
    ∃ c : ι → ℝ, (∑ i : ι, c i = 1) ∧ (∀ k : κ, ∑ i : ι, c i * v i k = w k) := by
  let T : (ι → ℝ) →ₗ[ℝ] (ℝ × (κ → ℝ)) :=
    { toFun := fun c => (∑ i : ι, c i, fun k => ∑ i : ι, c i * v i k)
      map_add' := fun c₁ c₂ => by
        ext
        · simp [Finset.sum_add_distrib]
        · simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext
        · simp [Finset.mul_sum]
        · simp [mul_assoc, Finset.mul_sum] }
  have htop : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range T)
    have hQne : Q ≠ ⊥ := by
      intro hbot
      apply hne
      have hsup := hQ.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hsup
    obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
    let projQ : (ℝ × (κ → ℝ)) →ₗ[ℝ] Q :=
      Submodule.projectionOnto Q (LinearMap.range T) hQ.symm
    let B := Module.Basis.ofVectorSpace ℝ Q
    have hq₀_repr : B.repr ⟨q₀, hq₀_mem⟩ ≠ 0 := by
      intro h0
      apply hq₀_ne
      have : (⟨q₀, hq₀_mem⟩ : Q) = 0 := B.repr.injective (by simpa using h0)
      exact congrArg Subtype.val this
    obtain ⟨idx, hidx⟩ : ∃ idx, B.repr ⟨q₀, hq₀_mem⟩ idx ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq₀_repr
      ext idx
      exact hall idx
    let φ : (ℝ × (κ → ℝ)) →ₗ[ℝ] ℝ := (Finsupp.lapply idx).comp (B.repr.toLinearMap.comp projQ)
    have hφ_range : ∀ c : ι → ℝ, φ (T c) = 0 := by
      intro c
      have hproj : projQ (T c) = 0 :=
        Submodule.projectionOnto_apply_right hQ.symm ⟨T c, LinearMap.mem_range_self T c⟩
      simp [φ, hproj]
    have hφ_q₀ : φ q₀ ≠ 0 := by
      have hproj : projQ q₀ = ⟨q₀, hq₀_mem⟩ :=
        Submodule.projectionOnto_apply_left hQ.symm ⟨q₀, hq₀_mem⟩
      simpa [φ, hproj] using hidx
    let c₀ : ℝ := φ (1, 0)
    let lam : κ → ℝ := fun k => φ (0, Pi.single k 1)
    have hφ_eval : ∀ (r : ℝ) (u : κ → ℝ), φ (r, u) = c₀ * r + ∑ k : κ, lam k * u k := by
      intro r u
      have hu : (r, u) = r • ((1 : ℝ), (0 : κ → ℝ)) +
          ∑ k : κ, u k • ((0 : ℝ), Pi.single k (1 : ℝ)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext k
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hu, map_add, map_smul, map_sum]
      simp only [map_smul, smul_eq_mul, c₀, lam]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro k _; ring
    have hvan : ∀ i : ι, c₀ + ∑ k : κ, lam k * v i k = 0 := by
      intro i
      classical
      have hTi : T (Pi.single i 1) = (1, v i) := by
        ext
        · simp [T]
        · simp [T, Pi.single_apply]
      have := hφ_range (Pi.single i 1)
      rw [hTi, hφ_eval, mul_one] at this
      exact this
    obtain ⟨hc₀, hlam⟩ := huniq c₀ lam hvan
    apply hφ_q₀
    rcases q₀ with ⟨r₀, u₀⟩
    rw [hφ_eval, hc₀, hlam]
    simp
  have hmem : ((1 : ℝ), w) ∈ LinearMap.range T := by rw [htop]; trivial
  rcases hmem with ⟨c, hc⟩
  exact ⟨c, congrArg Prod.fst hc, fun k => congrFun (congrArg Prod.snd hc) k⟩

/-- Collins–Gisin coordinate index type on Bob's setting subset `S`. -/
abbrev CGCoord (X A Y B : ℕ) [NeZero A] [NeZero B] (S : Finset (Fin Y)) :=
  (Fin X × {a : Fin A // a ≠ 0}) ⊕
  ((S × {b : Fin B // b ≠ 0}) ⊕
   (Fin X × {a : Fin A // a ≠ 0} × S × {b : Fin B // b ≠ 0}))

/-- Collins–Gisin coordinate vector of a behavior `p` on subset `S`. -/
def cgVec {X A Y B : ℕ} [NeZero A] [NeZero B] {S : Finset (Fin Y)}
    (y_ref : S) (x_ref : Fin X) (p : Behavior X A Y B) : CGCoord X A Y B S → ℝ
  | Sum.inl (x, a) => ∑ b : Fin B, p a.1 b x y_ref.1
  | Sum.inr (Sum.inl (y, b)) => ∑ a : Fin A, p a b.1 x_ref y.1
  | Sum.inr (Sum.inr (x, a, y, b)) => p a.1 b.1 x y.1

/-- Two nonsignalling behaviors with identical Collins–Gisin coordinates on `S` agree on `S`. -/
lemma eq_on_S_of_cgVec_eq {X A Y B : ℕ} [NeZero A] [NeZero B] {S : Finset (Fin Y)}
    (y_ref : S) (x_ref : Fin X) {p₁ p₂ : Behavior X A Y B}
    (h1 : IsNonsignalling p₁) (h2 : IsNonsignalling p₂)
    (hcg : cgVec y_ref x_ref p₁ = cgVec y_ref x_ref p₂) :
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S), p₁ a b x y.1 = p₂ a b x y.1 := by
  have hnz : ∀ (a : Fin A) (ha : a ≠ 0) (b : Fin B) (hb : b ≠ 0) (x : Fin X) (y : S),
      p₁ a b x y.1 = p₂ a b x y.1 := by
    intro a ha b hb x y
    exact congrFun hcg (Sum.inr (Sum.inr (x, ⟨a, ha⟩, y, ⟨b, hb⟩)))
  have hmA : ∀ (a : Fin A) (ha : a ≠ 0) (x : Fin X) (y : S),
      ∑ b : Fin B, p₁ a b x y.1 = ∑ b : Fin B, p₂ a b x y.1 := by
    intro a ha x y
    rw [h1.2.1 a x y.1 y_ref.1, h2.2.1 a x y.1 y_ref.1]
    exact congrFun hcg (Sum.inl (x, ⟨a, ha⟩))
  have hmB : ∀ (b : Fin B) (hb : b ≠ 0) (x : Fin X) (y : S),
      ∑ a : Fin A, p₁ a b x y.1 = ∑ a : Fin A, p₂ a b x y.1 := by
    intro b hb x y
    rw [h1.2.2 b y.1 x x_ref, h2.2.2 b y.1 x x_ref]
    exact congrFun hcg (Sum.inr (Sum.inl (y, ⟨b, hb⟩)))
  have ha_nz_b0 : ∀ (a : Fin A) (ha : a ≠ 0) (x : Fin X) (y : S),
      p₁ a 0 x y.1 = p₂ a 0 x y.1 := by
    intro a ha x y
    have hsum := hmA a ha x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin B)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin B))] at hsum
    have hrest : ∑ b ∈ Finset.univ.erase (0 : Fin B), p₁ a b x y.1 =
        ∑ b ∈ Finset.univ.erase (0 : Fin B), p₂ a b x y.1 := by
      apply Finset.sum_congr rfl; intro b hb
      exact hnz a ha b (Finset.ne_of_mem_erase hb) x y
    linarith
  have ha0_b_nz : ∀ (b : Fin B) (hb : b ≠ 0) (x : Fin X) (y : S),
      p₁ 0 b x y.1 = p₂ 0 b x y.1 := by
    intro b hb x y
    have hsum := hmB b hb x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin A)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin A))] at hsum
    have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin A), p₁ a b x y.1 =
        ∑ a ∈ Finset.univ.erase (0 : Fin A), p₂ a b x y.1 := by
      apply Finset.sum_congr rfl; intro a ha
      exact hnz a (Finset.ne_of_mem_erase ha) b hb x y
    linarith
  intro a b x y
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have htot : ∑ a' : Fin A, ∑ b' : Fin B, p₁ a' b' x y.1 =
          ∑ a' : Fin A, ∑ b' : Fin B, p₂ a' b' x y.1 := by rw [h1.1, h2.1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin A)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin A))] at htot
      have hrestA : ∑ a' ∈ Finset.univ.erase (0 : Fin A), ∑ b' : Fin B, p₁ a' b' x y.1 =
          ∑ a' ∈ Finset.univ.erase (0 : Fin A), ∑ b' : Fin B, p₂ a' b' x y.1 := by
        apply Finset.sum_congr rfl; intro a' ha'
        exact hmA a' (Finset.ne_of_mem_erase ha') x y
      have hrow0 : ∑ b' : Fin B, p₁ 0 b' x y.1 = ∑ b' : Fin B, p₂ 0 b' x y.1 := by linarith
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin B)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin B))] at hrow0
      have hrestB : ∑ b' ∈ Finset.univ.erase (0 : Fin B), p₁ 0 b' x y.1 =
          ∑ b' ∈ Finset.univ.erase (0 : Fin B), p₂ 0 b' x y.1 := by
        apply Finset.sum_congr rfl; intro b' hb'
        exact ha0_b_nz b' (Finset.ne_of_mem_erase hb') x y
      linarith
    · exact ha0_b_nz b hb x y
  · by_cases hb : b = 0
    · subst hb; exact ha_nz_b0 a ha x y
    · exact hnz a ha b hb x y

/-- An additive function on Alice's response strings `Fin X → Fin A`:
$h(f) = c_0 + \sum_x u(x, f(x))$ with $u(x, 0) = 0$. -/
def evalAdditive {X A : ℕ} [NeZero A] (c₀ : ℝ) (u : Fin X → {a : Fin A // a ≠ 0} → ℝ)
    (f : Fin X → Fin A) : ℝ :=
  c₀ + ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0}, if f x = a.1 then u x a else 0

lemma additive_eq_zero_iff {X A : ℕ} [NeZero A] (c₀ : ℝ) (u : Fin X → {a : Fin A // a ≠ 0} → ℝ) :
    (∀ f : Fin X → Fin A, evalAdditive c₀ u f = 0) ↔ (c₀ = 0 ∧ ∀ x a, u x a = 0) := by
  constructor
  · intro hall
    have hc₀ : c₀ = 0 := by
      have h0 := hall (fun _ => 0)
      simp only [evalAdditive] at h0
      have hsum0 : ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0}, (if (0 : Fin A) = a.1 then u x a else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro a _
        simp [Ne.symm a.2]
      linarith
    refine ⟨hc₀, fun x a => ?_⟩
    have h1 := hall (Function.update (fun _ => (0 : Fin A)) x a.1)
    simp only [evalAdditive, hc₀, zero_add] at h1
    rw [Finset.sum_eq_single x] at h1
    · rw [Finset.sum_eq_single a] at h1
      · simpa [Function.update_self] using h1
      · intro a' _ hne
        have : a.1 ≠ a'.1 := fun h => hne (Subtype.ext h.symm)
        simp [Function.update_self, this]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro x' _ hne
      apply Finset.sum_eq_zero; intro a' _
      simp [Function.update_of_ne hne, Ne.symm a'.2]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · rintro ⟨hc₀, hu⟩ f
    simp [evalAdditive, hc₀, hu]

/-- Evaluate a Collins–Gisin affine functional on a deterministic behavior `detBehavior f g`. -/
lemma cg_functional_detBehavior {X A Y B : ℕ} [NeZero A] [NeZero B] {S : Finset (Fin Y)}
    (y_ref : S) (x_ref : Fin X) (c₀ : ℝ) (lam : CGCoord X A Y B S → ℝ)
    (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    c₀ + ∑ k : CGCoord X A Y B S, lam k * cgVec y_ref x_ref (detBehavior f g) k =
      evalAdditive c₀ (fun x a => lam (Sum.inl (x, a))) f +
      ∑ y : S, ∑ b : {b : Fin B // b ≠ 0},
        (if g y.1 = b.1 then
          evalAdditive (lam (Sum.inr (Sum.inl (y, b))))
            (fun x a => lam (Sum.inr (Sum.inr (x, a, y, b)))) f
         else 0) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, cgVec, detBehavior, evalAdditive]
  have h1 : ∀ (x : Fin X) (a : {a : Fin A // a ≠ 0}),
      lam (Sum.inl (x, a)) * ∑ b : Fin B, (if f x = a.1 then (1 : ℝ) else 0) * (if g y_ref.1 = b then 1 else 0) =
      if f x = a.1 then lam (Sum.inl (x, a)) else 0 := by
    intro x a; split_ifs <;> simp
  have h2 : ∀ (y : S) (b : {b : Fin B // b ≠ 0}),
      lam (Sum.inr (Sum.inl (y, b))) * ∑ a : Fin A, (if f x_ref = a then (1 : ℝ) else 0) * (if g y.1 = b.1 then 1 else 0) =
      if g y.1 = b.1 then lam (Sum.inr (Sum.inl (y, b))) else 0 := by
    intro y b; split_ifs <;> simp
  have h3 : ∀ (x : Fin X) (a : {a : Fin A // a ≠ 0}) (y : S) (b : {b : Fin B // b ≠ 0}),
      lam (Sum.inr (Sum.inr (x, a, y, b))) * ((if f x = a.1 then (1 : ℝ) else 0) * (if g y.1 = b.1 then 1 else 0)) =
      if g y.1 = b.1 then (if f x = a.1 then lam (Sum.inr (Sum.inr (x, a, y, b))) else 0) else 0 := by
    intro x a y b; split_ifs <;> simp
  simp_rw [h1, h2, h3]
  have hswap : ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0}, ∑ y : S, ∑ b : {b : Fin B // b ≠ 0},
      (if g y.1 = b.1 then (if f x = a.1 then lam (Sum.inr (Sum.inr (x, a, y, b))) else 0) else 0) =
      ∑ y : S, ∑ b : {b : Fin B // b ≠ 0},
        (if g y.1 = b.1 then ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0},
          (if f x = a.1 then lam (Sum.inr (Sum.inr (x, a, y, b))) else 0) else 0) := by
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    by_cases hgb : g y.1 = b.1 <;> simp [hgb]
  rw [hswap]
  have hcomb : ∀ (y : S) (b : {b : Fin B // b ≠ 0}),
      (if g y.1 = b.1 then lam (Sum.inr (Sum.inl (y, b))) else 0) +
      (if g y.1 = b.1 then ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0},
        (if f x = a.1 then lam (Sum.inr (Sum.inr (x, a, y, b))) else 0) else 0) =
      if g y.1 = b.1 then
        lam (Sum.inr (Sum.inl (y, b))) + ∑ x : Fin X, ∑ a : {a : Fin A // a ≠ 0},
          (if f x = a.1 then lam (Sum.inr (Sum.inr (x, a, y, b))) else 0) else 0 := by
    intro y b; split_ifs <;> simp
  simp_rw [← hcomb, Finset.sum_add_distrib]
  ring

/-- Master Theorem: given an affine Bell functional `F`, a quantum violator `q` with `F q < 0`,
and a nonempty set `Vsat` of `F`-saturating deterministic strategies satisfying the uniqueness
property on every `univ.erase y₀`, there exists a finite-dimensional quantum behavior that is
nonlocal on `univ` and local on `univ.erase y₀` for every `y₀`. -/
lemma exists_sharp_behavior_of_facet {X A Y B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hY : 2 ≤ Y)
    (F : Behavior X A Y B → ℝ)
    (hF_local : ∀ p, IsLocalOn Finset.univ p → 0 ≤ F p)
    (hF_combo : ∀ (t : ℝ) (p₁ p₂ : Behavior X A Y B),
      F (fun a b x y => (1 - t) * p₁ a b x y + t * p₂ a b x y) = (1 - t) * F p₁ + t * F p₂)
    (hF_avg : ∀ (s : Finset ((Fin X → Fin A) × (Fin Y → Fin B))), s.Nonempty →
      F (fun a b x y => (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b x y) =
        (1 / (s.card : ℝ)) * ∑ v ∈ s, F (detBehavior v.1 v.2))
    (q : Behavior X A Y B) (hq : IsQuantum q) (hFq : F q < 0)
    (Vsat : Finset ((Fin X → Fin A) × (Fin Y → Fin B)))
    (hVsat_ne : Vsat.Nonempty)
    (hVsat_zero : ∀ v ∈ Vsat, F (detBehavior v.1 v.2) = 0)
    (hVsat_uniq : ∀ (y₀ : Fin Y)
      (h₀ : ℝ) (u : Fin X → {a : Fin A // a ≠ 0} → ℝ)
      (v₀ : Fin Y → {b : Fin B // b ≠ 0} → ℝ)
      (w : Fin Y → {b : Fin B // b ≠ 0} → Fin X → {a : Fin A // a ≠ 0} → ℝ),
      (∀ b, v₀ y₀ b = 0 ∧ ∀ x a, w y₀ b x a = 0) →
      (∀ s ∈ Vsat,
        evalAdditive h₀ u s.1 +
        ∑ y : Fin Y, ∑ b : {b : Fin B // b ≠ 0},
          (if s.2 y = b.1 then evalAdditive (v₀ y b) (w y b) s.1 else 0) = 0) →
      (∀ f, evalAdditive h₀ u f = 0) ∧
      (∀ y b f, evalAdditive (v₀ y b) (w y b) f = 0)) :
    ∃ p : Behavior X A Y B,
      IsQuantum p ∧ ¬ IsLocalOn Finset.univ p ∧
      ∀ y₀ : Fin Y, IsLocalOn (Finset.univ.erase y₀) p := by
  let p₀ : Behavior X A Y B :=
    fun a b x y => (1 / (Vsat.card : ℝ)) * ∑ v ∈ Vsat, detBehavior v.1 v.2 a b x y
  have hp₀_q : IsQuantum p₀ :=
    isQuantum_finset_avg Vsat hVsat_ne (fun v => detBehavior v.1 v.2)
      (fun v _ => isQuantum_detBehavior v.1 v.2)
  have hFp₀ : F p₀ = 0 := by
    rw [hF_avg Vsat hVsat_ne]
    simp [Finset.sum_eq_zero hVsat_zero]
  have hq_ns : IsNonsignalling q := isNonsignalling_of_isQuantum hq
  -- For each omitted setting y₀, express q on univ.erase y₀ as an affine combo of Vsat
  have haff : ∀ y₀ : Fin Y, ∃ c : Vsat → ℝ,
      (∑ v : Vsat, c v = 1) ∧
      (∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : Finset.univ.erase y₀),
        q a b x y.1 = ∑ v : Vsat, c v * detBehavior v.1.1 v.1.2 a b x y.1) := by
    intro y₀
    let S : Finset (Fin Y) := Finset.univ.erase y₀
    have hS_ne : S.Nonempty := by
      have hcard : S.card = Y - 1 := by simp [S]
      rw [← Finset.card_pos, hcard]; omega
    obtain ⟨y_ref_val, hy_ref⟩ := hS_ne
    let y_ref : S := ⟨y_ref_val, hy_ref⟩
    let x_ref : Fin X := 0
    have hdual : ∀ (c₀ : ℝ) (lam : CGCoord X A Y B S → ℝ),
        (∀ v : Vsat, c₀ + ∑ k : CGCoord X A Y B S,
          lam k * cgVec y_ref x_ref (detBehavior v.1.1 v.1.2) k = 0) →
        c₀ = 0 ∧ lam = 0 := by
      intro c₀ lam hvan
      let u : Fin X → {a : Fin A // a ≠ 0} → ℝ := fun x a => lam (Sum.inl (x, a))
      let v₀ : Fin Y → {b : Fin B // b ≠ 0} → ℝ := fun y b =>
        if hy : y ∈ S then lam (Sum.inr (Sum.inl (⟨y, hy⟩, b))) else 0
      let w : Fin Y → {b : Fin B // b ≠ 0} → Fin X → {a : Fin A // a ≠ 0} → ℝ := fun y b x a =>
        if hy : y ∈ S then lam (Sum.inr (Sum.inr (x, a, ⟨y, hy⟩, b))) else 0
      have hy₀_zero : ∀ b, v₀ y₀ b = 0 ∧ ∀ x a, w y₀ b x a = 0 := by
        intro b
        have hnot : y₀ ∉ S := Finset.notMem_erase y₀ Finset.univ
        simp [v₀, w, hnot]
      have hsat_van : ∀ s ∈ Vsat,
          evalAdditive c₀ u s.1 +
          ∑ y : Fin Y, ∑ b : {b : Fin B // b ≠ 0},
            (if s.2 y = b.1 then evalAdditive (v₀ y b) (w y b) s.1 else 0) = 0 := by
        intro s hs
        have h1 := hvan ⟨s, hs⟩
        rw [cg_functional_detBehavior] at h1
        convert h1 using 2
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact (Finset.sum_attach S (fun y => ∑ b : {b : Fin B // b ≠ 0},
            if s.2 y = b.1 then evalAdditive (v₀ y b) (w y b) s.1 else 0)).symm.trans
            (Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun b _ => by
              simp [v₀, w, y.2])
        · intro y _ hy
          apply Finset.sum_eq_zero; intro b _
          simp [v₀, w, hy, evalAdditive]
      obtain ⟨hh0, hhyb⟩ := hVsat_uniq y₀ c₀ u v₀ w hy₀_zero hsat_van
      have hu_zero := (additive_eq_zero_iff c₀ u).mp hh0
      refine ⟨hu_zero.1, ?_⟩
      funext k
      rcases k with ⟨x, a⟩ | ⟨y, b⟩ | ⟨x, a, y, b⟩
      · exact hu_zero.2 x a
      · have := (additive_eq_zero_iff (v₀ y.1 b) (w y.1 b)).mp (hhyb y.1 b)
        simpa [v₀, y.2] using this.1
      · have := (additive_eq_zero_iff (v₀ y.1 b) (w y.1 b)).mp (hhyb y.1 b)
        simpa [w, y.2] using this.2 x a
    open Classical in
    obtain ⟨c, hc1, hcg⟩ := exists_affine_combo_of_forall_dual_eq_zero
      (fun v : Vsat => cgVec y_ref x_ref (detBehavior v.1.1 v.1.2))
      (cgVec y_ref x_ref q) hdual
    refine ⟨c, hc1, ?_⟩
    let q_aff : Behavior X A Y B := fun a b x y => ∑ v : Vsat, c v * detBehavior v.1.1 v.1.2 a b x y
    have hq_aff_ns : IsNonsignalling q_aff :=
      isNonsignalling_affine_sum c hc1 (fun v => detBehavior v.1.1 v.1.2)
        (fun v => isNonsignalling_detBehavior v.1.1 v.1.2)
    have hcg_eq : cgVec y_ref x_ref q = cgVec y_ref x_ref q_aff := by
      funext k
      rw [← hcg k]
      rcases k with ⟨x, a⟩ | ⟨y, b⟩ | ⟨x, a, y, b⟩
      · simp only [cgVec, q_aff]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.mul_sum]
      · simp only [cgVec, q_aff]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [← Finset.mul_sum]
      · simp [cgVec, q_aff]
    exact eq_on_S_of_cgVec_eq y_ref x_ref hq_ns hq_aff_ns hcg_eq
  choose c hc1 hceq using haff
  -- Choose uniform ε > 0 small enough for all y₀
  let M : Fin Y → ℝ := fun y₀ => (Vsat.card : ℝ) * ∑ v : Vsat, |c y₀ v|
  have hM_nonneg : ∀ y₀, 0 ≤ M y₀ := fun y₀ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let ε : ℝ := 1 / (2 + ∑ y₀ : Fin Y, M y₀)
  have hdenom_pos : 0 < 2 + ∑ y₀ : Fin Y, M y₀ := by
    have : 0 ≤ ∑ y₀ : Fin Y, M y₀ := Finset.sum_nonneg fun y₀ _ => hM_nonneg y₀
    linarith
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    rw [div_le_one hdenom_pos]
    have : 0 ≤ ∑ y₀ : Fin Y, M y₀ := Finset.sum_nonneg fun y₀ _ => hM_nonneg y₀
    linarith
  let p : Behavior X A Y B := fun a b x y => (1 - ε) * p₀ a b x y + ε * q a b x y
  refine ⟨p, isQuantum_convex_combo hε_pos.le hε_le1 hp₀_q hq, ?_, ?_⟩
  · -- Nonlocal on univ: F p = ε * F q < 0
    intro hloc
    have hge := hF_local p hloc
    have hFp : F p = ε * F q := by
      rw [hF_combo ε p₀ q, hFp₀, mul_zero, zero_add]
    have hlt : F p < 0 := by rw [hFp]; exact mul_neg_of_pos_of_neg hε_pos hFq
    linarith
  · -- Local on univ.erase y₀ for every y₀
    intro y₀
    let S := Finset.univ.erase y₀
    have hVcard_pos : (0 : ℝ) < (Vsat.card : ℝ) := Nat.cast_pos.mpr hVsat_ne.card_pos
    let alpha : Vsat → ℝ := fun v => (1 - ε) / (Vsat.card : ℝ) + ε * c y₀ v
    have halpha_nonneg : ∀ v : Vsat, 0 ≤ alpha v := by
      intro v
      have hMy₀ : M y₀ ≤ ∑ y : Fin Y, M y :=
        Finset.single_le_sum (fun y _ => hM_nonneg y) (Finset.mem_univ y₀)
      have hcv : (Vsat.card : ℝ) * |c y₀ v| ≤ M y₀ := by
        dsimp [M]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun u _ => abs_nonneg (c y₀ u)) (Finset.mem_univ v))
          (Nat.cast_nonneg _)
      have hmul : ε * (1 + (Vsat.card : ℝ) * |c y₀ v|) ≤ 1 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, one_mul, div_le_one hdenom_pos]
        linarith
      have h1 : ε * (Vsat.card : ℝ) * |c y₀ v| ≤ 1 - ε := by linarith
      have h2 : ε * |c y₀ v| ≤ (1 - ε) / (Vsat.card : ℝ) := by
        rw [le_div_iff₀ hVcard_pos]; linarith
      have h3 : -|c y₀ v| ≤ c y₀ v := neg_abs_le _
      have h4 : -(ε * |c y₀ v|) ≤ ε * c y₀ v := by nlinarith
      dsimp [alpha]
      linarith
    have halpha_sum : ∑ v : Vsat, alpha v = 1 := by
      simp only [alpha, Finset.sum_add_distrib, ← Finset.mul_sum, hc1 y₀, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp [hVcard_pos.ne']
      ring
    -- Aggregate alpha v by (f, g|_S)
    let w : (Fin X → Fin A) → (S → Fin B) → ℝ := fun f gS =>
      ∑ v : Vsat, if v.1.1 = f ∧ (fun y : S => v.1.2 y.1) = gS then alpha v else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro f gS
      apply Finset.sum_nonneg; intro v _
      split_ifs
      · exact halpha_nonneg v
      · exact le_refl 0
    · calc
        ∑ f : Fin X → Fin A, ∑ gS : S → Fin B, w f gS
          = ∑ v : Vsat, ∑ f : Fin X → Fin A, ∑ gS : S → Fin B,
              (if v.1.1 = f ∧ (fun y : S => v.1.2 y.1) = gS then alpha v else 0) := by
            simp only [w]
            calc
              ∑ f : Fin X → Fin A, ∑ gS : S → Fin B, ∑ v : Vsat,
                  (if v.1.1 = f ∧ (fun y : S => v.1.2 y.1) = gS then alpha v else 0)
                = ∑ f : Fin X → Fin A, ∑ v : Vsat, ∑ gS : S → Fin B,
                    (if v.1.1 = f ∧ (fun y : S => v.1.2 y.1) = gS then alpha v else 0) := by
                  apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = ∑ v : Vsat, ∑ f : Fin X → Fin A, ∑ gS : S → Fin B,
                    (if v.1.1 = f ∧ (fun y : S => v.1.2 y.1) = gS then alpha v else 0) := Finset.sum_comm
        _ = ∑ v : Vsat, alpha v := by
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_eq_single v.1.1]
            · rw [Finset.sum_eq_single (fun y : S => v.1.2 y.1)]
              · simp
              · intro gS _ hgS; simp [Ne.symm hgS]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro f _ hf
              apply Finset.sum_eq_zero; intro gS _; simp [Ne.symm hf]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = 1 := halpha_sum
    · intro a b x y
      have hp_eq : p a b x y.1 = ∑ v : Vsat, alpha v * detBehavior v.1.1 v.1.2 a b x y.1 := by
        simp only [p, p₀, hceq y₀ a b x y, alpha, add_mul, Finset.sum_add_distrib]
        rw [← Finset.sum_attach Vsat (fun v => detBehavior v.1 v.2 a b x y.1)]
        simp only [Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro v _; ring
        · apply Finset.sum_congr rfl; intro v _; ring
      rw [hp_eq]
      symm
      calc
        ∑ f : Fin X → Fin A, ∑ gS : S → Fin B,
            w f gS * (if f x = a then (1 : ℝ) else 0) * (if gS y = b then (1 : ℝ) else 0)
          = ∑ v : Vsat, ∑ f : Fin X → Fin A, ∑ gS : S → Fin B,
              (if v.1.1 = f ∧ (fun y' : S => v.1.2 y'.1) = gS then alpha v else 0) *
                (if f x = a then (1 : ℝ) else 0) * (if gS y = b then (1 : ℝ) else 0) := by
            simp only [w, Finset.sum_mul]
            calc
              ∑ f : Fin X → Fin A, ∑ gS : S → Fin B, ∑ v : Vsat,
                  (if v.1.1 = f ∧ (fun y' : S => v.1.2 y'.1) = gS then alpha v else 0) *
                    (if f x = a then (1 : ℝ) else 0) * (if gS y = b then (1 : ℝ) else 0)
                = ∑ f : Fin X → Fin A, ∑ v : Vsat, ∑ gS : S → Fin B,
                    (if v.1.1 = f ∧ (fun y' : S => v.1.2 y'.1) = gS then alpha v else 0) *
                      (if f x = a then (1 : ℝ) else 0) * (if gS y = b then (1 : ℝ) else 0) := by
                  apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = ∑ v : Vsat, ∑ f : Fin X → Fin A, ∑ gS : S → Fin B,
                    (if v.1.1 = f ∧ (fun y' : S => v.1.2 y'.1) = gS then alpha v else 0) *
                      (if f x = a then (1 : ℝ) else 0) * (if gS y = b then (1 : ℝ) else 0) := Finset.sum_comm
        _ = ∑ v : Vsat, alpha v * detBehavior v.1.1 v.1.2 a b x y.1 := by
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.sum_eq_single v.1.1]
            · rw [Finset.sum_eq_single (fun y' : S => v.1.2 y'.1)]
              · simp [detBehavior]
              · intro gS _ hgS; simp [Ne.symm hgS]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro f _ hf
              apply Finset.sum_eq_zero; intro gS _; simp [Ne.symm hf]
            · intro h; exact absurd (Finset.mem_univ _) h

end Framework

/-! ## Section 2: Universal 2-Qubit Quantum Toolkit -/

section TwoQubit

/-- Maximally entangled 2-qubit state $|\Phi^+\rangle\langle\Phi^+|$ on `Fin 2 × Fin 2`. -/
noncomputable def rhoPhiPlus : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
    (star (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0))

lemma isDensityMatrix_rhoPhiPlus : IsDensityMatrix rhoPhiPlus := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  simp only [rhoPhiPlus, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, star_zero, mul_zero, add_zero, zero_add]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  field_simp [hne]
  linear_combination -hsq

/-- Rank-1 real projector $u u^*$ on $\mathbb{C}^2$. -/
noncomputable def rank1Proj (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (fun i => (u i : ℂ)) (star (fun i => (u i : ℂ)))

lemma rank1Proj_posSemidef (u : Fin 2 → ℝ) : (rank1Proj u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

lemma trace_rhoPhiPlus_kronecker (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    (rhoPhiPlus * (M ⊗ₖ N)).trace =
      (1 / 2 : ℂ) * (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1) := by
  simp only [rhoPhiPlus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.kroneckerMap, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [ite_true, ite_false, zero_ne_one, one_ne_zero, star_zero, mul_zero, zero_mul,
    add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    push_cast
    field_simp [hne]
    linear_combination -hsq
  calc
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (M 0 0 * N 0 0) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (M 1 0 * N 1 0) +
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (M 0 1 * N 0 1) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (M 1 1 * N 1 1))
      = (1 / 2 : ℂ) * (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1) := by
        rw [hhalf]; ring

/-- Projectors for $Z$, $X$, and $(Z \pm X)/\sqrt{2}$ on $\mathbb{C}^2$. -/
noncomputable def PZ0 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![1, 0]
noncomputable def PZ1 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![0, 1]
noncomputable def PX0 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
noncomputable def PX1 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

noncomputable def c8 : ℝ := Real.sqrt ((2 + Real.sqrt 2) / 4)
noncomputable def s8 : ℝ := Real.sqrt ((2 - Real.sqrt 2) / 4)

noncomputable def QPlus0 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![c8, s8]
noncomputable def QPlus1 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![-s8, c8]
noncomputable def QMinus0 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![c8, -s8]
noncomputable def QMinus1 : Matrix (Fin 2) (Fin 2) ℂ := rank1Proj ![s8, c8]

lemma c8_sq_add_s8_sq : c8 ^ 2 + s8 ^ 2 = 1 := by
  have h1 : (0 : ℝ) ≤ (2 + Real.sqrt 2) / 4 := by positivity
  have h2 : (0 : ℝ) ≤ (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  simp only [c8, s8, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

lemma c8_sq_sub_s8_sq : c8 ^ 2 - s8 ^ 2 = Real.sqrt 2 / 2 := by
  have h1 : (0 : ℝ) ≤ (2 + Real.sqrt 2) / 4 := by positivity
  have h2 : (0 : ℝ) ≤ (2 - Real.sqrt 2) / 4 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  simp only [c8, s8, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

lemma two_mul_c8_s8 : 2 * c8 * s8 = Real.sqrt 2 / 2 := by
  have h1 : (0 : ℝ) ≤ (2 + Real.sqrt 2) / 4 := by positivity
  have hmul : c8 * s8 = Real.sqrt 2 / 4 := by
    rw [c8, s8, ← Real.sqrt_mul h1]
    have : (2 + Real.sqrt 2) / 4 * ((2 - Real.sqrt 2) / 4) = 2 / 16 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [this, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
  linarith

lemma PZ_add : PZ0 + PZ1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PZ0, PZ1, rank1Proj, Matrix.vecMulVec_apply]

lemma PX_add : PX0 + PX1 = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PX0, PX1, rank1Proj, Matrix.vecMulVec_apply]
  · field_simp [hne]; linear_combination -hsq
  · field_simp [hne]; linear_combination -hsq

lemma QPlus_add : QPlus0 + QPlus1 = 1 := by
  have h1 : (c8 : ℂ) ^ 2 + (s8 : ℂ) ^ 2 = 1 := by exact_mod_cast c8_sq_add_s8_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QPlus0, QPlus1, rank1Proj, Matrix.vecMulVec_apply] <;>
    (first | linear_combination h1 | ring)

lemma QMinus_add : QMinus0 + QMinus1 = 1 := by
  have h1 : (c8 : ℂ) ^ 2 + (s8 : ℂ) ^ 2 = 1 := by exact_mod_cast c8_sq_add_s8_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QMinus0, QMinus1, rank1Proj, Matrix.vecMulVec_apply] <;>
    (first | linear_combination h1 | ring)

/-- Embed a 2-outcome qubit POVM `(E₀, E₁)` into a `Fin O`-outcome POVM (`2 ≤ O`). -/
def embedPOVM2 {O : ℕ} (E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ) : Fin O → Matrix (Fin 2) (Fin 2) ℂ :=
  fun o => if o.val = 0 then E₀ else if o.val = 1 then E₁ else 0

lemma isPOVM_embedPOVM2 {O : ℕ} (hO : 2 ≤ O) {E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : E₀.PosSemidef) (h1 : E₁.PosSemidef) (hadd : E₀ + E₁ = 1) :
    IsPOVM (embedPOVM2 (O := O) E₀ E₁) := by
  refine ⟨fun o => ?_, ?_⟩
  · dsimp only [embedPOVM2]
    split_ifs
    · exact h0
    · exact h1
    · exact Matrix.PosSemidef.zero
  · let o0 : Fin O := ⟨0, by omega⟩
    let o1 : Fin O := ⟨1, by omega⟩
    have h01 : o0 ≠ o1 := by intro h; have := congrArg Fin.val h; simp [o0, o1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ o1⟩)]
    have hrest : ∑ o ∈ (Finset.univ.erase o0).erase o1, embedPOVM2 (O := O) E₀ E₁ o = 0 := by
      apply Finset.sum_eq_zero; intro o ho
      have hne1 : o ≠ o1 := Finset.ne_of_mem_erase ho
      have hne0 : o ≠ o0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ho)
      have hv0 : o.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : o.val ≠ 1 := fun h => hne1 (Fin.ext h)
      simp [embedPOVM2, hv0, hv1]
    rw [hrest, add_zero]
    simp [embedPOVM2, o0, o1, hadd]

/-- Real-valued trace formula for two real rank-1 projectors against `rhoPhiPlus`. -/
lemma trace_rhoPhiPlus_rank1 (u v : Fin 2 → ℝ) :
    (rhoPhiPlus * (rank1Proj u ⊗ₖ rank1Proj v)).trace =
      (((1 / 2 : ℝ) * (u 0 * v 0 + u 1 * v 1) ^ 2 : ℝ) : ℂ) := by
  rw [trace_rhoPhiPlus_kronecker]
  simp only [rank1Proj, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

lemma trace_rhoPhiPlus_one_rank1 (v : Fin 2 → ℝ) :
    (rhoPhiPlus * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ rank1Proj v)).trace =
      (((1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) := by
  rw [trace_rhoPhiPlus_kronecker]
  simp only [rank1Proj, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, one_mul, add_zero]
  push_cast; ring

lemma trace_rhoPhiPlus_rank1_one (u : Fin 2 → ℝ) :
    (rhoPhiPlus * (rank1Proj u ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace =
      (((1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) : ℝ) : ℂ) := by
  rw [trace_rhoPhiPlus_kronecker]
  simp only [rank1Proj, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, mul_one, add_zero]
  push_cast; ring

/-- Real behavior induced by `rhoPhiPlus` and local 2-qubit POVMs `M`, `N`. -/
noncomputable def twoQubitBehavior {X A Y B : ℕ}
    (M : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ)
    (N : Fin Y → Fin B → Matrix (Fin 2) (Fin 2) ℂ) : Behavior X A Y B :=
  fun a b x y => ((rhoPhiPlus * (M x a ⊗ₖ N y b)).trace).re

lemma isQuantum_twoQubitBehavior {X A Y B : ℕ}
    (M : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ)
    (N : Fin Y → Fin B → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ x, IsPOVM (M x)) (hN : ∀ y, IsPOVM (N y))
    (hreal : ∀ a b x y, ((rhoPhiPlus * (M x a ⊗ₖ N y b)).trace).im = 0) :
    IsQuantum (twoQubitBehavior M N) := by
  refine ⟨2, 2, by norm_num, by norm_num, rhoPhiPlus, M, N, isDensityMatrix_rhoPhiPlus, hM, hN, ?_⟩
  intro a b x y
  apply Complex.ext
  · simp [twoQubitBehavior]
  · simp [twoQubitBehavior, hreal a b x y]

/-- Helper: trace of `rhoPhiPlus * (M ⊗ₖ N)` is real whenever `M, N` are real-entry matrices. -/
lemma trace_im_zero_of_real {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, (M i j).im = 0) (hN : ∀ i j, (N i j).im = 0) :
    ((rhoPhiPlus * (M ⊗ₖ N)).trace).im = 0 := by
  rw [trace_rhoPhiPlus_kronecker]
  simp [Complex.mul_im, Complex.add_im, hM, hN]

lemma rank1Proj_im_zero (u : Fin 2 → ℝ) (i j : Fin 2) : (rank1Proj u i j).im = 0 := by
  simp [rank1Proj, Matrix.vecMulVec_apply]

lemma one_im_zero (i j : Fin 2) : ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).im = 0 := by
  simp [Matrix.one_apply]; split_ifs <;> simp

lemma zero_im_zero (i j : Fin 2) : ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j).im = 0 := by
  simp

end TwoQubit

/-! ## Section 3: Case $X \ge 3$, $A \ge 2$, $B \ge 2$ (Coordinate-Line + Singleton Partition) -/

section CaseGe3

/-- Coordinate line $L_i = \{f : f(i - 1) = 1 \land \forall j \notin \{i - 1, i\}, f(j) = 0\}$. -/
def inLine {X A : ℕ} [NeZero X] [NeZero A] (hA : 2 ≤ A) (i : Fin X) (f : Fin X → Fin A) : Prop :=
  f (i - 1) = ⟨1, by omega⟩ ∧ ∀ j : Fin X, j ≠ i - 1 → j ≠ i → f j = 0

instance {X A : ℕ} [NeZero X] [NeZero A] (hA : 2 ≤ A) (i : Fin X) (f : Fin X → Fin A) :
    Decidable (inLine hA i f) := by
  unfold inLine; infer_instance

lemma fin_sub_one_ne {X : ℕ} [NeZero X] (hX : 3 ≤ X) (k : Fin X) : k - 1 ≠ k := by
  intro hk
  have h1 : (1 : Fin X) = 0 := by
    have := congrArg (fun z => k - z) hk
    simpa [sub_sub_cancel] using this
  have hv := congrArg Fin.val h1
  simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < X)] at hv
  omega

lemma fin_sub_two_ne {X : ℕ} [NeZero X] (hX : 3 ≤ X) (k : Fin X) : k - 1 - 1 ≠ k := by
  intro hk
  have h2 : (1 : Fin X) + 1 = 0 := by
    have := congrArg (fun z => k - z) hk
    have hring : k - (k - 1 - 1) = (1 : Fin X) + 1 := by abel
    rw [hring, sub_self] at this
    exact this
  have hv := congrArg Fin.val h2
  simp only [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < X),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < X)] at hv
  omega

/-- For $X \ge 3$, the $X$ coordinate lines $L_i$ are pairwise disjoint. -/
lemma inLine_disjoint {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A)
    {i j : Fin X} (hij : i ≠ j) {f : Fin X → Fin A}
    (hi : inLine hA i f) (hj : inLine hA j f) : False := by
  have h1ne0 : (⟨1, by omega⟩ : Fin A) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
  by_cases hji : j = i - 1
  · subst hji
    have h1 := hj.1
    have h0 := hi.2 (i - 1 - 1) (fin_sub_one_ne hX (i - 1)) (fin_sub_two_ne hX i)
    rw [h1] at h0
    exact h1ne0 h0
  · have h1 := hi.1
    have hne1 : i - 1 ≠ j - 1 := fun h => hij (by
      have := congrArg (· + 1) h; simpa using this)
    have h0 := hj.2 (i - 1) hne1 (Ne.symm hji)
    rw [h1] at h0
    exact h1ne0 h0

/-- The partition $\mathcal{C}$ of $\Omega = (\mathrm{Fin}\,X \to \mathrm{Fin}\,A)$ into $X$ lines
and $A^X - A X$ uncovered singletons. -/
abbrev Cell (X A : ℕ) [NeZero X] [NeZero A] (hA : 2 ≤ A) :=
  Fin X ⊕ {f : Fin X → Fin A // ∀ i : Fin X, ¬ inLine hA i f}

/-- Cardinality of `Cell X A` equals `settingBound X A = A^X - X*(A - 1)`. -/
lemma card_cell {X A : ℕ} [NeZero X] [NeZero A] (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Fintype.card (Cell X A hA) = settingBound X A := by
  let lineSet (i : Fin X) : Finset (Fin X → Fin A) := Finset.univ.filter (inLine hA i)
  have hline_card : ∀ i : Fin X, (lineSet i).card = A := by
    intro i
    let phi : Fin A → (Fin X → Fin A) := fun a j =>
      if j = i then a else if j = i - 1 then ⟨1, by omega⟩ else 0
    have hsub_ne : i - 1 ≠ i := fin_sub_one_ne hX i
    have hbij : Finset.image phi Finset.univ = lineSet i := by
      ext f
      simp only [Finset.mem_image, Finset.mem_univ, true_and, lineSet, Finset.mem_filter]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨?_, fun j hj1 hj2 => ?_⟩
        · simp [phi, hsub_ne]
        · simp [phi, hj1, hj2]
      · intro hf
        refine ⟨f i, ?_⟩
        funext j
        dsimp only [phi]
        split_ifs with h1 h2
        · subst h1; rfl
        · subst h2; exact hf.1.symm
        · exact (hf.2 j h2 h1).symm
    have hinj : Function.Injective phi := by
      intro a₁ a₂ h
      have := congrFun h i
      simpa [phi] using this
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let unionLines : Finset (Fin X → Fin A) := Finset.univ.biUnion lineSet
  have hunion_card : unionLines.card = X * A := by
    rw [Finset.card_biUnion]
    · simp [hline_card]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hfi hfj
      simp only [lineSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfi hfj
      exact inLine_disjoint hX hA hij hfi hfj
  have huncov_card : Fintype.card {f : Fin X → Fin A // ∀ i : Fin X, ¬ inLine hA i f} =
      A ^ X - X * A := by
    have hfilt : (Finset.univ.filter (fun f : Fin X → Fin A => ∀ i : Fin X, ¬ inLine hA i f)) =
        Finset.univ \ unionLines := by
      ext f
      simp [unionLines, lineSet]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hunion_card]
  have hle : X * A ≤ A ^ X := by
    rw [← hunion_card]
    calc
      unionLines.card ≤ (Finset.univ : Finset (Fin X → Fin A)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = A ^ X := by simp
  rw [Fintype.card_sum, Fintype.card_fin, huncov_card, settingBound]
  have hXA : X * (A - 1) + X = X * A := by
    have : A = (A - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  omega

/-- Fixed coordinate set $J_C$ for cell $C$. -/
def cellFixed {X A : ℕ} [NeZero X] [NeZero A] {hA : 2 ≤ A} : Cell X A hA → Finset (Fin X)
  | Sum.inl i => Finset.univ.erase i
  | Sum.inr _ => Finset.univ

/-- Prescribed value $c_j$ at coordinate $j$ for cell $C$. -/
def cellVal {X A : ℕ} [NeZero X] [NeZero A] {hA : 2 ≤ A} : Cell X A hA → Fin X → Fin A
  | Sum.inl i, j => if j = i - 1 then ⟨1, by omega⟩ else 0
  | Sum.inr f, j => f.1 j

/-- Cell membership predicate $f \in C$. -/
def inCell {X A : ℕ} [NeZero X] [NeZero A] {hA : 2 ≤ A} (C : Cell X A hA) (f : Fin X → Fin A) : Prop :=
  ∀ j ∈ cellFixed C, f j = cellVal C j

/-- Additive function $\ell_C(f) = \sum_{j \in J_C} \mathbf{1}_{f(j) \ne c_j} - 1$. -/
def ellCell {X A : ℕ} [NeZero X] [NeZero A] {hA : 2 ≤ A} (C : Cell X A hA) (f : Fin X → Fin A) : ℝ :=
  (∑ j ∈ cellFixed C, if f j ≠ cellVal C j then (1 : ℝ) else 0) - 1

/-- Observable Bell functional $F_{\mathrm{ge3}}(p)$ for $X \ge 3$. -/
def F_ge3 {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (p : Behavior X A (settingBound X A) B) : ℝ :=
  1 + ∑ y : Fin (settingBound X A), ∑ b : {b : Fin B // b ≠ 0},
    (((cellFixed (e y)).card - 1 : ℝ) * (∑ a : Fin A, p a b.1 0 y) -
      ∑ j ∈ cellFixed (e y), p (cellVal (e y) j) b.1 j y)

lemma F_ge3_detBehavior {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (f : Fin X → Fin A) (g : Fin (settingBound X A) → Fin B) :
    F_ge3 hA e (detBehavior f g) =
      1 + ∑ y : Fin (settingBound X A), if g y ≠ 0 then ellCell (e y) f else 0 := by
  unfold F_ge3 ellCell detBehavior
  congr 1
  apply Finset.sum_congr rfl; intro y _
  have hterm : ∀ b : {b : Fin B // b ≠ 0},
      (((cellFixed (e y)).card - 1 : ℝ) *
          (∑ a : Fin A, (if f 0 = a then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)) -
        ∑ j ∈ cellFixed (e y),
          (if f j = cellVal (e y) j then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)) =
      if g y = b.1 then ((∑ j ∈ cellFixed (e y), if f j ≠ cellVal (e y) j then (1 : ℝ) else 0) - 1) else 0 := by
    intro b
    by_cases hgb : g y = b.1
    · simp only [hgb, ↓reduceIte, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
      have hcard : ((cellFixed (e y)).card : ℝ) =
          ∑ j ∈ cellFixed (e y), ((if f j = cellVal (e y) j then (1 : ℝ) else 0) +
            (if f j ≠ cellVal (e y) j then (1 : ℝ) else 0)) := by
        have : ∀ j ∈ cellFixed (e y),
            (if f j = cellVal (e y) j then (1 : ℝ) else 0) +
            (if f j ≠ cellVal (e y) j then (1 : ℝ) else 0) = 1 := by
          intro j _; by_cases h : f j = cellVal (e y) j <;> simp [h]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib] at hcard
      linarith
    · simp [hgb]
  simp_rw [hterm]
  by_cases hg0 : g y = 0
  · simp [hg0]
    apply Finset.sum_eq_zero; intro b _; simp [Ne.symm b.2]
  · simp only [hg0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨g y, hg0⟩]
    · simp
    · intro b _ hne
      have : g y ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma F_ge3_det_nonneg {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (f : Fin X → Fin A) (g : Fin (settingBound X A) → Fin B) :
    0 ≤ F_ge3 hA e (detBehavior f g) := by
  rw [F_ge3_detBehavior]
  -- Every f belongs to a unique cell C_f; ellCell C f = -1 iff f ∈ C, else ≥ 0.
  have hcell_ge : ∀ C : Cell X A hA, -1 ≤ ellCell C f := by
    intro C; unfold ellCell
    have : 0 ≤ ∑ j ∈ cellFixed C, if f j ≠ cellVal C j then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  have hcell_neg : ∀ C : Cell X A hA, ellCell C f < 0 → inCell C f := by
    intro C hlt j hj
    by_contra hne
    have h1 : (1 : ℝ) ≤ ∑ j' ∈ cellFixed C, if f j' ≠ cellVal C j' then (1 : ℝ) else 0 := by
      calc (1 : ℝ) = (if f j ≠ cellVal C j then (1 : ℝ) else 0) := by simp [hne]
        _ ≤ _ := Finset.single_le_sum (f := fun j' => if f j' ≠ cellVal C j' then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hj
    unfold ellCell at hlt; linarith
  have huniq_cell : ∀ C₁ C₂ : Cell X A hA, inCell C₁ f → inCell C₂ f → C₁ = C₂ := by
    intro C₁ C₂ h1 h2
    have hsub_ne : ∀ i : Fin X, i - 1 ≠ i := fin_sub_one_ne hX
    have hinL : ∀ i : Fin X, inCell (Sum.inl i : Cell X A hA) f → inLine hA i f := by
      intro i hi
      refine ⟨?_, fun j hj1 hj2 => ?_⟩
      · have := hi (i - 1) (Finset.mem_erase.mpr ⟨hsub_ne i, Finset.mem_univ _⟩)
        simpa [cellVal] using this
      · have := hi j (Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩)
        simpa [cellVal, hj1] using this
    rcases C₁ with i₁ | f₁ <;> rcases C₂ with i₂ | f₂
    · by_contra hne
      exact inLine_disjoint hX hA (fun h => hne (congrArg Sum.inl h)) (hinL i₁ h1) (hinL i₂ h2)
    · have hf : f = f₂.1 := funext fun j => h2 j (Finset.mem_univ j)
      subst hf
      exact absurd (hinL i₁ h1) (f₂.2 i₁)
    · have hf : f = f₁.1 := funext fun j => h1 j (Finset.mem_univ j)
      subst hf
      exact absurd (hinL i₂ h2) (f₁.2 i₂)
    · congr 1; apply Subtype.ext; funext j
      have h1j := h1 j (Finset.mem_univ j)
      have h2j := h2 j (Finset.mem_univ j)
      dsimp only [cellVal] at h1j h2j
      exact h1j.symm.trans h2j
  -- Pick the unique cell C_f containing f
  have hex_cell : ∃ C : Cell X A hA, inCell C f := by
    by_cases h : ∃ i : Fin X, inLine hA i f
    · rcases h with ⟨i, hi⟩
      refine ⟨Sum.inl i, fun j hj => ?_⟩
      have hjne : j ≠ i := Finset.ne_of_mem_erase hj
      dsimp only [cellVal]
      split_ifs with hj1
      · subst hj1; exact hi.1
      · exact hi.2 j hj1 hjne
    · push Not at h
      exact ⟨Sum.inr ⟨f, h⟩, fun j _ => rfl⟩
  rcases hex_cell with ⟨Cf, hCf⟩
  let yf : Fin (settingBound X A) := e.symm Cf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yf)]
  have hrest : 0 ≤ ∑ y ∈ Finset.univ.erase yf, if g y ≠ 0 then ellCell (e y) f else 0 := by
    apply Finset.sum_nonneg; intro y hy
    split_ifs
    · by_contra hlt
      push Not at hlt
      have hin : inCell (e y) f := hcell_neg (e y) hlt
      have heq : e y = Cf := huniq_cell (e y) Cf hin hCf
      exact Finset.ne_of_mem_erase hy (by dsimp only [yf]; rw [← heq]; simp)
    · exact le_refl 0
  have hyf : -1 ≤ if g yf ≠ 0 then ellCell (e yf) f else 0 := by
    split_ifs
    · exact hcell_ge (e yf)
    · norm_num
  linarith

lemma F_ge3_combo {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA) (t : ℝ)
    (p₁ p₂ : Behavior X A (settingBound X A) B) :
    F_ge3 hA e (fun a b x y => (1 - t) * p₁ a b x y + t * p₂ a b x y) =
      (1 - t) * F_ge3 hA e p₁ + t * F_ge3 hA e p₂ := by
  unfold F_ge3
  have hterm : ∀ y (b : {b : Fin B // b ≠ 0}),
      (((cellFixed (e y)).card - 1 : ℝ) *
          (∑ a : Fin A, ((1 - t) * p₁ a b.1 0 y + t * p₂ a b.1 0 y)) -
        ∑ j ∈ cellFixed (e y), ((1 - t) * p₁ (cellVal (e y) j) b.1 j y +
          t * p₂ (cellVal (e y) j) b.1 j y)) =
      (1 - t) * (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, p₁ a b.1 0 y -
          ∑ j ∈ cellFixed (e y), p₁ (cellVal (e y) j) b.1 j y) +
      t * (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, p₂ a b.1 0 y -
          ∑ j ∈ cellFixed (e y), p₂ (cellVal (e y) j) b.1 j y) := by
    intro y b
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma F_ge3_local_nonneg {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hX : 3 ≤ X) (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (p : Behavior X A (settingBound X A) B) (hloc : IsLocalOn Finset.univ p) :
    0 ≤ F_ge3 hA e p := by
  rcases hloc with ⟨w, hw0, hw1, hwp⟩
  let U : Finset (Fin (settingBound X A)) := Finset.univ
  let toFull (g : U → Fin B) : Fin (settingBound X A) → Fin B := fun y => g ⟨y, Finset.mem_univ y⟩
  have hpeq : ∀ a b x y, p a b x y = ∑ f : Fin X → Fin A, ∑ g : U → Fin B,
      w f g * detBehavior f (toFull g) a b x y := by
    intro a b x y
    have := hwp a b x ⟨y, Finset.mem_univ y⟩
    simpa [detBehavior, toFull, mul_assoc] using this
  have hF_lin : F_ge3 hA e p = ∑ f : Fin X → Fin A, ∑ g : U → Fin B,
      w f g * F_ge3 hA e (detBehavior f (toFull g)) := by
    unfold F_ge3
    simp_rw [hpeq]
    have h1 : (1 : ℝ) = ∑ f : Fin X → Fin A, ∑ g : U → Fin B, w f g * 1 := by
      simp only [mul_one]; exact hw1.symm
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← h1]
    congr 1
    calc
      ∑ y, ∑ b : {b : Fin B // b ≠ 0},
          (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y -
            ∑ j ∈ cellFixed (e y), ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) (cellVal (e y) j) b.1 j y)
        = ∑ y, ∑ b : {b : Fin B // b ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g *
            (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y -
              ∑ j ∈ cellFixed (e y), detBehavior f (toFull g) (cellVal (e y) j) b.1 j y) := by
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro b _
          have hA1 : (∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y) =
              ∑ f, ∑ g : U → Fin B, w f g * ∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y := by
            calc
              ∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y
                = ∑ f, ∑ a : Fin A, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y := Finset.sum_comm
              _ = ∑ f, ∑ g : U → Fin B, ∑ a : Fin A, w f g * detBehavior f (toFull g) a b.1 0 y := by
                apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = _ := by
                apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
                rw [← Finset.mul_sum]
          have hJ1 : (∑ j ∈ cellFixed (e y), ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) (cellVal (e y) j) b.1 j y) =
              ∑ f, ∑ g : U → Fin B, w f g * ∑ j ∈ cellFixed (e y), detBehavior f (toFull g) (cellVal (e y) j) b.1 j y := by
            calc
              ∑ j ∈ cellFixed (e y), ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) (cellVal (e y) j) b.1 j y
                = ∑ f, ∑ j ∈ cellFixed (e y), ∑ g : U → Fin B, w f g * detBehavior f (toFull g) (cellVal (e y) j) b.1 j y := Finset.sum_comm
              _ = ∑ f, ∑ g : U → Fin B, ∑ j ∈ cellFixed (e y), w f g * detBehavior f (toFull g) (cellVal (e y) j) b.1 j y := by
                apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = _ := by
                apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
                rw [← Finset.mul_sum]
          rw [hA1, hJ1, Finset.mul_sum]
          simp only [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro g _; ring
      _ = ∑ y, ∑ f, ∑ b : {b : Fin B // b ≠ 0}, ∑ g : U → Fin B, w f g * _ := by
          apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
      _ = ∑ f, ∑ y, ∑ b : {b : Fin B // b ≠ 0}, ∑ g : U → Fin B, w f g * _ := Finset.sum_comm
      _ = ∑ f, ∑ y, ∑ g : U → Fin B, ∑ b : {b : Fin B // b ≠ 0}, w f g * _ := by
          apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
      _ = ∑ f, ∑ g : U → Fin B, ∑ y, ∑ b : {b : Fin B // b ≠ 0}, w f g * _ := by
          apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
          simp only [← Finset.mul_sum]
  rw [hF_lin]
  exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
    mul_nonneg (hw0 f g) (F_ge3_det_nonneg hX hA e f (toFull g))

lemma F_ge3_avg {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (s : Finset ((Fin X → Fin A) × (Fin (settingBound X A) → Fin B))) (hs : s.Nonempty) :
    F_ge3 hA e (fun a b x y => (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b x y) =
      (1 / (s.card : ℝ)) * ∑ v ∈ s, F_ge3 hA e (detBehavior v.1 v.2) := by
  have hsc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold F_ge3
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
  have h1 : (1 / (s.card : ℝ)) * (s.card : ℝ) = 1 := by field_simp [hsc]
  rw [h1]
  congr 1
  rw [Finset.mul_sum]
  calc
    ∑ y, ∑ b : {b : Fin B // b ≠ 0},
        (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b.1 0 y -
          ∑ j ∈ cellFixed (e y), (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 (cellVal (e y) j) b.1 j y)
      = ∑ y, ∑ b : {b : Fin B // b ≠ 0}, ∑ v ∈ s, (1 / (s.card : ℝ)) *
          (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y -
            ∑ j ∈ cellFixed (e y), detBehavior v.1 v.2 (cellVal (e y) j) b.1 j y) := by
        apply Finset.sum_congr rfl; intro y _
        apply Finset.sum_congr rfl; intro b _
        simp only [← Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := cellFixed (e y)) (t := s)]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
    _ = ∑ y, ∑ v ∈ s, ∑ b : {b : Fin B // b ≠ 0}, (1 / (s.card : ℝ)) *
          (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y -
            ∑ j ∈ cellFixed (e y), detBehavior v.1 v.2 (cellVal (e y) j) b.1 j y) := by
        apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
    _ = ∑ v ∈ s, ∑ y, ∑ b : {b : Fin B // b ≠ 0}, (1 / (s.card : ℝ)) *
          (((cellFixed (e y)).card - 1 : ℝ) * ∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y -
            ∑ j ∈ cellFixed (e y), detBehavior v.1 v.2 (cellVal (e y) j) b.1 j y) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro v _
        simp only [← Finset.mul_sum]

/-- Key uniqueness lemma for $X \ge 3$ (Zambrini Cruzeiro & Gisin, Sections 7.3–7.4 & 9). -/
lemma uniqueness_ge3 {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (e : Fin (settingBound X A) ≃ Cell X A hA)
    (y₀ : Fin (settingBound X A))
    (h₀ : ℝ) (u : Fin X → {a : Fin A // a ≠ 0} → ℝ)
    (v₀ : Fin (settingBound X A) → {b : Fin B // b ≠ 0} → ℝ)
    (w : Fin (settingBound X A) → {b : Fin B // b ≠ 0} → Fin X → {a : Fin A // a ≠ 0} → ℝ)
    (hy₀_zero : ∀ b, v₀ y₀ b = 0 ∧ ∀ x a, w y₀ b x a = 0)
    (hsat : ∀ s : (Fin X → Fin A) × (Fin (settingBound X A) → Fin B),
      F_ge3 hA e (detBehavior s.1 s.2) = 0 →
      evalAdditive h₀ u s.1 +
      ∑ y : Fin (settingBound X A), ∑ b : {b : Fin B // b ≠ 0},
        (if s.2 y = b.1 then evalAdditive (v₀ y b) (w y b) s.1 else 0) = 0) :
    (∀ f, evalAdditive h₀ u f = 0) ∧
    (∀ y b f, evalAdditive (v₀ y b) (w y b) f = 0) := by
  let b1 : Fin B := ⟨1, by omega⟩
  have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
  -- Helper: canonical saturating Bob response for a given f: 1 on unique cell C_f, 0 elsewhere
  have hex_unique_cell : ∀ f : Fin X → Fin A, ∃! y : Fin (settingBound X A), inCell (e y) f := by
    intro f
    have hsub_ne : ∀ i : Fin X, i - 1 ≠ i := fin_sub_one_ne hX
    have hinL : ∀ i : Fin X, inCell (Sum.inl i : Cell X A hA) f → inLine hA i f := by
      intro i hi
      refine ⟨?_, fun j hj1 hj2 => ?_⟩
      · have := hi (i - 1) (Finset.mem_erase.mpr ⟨hsub_ne i, Finset.mem_univ _⟩)
        simpa [cellVal] using this
      · have := hi j (Finset.mem_erase.mpr ⟨hj2, Finset.mem_univ _⟩)
        simpa [cellVal, hj1] using this
    have hex : ∃ C : Cell X A hA, inCell C f := by
      by_cases h : ∃ i : Fin X, inLine hA i f
      · rcases h with ⟨i, hi⟩
        refine ⟨Sum.inl i, fun j hj => ?_⟩
        have hjne : j ≠ i := Finset.ne_of_mem_erase hj
        dsimp only [cellVal]; split_ifs with hj1
        · subst hj1; exact hi.1
        · exact hi.2 j hj1 hjne
      · push Not at h
        exact ⟨Sum.inr ⟨f, h⟩, fun j _ => rfl⟩
    rcases hex with ⟨Cf, hCf⟩
    refine ⟨e.symm Cf, by simpa using hCf, fun y hy => ?_⟩
    dsimp only at hy
    apply e.injective; rw [e.apply_symm_apply]
    rcases h1 : e y with i₁ | f₁ <;> rcases h2 : Cf with i₂ | f₂
    · by_contra hne
      rw [h1] at hy; rw [h2] at hCf
      exact inLine_disjoint hX hA (fun h => hne (congrArg Sum.inl h)) (hinL i₁ hy) (hinL i₂ hCf)
    · rw [h1] at hy; rw [h2] at hCf
      have hf : f = f₂.1 := funext fun j => hCf j (Finset.mem_univ j)
      subst hf; exact absurd (hinL i₁ hy) (f₂.2 i₁)
    · rw [h1] at hy; rw [h2] at hCf
      have hf : f = f₁.1 := funext fun j => hy j (Finset.mem_univ j)
      subst hf; exact absurd (hinL i₂ hCf) (f₁.2 i₂)
    · rw [h1] at hy; rw [h2] at hCf
      congr 1; apply Subtype.ext; funext j
      have h1j := hy j (Finset.mem_univ j)
      have h2j := hCf j (Finset.mem_univ j)
      dsimp only [cellVal] at h1j h2j
      exact h1j.symm.trans h2j
  have hell_inCell : ∀ (C : Cell X A hA) (f : Fin X → Fin A), inCell C f → ellCell C f = -1 := by
    intro C f hC; unfold ellCell
    have : ∑ j ∈ cellFixed C, (if f j ≠ cellVal C j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj; simp [hC j hj]
    linarith
  -- Step 1: On every tie of y (ellCell (e y) f = 0), evalAdditive (v₀ y b) (w y b) f = 0.
  have htie_van : ∀ (y : Fin (settingBound X A)) (b : {b : Fin B // b ≠ 0}) (f : Fin X → Fin A),
      ellCell (e y) f = 0 → evalAdditive (v₀ y b) (w y b) f = 0 := by
    intro y b f htie
    obtain ⟨yf, hyf, _⟩ := hex_unique_cell f
    have hy_ne : y ≠ yf := by
      intro heq; subst heq
      have := hell_inCell (e y) f hyf; linarith
    let g0 : Fin (settingBound X A) → Fin B := fun z => if z = yf then b1 else 0
    let gb : Fin (settingBound X A) → Fin B := Function.update g0 y b.1
    have hsat0 : F_ge3 hA e (detBehavior f g0) = 0 := by
      rw [F_ge3_detBehavior]
      rw [Finset.sum_eq_single yf]
      · simp [g0, hb1, hell_inCell (e yf) f hyf]
      · intro z _ hz; simp [g0, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsatb : F_ge3 hA e (detBehavior f gb) = 0 := by
      rw [F_ge3_detBehavior]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have h1 : (if gb y ≠ 0 then ellCell (e y) f else 0) = 0 := by simp [htie]
      rw [h1, zero_add, Finset.sum_eq_single yf]
      · simp [gb, Function.update_of_ne hy_ne.symm, g0, hb1, hell_inCell (e yf) f hyf]
      · intro z hz hzyf
        have hzy : z ≠ y := Finset.ne_of_mem_erase hz
        simp [gb, Function.update_of_ne hzy, g0, hzyf]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hy_ne.symm, Finset.mem_univ _⟩) h
    have heq0 := hsat (f, g0) hsat0
    have heqb := hsat (f, gb) hsatb
    have hdiff : (∑ z : Fin (settingBound X A), ∑ b' : {b : Fin B // b ≠ 0},
          if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) -
        (∑ z : Fin (settingBound X A), ∑ b' : {b : Fin B // b ≠ 0},
          if g0 z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
        evalAdditive (v₀ y b) (w y b) f := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hrest : ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
          ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if g0 z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) := by
        apply Finset.sum_congr rfl; intro z hz
        simp [gb, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      have hy0 : ∑ b' : {b : Fin B // b ≠ 0},
          (if g0 y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b' _; simp [g0, hy_ne, Ne.symm b'.2]
      have hyb : ∑ b' : {b : Fin B // b ≠ 0},
          (if gb y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) =
          evalAdditive (v₀ y b) (w y b) f := by
        rw [Finset.sum_eq_single b]
        · simp [gb]
        · intro b' _ hne
          have : b.1 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
          simp [gb, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    linarith
  -- Step 2: Any additive function vanishing on all ties of C is a scalar multiple of ellCell C.
  have hprop : ∀ (C : Cell X A hA) (c₀ : ℝ) (u' : Fin X → {a : Fin A // a ≠ 0} → ℝ),
      (∀ f, ellCell C f = 0 → evalAdditive c₀ u' f = 0) →
      ∃ lam : ℝ, ∀ f, evalAdditive c₀ u' f = lam * ellCell C f := by
    intro C c₀ u' hvan
    -- Pick a base string f0 ∈ C
    let f0 : Fin X → Fin A := fun j => cellVal C j
    have hf0_in : inCell C f0 := fun j _ => rfl
    -- Rewrite evalAdditive c₀ u' f = evalAdditive c₀ u' f0 + ∑ j, delta j (f j)
    let uFull (j : Fin X) (a : Fin A) : ℝ := if ha : a ≠ 0 then u' j ⟨a, ha⟩ else 0
    have heval : ∀ f : Fin X → Fin A, evalAdditive c₀ u' f = c₀ + ∑ j : Fin X, uFull j (f j) := by
      intro f; unfold evalAdditive; congr 1
      apply Finset.sum_congr rfl; intro j _
      by_cases hf : f j = 0
      · simp only [hf, uFull, ne_eq, not_true_eq_false, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
      · simp only [uFull, hf, ne_eq, not_false_eq_true, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨f j, hf⟩]
        · simp
        · intro a _ hne
          have : f j ≠ a.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    let delta (j : Fin X) (a : Fin A) : ℝ := uFull j a - uFull j (f0 j)
    let base : ℝ := evalAdditive c₀ u' f0
    have heval_delta : ∀ f : Fin X → Fin A, evalAdditive c₀ u' f = base + ∑ j : Fin X, delta j (f j) := by
      intro f
      simp only [base, heval, delta, Finset.sum_sub_distrib]
      ring
    -- Helper: changing a single coordinate j ∈ cellFixed C to a ≠ cellVal C j gives a tie!
    have htie_single : ∀ j ∈ cellFixed C, ∀ a : Fin A, a ≠ cellVal C j →
        ellCell C (Function.update f0 j a) = 0 := by
      intro j hj a ha
      unfold ellCell
      rw [Finset.sum_eq_single j]
      · simp [Function.update_self, ha]
      · intro j' hj' hne; simp [Function.update_of_ne hne, f0]
      · intro h; exact absurd hj h
    -- For every j ∈ cellFixed C and a ≠ cellVal C j, delta j a = -base!
    have hdelta_fixed : ∀ j ∈ cellFixed C, ∀ a : Fin A, a ≠ cellVal C j → delta j a = -base := by
      intro j hj a ha
      have h0 := hvan (Function.update f0 j a) (htie_single j hj a ha)
      rw [heval_delta, Finset.sum_eq_single j] at h0
      · simp only [Function.update_self] at h0; linarith
      · intro j' _ hne; simp [Function.update_of_ne hne, delta]
      · intro h; exact absurd (Finset.mem_univ j) h
    -- For any free coordinate i ∉ cellFixed C (only when C = inl i), delta i a = 0 for all a!
    have hdelta_free : ∀ i : Fin X, i ∉ cellFixed C → ∀ a : Fin A, delta i a = 0 := by
      intro i hi a
      -- Pick any j ∈ cellFixed C (exists since X ≥ 3) and a_j ≠ cellVal C j (exists since A ≥ 2)
      have hex_j : ∃ j : Fin X, j ∈ cellFixed C := by
        cases C with
        | inl i' =>
          have hcard : (Finset.univ.erase i').card = X - 1 := by simp
          have hne : (Finset.univ.erase i').Nonempty := by rw [← Finset.card_pos, hcard]; omega
          exact hne
        | inr _ => exact ⟨0, Finset.mem_univ 0⟩
      rcases hex_j with ⟨j, hj⟩
      have hj_ne_i : j ≠ i := fun h => hi (h ▸ hj)
      have hex_aj : ∃ aj : Fin A, aj ≠ cellVal C j := by
        by_cases h0 : cellVal C j = 0
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; simp at this⟩
        · exact ⟨0, Ne.symm h0⟩
      rcases hex_aj with ⟨aj, haj⟩
      let f1 := Function.update (Function.update f0 j aj) i a
      have htie1 : ellCell C f1 = 0 := by
        unfold ellCell
        rw [Finset.sum_eq_single j]
        · simp [f1, Function.update_of_ne hj_ne_i, Function.update_self, haj]
        · intro j' hj' hne
          have hj'i : j' ≠ i := fun h => hi (h ▸ hj')
          simp [f1, Function.update_of_ne hj'i, Function.update_of_ne hne, f0]
        · intro h; exact absurd hj h
      have h0 := hvan f1 htie1
      rw [heval_delta] at h0
      have hsum : ∑ k : Fin X, delta k (f1 k) = delta i a + delta j aj := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne_i, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, delta k (f1 k) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [f1, Function.update_of_ne hki, Function.update_of_ne hkj, delta]
        rw [hrest, add_zero]
        simp [f1, Function.update_self, Function.update_of_ne hj_ne_i]
      rw [hsum, hdelta_fixed j hj aj haj] at h0
      linarith
    refine ⟨-base, fun f => ?_⟩
    rw [heval_delta, ellCell]
    have hsum : ∑ j : Fin X, delta j (f j) =
        ∑ j ∈ cellFixed C, if f j ≠ cellVal C j then -base else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (cellFixed C))]
      · apply Finset.sum_congr rfl; intro j hj
        by_cases hfj : f j = cellVal C j
        · simp [hfj, delta, f0]
        · simp [hfj, hdelta_fixed j hj (f j) hfj]
      · intro j _ hj
        exact hdelta_free j hj (f j)
    rw [hsum]
    have hmul : ∑ j ∈ cellFixed C, (if f j ≠ cellVal C j then -base else 0) =
        (-base) * ∑ j ∈ cellFixed C, (if f j ≠ cellVal C j then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [hmul]; ring
  -- Apply Step 2 to every (y, b)
  have hlam_ex : ∀ y b, ∃ lam : ℝ, ∀ f, evalAdditive (v₀ y b) (w y b) f = lam * ellCell (e y) f :=
    fun y b => hprop (e y) (v₀ y b) (w y b) (htie_van y b)
  choose lam hlam using hlam_ex
  -- Step 3: For every f ∈ C = e y and every b ≠ 0, evalAdditive h₀ u f = lam y b!
  have hh_eq_lam : ∀ (y : Fin (settingBound X A)) (b : {b : Fin B // b ≠ 0}) (f : Fin X → Fin A),
      inCell (e y) f → evalAdditive h₀ u f = lam y b := by
    intro y b f hf
    let gb : Fin (settingBound X A) → Fin B := fun z => if z = y then b.1 else 0
    have hsatb : F_ge3 hA e (detBehavior f gb) = 0 := by
      rw [F_ge3_detBehavior, Finset.sum_eq_single y]
      · simp [gb, b.2, hell_inCell (e y) f hf]
      · intro z _ hz; simp [gb, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h0 := hsat (f, gb) hsatb
    rw [Finset.sum_eq_single y] at h0
    · rw [Finset.sum_eq_single b] at h0
      · simp only [gb, ↓reduceIte, hlam y b f, hell_inCell (e y) f hf] at h0
        linarith
      · intro b' _ hne
        have : b.1 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
        simp [gb, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      apply Finset.sum_eq_zero; intro b' _; simp [gb, hz, Ne.symm b'.2]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 4: Since evalAdditive h₀ u is constant on EVERY line L_i, u i a = 0 for all i, a!
  have hu_zero : ∀ (i : Fin X) (a : {a : Fin A // a ≠ 0}), u i a = 0 := by
    intro i a
    let yi : Fin (settingBound X A) := e.symm (Sum.inl i)
    let f0 : Fin X → Fin A := fun j => if j = i then 0 else if j = i - 1 then ⟨1, by omega⟩ else 0
    let fa : Fin X → Fin A := Function.update f0 i a.1
    have hf0_in : inCell (e yi) f0 := by
      simp only [yi, e.apply_symm_apply]; intro j hj
      have hjne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [f0, cellVal, hjne]
    have hfa_in : inCell (e yi) fa := by
      simp only [yi, e.apply_symm_apply]; intro j hj
      have hjne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [fa, f0, cellVal, hjne]
    have heq : evalAdditive h₀ u fa = evalAdditive h₀ u f0 := by
      rw [hh_eq_lam yi ⟨b1, hb1⟩ fa hfa_in, hh_eq_lam yi ⟨b1, hb1⟩ f0 hf0_in]
    simp only [evalAdditive] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at heq
    have hrest : ∑ x ∈ Finset.univ.erase i, ∑ a' : {a : Fin A // a ≠ 0}, (if fa x = a'.1 then u x a' else 0) =
        ∑ x ∈ Finset.univ.erase i, ∑ a' : {a : Fin A // a ≠ 0}, (if f0 x = a'.1 then u x a' else 0) := by
      apply Finset.sum_congr rfl; intro x hx
      simp [fa, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have h0_sum : ∑ a' : {a : Fin A // a ≠ 0}, (if f0 i = a'.1 then u i a' else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a' _; simp [f0, Ne.symm a'.2]
    have ha_sum : ∑ a' : {a : Fin A // a ≠ 0}, (if fa i = a'.1 then u i a' else 0) = u i a := by
      rw [Finset.sum_eq_single a]
      · simp [fa]
      · intro a' _ hne
        have : a.1 ≠ a'.1 := fun h => hne (Subtype.ext h.symm)
        simp [fa, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  have hh_const : ∀ f : Fin X → Fin A, evalAdditive h₀ u f = h₀ := by
    intro f; simp [evalAdditive, hu_zero]
  -- Step 5: Every cell has a member f, so lam y b = h₀ for ALL y, b; at y₀, lam y₀ b1 = 0 => h₀ = 0!
  have hlam_eq_h0 : ∀ y b, lam y b = h₀ := by
    intro y b
    let fy : Fin X → Fin A := fun j => cellVal (e y) j
    have hfy : inCell (e y) fy := fun j _ => rfl
    have := hh_eq_lam y b fy hfy
    rw [hh_const] at this
    exact this.symm
  have hh0_zero : h₀ = 0 := by
    let fy₀ : Fin X → Fin A := fun j => cellVal (e y₀) j
    have hfy₀ : inCell (e y₀) fy₀ := fun j _ => rfl
    have h1 := hlam y₀ ⟨b1, hb1⟩ fy₀
    rw [hlam_eq_h0, hell_inCell (e y₀) fy₀ hfy₀] at h1
    have h2 : evalAdditive (v₀ y₀ ⟨b1, hb1⟩) (w y₀ ⟨b1, hb1⟩) fy₀ = 0 := by
      simp [evalAdditive, (hy₀_zero ⟨b1, hb1⟩).1, (hy₀_zero ⟨b1, hb1⟩).2]
    linarith
  refine ⟨fun f => by rw [hh_const, hh0_zero], fun y b f => ?_⟩
  rw [hlam y b f, hlam_eq_h0, hh0_zero, zero_mul]

/-- Complete proof for $X \ge 3, A \ge 2, B \ge 2$. -/
lemma main_ge3 {X A B : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Behavior X A (settingBound X A) B,
      IsQuantum p ∧ ¬ IsLocalOn Finset.univ p ∧
      ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  have : NeZero X := ⟨by omega⟩
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have hcard : Fintype.card (Cell X A hA) = settingBound X A := card_cell hX hA
  let e : Fin (settingBound X A) ≃ Cell X A hA :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Cell X A hA)).symm
  have hK2 : 2 ≤ settingBound X A := by
    rw [← hcard, Fintype.card_sum, Fintype.card_fin]; omega
  -- Construct 2-qubit quantum violator q_ge3
  let x0 : Fin X := ⟨0, by omega⟩
  let x1 : Fin X := ⟨1, by omega⟩
  let x2 : Fin X := ⟨2, by omega⟩
  have hx01 : x0 ≠ x1 := by intro h; have := congrArg Fin.val h; simp [x0, x1] at this
  have hx02 : x0 ≠ x2 := by intro h; have := congrArg Fin.val h; simp [x0, x2] at this
  have hx12 : x1 ≠ x2 := by intro h; have := congrArg Fin.val h; simp [x1, x2] at this
  let M : Fin X → Fin A → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    if x = x0 then embedPOVM2 PZ0 PZ1
    else if x = x1 then embedPOVM2 PX0 PX1
    else embedPOVM2 1 0
  have hM : ∀ x, IsPOVM (M x) := by
    intro x; dsimp only [M]; split_ifs
    · exact isPOVM_embedPOVM2 hA (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) PZ_add
    · exact isPOVM_embedPOVM2 hA (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) PX_add
    · exact isPOVM_embedPOVM2 hA Matrix.PosSemidef.one Matrix.PosSemidef.zero (add_zero 1)
  have h0_not_line : ∀ i : Fin X, ¬ inLine hA i (fun _ => 0) := by
    intro i hi
    have h1 := congrArg Fin.val hi.1
    simp at h1
  let C_L2 : Cell X A hA := Sum.inl x1
  let C_L3 : Cell X A hA := Sum.inl x2
  let C_0 : Cell X A hA := Sum.inr ⟨fun _ => 0, h0_not_line⟩
  let yL2 : Fin (settingBound X A) := e.symm C_L2
  let yL3 : Fin (settingBound X A) := e.symm C_L3
  let yC0 : Fin (settingBound X A) := e.symm C_0
  have hy_ne1 : yL2 ≠ yL3 := fun h => hx12 (Sum.inl.inj (show C_L2 = C_L3 by simpa [yL2, yL3] using congrArg e h))
  have hy_ne2 : yL2 ≠ yC0 := fun h => Sum.inl_ne_inr (show C_L2 = C_0 by simpa [yL2, yC0] using congrArg e h)
  have hy_ne3 : yL3 ≠ yC0 := fun h => Sum.inl_ne_inr (show C_L3 = C_0 by simpa [yL3, yC0] using congrArg e h)
  let N : Fin (settingBound X A) → Fin B → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    if y = yL2 then embedPOVM2 PZ0 PZ1
    else if y = yL3 then embedPOVM2 QMinus1 QMinus0
    else if y = yC0 then embedPOVM2 QPlus1 QPlus0
    else embedPOVM2 1 0
  have hN : ∀ y, IsPOVM (N y) := by
    intro y; dsimp only [N]; split_ifs
    · exact isPOVM_embedPOVM2 hB (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) PZ_add
    · exact isPOVM_embedPOVM2 hB (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) (by rw [add_comm]; exact QMinus_add)
    · exact isPOVM_embedPOVM2 hB (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) (by rw [add_comm]; exact QPlus_add)
    · exact isPOVM_embedPOVM2 hB Matrix.PosSemidef.one Matrix.PosSemidef.zero (add_zero 1)
  have hreal : ∀ a b x y, ((rhoPhiPlus * (M x a ⊗ₖ N y b)).trace).im = 0 := by
    intro a b x y
    apply trace_im_zero_of_real
    · intro i j; dsimp only [M]; split_ifs <;> dsimp only [embedPOVM2] <;> split_ifs <;>
        first | exact rank1Proj_im_zero _ i j | exact one_im_zero i j | exact zero_im_zero i j
    · intro i j; dsimp only [N]; split_ifs <;> dsimp only [embedPOVM2] <;> split_ifs <;>
        first | exact rank1Proj_im_zero _ i j | exact one_im_zero i j | exact zero_im_zero i j
  let q := twoQubitBehavior M N
  have hq : IsQuantum q := isQuantum_twoQubitBehavior M N hM hN hreal
  -- Evaluate F_ge3 hA e q = (1 - sqrt 2) / 2 < 0
  have hFq : F_ge3 hA e q < 0 := by
    let b1 : Fin B := ⟨1, by omega⟩
    have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
    have hq_b_gt1 : ∀ a (b : {b : Fin B // b ≠ 0}) x y, b ≠ ⟨b1, hb1⟩ → q a b.1 x y = 0 := by
      intro a b x y hne
      have hv0 : b.1.val ≠ 0 := fun h => b.2 (Fin.ext h)
      have hv1 : b.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
      have hN0 : N y b.1 = 0 := by dsimp only [N]; split_ifs <;> simp [embedPOVM2, hv0, hv1]
      simp [q, twoQubitBehavior, hN0]
    have hq_other_y : ∀ a x y, y ≠ yL2 → y ≠ yL3 → y ≠ yC0 → q a b1 x y = 0 := by
      intro a x y h1 h2 h3
      have hN0 : N y b1 = 0 := by simp [N, h1, h2, h3, embedPOVM2, b1]
      simp [q, twoQubitBehavior, hN0]
    have hq_ns := isNonsignalling_of_isQuantum hq
    -- Simplify inner sum over b ≠ 0 to just b1
    have hinner : ∀ y : Fin (settingBound X A),
        (∑ b : {b : Fin B // b ≠ 0},
          (((cellFixed (e y)).card - 1 : ℝ) * (∑ a : Fin A, q a b.1 0 y) -
            ∑ j ∈ cellFixed (e y), q (cellVal (e y) j) b.1 j y)) =
        ((cellFixed (e y)).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 y) -
          ∑ j ∈ cellFixed (e y), q (cellVal (e y) j) b1 j y := by
      intro y
      rw [Finset.sum_eq_single ⟨b1, hb1⟩]
      · intro b _ hne
        simp [hq_b_gt1 _ b _ y hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Simplify outer sum over y to yL2, yL3, yC0
    have hF_eval : F_ge3 hA e q =
        1 + (((cellFixed C_L2).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yL2) -
              ∑ j ∈ cellFixed C_L2, q (cellVal C_L2 j) b1 j yL2)
          + (((cellFixed C_L3).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yL3) -
              ∑ j ∈ cellFixed C_L3, q (cellVal C_L3 j) b1 j yL3)
          + (((cellFixed C_0).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yC0) -
              ∑ j ∈ cellFixed C_0, q (cellVal C_0 j) b1 j yC0) := by
      unfold F_ge3
      simp_rw [hinner]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yL2),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy_ne1.symm, Finset.mem_univ yL3⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hy_ne3.symm, Finset.mem_erase.mpr ⟨hy_ne2.symm, Finset.mem_univ yC0⟩⟩)]
      have hrest : ∑ y ∈ ((Finset.univ.erase yL2).erase yL3).erase yC0,
          (((cellFixed (e y)).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 y) -
            ∑ j ∈ cellFixed (e y), q (cellVal (e y) j) b1 j y) = 0 := by
        apply Finset.sum_eq_zero; intro y hy
        have h3 : y ≠ yC0 := Finset.ne_of_mem_erase hy
        have h2 : y ≠ yL3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
        have h1 : y ≠ yL2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        simp [hq_other_y _ _ y h1 h2 h3]
      rw [hrest, add_zero]
      simp only [yL2, yL3, yC0, e.apply_symm_apply]
      ring
    -- Helper: for j ∉ {x0, x1}, q 0 b1 j y = ∑ a, q a b1 0 y
    have hq_det_j : ∀ j y, j ≠ x0 → j ≠ x1 → q 0 b1 j y = ∑ a : Fin A, q a b1 0 y := by
      intro j y hj0 hj1
      rw [hq_ns.2.2 b1 y 0 j]
      rw [Finset.sum_eq_single (0 : Fin A)]
      · intro a _ ha
        have hv0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
        have hM0 : M j a = 0 := by simp [M, hj0, hj1, embedPOVM2, hv0]
        simp [q, twoQubitBehavior, hM0]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Helper: ∑ a, q a b1 0 y = ((rhoPhiPlus * (1 ⊗ₖ N y b1)).trace).re
    have hq_mB : ∀ y, ∑ a : Fin A, q a b1 0 y = ((rhoPhiPlus * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N y b1)).trace).re := by
      intro y
      have hsumC : (∑ a : Fin A, (q a b1 0 y : ℂ)) = (rhoPhiPlus * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N y b1)).trace := by
        have htr : ∀ a, (q a b1 0 y : ℂ) = (rhoPhiPlus * (M 0 a ⊗ₖ N y b1)).trace := by
          intro a; apply Complex.ext <;> simp [q, twoQubitBehavior, hreal a b1 0 y]
        simp_rw [htr, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_left, (hM 0).2]
      have := congrArg Complex.re hsumC
      simpa using this
    -- Compute the 3 cell contributions!
    have hx1_sub : x1 - 1 = x0 := by
      rw [sub_eq_iff_eq_add]; apply Fin.ext
      simp only [x0, x1, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < X), zero_add]
    have hx2_sub : x2 - 1 = x1 := by
      rw [sub_eq_iff_eq_add]; apply Fin.ext
      simp only [x1, x2, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < X),
        Nat.mod_eq_of_lt (by omega : 1 + 1 < X)]
    -- (1) C_L2 = inl x1: fixed = univ.erase x1, val x0 = 1, val j = 0 for j ∉ {x0, x1}
    have hL2 : ((cellFixed C_L2).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yL2) -
        ∑ j ∈ cellFixed C_L2, q (cellVal C_L2 j) b1 j yL2 = -1 / 2 := by
      have hx0_mem : x0 ∈ cellFixed C_L2 := Finset.mem_erase.mpr ⟨hx01, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hx0_mem]
      have hrest : ∑ j ∈ (cellFixed C_L2).erase x0, q (cellVal C_L2 j) b1 j yL2 =
          (((cellFixed C_L2).card - 1 : ℝ)) * (∑ a : Fin A, q a b1 0 yL2) := by
        have hcongr : ∀ j ∈ (cellFixed C_L2).erase x0,
            q (cellVal C_L2 j) b1 j yL2 = ∑ a : Fin A, q a b1 0 yL2 := by
          intro j hj
          have hj0 : j ≠ x0 := Finset.ne_of_mem_erase hj
          have hj1 : j ≠ x1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hval : cellVal C_L2 j = 0 := by simp [C_L2, cellVal, hx1_sub, hj0]
          rw [hval]; exact hq_det_j j yL2 hj0 hj1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hx0_mem]
        have hpos : 1 ≤ (cellFixed C_L2).card := Finset.one_le_card.mpr ⟨x0, hx0_mem⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      rw [hrest]
      have hv0 : cellVal C_L2 x0 = ⟨1, by omega⟩ := by simp [C_L2, cellVal, hx1_sub]
      rw [hv0]
      have hqval : q ⟨1, by omega⟩ b1 x0 yL2 = 1 / 2 := by
        dsimp only [q, twoQubitBehavior]
        have hM1 : M x0 ⟨1, by omega⟩ = PZ1 := by simp [M, embedPOVM2]
        have hN1 : N yL2 b1 = PZ1 := by simp [N, embedPOVM2, b1]
        rw [hM1, hN1, PZ1, trace_rhoPhiPlus_rank1]
        simp
      linarith
    -- (2) C_L3 = inl x2: fixed = univ.erase x2, val x0 = 0, val x1 = 1, val j = 0 for j ∉ {x0, x1, x2}
    have hL3 : ((cellFixed C_L3).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yL3) -
        ∑ j ∈ cellFixed C_L3, q (cellVal C_L3 j) b1 j yL3 = -Real.sqrt 2 / 4 := by
      have hx0_mem : x0 ∈ cellFixed C_L3 := Finset.mem_erase.mpr ⟨hx02, Finset.mem_univ _⟩
      have hx1_mem : x1 ∈ (cellFixed C_L3).erase x0 :=
        Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_erase.mpr ⟨hx12, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hx0_mem, ← Finset.add_sum_erase _ _ hx1_mem]
      have hrest : ∑ j ∈ ((cellFixed C_L3).erase x0).erase x1, q (cellVal C_L3 j) b1 j yL3 =
          (((cellFixed C_L3).card - 2 : ℝ)) * (∑ a : Fin A, q a b1 0 yL3) := by
        have hcongr : ∀ j ∈ ((cellFixed C_L3).erase x0).erase x1,
            q (cellVal C_L3 j) b1 j yL3 = ∑ a : Fin A, q a b1 0 yL3 := by
          intro j hj
          have hj1 : j ≠ x1 := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ x0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hval : cellVal C_L3 j = 0 := by simp [C_L3, cellVal, hx2_sub, hj1]
          rw [hval]; exact hq_det_j j yL3 hj0 hj1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hx1_mem, Finset.card_erase_of_mem hx0_mem]
        have hge2 : 2 ≤ (cellFixed C_L3).card := by
          have : (cellFixed C_L3).card = X - 1 := by simp [C_L3, cellFixed]
          omega
        have : (((cellFixed C_L3).card - 1 - 1 : ℕ) : ℝ) = ((cellFixed C_L3).card : ℝ) - 2 := by
          rw [Nat.sub_sub, Nat.cast_sub hge2]; norm_num
        rw [this]
      rw [hrest]
      have hmB : ∑ a : Fin A, q a b1 0 yL3 = 1 / 2 := by
        rw [hq_mB]
        have hN1 : N yL3 b1 = QMinus0 := by simp [N, hy_ne1.symm, embedPOVM2, b1]
        rw [hN1, QMinus0, trace_rhoPhiPlus_one_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re,
          neg_sq]
        linarith [c8_sq_add_s8_sq]
      have hq0 : q (cellVal C_L3 x0) b1 x0 yL3 = c8 ^ 2 / 2 := by
        have hv : cellVal C_L3 x0 = 0 := by simp [C_L3, cellVal, hx2_sub, hx01]
        rw [hv]; dsimp only [q, twoQubitBehavior]
        have hM0 : M x0 0 = PZ0 := by simp [M, embedPOVM2]
        have hN1 : N yL3 b1 = QMinus0 := by simp [N, hy_ne1.symm, embedPOVM2, b1]
        rw [hM0, hN1, PZ0, QMinus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]; ring
      have hq1 : q (cellVal C_L3 x1) b1 x1 yL3 = (c8 + s8) ^ 2 / 4 := by
        have hv : cellVal C_L3 x1 = ⟨1, by omega⟩ := by simp [C_L3, cellVal, hx2_sub]
        rw [hv]; dsimp only [q, twoQubitBehavior]
        have hM1 : M x1 ⟨1, by omega⟩ = PX1 := by simp [M, hx01.symm, embedPOVM2]
        have hN1 : N yL3 b1 = QMinus0 := by simp [N, hy_ne1.symm, embedPOVM2, b1]
        rw [hM1, hN1, PX1, QMinus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; nlinarith [hsq]
      have hc8 : c8 ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by positivity)
      have hcs : (c8 + s8) ^ 2 = 1 + Real.sqrt 2 / 2 := by
        nlinarith [c8_sq_add_s8_sq, two_mul_c8_s8]
      linarith
    -- (3) C_0 = inr 0: fixed = univ, val j = 0 for all j
    have hC0 : ((cellFixed C_0).card - 1 : ℝ) * (∑ a : Fin A, q a b1 0 yC0) -
        ∑ j ∈ cellFixed C_0, q (cellVal C_0 j) b1 j yC0 = -Real.sqrt 2 / 4 := by
      have hx0_mem : x0 ∈ cellFixed C_0 := Finset.mem_univ x0
      have hx1_mem : x1 ∈ (cellFixed C_0).erase x0 := Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hx0_mem, ← Finset.add_sum_erase _ _ hx1_mem]
      have hrest : ∑ j ∈ ((cellFixed C_0).erase x0).erase x1, q (cellVal C_0 j) b1 j yC0 =
          (((cellFixed C_0).card - 2 : ℝ)) * (∑ a : Fin A, q a b1 0 yC0) := by
        have hcongr : ∀ j ∈ ((cellFixed C_0).erase x0).erase x1,
            q (cellVal C_0 j) b1 j yC0 = ∑ a : Fin A, q a b1 0 yC0 := by
          intro j hj
          have hj1 : j ≠ x1 := Finset.ne_of_mem_erase hj
          have hj0 : j ≠ x0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          exact hq_det_j j yC0 hj0 hj1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hx1_mem, Finset.card_erase_of_mem hx0_mem]
        have hge2 : 2 ≤ (cellFixed C_0).card := by simp [C_0, cellFixed]; omega
        have : (((cellFixed C_0).card - 1 - 1 : ℕ) : ℝ) = ((cellFixed C_0).card : ℝ) - 2 := by
          rw [Nat.sub_sub, Nat.cast_sub hge2]; norm_num
        rw [this]
      rw [hrest]
      have hmB : ∑ a : Fin A, q a b1 0 yC0 = 1 / 2 := by
        rw [hq_mB]
        have hN1 : N yC0 b1 = QPlus0 := by simp [N, hy_ne2.symm, hy_ne3.symm, embedPOVM2, b1]
        rw [hN1, QPlus0, trace_rhoPhiPlus_one_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
        linarith [c8_sq_add_s8_sq]
      have hq0 : q (cellVal C_0 x0) b1 x0 yC0 = c8 ^ 2 / 2 := by
        dsimp only [C_0, cellVal, q, twoQubitBehavior]
        have hM0 : M x0 0 = PZ0 := by simp [M, embedPOVM2]
        have hN1 : N yC0 b1 = QPlus0 := by simp [N, hy_ne2.symm, hy_ne3.symm, embedPOVM2, b1]
        rw [hM0, hN1, PZ0, QPlus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]; ring
      have hq1 : q (cellVal C_0 x1) b1 x1 yC0 = (c8 + s8) ^ 2 / 4 := by
        dsimp only [C_0, cellVal, q, twoQubitBehavior]
        have hM1 : M x1 0 = PX0 := by simp [M, hx01.symm, embedPOVM2]
        have hN1 : N yC0 b1 = QPlus0 := by simp [N, hy_ne2.symm, hy_ne3.symm, embedPOVM2, b1]
        rw [hM1, hN1, PX0, QPlus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; nlinarith [hsq]
      have hc8 : c8 ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by positivity)
      have hcs : (c8 + s8) ^ 2 = 1 + Real.sqrt 2 / 2 := by
        nlinarith [c8_sq_add_s8_sq, two_mul_c8_s8]
      linarith
    rw [hF_eval, hL2, hL3, hC0]
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  -- Apply Master Theorem with Vsat = all F_ge3-saturating deterministic strategies!
  classical
  let Vsat : Finset ((Fin X → Fin A) × (Fin (settingBound X A) → Fin B)) :=
    Finset.univ.filter fun s => F_ge3 hA e (detBehavior s.1 s.2) = 0
  have hVsat_ne : Vsat.Nonempty := by
    let b1 : Fin B := ⟨1, by omega⟩
    have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
    let g0 : Fin (settingBound X A) → Fin B := fun y => if y = yC0 then b1 else 0
    refine ⟨(fun _ => 0, g0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [F_ge3_detBehavior, Finset.sum_eq_single yC0]
    · simp [g0, hb1, yC0, C_0, ellCell, cellFixed, cellVal]
    · intro y _ hy; simp [g0, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact exists_sharp_behavior_of_facet hK2 (F_ge3 hA e)
    (F_ge3_local_nonneg hX hA e) (F_ge3_combo hA e) (F_ge3_avg hA e)
    q hq hFq Vsat hVsat_ne
    (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun y₀ h₀ u v₀ w hy₀ hsat =>
      uniqueness_ge3 hX hA hB e y₀ h₀ u v₀ w hy₀
        (fun s hs => hsat s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)))

end CaseGe3

/-! ## Section 4: Case $X = 2$, $A \ge 2$, $B \ge 2$ (Grid-Pair + $*$ Facet) -/

section CaseEq2

/-- Bob's $K = (A - 1)^2 + 1$ settings for $X = 2$: pairs of nonzero outcomes plus `*` (`none`). -/
abbrev Setting2 (A : ℕ) [NeZero A] := Option ({a : Fin A // a ≠ 0} × {a : Fin A // a ≠ 0})

lemma card_setting2 {A : ℕ} [NeZero A] (hA : 2 ≤ A) :
    Fintype.card (Setting2 A) = settingBound 2 A := by
  have hsub : Fintype.card {a : Fin A // a ≠ 0} = A - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have : Fintype.card {a : Fin A // a = 0} = 1 := Fintype.card_unique
    omega
  rw [Fintype.card_option, Fintype.card_prod, hsub, settingBound]
  have h1 : (A - 1) * (A - 1) + 1 = A ^ 2 - 2 * (A - 1) := by
    have h1A : 1 ≤ A := by omega
    have hle : 2 * (A - 1) ≤ A ^ 2 := by
      have : A - 1 ≤ A := Nat.sub_le A 1
      nlinarith
    zify [h1A, hle]
    ring
  exact h1

/-- Additive functions $\ell_{i,j}$ and $\ell_*$ on `Fin 2 → Fin A`. -/
def ell2 {A : ℕ} [NeZero A] : Setting2 A → (Fin 2 → Fin A) → ℝ
  | some (i, j), f => -(if f 0 = i.1 then (1 : ℝ) else 0) + (if f 1 = j.1 then 1 else 0)
  | none, f => (if f 0 ≠ 0 then (1 : ℝ) else 0) + (if f 1 ≠ 0 then 1 else 0) - 1

/-- Observable Bell functional $F_{\mathrm{eq2}}(p)$ for $X = 2$ (Eq. 89 of arXiv:2611.37893). -/
def F_eq2 {A B : ℕ} [NeZero A] [NeZero B]
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (p : Behavior 2 A (settingBound 2 A) B) : ℝ :=
  let yStar := e.symm none
  1 + ((A : ℝ) - 2) * (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, p a.1 b 0 yStar)
    - (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, p a.1 b 1 yStar)
    + ∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
        match e y with
        | some (i, j) => -p i.1 b.1 0 y + p j.1 b.1 1 y
        | none => (∑ a : {a : Fin A // a ≠ 0}, p a.1 b.1 0 y)
                + (∑ a : {a : Fin A // a ≠ 0}, p a.1 b.1 1 y)
                - (∑ a : Fin A, p a b.1 0 y)

lemma F_eq2_detBehavior {A B : ℕ} [NeZero A] [NeZero B]
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (f : Fin 2 → Fin A) (g : Fin (settingBound 2 A) → Fin B) :
    F_eq2 e (detBehavior f g) =
      1 + ((A : ℝ) - 2) * (if f 0 ≠ 0 then 1 else 0) - (if f 1 ≠ 0 then 1 else 0) +
      ∑ y : Fin (settingBound 2 A), if g y ≠ 0 then ell2 (e y) f else 0 := by
  unfold F_eq2 detBehavior
  dsimp only
  have hmA : ∀ x : Fin 2, ∀ y,
      (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B,
        (if f x = a.1 then (1 : ℝ) else 0) * (if g y = b then 1 else 0)) =
      if f x ≠ 0 then 1 else 0 := by
    intro x y
    have hinner : ∀ a : {a : Fin A // a ≠ 0},
        (∑ b : Fin B, (if f x = a.1 then (1 : ℝ) else 0) * (if g y = b then 1 else 0)) =
        if f x = a.1 then 1 else 0 := by intro a; split_ifs <;> simp
    simp_rw [hinner]
    by_cases hfx : f x = 0
    · simp only [hfx, ne_eq, not_true_eq_false, ↓reduceIte]
      apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
    · simp only [hfx, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨f x, hfx⟩]
      · simp
      · intro a _ hne
        have : f x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmA 0, hmA 1]
  congr 1
  apply Finset.sum_congr rfl; intro y _
  have hterm : ∀ b : {b : Fin B // b ≠ 0},
      (match e y with
        | some (i, j) =>
            -((if f 0 = i.1 then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)) +
              (if f 1 = j.1 then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)
        | none =>
            (∑ a : {a : Fin A // a ≠ 0}, (if f 0 = a.1 then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)) +
            (∑ a : {a : Fin A // a ≠ 0}, (if f 1 = a.1 then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0)) -
            (∑ a : Fin A, (if f 0 = a then (1 : ℝ) else 0) * (if g y = b.1 then 1 else 0))) =
      if g y = b.1 then ell2 (e y) f else 0 := by
    intro b
    cases h : e y with
    | some ij =>
      rcases ij with ⟨i, j⟩
      by_cases hgb : g y = b.1 <;> simp [hgb, ell2]
    | none =>
      by_cases hgb : g y = b.1
      · simp only [hgb, ↓reduceIte, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ell2]
        have hnz : ∀ x : Fin 2, (∑ a : {a : Fin A // a ≠ 0}, if f x = a.1 then (1 : ℝ) else 0) =
            if f x ≠ 0 then 1 else 0 := by
          intro x
          by_cases hfx : f x = 0
          · simp only [hfx, ne_eq, not_true_eq_false, ↓reduceIte]
            apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
          · simp only [hfx, ne_eq, not_false_eq_true, ↓reduceIte]
            rw [Finset.sum_eq_single ⟨f x, hfx⟩]
            · simp
            · intro a _ hne
              have : f x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [hnz 0, hnz 1]
      · simp [hgb]
  simp_rw [hterm]
  by_cases hg0 : g y = 0
  · simp only [hg0, ne_eq, not_true_eq_false, ↓reduceIte]
    apply Finset.sum_eq_zero; intro b _; simp [Ne.symm b.2]
  · simp only [hg0, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨g y, hg0⟩]
    · simp
    · intro b _ hne
      have : g y ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma F_eq2_det_nonneg {A B : ℕ} [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (f : Fin 2 → Fin A) (g : Fin (settingBound 2 A) → Fin B) :
    0 ≤ F_eq2 e (detBehavior f g) := by
  rw [F_eq2_detBehavior]
  have hmin : ∀ y, min 0 (ell2 (e y) f) ≤ if g y ≠ 0 then ell2 (e y) f else 0 := by
    intro y; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hsum_ge : ∑ y : Fin (settingBound 2 A), min 0 (ell2 (e y) f) ≤
      ∑ y : Fin (settingBound 2 A), if g y ≠ 0 then ell2 (e y) f else 0 :=
    Finset.sum_le_sum fun y _ => hmin y
  -- Compute ∑ y, min 0 (ell2 (e y) f) = -(1 + (A - 2) * r - c)
  have hsum_min : ∑ y : Fin (settingBound 2 A), min 0 (ell2 (e y) f) =
      -(1 + ((A : ℝ) - 2) * (if f 0 ≠ 0 then 1 else 0) - (if f 1 ≠ 0 then 1 else 0)) := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_option, Fintype.sum_prod_type]
    have hcard_nz : (Fintype.card {a : Fin A // a ≠ 0} : ℝ) = (A : ℝ) - 1 := by
      have : Fintype.card {a : Fin A // a ≠ 0} = A - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {a : Fin A // a = 0} = 1 := Fintype.card_unique
        omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    have hstar : min 0 (ell2 none f) =
        -(1 - (if f 0 ≠ 0 then (1 : ℝ) else 0) - (if f 1 ≠ 0 then 1 else 0) +
          (if f 0 ≠ 0 then 1 else 0) * (if f 1 ≠ 0 then 1 else 0)) := by
      unfold ell2
      by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;> simp [h0, h1]
    have hpair : ∀ i j : {a : Fin A // a ≠ 0},
        min 0 (ell2 (some (i, j)) f) =
        -(if f 0 = i.1 then (1 : ℝ) else 0) +
          (if f 0 = i.1 then (1 : ℝ) else 0) * (if f 1 = j.1 then 1 else 0) := by
      intro i j; unfold ell2
      by_cases h0 : f 0 = i.1 <;> by_cases h1 : f 1 = j.1 <;> simp [h0, h1]
    simp_rw [hpair]
    have hnz : ∀ x : Fin 2, (∑ a : {a : Fin A // a ≠ 0}, if f x = a.1 then (1 : ℝ) else 0) =
        if f x ≠ 0 then 1 else 0 := by
      intro x
      by_cases hfx : f x = 0
      · simp only [hfx, ne_eq, not_true_eq_false, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
      · simp only [hfx, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨f x, hfx⟩]
        · simp
        · intro a _ hne
          have : f x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hnz 0, hnz 1, hcard_nz, hstar]
    ring
  linarith

lemma F_eq2_combo {A B : ℕ} [NeZero A] [NeZero B]
    (e : Fin (settingBound 2 A) ≃ Setting2 A) (t : ℝ)
    (p₁ p₂ : Behavior 2 A (settingBound 2 A) B) :
    F_eq2 e (fun a b x y => (1 - t) * p₁ a b x y + t * p₂ a b x y) =
      (1 - t) * F_eq2 e p₁ + t * F_eq2 e p₂ := by
  unfold F_eq2
  dsimp only
  have hmatch : ∀ y (b : {b : Fin B // b ≠ 0}),
      (match e y with
        | some (i, j) =>
            -((1 - t) * p₁ i.1 b.1 0 y + t * p₂ i.1 b.1 0 y) +
              ((1 - t) * p₁ j.1 b.1 1 y + t * p₂ j.1 b.1 1 y)
        | none =>
            (∑ a : {a : Fin A // a ≠ 0}, ((1 - t) * p₁ a.1 b.1 0 y + t * p₂ a.1 b.1 0 y)) +
            (∑ a : {a : Fin A // a ≠ 0}, ((1 - t) * p₁ a.1 b.1 1 y + t * p₂ a.1 b.1 1 y)) -
            (∑ a : Fin A, ((1 - t) * p₁ a b.1 0 y + t * p₂ a b.1 0 y))) =
      (1 - t) * (match e y with
        | some (i, j) => -p₁ i.1 b.1 0 y + p₁ j.1 b.1 1 y
        | none => (∑ a : {a : Fin A // a ≠ 0}, p₁ a.1 b.1 0 y) +
                  (∑ a : {a : Fin A // a ≠ 0}, p₁ a.1 b.1 1 y) - (∑ a : Fin A, p₁ a b.1 0 y)) +
      t * (match e y with
        | some (i, j) => -p₂ i.1 b.1 0 y + p₂ j.1 b.1 1 y
        | none => (∑ a : {a : Fin A // a ≠ 0}, p₂ a.1 b.1 0 y) +
                  (∑ a : {a : Fin A // a ≠ 0}, p₂ a.1 b.1 1 y) - (∑ a : Fin A, p₂ a b.1 0 y)) := by
    intro y b
    cases e y with
    | some ij => rcases ij with ⟨i, j⟩; ring
    | none => simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [hmatch]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma F_eq2_local_nonneg {A B : ℕ} [NeZero A] [NeZero B] (hA : 2 ≤ A)
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (p : Behavior 2 A (settingBound 2 A) B) (hloc : IsLocalOn Finset.univ p) :
    0 ≤ F_eq2 e p := by
  rcases hloc with ⟨w, hw0, hw1, hwp⟩
  let U : Finset (Fin (settingBound 2 A)) := Finset.univ
  let toFull (g : U → Fin B) : Fin (settingBound 2 A) → Fin B := fun y => g ⟨y, Finset.mem_univ y⟩
  have hpeq : ∀ a b x y, p a b x y = ∑ f : Fin 2 → Fin A, ∑ g : U → Fin B,
      w f g * detBehavior f (toFull g) a b x y := by
    intro a b x y
    have := hwp a b x ⟨y, Finset.mem_univ y⟩
    simpa [detBehavior, toFull, mul_assoc] using this
  have hlin : F_eq2 e p = ∑ f : Fin 2 → Fin A, ∑ g : U → Fin B,
      w f g * F_eq2 e (detBehavior f (toFull g)) := by
    unfold F_eq2
    dsimp only
    simp_rw [hpeq]
    have h1 : (1 : ℝ) = ∑ f, ∑ g : U → Fin B, w f g * 1 := by
      simp only [mul_one]; exact hw1.symm
    have hswap1 : ∀ (x : Fin 2) (y : Fin (settingBound 2 A)),
        (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b x y) =
        ∑ f, ∑ g : U → Fin B, w f g * (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior f (toFull g) a.1 b x y) := by
      intro x y
      calc
        ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b x y
          = ∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ b : Fin B, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b x y := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ f, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b x y := Finset.sum_comm
        _ = ∑ f, ∑ a : {a : Fin A // a ≠ 0}, ∑ g : U → Fin B, ∑ b : Fin B, w f g * detBehavior f (toFull g) a.1 b x y := by
            apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ f, ∑ g : U → Fin B, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, w f g * detBehavior f (toFull g) a.1 b x y := by
            apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
            simp only [← Finset.mul_sum]
    have hswap2 : (∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
        match e y with
        | some (i, j) =>
            -(∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) i.1 b.1 0 y) +
              ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) j.1 b.1 1 y
        | none =>
            (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 0 y) +
            (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 1 y) -
            (∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y)) =
        ∑ f, ∑ g : U → Fin B, w f g * (∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
          match e y with
          | some (i, j) => -detBehavior f (toFull g) i.1 b.1 0 y + detBehavior f (toFull g) j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 1 y) -
                    (∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y)) := by
      have hterm : ∀ y (b : {b : Fin B // b ≠ 0}),
          (match e y with
          | some (i, j) =>
              -(∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) i.1 b.1 0 y) +
                ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) j.1 b.1 1 y
          | none =>
              (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 0 y) +
              (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 1 y) -
              (∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y)) =
          ∑ f, ∑ g : U → Fin B, w f g * (match e y with
          | some (i, j) => -detBehavior f (toFull g) i.1 b.1 0 y + detBehavior f (toFull g) j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 1 y) -
                    (∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y)) := by
        intro y b
        cases e y with
        | some ij =>
          rcases ij with ⟨i, j⟩
          simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _; ring
        | none =>
          have hs1 : (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 0 y) =
              ∑ f, ∑ g : U → Fin B, w f g * ∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 0 y := by
            calc
              _ = ∑ f, ∑ a : {a : Fin A // a ≠ 0}, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 0 y := Finset.sum_comm
              _ = ∑ f, ∑ g : U → Fin B, ∑ a : {a : Fin A // a ≠ 0}, w f g * detBehavior f (toFull g) a.1 b.1 0 y := by
                apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = _ := by apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _; rw [← Finset.mul_sum]
          have hs2 : (∑ a : {a : Fin A // a ≠ 0}, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 1 y) =
              ∑ f, ∑ g : U → Fin B, w f g * ∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 1 y := by
            calc
              _ = ∑ f, ∑ a : {a : Fin A // a ≠ 0}, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a.1 b.1 1 y := Finset.sum_comm
              _ = ∑ f, ∑ g : U → Fin B, ∑ a : {a : Fin A // a ≠ 0}, w f g * detBehavior f (toFull g) a.1 b.1 1 y := by
                apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = _ := by apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _; rw [← Finset.mul_sum]
          have hs3 : (∑ a : Fin A, ∑ f, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y) =
              ∑ f, ∑ g : U → Fin B, w f g * ∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y := by
            calc
              _ = ∑ f, ∑ a : Fin A, ∑ g : U → Fin B, w f g * detBehavior f (toFull g) a b.1 0 y := Finset.sum_comm
              _ = ∑ f, ∑ g : U → Fin B, ∑ a : Fin A, w f g * detBehavior f (toFull g) a b.1 0 y := by
                apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
              _ = _ := by apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _; rw [← Finset.mul_sum]
          rw [hs1, hs2, hs3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro f _
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro g _; ring
      simp_rw [hterm]
      calc
        ∑ y, ∑ b, ∑ f, ∑ g : U → Fin B, w f g * _
          = ∑ y, ∑ f, ∑ b, ∑ g : U → Fin B, w f g * _ := by apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
        _ = ∑ f, ∑ y, ∑ b, ∑ g : U → Fin B, w f g * _ := Finset.sum_comm
        _ = ∑ f, ∑ y, ∑ g : U → Fin B, ∑ b, w f g * _ := by
          apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
        _ = ∑ f, ∑ g : U → Fin B, ∑ y, ∑ b, w f g * _ := by apply Finset.sum_congr rfl; intro f _; exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl; intro f _; apply Finset.sum_congr rfl; intro g _
          simp only [← Finset.mul_sum]
    rw [hswap1 0, hswap1 1, hswap2]
    symm
    calc
      ∑ f, ∑ g : U → Fin B, w f g * (1 + ((A : ℝ) - 2) * (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior f (toFull g) a.1 b 0 (e.symm none)) -
          (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior f (toFull g) a.1 b 1 (e.symm none)) +
          ∑ y, ∑ b : {b : Fin B // b ≠ 0}, match e y with
            | some (i, j) => -detBehavior f (toFull g) i.1 b.1 0 y + detBehavior f (toFull g) j.1 b.1 1 y
            | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 0 y) +
                      (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 1 y) -
                      (∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y))
        = (∑ f, ∑ g : U → Fin B, w f g * 1) +
          ((A : ℝ) - 2) * (∑ f, ∑ g : U → Fin B, w f g * ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior f (toFull g) a.1 b 0 (e.symm none)) -
          (∑ f, ∑ g : U → Fin B, w f g * ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior f (toFull g) a.1 b 1 (e.symm none)) +
          (∑ f, ∑ g : U → Fin B, w f g * ∑ y, ∑ b : {b : Fin B // b ≠ 0}, match e y with
            | some (i, j) => -detBehavior f (toFull g) i.1 b.1 0 y + detBehavior f (toFull g) j.1 b.1 1 y
            | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 0 y) +
                      (∑ a : {a : Fin A // a ≠ 0}, detBehavior f (toFull g) a.1 b.1 1 y) -
                      (∑ a : Fin A, detBehavior f (toFull g) a b.1 0 y)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro g _; ring
      _ = _ := by rw [← h1]
  rw [hlin]
  exact Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
    mul_nonneg (hw0 f g) (F_eq2_det_nonneg hA e f (toFull g))

lemma F_eq2_avg {A B : ℕ} [NeZero A] [NeZero B]
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (s : Finset ((Fin 2 → Fin A) × (Fin (settingBound 2 A) → Fin B))) (hs : s.Nonempty) :
    F_eq2 e (fun a b x y => (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b x y) =
      (1 / (s.card : ℝ)) * ∑ v ∈ s, F_eq2 e (detBehavior v.1 v.2) := by
  have hsc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold F_eq2
  dsimp only
  have h1 : (1 : ℝ) = (1 / (s.card : ℝ)) * ∑ _v ∈ s, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp [hsc]
  have hsw1 : ∀ (x : Fin 2) (y : Fin (settingBound 2 A)),
      (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a.1 b x y) =
      (1 / (s.card : ℝ)) * ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b x y := by
    intro x y
    simp only [← Finset.mul_sum]
    congr 1
    calc
      ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, ∑ v ∈ s, detBehavior v.1 v.2 a.1 b x y
        = ∑ a : {a : Fin A // a ≠ 0}, ∑ v ∈ s, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b x y := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b x y := Finset.sum_comm
  have hsw2 : (∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
      match e y with
      | some (i, j) =>
          -((1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 i.1 b.1 0 y) +
            (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 j.1 b.1 1 y
      | none =>
          (∑ a : {a : Fin A // a ≠ 0}, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 0 y) +
          (∑ a : {a : Fin A // a ≠ 0}, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 1 y) -
          (∑ a : Fin A, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b.1 0 y)) =
      (1 / (s.card : ℝ)) * ∑ v ∈ s, ∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
        match e y with
        | some (i, j) => -detBehavior v.1 v.2 i.1 b.1 0 y + detBehavior v.1 v.2 j.1 b.1 1 y
        | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 0 y) +
                  (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 1 y) -
                  (∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y) := by
    have hterm : ∀ y (b : {b : Fin B // b ≠ 0}),
        (match e y with
        | some (i, j) =>
            -((1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 i.1 b.1 0 y) +
              (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 j.1 b.1 1 y
        | none =>
            (∑ a : {a : Fin A // a ≠ 0}, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 0 y) +
            (∑ a : {a : Fin A // a ≠ 0}, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 1 y) -
            (∑ a : Fin A, (1 / (s.card : ℝ)) * ∑ v ∈ s, detBehavior v.1 v.2 a b.1 0 y)) =
        (1 / (s.card : ℝ)) * ∑ v ∈ s,
          match e y with
          | some (i, j) => -detBehavior v.1 v.2 i.1 b.1 0 y + detBehavior v.1 v.2 j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 1 y) -
                    (∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y) := by
      intro y b
      cases e y with
      | some ij =>
        rcases ij with ⟨i, j⟩
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
      | none =>
        simp only [← Finset.mul_sum]
        have hs1 : (∑ a : {a : Fin A // a ≠ 0}, ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 0 y) =
            ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 0 y := Finset.sum_comm
        have hs2 : (∑ a : {a : Fin A // a ≠ 0}, ∑ v ∈ s, detBehavior v.1 v.2 a.1 b.1 1 y) =
            ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 1 y := Finset.sum_comm
        have hs3 : (∑ a : Fin A, ∑ v ∈ s, detBehavior v.1 v.2 a b.1 0 y) =
            ∑ v ∈ s, ∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y := Finset.sum_comm
        rw [hs1, hs2, hs3, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc
      ∑ y, ∑ b, ∑ v ∈ s, _
        = ∑ y, ∑ v ∈ s, ∑ b, _ := by apply Finset.sum_congr rfl; intro y _; exact Finset.sum_comm
      _ = ∑ v ∈ s, ∑ y, ∑ b, _ := Finset.sum_comm
  rw [hsw1 0, hsw1 1, hsw2]
  symm
  calc
    (1 / (s.card : ℝ)) * ∑ v ∈ s, (1 + ((A : ℝ) - 2) * (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b 0 (e.symm none)) -
        (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b 1 (e.symm none)) +
        ∑ y, ∑ b : {b : Fin B // b ≠ 0}, match e y with
          | some (i, j) => -detBehavior v.1 v.2 i.1 b.1 0 y + detBehavior v.1 v.2 j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 1 y) -
                    (∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y))
      = ((1 / (s.card : ℝ)) * ∑ _v ∈ s, (1 : ℝ)) +
        ((A : ℝ) - 2) * ((1 / (s.card : ℝ)) * ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b 0 (e.symm none)) -
        ((1 / (s.card : ℝ)) * ∑ v ∈ s, ∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, detBehavior v.1 v.2 a.1 b 1 (e.symm none)) +
        ((1 / (s.card : ℝ)) * ∑ v ∈ s, ∑ y, ∑ b : {b : Fin B // b ≠ 0}, match e y with
          | some (i, j) => -detBehavior v.1 v.2 i.1 b.1 0 y + detBehavior v.1 v.2 j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, detBehavior v.1 v.2 a.1 b.1 1 y) -
                    (∑ a : Fin A, detBehavior v.1 v.2 a b.1 0 y)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ = _ := by rw [← h1]

/-- Key uniqueness lemma for $X = 2$ (Zambrini Cruzeiro & Gisin, Sections 8.2–8.4 & 9). -/
lemma uniqueness_eq2 {A B : ℕ} [NeZero A] [NeZero B] (hA : 2 ≤ A) (hB : 2 ≤ B)
    (e : Fin (settingBound 2 A) ≃ Setting2 A)
    (y₀ : Fin (settingBound 2 A))
    (h₀ : ℝ) (u : Fin 2 → {a : Fin A // a ≠ 0} → ℝ)
    (v₀ : Fin (settingBound 2 A) → {b : Fin B // b ≠ 0} → ℝ)
    (w : Fin (settingBound 2 A) → {b : Fin B // b ≠ 0} → Fin 2 → {a : Fin A // a ≠ 0} → ℝ)
    (hy₀_zero : ∀ b, v₀ y₀ b = 0 ∧ ∀ x a, w y₀ b x a = 0)
    (hsat : ∀ s : (Fin 2 → Fin A) × (Fin (settingBound 2 A) → Fin B),
      F_eq2 e (detBehavior s.1 s.2) = 0 →
      evalAdditive h₀ u s.1 +
      ∑ y : Fin (settingBound 2 A), ∑ b : {b : Fin B // b ≠ 0},
        (if s.2 y = b.1 then evalAdditive (v₀ y b) (w y b) s.1 else 0) = 0) :
    (∀ f, evalAdditive h₀ u f = 0) ∧
    (∀ y b f, evalAdditive (v₀ y b) (w y b) f = 0) := by
  let b1 : Fin B := ⟨1, by omega⟩
  have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
  -- Helper: canonical minimizing Bob response for f: b1 where ell2 (e y) f < 0, 0 elsewhere
  let gMin (f : Fin 2 → Fin A) : Fin (settingBound 2 A) → Fin B :=
    fun y => if ell2 (e y) f < 0 then b1 else 0
  have hgMin_sat : ∀ f : Fin 2 → Fin A, F_eq2 e (detBehavior f (gMin f)) = 0 := by
    intro f
    rw [F_eq2_detBehavior]
    have hterm : ∀ y, (if gMin f y ≠ 0 then ell2 (e y) f else 0) = min 0 (ell2 (e y) f) := by
      intro y; dsimp only [gMin]
      by_cases hlt : ell2 (e y) f < 0
      · simp [hlt, hb1, min_eq_right hlt.le]
      · simp [hlt, min_eq_left (not_lt.mp hlt)]
    simp_rw [hterm]
    -- Same exact sum identity as in F_eq2_det_nonneg
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_option, Fintype.sum_prod_type]
    have hcard_nz : (Fintype.card {a : Fin A // a ≠ 0} : ℝ) = (A : ℝ) - 1 := by
      have : Fintype.card {a : Fin A // a ≠ 0} = A - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have : Fintype.card {a : Fin A // a = 0} = 1 := Fintype.card_unique
        omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    have hstar : min 0 (ell2 none f) =
        -(1 - (if f 0 ≠ 0 then (1 : ℝ) else 0) - (if f 1 ≠ 0 then 1 else 0) +
          (if f 0 ≠ 0 then 1 else 0) * (if f 1 ≠ 0 then 1 else 0)) := by
      unfold ell2
      by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;> simp [h0, h1]
    have hpair : ∀ i j : {a : Fin A // a ≠ 0},
        min 0 (ell2 (some (i, j)) f) =
        -(if f 0 = i.1 then (1 : ℝ) else 0) +
          (if f 0 = i.1 then (1 : ℝ) else 0) * (if f 1 = j.1 then 1 else 0) := by
      intro i j; unfold ell2
      by_cases h0 : f 0 = i.1 <;> by_cases h1 : f 1 = j.1 <;> simp [h0, h1]
    simp_rw [hpair]
    have hnz : ∀ x : Fin 2, (∑ a : {a : Fin A // a ≠ 0}, if f x = a.1 then (1 : ℝ) else 0) =
        if f x ≠ 0 then 1 else 0 := by
      intro x
      by_cases hfx : f x = 0
      · simp only [hfx, ne_eq, not_true_eq_false, ↓reduceIte]
        apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
      · simp only [hfx, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨f x, hfx⟩]
        · simp
        · intro a _ hne
          have : f x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, hnz 0, hnz 1, hcard_nz, hstar]
    ring
  -- Step 1: On every tie of y (ell2 (e y) f = 0), evalAdditive (v₀ y b) (w y b) f = 0.
  have htie_van : ∀ (y : Fin (settingBound 2 A)) (b : {b : Fin B // b ≠ 0}) (f : Fin 2 → Fin A),
      ell2 (e y) f = 0 → evalAdditive (v₀ y b) (w y b) f = 0 := by
    intro y b f htie
    have hgm0 : gMin f y = 0 := by simp [gMin, htie]
    let gb := Function.update (gMin f) y b.1
    have hsatb : F_eq2 e (detBehavior f gb) = 0 := by
      have h0 := hgMin_sat f
      rw [F_eq2_detBehavior] at h0 ⊢
      have hsum_eq : ∑ z : Fin (settingBound 2 A), (if gb z ≠ 0 then ell2 (e z) f else 0) =
          ∑ z : Fin (settingBound 2 A), (if gMin f z ≠ 0 then ell2 (e z) f else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
        have hrest : ∑ z ∈ Finset.univ.erase y, (if gb z ≠ 0 then ell2 (e z) f else 0) =
            ∑ z ∈ Finset.univ.erase y, (if gMin f z ≠ 0 then ell2 (e z) f else 0) := by
          apply Finset.sum_congr rfl; intro z hz
          simp [gb, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
        rw [hrest]; simp [htie]
      linarith
    have heq0 := hsat (f, gMin f) (hgMin_sat f)
    have heqb := hsat (f, gb) hsatb
    have hdiff : (∑ z, ∑ b' : {b : Fin B // b ≠ 0},
          if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) -
        (∑ z, ∑ b' : {b : Fin B // b ≠ 0},
          if gMin f z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
        evalAdditive (v₀ y b) (w y b) f := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hrest : ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
          ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if gMin f z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) := by
        apply Finset.sum_congr rfl; intro z hz
        simp [gb, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      have hy0 : ∑ b' : {b : Fin B // b ≠ 0},
          (if gMin f y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b' _; simp [hgm0, Ne.symm b'.2]
      have hyb : ∑ b' : {b : Fin B // b ≠ 0},
          (if gb y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) =
          evalAdditive (v₀ y b) (w y b) f := by
        rw [Finset.sum_eq_single b]
        · simp [gb]
        · intro b' _ hne
          have : b.1 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
          simp [gb, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    linarith
  -- Helper: split evalAdditive c₀ u' on Fin 2 → Fin A into U (f 0) + V (f 1)
  have hsplit : ∀ (c₀ : ℝ) (u' : Fin 2 → {a : Fin A // a ≠ 0} → ℝ),
      ∃ (U V : Fin A → ℝ), ∀ f : Fin 2 → Fin A, evalAdditive c₀ u' f = U (f 0) + V (f 1) := by
    intro c₀ u'
    refine ⟨fun a => c₀ + if ha : a ≠ 0 then u' 0 ⟨a, ha⟩ else 0,
            fun a => if ha : a ≠ 0 then u' 1 ⟨a, ha⟩ else 0, fun f => ?_⟩
    unfold evalAdditive
    rw [Fin.sum_univ_two]
    have hterm : ∀ x : Fin 2, (∑ a : {a : Fin A // a ≠ 0}, if f x = a.1 then u' x a else 0) =
        if hx : f x ≠ 0 then u' x ⟨f x, hx⟩ else 0 := by
      intro x
      by_cases hx : f x = 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro a _; simp [Ne.symm a.2]
      · simp only [hx, ne_eq, not_false_eq_true, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨f x, hx⟩]
        · simp
        · intro a _ hne
          have : f x ≠ a.1 := fun h => hne (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm 0, hterm 1]; ring
  -- Step 2: Ties fix evalAdditive (v₀ y b) (w y b) = lam y b * ell2 (e y)
  have hlam_ex : ∀ y b, ∃ lam : ℝ, ∀ f, evalAdditive (v₀ y b) (w y b) f = lam * ell2 (e y) f := by
    intro y b
    obtain ⟨U, V, hUV⟩ := hsplit (v₀ y b) (w y b)
    have hvan : ∀ a₁ a₂ : Fin A, ell2 (e y) ![a₁, a₂] = 0 → U a₁ + V a₂ = 0 := by
      intro a₁ a₂ htie
      have := htie_van y b ![a₁, a₂] htie
      simpa [hUV] using this
    cases he : e y with
    | some ij =>
      rcases ij with ⟨i, j⟩
      have h00 : U 0 + V 0 = 0 := hvan 0 0 (by simp [he, ell2, Ne.symm i.2, Ne.symm j.2])
      have hU_out : ∀ a₁ : Fin A, a₁ ≠ i.1 → U a₁ = U 0 := by
        intro a₁ ha₁
        have := hvan a₁ 0 (by simp [he, ell2, ha₁, Ne.symm j.2])
        linarith
      have hV_out : ∀ a₂ : Fin A, a₂ ≠ j.1 → V a₂ = V 0 := by
        intro a₂ ha₂
        have := hvan 0 a₂ (by simp [he, ell2, Ne.symm i.2, ha₂])
        linarith
      have hij : U i.1 + V j.1 = 0 := hvan i.1 j.1 (by simp [he, ell2])
      refine ⟨-(U i.1 - U 0), fun f => ?_⟩
      rw [hUV, ell2]
      by_cases h0 : f 0 = i.1 <;> by_cases h1 : f 1 = j.1
      · simp [h0, h1, hij]
      · simp [h0, h1, hV_out (f 1) h1]; linarith
      · simp [h0, h1, hU_out (f 0) h0]; linarith
      · simp [h0, h1, hU_out (f 0) h0, hV_out (f 1) h1]; linarith
    | none =>
      have hU_nz : ∀ a₁ : Fin A, a₁ ≠ 0 → U a₁ = -V 0 := by
        intro a₁ ha₁
        have := hvan a₁ 0 (by simp [he, ell2, ha₁])
        linarith
      have hV_nz : ∀ a₂ : Fin A, a₂ ≠ 0 → V a₂ = -U 0 := by
        intro a₂ ha₂
        have := hvan 0 a₂ (by simp [he, ell2, ha₂])
        linarith
      refine ⟨-(U 0 + V 0), fun f => ?_⟩
      rw [hUV, ell2]
      by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0
      · simp [h0, h1]
      · simp [h0, h1, hV_nz (f 1) h1]
      · simp [h0, h1, hU_nz (f 0) h0]
      · simp [h0, h1, hU_nz (f 0) h0, hV_nz (f 1) h1]
  choose lam hlam using hlam_ex
  -- Step 3: lam y b is independent of b ≠ 0 (since every y has an f with ell2 (e y) f = -1)
  have hlam_indep : ∀ y (b : {b : Fin B // b ≠ 0}), lam y b = lam y ⟨b1, hb1⟩ := by
    intro y b
    have hex_neg : ∃ f : Fin 2 → Fin A, ell2 (e y) f = -1 := by
      cases he : e y with
      | some ij => exact ⟨![ij.1.1, 0], by simp [ell2, Ne.symm ij.2.2]⟩
      | none => exact ⟨![0, 0], by simp [ell2]⟩
    rcases hex_neg with ⟨f, hf⟩
    have hlt : ell2 (e y) f < 0 := by linarith
    let gb := Function.update (gMin f) y b.1
    have hsatb : F_eq2 e (detBehavior f gb) = 0 := by
      have h0 := hgMin_sat f
      rw [F_eq2_detBehavior] at h0 ⊢
      have hsum_eq : ∑ z : Fin (settingBound 2 A), (if gb z ≠ 0 then ell2 (e z) f else 0) =
          ∑ z : Fin (settingBound 2 A), (if gMin f z ≠ 0 then ell2 (e z) f else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
        have hrest : ∑ z ∈ Finset.univ.erase y, (if gb z ≠ 0 then ell2 (e z) f else 0) =
            ∑ z ∈ Finset.univ.erase y, (if gMin f z ≠ 0 then ell2 (e z) f else 0) := by
          apply Finset.sum_congr rfl; intro z hz
          simp [gb, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
        rw [hrest]; simp [gb, b.2, gMin, hlt, hb1]
      linarith
    have heq0 := hsat (f, gMin f) (hgMin_sat f)
    have heqb := hsat (f, gb) hsatb
    have hdiff : (∑ z, ∑ b' : {b : Fin B // b ≠ 0},
          if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) -
        (∑ z, ∑ b' : {b : Fin B // b ≠ 0},
          if gMin f z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
        (lam y b - lam y ⟨b1, hb1⟩) * (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hrest : ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if gb z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) =
          ∑ z ∈ Finset.univ.erase y, ∑ b' : {b : Fin B // b ≠ 0},
            (if gMin f z = b'.1 then evalAdditive (v₀ z b') (w z b') f else 0) := by
        apply Finset.sum_congr rfl; intro z hz
        simp [gb, Function.update_of_ne (Finset.ne_of_mem_erase hz)]
      have hyb : ∑ b' : {b : Fin B // b ≠ 0},
          (if gb y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) = lam y b * (-1) := by
        rw [Finset.sum_eq_single b]
        · simp [gb, hlam y b f, hf]
        · intro b' _ hne
          have : b.1 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
          simp [gb, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hy1 : ∑ b' : {b : Fin B // b ≠ 0},
          (if gMin f y = b'.1 then evalAdditive (v₀ y b') (w y b') f else 0) = lam y ⟨b1, hb1⟩ * (-1) := by
        rw [Finset.sum_eq_single ⟨b1, hb1⟩]
        · simp [gMin, hlam y ⟨b1, hb1⟩ f, hf]
        · intro b' _ hne
          have : b1 ≠ b'.1 := fun h => hne (Subtype.ext h.symm)
          simp [gMin, hlt, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    linarith
  -- Step 4: Equality of all lam y = lam (e.symm none) via h(a₁, a₂) = U a₁ + V a₂
  let lamY (y : Fin (settingBound 2 A)) : ℝ := lam y ⟨b1, hb1⟩
  obtain ⟨U, V, hUV⟩ := hsplit h₀ u
  have hformula : ∀ f : Fin 2 → Fin A,
      U (f 0) + V (f 1) = ∑ y : Fin (settingBound 2 A), if ell2 (e y) f < 0 then lamY y else 0 := by
    intro f
    have h0 := hsat (f, gMin f) (hgMin_sat f)
    rw [hUV] at h0
    have hsum : (∑ y, ∑ b : {b : Fin B // b ≠ 0},
          if gMin f y = b.1 then evalAdditive (v₀ y b) (w y b) f else 0) =
        ∑ y, if ell2 (e y) f < 0 then -lamY y else 0 := by
      apply Finset.sum_congr rfl; intro y _
      by_cases hlt : ell2 (e y) f < 0
      · have hell_m1 : ell2 (e y) f = -1 := by
          cases he : e y with
          | some ij =>
            rw [he] at hlt; simp only [ell2] at hlt ⊢
            by_cases h1 : f 0 = ij.1.1 <;> by_cases h2 : f 1 = ij.2.1 <;>
              simp [h1, h2] at hlt ⊢; linarith
          | none =>
            rw [he] at hlt; simp only [ell2] at hlt ⊢
            by_cases h1 : f 0 = 0 <;> by_cases h2 : f 1 = 0 <;>
              simp [h1, h2] at hlt ⊢; linarith
        simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨b1, hb1⟩]
        · simp [gMin, hlam y ⟨b1, hb1⟩ f, hell_m1, lamY]
        · intro b _ hne
          have : b1 ≠ b.1 := fun h => hne (Subtype.ext h.symm)
          simp [gMin, hlt, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hlt, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b _; simp [gMin, hlt, Ne.symm b.2]
    rw [hsum] at h0
    have hneg : (∑ y, if ell2 (e y) f < 0 then -lamY y else 0) =
        -(∑ y, if ell2 (e y) f < 0 then lamY y else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    linarith
  let yStar := e.symm none
  have h00 : U 0 + V 0 = lamY yStar := by
    have := hformula ![0, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, Finset.sum_eq_single yStar]
    · simp [yStar, ell2]
    · intro y _ hy
      cases h : e y with
      | none => exact absurd (by dsimp only [yStar]; rw [← h]; simp) hy
      | some ij => simp [ell2, Ne.symm ij.1.2, Ne.symm ij.2.2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0j : ∀ j : {a : Fin A // a ≠ 0}, U 0 + V j.1 = 0 := by
    intro j
    have := hformula ![0, j.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this]
    apply Finset.sum_eq_zero; intro y _
    cases h : e y with
    | none => simp [ell2, Matrix.cons_val_zero, Matrix.cons_val_one, j.2]
    | some ij =>
      simp only [ell2, Matrix.cons_val_zero, Matrix.cons_val_one, Ne.symm ij.1.2, ↓reduceIte, neg_zero, zero_add]
      by_cases hj : j.1 = ij.2.1 <;> simp [hj]
  have hlam_eq_star : ∀ i j : {a : Fin A // a ≠ 0}, lamY (e.symm (some (i, j))) = lamY yStar := by
    intro i j
    have hi0 := hformula ![i.1, 0]
    have hij := hformula ![i.1, j.1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hij
    let yij := e.symm (some (i, j))
    have hdiff : (∑ y, if ell2 (e y) ![i.1, 0] < 0 then lamY y else 0) -
        (∑ y, if ell2 (e y) ![i.1, j.1] < 0 then lamY y else 0) = lamY yij := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yij),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ yij)]
      have hrest : ∑ y ∈ Finset.univ.erase yij, (if ell2 (e y) ![i.1, 0] < 0 then lamY y else 0) =
          ∑ y ∈ Finset.univ.erase yij, (if ell2 (e y) ![i.1, j.1] < 0 then lamY y else 0) := by
        apply Finset.sum_congr rfl; intro y hy
        cases h : e y with
        | none => simp [ell2, i.2, j.2]
        | some pq =>
          rcases pq with ⟨p, q⟩
          by_cases hpi : i.1 = p.1
          · have hqj : j.1 ≠ q.1 := by
              intro hq; apply Finset.ne_of_mem_erase hy
              apply e.injective
              rw [h, e.apply_symm_apply]
              congr 1; exact Prod.ext (Subtype.ext hpi.symm) (Subtype.ext hq.symm)
            simp only [ell2, Matrix.cons_val_zero, Matrix.cons_val_one, hpi, ↓reduceIte,
              Ne.symm q.2, hqj, add_zero]
          · simp only [ell2, Matrix.cons_val_zero, Matrix.cons_val_one, hpi, ↓reduceIte,
              neg_zero, zero_add, Ne.symm q.2]
            by_cases hj : j.1 = q.1 <;> simp [hj]
      have h1 : (if ell2 (e yij) ![i.1, 0] < 0 then lamY yij else 0) = lamY yij := by
        simp [yij, ell2, Ne.symm j.2]
      have h2 : (if ell2 (e yij) ![i.1, j.1] < 0 then lamY yij else 0) = 0 := by
        simp [yij, ell2]
      linarith
    have hVj := h0j j
    linarith
  have hall_lam : ∀ y, lamY y = lamY yStar := by
    intro y
    cases h : e y with
    | none =>
      have : y = yStar := by apply e.injective; rw [h, e.apply_symm_apply]
      rw [this]
    | some ij =>
      have : y = e.symm (some ij) := by apply e.injective; rw [h, e.apply_symm_apply]
      rw [this]; exact hlam_eq_star ij.1 ij.2
  -- Step 5: At y₀, evalAdditive (v₀ y₀ b1) (w y₀ b1) = 0 => lamY y₀ = 0 => lamY yStar = 0 => all 0!
  have hstar_zero : lamY yStar = 0 := by
    have hex_neg : ∃ f : Fin 2 → Fin A, ell2 (e y₀) f = -1 := by
      cases he : e y₀ with
      | some ij => exact ⟨![ij.1.1, 0], by simp [ell2, Ne.symm ij.2.2]⟩
      | none => exact ⟨![0, 0], by simp [ell2]⟩
    rcases hex_neg with ⟨f, hf⟩
    have h1 := hlam y₀ ⟨b1, hb1⟩ f
    rw [hf] at h1
    have h2 : evalAdditive (v₀ y₀ ⟨b1, hb1⟩) (w y₀ ⟨b1, hb1⟩) f = 0 := by
      simp [evalAdditive, (hy₀_zero ⟨b1, hb1⟩).1, (hy₀_zero ⟨b1, hb1⟩).2]
    have h3 : lamY y₀ = 0 := by dsimp [lamY]; linarith
    rw [← hall_lam y₀, h3]
  refine ⟨fun f => ?_, fun y b f => ?_⟩
  · rw [hUV, hformula]
    apply Finset.sum_eq_zero; intro y _
    simp [hall_lam y, hstar_zero]
  · rw [hlam y b f, hlam_indep y b]
    have : lam y ⟨b1, hb1⟩ = 0 := by simpa [lamY, hstar_zero] using hall_lam y
    rw [this, zero_mul]

/-- Complete proof for $X = 2, A \ge 2, B \ge 2$. -/
lemma main_eq2 {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Behavior 2 A (settingBound 2 A) B,
      IsQuantum p ∧ ¬ IsLocalOn Finset.univ p ∧
      ∀ y₀ : Fin (settingBound 2 A), IsLocalOn (Finset.univ.erase y₀) p := by
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have hcard : Fintype.card (Setting2 A) = settingBound 2 A := card_setting2 hA
  let e : Fin (settingBound 2 A) ≃ Setting2 A :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Setting2 A)).symm
  have hK2 : 2 ≤ settingBound 2 A := by
    rw [← hcard, Fintype.card_option, Fintype.card_prod]
    have hsub : 1 ≤ Fintype.card {a : Fin A // a ≠ 0} := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {a : Fin A // a = 0} = 1 := Fintype.card_unique
      omega
    nlinarith
  -- Construct 2-qubit quantum violator q_eq2
  let a1 : {a : Fin A // a ≠ 0} := ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩
  let M : Fin 2 → Fin A → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    if x = 0 then embedPOVM2 PZ0 PZ1 else embedPOVM2 PX0 PX1
  have hM : ∀ x, IsPOVM (M x) := by
    intro x; dsimp only [M]; split_ifs
    · exact isPOVM_embedPOVM2 hA (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) PZ_add
    · exact isPOVM_embedPOVM2 hA (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) PX_add
  let N : Fin (settingBound 2 A) → Fin B → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    match e y with
    | none => embedPOVM2 QPlus1 QPlus0
    | some (i, j) =>
      if i = a1 then (if j = a1 then embedPOVM2 QMinus0 QMinus1 else embedPOVM2 0 1)
      else embedPOVM2 1 0
  have hN : ∀ y, IsPOVM (N y) := by
    intro y; dsimp only [N]
    cases e y with
    | none => exact isPOVM_embedPOVM2 hB (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) (by rw [add_comm]; exact QPlus_add)
    | some ij =>
      rcases ij with ⟨i, j⟩
      dsimp only
      split_ifs
      · exact isPOVM_embedPOVM2 hB (rank1Proj_posSemidef _) (rank1Proj_posSemidef _) QMinus_add
      · exact isPOVM_embedPOVM2 hB Matrix.PosSemidef.zero Matrix.PosSemidef.one (zero_add 1)
      · exact isPOVM_embedPOVM2 hB Matrix.PosSemidef.one Matrix.PosSemidef.zero (add_zero 1)
  have hreal : ∀ a b x y, ((rhoPhiPlus * (M x a ⊗ₖ N y b)).trace).im = 0 := by
    intro a b x y
    apply trace_im_zero_of_real
    · intro i j; dsimp only [M]; split_ifs <;> dsimp only [embedPOVM2] <;> split_ifs <;>
        first | exact rank1Proj_im_zero _ i j | exact zero_im_zero i j
    · intro i j; dsimp only [N]
      cases e y with
      | none => dsimp only [embedPOVM2]; split_ifs <;>
          first | exact rank1Proj_im_zero _ i j | exact zero_im_zero i j
      | some ij =>
        rcases ij with ⟨p, q'⟩; dsimp only; split_ifs <;> dsimp only [embedPOVM2] <;> split_ifs <;>
          first | exact rank1Proj_im_zero _ i j | exact one_im_zero i j | exact zero_im_zero i j
  let q := twoQubitBehavior M N
  have hq : IsQuantum q := isQuantum_twoQubitBehavior M N hM hN hreal
  -- Evaluate F_eq2 e q = (1 - sqrt 2) / 2 < 0
  have hFq : F_eq2 e q < 0 := by
    let b1 : Fin B := ⟨1, by omega⟩
    have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
    have hq_a_gt1 : ∀ (a : {a : Fin A // a ≠ 0}) b x y, a ≠ a1 → q a.1 b x y = 0 := by
      intro a b x y hne
      have hv0 : a.1.val ≠ 0 := fun h => a.2 (Fin.ext h)
      have hv1 : a.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
      have hM0 : M x a.1 = 0 := by dsimp only [M]; split_ifs <;> simp [embedPOVM2, hv0, hv1]
      simp [q, twoQubitBehavior, hM0]
    have hq_b_gt1 : ∀ a (b : {b : Fin B // b ≠ 0}) x y, b ≠ ⟨b1, hb1⟩ → q a b.1 x y = 0 := by
      intro a b x y hne
      have hv0 : b.1.val ≠ 0 := fun h => b.2 (Fin.ext h)
      have hv1 : b.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
      have hN0 : N y b.1 = 0 := by
        dsimp only [N]; cases e y with
        | none => simp [embedPOVM2, hv0, hv1]
        | some ij => rcases ij with ⟨p, q'⟩; dsimp only; split_ifs <;> simp [embedPOVM2, hv0, hv1]
      simp [q, twoQubitBehavior, hN0]
    have hq_mA : ∀ x y, (∑ a : {a : Fin A // a ≠ 0}, ∑ b : Fin B, q a.1 b x y) = 1 / 2 := by
      intro x y
      rw [Finset.sum_eq_single a1]
      · have hsumC : (∑ b : Fin B, (q a1.1 b x y : ℂ)) =
            (rhoPhiPlus * (M x a1.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
          have htr : ∀ b, (q a1.1 b x y : ℂ) = (rhoPhiPlus * (M x a1.1 ⊗ₖ N y b)).trace := by
            intro b; apply Complex.ext <;> simp [q, twoQubitBehavior, hreal a1.1 b x y]
          simp_rw [htr, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_right, (hN y).2]
        have hre := congrArg Complex.re hsumC
        simp only [Complex.re_sum, Complex.ofReal_re] at hre
        rw [hre]
        fin_cases x
        · change (rhoPhiPlus * (M 0 a1.1 ⊗ₖ 1)).trace.re = 1 / 2
          have hM1 : M 0 a1.1 = PZ1 := by simp [M, embedPOVM2, a1]
          rw [hM1, PZ1, trace_rhoPhiPlus_rank1_one]; simp
        · change (rhoPhiPlus * (M 1 a1.1 ⊗ₖ 1)).trace.re = 1 / 2
          have hM1 : M 1 a1.1 = PX1 := by simp [M, embedPOVM2, a1]
          rw [hM1, PX1, trace_rhoPhiPlus_rank1_one]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re, neg_sq]
          have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hne]; linarith [hsq]
      · intro a _ hne; apply Finset.sum_eq_zero; intro b _; exact hq_a_gt1 a b x y hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq_mB : ∀ y, ∑ a : Fin A, q a b1 0 y =
        ((rhoPhiPlus * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N y b1)).trace).re := by
      intro y
      have hsumC : (∑ a : Fin A, (q a b1 0 y : ℂ)) =
          (rhoPhiPlus * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ N y b1)).trace := by
        have htr : ∀ a, (q a b1 0 y : ℂ) = (rhoPhiPlus * (M 0 a ⊗ₖ N y b1)).trace := by
          intro a; apply Complex.ext <;> simp [q, twoQubitBehavior, hreal a b1 0 y]
        simp_rw [htr, ← Matrix.trace_sum, ← Finset.mul_sum, kronecker_sum_left, (hM 0).2]
      have := congrArg Complex.re hsumC; simpa using this
    unfold F_eq2
    dsimp only
    rw [hq_mA 0, hq_mA 1]
    -- Reduce inner sum over b ≠ 0 to b1, then reindex y via e.symm
    have hinner : ∀ y : Fin (settingBound 2 A),
        (∑ b : {b : Fin B // b ≠ 0}, match e y with
          | some (i, j) => -q i.1 b.1 0 y + q j.1 b.1 1 y
          | none => (∑ a : {a : Fin A // a ≠ 0}, q a.1 b.1 0 y) +
                    (∑ a : {a : Fin A // a ≠ 0}, q a.1 b.1 1 y) - (∑ a : Fin A, q a b.1 0 y)) =
        match e y with
          | some (i, j) => -q i.1 b1 0 y + q j.1 b1 1 y
          | none => q a1.1 b1 0 y + q a1.1 b1 1 y - (∑ a : Fin A, q a b1 0 y) := by
      intro y
      rw [Finset.sum_eq_single ⟨b1, hb1⟩]
      · cases e y with
        | some ij => rfl
        | none =>
          have hs0 : (∑ a : {a : Fin A // a ≠ 0}, q a.1 b1 0 y) = q a1.1 b1 0 y := by
            rw [Finset.sum_eq_single a1]
            · intro a _ hne; exact hq_a_gt1 a b1 0 y hne
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs1 : (∑ a : {a : Fin A // a ≠ 0}, q a.1 b1 1 y) = q a1.1 b1 1 y := by
            rw [Finset.sum_eq_single a1]
            · intro a _ hne; exact hq_a_gt1 a b1 1 y hne
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs0, hs1]
      · intro b _ hne
        cases e y with
        | some ij => simp [hq_b_gt1 _ b _ y hne]
        | none => simp [hq_b_gt1 _ b _ y hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_option, Fintype.sum_prod_type]
    -- (1) Evaluate none (*) contribution = -sqrt 2 / 4
    have hstar : q a1.1 b1 0 (e.symm none) + q a1.1 b1 1 (e.symm none) -
        (∑ a : Fin A, q a b1 0 (e.symm none)) = -Real.sqrt 2 / 4 := by
      have hN1 : N (e.symm none) b1 = QPlus0 := by simp [N, embedPOVM2, b1]
      have hmB : ∑ a : Fin A, q a b1 0 (e.symm none) = 1 / 2 := by
        rw [hq_mB, hN1, QPlus0, trace_rhoPhiPlus_one_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
        linarith [c8_sq_add_s8_sq]
      have hq0 : q a1.1 b1 0 (e.symm none) = s8 ^ 2 / 2 := by
        dsimp only [q, twoQubitBehavior]
        have hM1 : M 0 a1.1 = PZ1 := by simp [M, embedPOVM2, a1]
        rw [hM1, hN1, PZ1, QPlus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]; ring
      have hq1 : q a1.1 b1 1 (e.symm none) = (c8 - s8) ^ 2 / 4 := by
        dsimp only [q, twoQubitBehavior]
        have hM1 : M 1 a1.1 = PX1 := by simp [M, embedPOVM2, a1]
        rw [hM1, hN1, PX1, QPlus0, trace_rhoPhiPlus_rank1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; nlinarith [hsq]
      have hs8 : s8 ^ 2 = (2 - Real.sqrt 2) / 4 := by
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        exact Real.sq_sqrt (by linarith)
      have hcs : (c8 - s8) ^ 2 = 1 - Real.sqrt 2 / 2 := by
        nlinarith [c8_sq_add_s8_sq, two_mul_c8_s8]
      linarith
    -- (2) Evaluate pairs (i, j): only i = a1 is nonzero!
    have hpairs : (∑ i : {a : Fin A // a ≠ 0}, ∑ j : {a : Fin A // a ≠ 0},
        (-q i.1 b1 0 (e.symm (some (i, j))) + q j.1 b1 1 (e.symm (some (i, j))))) =
        -Real.sqrt 2 / 4 - ((A : ℝ) - 2) * (1 / 2) := by
      rw [Finset.sum_eq_single a1]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a1)]
        have ha1a1 : -q a1.1 b1 0 (e.symm (some (a1, a1))) + q a1.1 b1 1 (e.symm (some (a1, a1))) =
            -Real.sqrt 2 / 4 := by
          have hN1 : N (e.symm (some (a1, a1))) b1 = QMinus1 := by simp [N, embedPOVM2, b1]
          have hq0 : q a1.1 b1 0 (e.symm (some (a1, a1))) = c8 ^ 2 / 2 := by
            dsimp only [q, twoQubitBehavior]
            have hM1 : M 0 a1.1 = PZ1 := by simp [M, embedPOVM2, a1]
            rw [hM1, hN1, PZ1, QMinus1, trace_rhoPhiPlus_rank1]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]; ring
          have hq1 : q a1.1 b1 1 (e.symm (some (a1, a1))) = (s8 - c8) ^ 2 / 4 := by
            dsimp only [q, twoQubitBehavior]
            have hM1 : M 1 a1.1 = PX1 := by simp [M, embedPOVM2, a1]
            rw [hM1, hN1, PX1, QMinus1, trace_rhoPhiPlus_rank1]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hne]; nlinarith [hsq]
          have hc8 : c8 ^ 2 = (2 + Real.sqrt 2) / 4 := Real.sq_sqrt (by positivity)
          have hcs : (s8 - c8) ^ 2 = 1 - Real.sqrt 2 / 2 := by
            nlinarith [c8_sq_add_s8_sq, two_mul_c8_s8]
          linarith
        have hrest : (∑ j ∈ Finset.univ.erase a1,
            (-q a1.1 b1 0 (e.symm (some (a1, j))) + q j.1 b1 1 (e.symm (some (a1, j))))) =
            -((A : ℝ) - 2) * (1 / 2) := by
          have hcongr : ∀ j ∈ Finset.univ.erase a1,
              (-q a1.1 b1 0 (e.symm (some (a1, j))) + q j.1 b1 1 (e.symm (some (a1, j)))) = -(1 / 2) := by
            intro j hj
            have hjne : j ≠ a1 := Finset.ne_of_mem_erase hj
            rw [hq_a_gt1 j b1 1 _ hjne, add_zero]
            have hN1 : N (e.symm (some (a1, j))) b1 = 1 := by simp [N, hjne, embedPOVM2, b1]
            have hM1 : M 0 a1.1 = PZ1 := by simp [M, embedPOVM2, a1]
            dsimp only [q, twoQubitBehavior]
            rw [hM1, hN1, PZ1, trace_rhoPhiPlus_rank1_one]; simp
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ a1), Finset.card_univ]
          have hcard_nz : Fintype.card {a : Fin A // a ≠ 0} = A - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin]
            have : Fintype.card {a : Fin A // a = 0} = 1 := Fintype.card_unique
            omega
          rw [hcard_nz, Nat.sub_sub, Nat.cast_sub hA]
          ring
        linarith
      · intro i _ hi
        apply Finset.sum_eq_zero; intro j _
        have hN0 : N (e.symm (some (i, j))) b1 = 0 := by simp [N, hi, embedPOVM2, b1]
        simp [q, twoQubitBehavior, hN0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstar, hpairs]
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  -- Apply Master Theorem with Vsat = all F_eq2-saturating deterministic strategies!
  classical
  let Vsat : Finset ((Fin 2 → Fin A) × (Fin (settingBound 2 A) → Fin B)) :=
    Finset.univ.filter fun s => F_eq2 e (detBehavior s.1 s.2) = 0
  have hVsat_ne : Vsat.Nonempty := by
    let b1 : Fin B := ⟨1, by omega⟩
    have hb1 : b1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b1] at this
    let g0 : Fin (settingBound 2 A) → Fin B := fun y => if e y = none then b1 else 0
    refine ⟨(fun _ => 0, g0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [F_eq2_detBehavior, Finset.sum_eq_single (e.symm none)]
    · simp [g0, hb1, ell2]
    · intro y _ hy
      have hne : e y ≠ none := fun h => hy (by rw [← h]; simp)
      simp [g0, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact exists_sharp_behavior_of_facet hK2 (F_eq2 e)
    (F_eq2_local_nonneg hA e) (F_eq2_combo e) (F_eq2_avg e)
    q hq hFq Vsat hVsat_ne
    (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun y₀ h₀ u v₀ w hy₀ hsat =>
      uniqueness_eq2 hA hB e y₀ h₀ u v₀ w hy₀
        (fun s hs => hsat s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)))

end CaseEq2

/-! ## Section 5: Main Theorem -/

/-- Sharpness of the Bell locality setting bound for finite-dimensional quantum correlations:
for every $X, A, B \ge 2$ with $K = A^X - X(A - 1)$, there exists a finite-dimensional quantum
behavior $p(a, b \mid x, y)$ that is nonlocal on all $K$ Bob settings and becomes local on
$[K] \setminus \{y_0\}$ for every $y_0 \in [K]$. -/
theorem main :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (settingBound X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn Finset.univ p ∧
        ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  intro X A B hX hA hB
  rcases eq_or_lt_of_le hX with rfl | hX3
  · exact main_eq2 hA hB
  · exact main_ge3 hX3 hA hB

end OMA.Physics.sharp_quantum_bell_setting_bound

