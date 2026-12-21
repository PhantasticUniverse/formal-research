import Mathlib

/-!
# A correction and a divisibility theorem for Sun's Legendre determinants

Complete Lean 4 formalization of:
  "A correction and a divisibility theorem for Sun's Legendre determinants"
  (Xavier Butler, 2026)

Covers:
1. General matrix identities (bordered determinant expansion, rank-1 Matrix Determinant Lemma
   without invertibility hypotheses, invariance of the rank-1 adjugate contraction,
   row/column border reduction, and Jacobi's complementary principal minor identity).
2. Elementary Jacobsthal-sum derivation of the Fourier block identities (Section 1.1) for
   both `p ≡ 3 [MOD 4]` and `p ≡ 1 [MOD 4]` (`B u = -v`, `Bᵀ v = -u`, `B Bᵀ = p I - 2 v vᵀ`,
   `B⁻¹`, and `D² = p I`).
3. Border expansion (Equation (4)) for arbitrary principal deletions `R ⊆ I`.
4. Proposition 2 (`prop:complement`): complementary minor formulas for arbitrary `R ⊆ I`
   in both parities, plus the even-parity single-deletion formula.
5. Theorem 1 (`thm:correction`): integrality of `a_r`, Equation (1) for every `r ∈ I`,
   the corrected Equation (3.25) at `r = m`, `(det B)^2 = p^((p-3)/2)`, and the explicit
   `p = 7` counterexample `det M_{\widehat 3}(0,0,1,0) = -8`.
6. Theorem 3 (`thm:divisibility`): exact evaluation `det D = (-p)^((p-1)/4)`, divisibility
   `4 ∣ vᵀ D v`, Sun's Conjecture 3.7(ii) for all `p ≡ 1 [MOD 4]`, and the explicit
   kernel-verified evaluation `vᵀ D v = -32`, `x_41 = 8`, `det M_{3.20}(1, 1) = 32 * 41^9`
   at `p = 41`.
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace SunLegendreDeterminants

/-! ## Section 0: General Matrix Identities -/

section MatrixLemmas

variable {R : Type*} [CommRing R]

private lemma det_fromBlocks_border_of_regular {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (hA : IsLeftRegular A.det) (x : R) (u v : α → R) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x)
      (Matrix.replicateRow Unit v) (Matrix.replicateCol Unit u) A).det =
    x * A.det - v ⬝ᵥ A.adjugate *ᵥ u := by
  by_cases hne : Nonempty α
  · have hcard : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr hne
    let X : Matrix Unit Unit R := Matrix.of fun _ _ => x
    let V : Matrix Unit α R := Matrix.replicateRow Unit v
    let U : Matrix α Unit R := Matrix.replicateCol Unit u
    let M : Matrix (Unit ⊕ α) (Unit ⊕ α) R := Matrix.fromBlocks X V U A
    let N : Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
      Matrix.fromBlocks (A.det • (1 : Matrix Unit Unit R)) 0 (-(A.adjugate * U)) A.adjugate
    have hMN : M * N =
        Matrix.fromBlocks (A.det • X - V * A.adjugate * U) (V * A.adjugate)
          0 (A.det • (1 : Matrix α α R)) := by
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
      · simp
      · simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc,
          Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel]
      · simp [Matrix.mul_adjugate]
    have hdet := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁] at hdet
    have hN11 : (A.det • (1 : Matrix Unit Unit R)).det = A.det := by
      simp [Matrix.det_unique]
    have hAdj : A.adjugate.det = A.det ^ (Fintype.card α - 1) := Matrix.det_adjugate A
    have hR22 : (A.det • (1 : Matrix α α R)).det = A.det ^ Fintype.card α := by
      simp
    have hR11 : (A.det • X - V * A.adjugate * U).det =
        x * A.det - v ⬝ᵥ A.adjugate *ᵥ u := by
      rw [Matrix.det_unique]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.mul_apply, V, U, X, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
        dotProduct, mulVec]
      rw [mul_comm A.det x]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hN11, hAdj, hR22, hR11] at hdet
    have hpow : A.det * A.det ^ (Fintype.card α - 1) = A.det ^ Fintype.card α := by
      rw [← pow_succ', Nat.sub_add_cancel hcard]
    rw [hpow] at hdet
    exact (hA.pow (Fintype.card α)) (by simpa [mul_comm] using hdet)
  · have : IsEmpty α := not_nonempty_iff.mp hne
    have heq : (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x)
        (Matrix.replicateRow Unit v) (Matrix.replicateCol Unit u) A) =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x) 0 0 A := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => exact isEmptyElim j
      | inr i => exact isEmptyElim i
    rw [heq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
    simp [dotProduct]

/-- General bordered determinant formula over any commutative ring (no invertibility required). -/
theorem det_fromBlocks_border {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (x : R) (u v : α → R) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x)
      (Matrix.replicateRow Unit v) (Matrix.replicateCol Unit u) A).det =
    x * A.det - v ⬝ᵥ A.adjugate *ᵥ u := by
  let AX : Matrix α α R[X] := (Polynomial.X : R[X]) • (1 : Matrix α α R[X]) + A.map (Polynomial.C : R → R[X])
  have hchar : AX.det = (-A).charpoly := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [AX, h, sub_eq_add_neg]
  have hreg : IsLeftRegular AX.det := by
    rw [hchar]
    exact (Matrix.charpoly_monic (-A)).isRegular.left
  have hpoly := det_fromBlocks_border_of_regular AX hreg (Polynomial.C x)
    (fun i => Polynomial.C (u i)) (fun i => Polynomial.C (v i))
  have hev := congrArg (Polynomial.eval (0 : R)) hpoly
  have hAX0 : AX.map (Polynomial.eval (0 : R)) = A := by
    ext i j
    by_cases h : i = j <;> simp [AX, h]
  have hLHS : Polynomial.eval 0 (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => Polynomial.C x)
        (Matrix.replicateRow Unit (fun i => Polynomial.C (v i)))
        (Matrix.replicateCol Unit (fun i => Polynomial.C (u i))) AX).det =
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x)
        (Matrix.replicateRow Unit v) (Matrix.replicateCol Unit u) A).det := by
    change (Polynomial.evalRingHom (0 : R)) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => simp
      | inr j => simp
    | inr i => cases j with
      | inl j => simp
      | inr j => by_cases h : i = j <;> simp [AX, h]
  have hRHS : Polynomial.eval 0 (Polynomial.C x * AX.det -
        (fun i => Polynomial.C (v i)) ⬝ᵥ AX.adjugate *ᵥ (fun i => Polynomial.C (u i))) =
      x * A.det - v ⬝ᵥ A.adjugate *ᵥ u := by
    have hdet0 : Polynomial.eval 0 AX.det = A.det := by
      change (Polynomial.evalRingHom (0 : R)) AX.det = A.det
      rw [RingHom.map_det]
      exact congrArg Matrix.det hAX0
    have hadj0 : AX.adjugate.map (Polynomial.evalRingHom (0 : R)) = A.adjugate := by
      change (Polynomial.evalRingHom (0 : R)).mapMatrix AX.adjugate = A.adjugate
      rw [RingHom.map_adjugate]
      exact congrArg Matrix.adjugate hAX0
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hdet0]
    congr 1
    simp only [dotProduct, mulVec, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have hij := congrFun (congrFun hadj0 i) j
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom] at hij
    rw [hij]
  rw [hLHS, hRHS] at hev
  exact hev

/-- General rank-1 Matrix Determinant Lemma over any commutative ring (no invertibility required). -/
theorem det_add_vecMulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (u v : α → R) :
    (A + Matrix.vecMulVec u v).det = A.det + v ⬝ᵥ A.adjugate *ᵥ u := by
  have h1 : A + Matrix.vecMulVec u v =
      A - Matrix.replicateCol Unit u * Matrix.replicateRow Unit (-v) := by
    ext i j
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply, sub_eq_add_neg]
  rw [h1, ← Matrix.det_fromBlocks_one₁₁]
  have h1' : (1 : Matrix Unit Unit R) = Matrix.of fun _ _ : Unit => (1 : R) := by
    ext i j; simp
  rw [h1', det_fromBlocks_border]
  simp [dotProduct, sub_eq_add_neg]

/-- Scaled rank-1 Matrix Determinant Lemma. -/
theorem det_add_smul_vecMulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (t : R) (u v : α → R) :
    (A + t • Matrix.vecMulVec u v).det = A.det + t * (v ⬝ᵥ A.adjugate *ᵥ u) := by
  have h : t • Matrix.vecMulVec u v = Matrix.vecMulVec (t • u) v := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [h, det_add_vecMulVec]
  simp [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The adjugate contraction `vᵀ adj(A + w v vᵀ) v` is independent of `w`. -/
theorem adjugate_contraction_add_smul_vecMulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α R) (w : R) (v : α → R) :
    v ⬝ᵥ (A + w • Matrix.vecMulVec v v).adjugate *ᵥ v = v ⬝ᵥ A.adjugate *ᵥ v := by
  have h1 : (A + (w + 1) • Matrix.vecMulVec v v).det =
      (A + w • Matrix.vecMulVec v v).det +
        v ⬝ᵥ (A + w • Matrix.vecMulVec v v).adjugate *ᵥ v := by
    have : A + (w + 1) • Matrix.vecMulVec v v =
        (A + w • Matrix.vecMulVec v v) + Matrix.vecMulVec v v := by
      rw [add_smul, one_smul, add_assoc]
    rw [this, det_add_vecMulVec]
  have h2 : (A + (w + 1) • Matrix.vecMulVec v v).det =
      A.det + (w + 1) * (v ⬝ᵥ A.adjugate *ᵥ v) :=
    det_add_smul_vecMulVec A (w + 1) v v
  have h3 : (A + w • Matrix.vecMulVec v v).det =
      A.det + w * (v ⬝ᵥ A.adjugate *ᵥ v) :=
    det_add_smul_vecMulVec A w v v
  rw [h2, h3] at h1
  have h4 : A.det + w * (v ⬝ᵥ A.adjugate *ᵥ v) +
      v ⬝ᵥ (A + w • Matrix.vecMulVec v v).adjugate *ᵥ v =
      A.det + w * (v ⬝ᵥ A.adjugate *ᵥ v) + v ⬝ᵥ A.adjugate *ᵥ v := by
    calc A.det + w * (v ⬝ᵥ A.adjugate *ᵥ v) +
          v ⬝ᵥ (A + w • Matrix.vecMulVec v v).adjugate *ᵥ v
        = A.det + (w + 1) * (v ⬝ᵥ A.adjugate *ᵥ v) := h1.symm
      _ = A.det + w * (v ⬝ᵥ A.adjugate *ᵥ v) + v ⬝ᵥ A.adjugate *ᵥ v := by ring
  exact add_left_cancel h4

/-- Row-zero and column-zero subtraction on an `Option α`-indexed matrix preserves `det`. -/
theorem det_option_border_sub {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) R) :
    M.det =
      (Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit => M none none)
        (Matrix.replicateRow Unit fun k => M none (some k) - M none none)
        (Matrix.replicateCol Unit fun j => M (some j) none - M none none)
        (Matrix.of fun j k => M (some j) (some k) - M none (some k) - M (some j) none +
          M none none)).det := by
  let e : (Unit ⊕ α) ≃ Option α :=
    { toFun := fun s => match s with | Sum.inl () => none | Sum.inr j => some j
      invFun := fun o => match o with | none => Sum.inl () | some j => Sum.inr j
      left_inv := fun s => by cases s with | inl u => cases u; rfl | inr j => rfl
      right_inv := fun o => by cases o <;> rfl }
  have hreindex : M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
  rw [hreindex]
  let A : Matrix Unit Unit R := Matrix.of fun _ _ => M none none
  let B : Matrix Unit α R := Matrix.replicateRow Unit fun k => M none (some k)
  let C : Matrix α Unit R := Matrix.replicateCol Unit fun j => M (some j) none
  let D : Matrix α α R := Matrix.of fun j k => M (some j) (some k)
  have hM : M.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hM]
  let L : Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
    Matrix.fromBlocks 1 0 (Matrix.replicateCol Unit (fun _ => (-1 : R))) 1
  let U : Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
    Matrix.fromBlocks 1 (Matrix.replicateRow Unit (fun _ => (-1 : R))) 0 1
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  have hmul : (Matrix.fromBlocks A B C D).det = (L * Matrix.fromBlocks A B C D * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one]
  rw [hmul]
  congr 1
  simp only [L, U, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j; simp [A]
  · ext i j
    simp [A, B, Matrix.mul_apply, sub_eq_add_neg]
    ring
  · ext i j
    simp [A, C, Matrix.mul_apply, sub_eq_add_neg]
    ring
  · ext i j
    simp [A, B, C, D, Matrix.mul_apply, sub_eq_add_neg]
    ring

/-- Jacobi's complementary principal minor identity for any `A * B = 1` over a commutative ring. -/
theorem det_jacobi_complementary_principal_minor {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α R) (hAB : A * B = 1) (S : Finset α) :
    (A.submatrix (fun i : {i // i ∉ S} => i.1) (fun j : {j // j ∉ S} => j.1)).det =
    A.det * (B.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ S} => j.1)).det := by
  let e : ({i // i ∈ S} ⊕ {i // i ∉ S}) ≃ α :=
    { toFun := fun s => match s with | Sum.inl i => i.1 | Sum.inr i => i.1
      invFun := fun a => if ha : a ∈ S then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr i => simp [i.2]
      right_inv := fun a => by by_cases ha : a ∈ S <;> simp [ha] }
  let A' := A.submatrix e e
  let B' := B.submatrix e e
  have hA'B' : A' * B' = 1 := by
    ext i j
    simp only [A', B', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun x => A (e i) x * B x (e j))]
    have h := congrFun (congrFun hAB (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  let A₁₁ := A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ S} => j.1)
  let A₁₂ := A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∉ S} => j.1)
  let A₂₁ := A.submatrix (fun i : {i // i ∉ S} => i.1) (fun j : {j // j ∈ S} => j.1)
  let A₂₂ := A.submatrix (fun i : {i // i ∉ S} => i.1) (fun j : {j // j ∉ S} => j.1)
  let B₁₁ := B.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ S} => j.1)
  let B₁₂ := B.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∉ S} => j.1)
  let B₂₁ := B.submatrix (fun i : {i // i ∉ S} => i.1) (fun j : {j // j ∈ S} => j.1)
  let B₂₂ := B.submatrix (fun i : {i // i ∉ S} => i.1) (fun j : {j // j ∉ S} => j.1)
  have hA' : A' = Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext i j; cases i <;> cases j <;> rfl
  have hB' : B' = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    ext i j; cases i <;> cases j <;> rfl
  rw [hA', hB', Matrix.fromBlocks_multiply] at hA'B'
  have h11 : A₁₁ * B₁₁ + A₁₂ * B₂₁ = 1 := by
    ext i j
    have h := congrFun (congrFun hA'B' (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks, Matrix.one_apply] using h
  have h21 : A₂₁ * B₁₁ + A₂₂ * B₂₁ = 0 := by
    ext i j
    have h := congrFun (congrFun hA'B' (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.fromBlocks, Matrix.one_apply] using h
  have hprod : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Matrix.fromBlocks B₁₁ 0 B₂₁ 1 =
      Matrix.fromBlocks 1 A₁₂ 0 A₂₂ := by
    rw [Matrix.fromBlocks_multiply]
    simp [h11, h21]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one, ← hA', Matrix.det_submatrix_equiv_self] at hdet
  exact hdet.symm

end MatrixLemmas

/-! ## Section 1: Definitions and Fundamental Jacobsthal / Fourier Block Identities -/

section Setup

/-- `m(p) = (p - 1) / 2`. -/
def halfSize (p : ℕ) : ℕ := (p - 1) / 2

/-- Index map `j ↦ j + 1 ∈ {1, ..., m}` for `j : Fin (halfSize p)`. -/
def idx {p : ℕ} (j : Fin (halfSize p)) : ℤ := (j.val : ℤ) + 1

/-- Index map on `{0} ∪ {1, ..., m}` encoded as `Option (Fin (halfSize p))`. -/
def optIdx {p : ℕ} : Option (Fin (halfSize p)) → ℤ
  | none => 0
  | some j => idx j

/-- All-ones vector `u` on `I = Fin (halfSize p)`. -/
def uVec (p : ℕ) : Fin (halfSize p) → ℤ := fun _ => 1

/-- Legendre-symbol vector `v_j = χ(j)` on `I`. -/
def vVec (p : ℕ) [Fact (Nat.Prime p)] : Fin (halfSize p) → ℤ :=
  fun j => legendreSym p (idx j)

/-- The imbalance sum `S = uᵀ v = ∑_{j=1}^m χ(j)`. -/
def imbalanceS (p : ℕ) [Fact (Nat.Prime p)] : ℤ :=
  ∑ j : Fin (halfSize p), vVec p j

/-- Even-parity matrix `B_{jk} = χ(j+k) + χ(j-k)` on `I × I`. -/
def matB (p : ℕ) [Fact (Nat.Prime p)] : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ :=
  Matrix.of fun j k => legendreSym p (idx j + idx k) + legendreSym p (idx j - idx k)

/-- Odd-parity matrix `D_{jk} = χ(j+k) - χ(j-k)` on `I × I`. -/
def matD (p : ℕ) [Fact (Nat.Prime p)] : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ :=
  Matrix.of fun j k => legendreSym p (idx j + idx k) - legendreSym p (idx j - idx k)

/-- The border parameter `a = 1 + χ(-1)` (`0` when `p ≡ 3 [MOD 4]`, `2` when `p ≡ 1 [MOD 4]`). -/
def paramA (p : ℕ) [Fact (Nat.Prime p)] : ℤ := 1 + legendreSym p (-1)

/-- The reduced interior matrix `H(w) = B - 2 v uᵀ - a u vᵀ + w v vᵀ`. -/
def matH (p : ℕ) [Fact (Nat.Prime p)] (w : ℤ) :
    Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ :=
  matB p - (2 : ℤ) • Matrix.vecMulVec (vVec p) (uVec p) -
    paramA p • Matrix.vecMulVec (uVec p) (vVec p) +
    w • Matrix.vecMulVec (vVec p) (vVec p)

/-- Sun's bordered matrix `M(x, y, z, w)` on `{0} ∪ I`. -/
def matM (p : ℕ) [Fact (Nat.Prime p)] (x y z w : ℤ) :
    Matrix (Option (Fin (halfSize p))) (Option (Fin (halfSize p))) ℤ :=
  Matrix.of fun j k =>
    x + legendreSym p (optIdx j + optIdx k) + legendreSym p (optIdx j - optIdx k) +
      y * legendreSym p (optIdx j) + z * legendreSym p (optIdx k) +
      w * legendreSym p (optIdx j * optIdx k)

/-- Principal deletion `M_{\widehat R}(x, y, z, w)` deleting rows and columns in `R ⊆ I`. -/
def matM_del (p : ℕ) [Fact (Nat.Prime p)] (R : Finset (Fin (halfSize p))) (x y z w : ℤ) :
    Matrix (Option {j : Fin (halfSize p) // j ∉ R})
      (Option {j : Fin (halfSize p) // j ∉ R}) ℤ :=
  (matM p x y z w).submatrix (Option.map Subtype.val) (Option.map Subtype.val)

/-- Retained interior submatrix `H_R^{ret}(w) = H(w)_{I \ R, I \ R}`. -/
def matH_ret (p : ℕ) [Fact (Nat.Prime p)] (R : Finset (Fin (halfSize p))) (w : ℤ) :
    Matrix {j : Fin (halfSize p) // j ∉ R} {j : Fin (halfSize p) // j ∉ R} ℤ :=
  (matH p w).submatrix Subtype.val Subtype.val

/-- Retained determinant `F_R(w) = det H_R^{ret}(w)`. -/
def polyF (p : ℕ) [Fact (Nat.Prime p)] (R : Finset (Fin (halfSize p))) (w : ℤ) : ℤ :=
  (matH_ret p R w).det

/-- Derivative `F_R'(w) = v_{I\R}ᵀ adj(H_R^{ret}(0)) v_{I\R}` (independent of `w`). -/
def polyF_deriv (p : ℕ) [Fact (Nat.Prime p)] (R : Finset (Fin (halfSize p))) : ℤ :=
  (fun j : {j // j ∉ R} => vVec p j.1) ⬝ᵥ
    (matH_ret p R 0).adjugate *ᵥ (fun j : {j // j ∉ R} => vVec p j.1)

/-- The coefficient `a_r = ((B v)_r - S χ(2r)) / 2` from Theorem 1. -/
def coeffA (p : ℕ) [Fact (Nat.Prime p)] (r : Fin (halfSize p)) : ℤ :=
  ((matB p *ᵥ vVec p) r - imbalanceS p * legendreSym p (2 * idx r)) / 2

/-- Sun's equation (3.20) matrix on `{0} ∪ I`. -/
def matSun320 (p : ℕ) [Fact (Nat.Prime p)] (y z : ℤ) :
    Matrix (Option (Fin (halfSize p))) (Option (Fin (halfSize p))) ℤ :=
  Matrix.of fun j k =>
    legendreSym p (optIdx j + optIdx k) - legendreSym p (optIdx j - optIdx k) +
      y * legendreSym p (optIdx j) + z * legendreSym p (optIdx k)

/-- The coefficient `x_p = -(-1)^((p-1)/4) (vᵀ D v) / 4` from Theorem 3. -/
def coeffX (p : ℕ) [Fact (Nat.Prime p)] : ℤ :=
  -((-1 : ℤ) ^ ((p - 1) / 4)) * ((vVec p ⬝ᵥ matD p *ᵥ vVec p) / 4)

end Setup

section JacobsthalAndFourier

variable {p : ℕ} [Fact (Nat.Prime p)]

private lemma prime_odd (hp3 : 3 < p) : p % 2 = 1 := by
  have hp : Nat.Prime p := Fact.out
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

omit [Fact (Nat.Prime p)] in
private lemma prime_ne_two (hp3 : 3 < p) : p ≠ 2 := by omega

private lemma ringChar_zmod_ne_two (hp3 : 3 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

private lemma two_mul_halfSize_add_one (hp3 : 3 < p) : 2 * halfSize p + 1 = p := by
  have hodd := prime_odd hp3
  unfold halfSize
  omega

private lemma idx_zmod_ne_zero (hp3 : 3 < p) (j : Fin (halfSize p)) :
    ((idx j : ℤ) : ZMod p) ≠ 0 := by
  have h2m := two_mul_halfSize_add_one hp3
  have hj : 0 < j.val + 1 ∧ j.val + 1 < p := by omega
  have : ((idx j : ℤ) : ZMod p) = ((j.val + 1 : ℕ) : ZMod p) := by
    unfold idx; push_cast; rfl
  rw [this, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hj.1 hj.2

private lemma idx_add_zmod_ne_zero (hp3 : 3 < p) (j k : Fin (halfSize p)) :
    (((idx j + idx k : ℤ) : ZMod p)) ≠ 0 := by
  have h2m := two_mul_halfSize_add_one hp3
  have hjk : 0 < (j.val + 1) + (k.val + 1) ∧ (j.val + 1) + (k.val + 1) < p := by omega
  have : ((idx j + idx k : ℤ) : ZMod p) = (((j.val + 1) + (k.val + 1) : ℕ) : ZMod p) := by
    unfold idx; push_cast; ring
  rw [this, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hjk.1 hjk.2

private lemma idx_zmod_injective (hp3 : 3 < p) :
    Function.Injective (fun j : Fin (halfSize p) => ((idx j : ℤ) : ZMod p)) := by
  intro j k hjk
  have h2m := two_mul_halfSize_add_one hp3
  have hcast : ∀ i : Fin (halfSize p), ((idx i : ℤ) : ZMod p) = ((i.val + 1 : ℕ) : ZMod p) := by
    intro i; unfold idx; push_cast; rfl
  dsimp only at hjk
  rw [hcast j, hcast k] at hjk
  have hval := congrArg ZMod.val hjk
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

private lemma idx_sub_zmod_ne_zero (hp3 : 3 < p) {j k : Fin (halfSize p)} (hne : j ≠ k) :
    (((idx j - idx k : ℤ) : ZMod p)) ≠ 0 := by
  intro h
  have : ((idx j : ℤ) : ZMod p) = ((idx k : ℤ) : ZMod p) := by
    rw [Int.cast_sub] at h
    exact sub_eq_zero.mp h
  exact hne (idx_zmod_injective hp3 this)

/-- Partition of `ZMod p` into `{0}`, `{1, ..., m}`, and `{-1, ..., -m}`. -/
private noncomputable def zmodSplitEquiv (hp3 : 3 < p) :
    Option (Fin (halfSize p) ⊕ Fin (halfSize p)) ≃ ZMod p :=
  Equiv.ofBijective
    (fun s => match s with
      | none => 0
      | some (Sum.inl j) => ((idx j : ℤ) : ZMod p)
      | some (Sum.inr j) => -((idx j : ℤ) : ZMod p))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some s =>
          cases s with
          | inl j => exact absurd hab.symm (idx_zmod_ne_zero hp3 j)
          | inr j =>
            have : ((idx j : ℤ) : ZMod p) = 0 := neg_eq_zero.mp hab.symm
            exact absurd this (idx_zmod_ne_zero hp3 j)
      | some sa =>
        cases b with
        | none =>
          cases sa with
          | inl j => exact absurd hab (idx_zmod_ne_zero hp3 j)
          | inr j =>
            have : ((idx j : ℤ) : ZMod p) = 0 := neg_eq_zero.mp hab
            exact absurd this (idx_zmod_ne_zero hp3 j)
        | some sb =>
          cases sa with
          | inl j =>
            cases sb with
            | inl k => exact congrArg (some ∘ Sum.inl) (idx_zmod_injective hp3 hab)
            | inr k =>
              dsimp only at hab
              have hsum : ((idx j + idx k : ℤ) : ZMod p) = 0 := by
                rw [Int.cast_add, hab, neg_add_cancel]
              exact absurd hsum (idx_add_zmod_ne_zero hp3 j k)
          | inr j =>
            cases sb with
            | inl k =>
              dsimp only at hab
              have hsum : ((idx j + idx k : ℤ) : ZMod p) = 0 := by
                rw [Int.cast_add]
                have : ((idx j : ℤ) : ZMod p) = -((idx k : ℤ) : ZMod p) := neg_eq_iff_eq_neg.mp hab
                rw [this, neg_add_cancel]
              exact absurd hsum (idx_add_zmod_ne_zero hp3 j k)
            | inr k =>
              exact congrArg (some ∘ Sum.inr) (idx_zmod_injective hp3 (neg_injective hab)), by
      have h2m := two_mul_halfSize_add_one hp3
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, ZMod.card]
      omega⟩)

private lemma sum_zmod_split (hp3 : 3 < p) {M : Type*} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ x : ZMod p, f x =
      f 0 + ∑ j : Fin (halfSize p), (f ((idx j : ℤ) : ZMod p) + f (-((idx j : ℤ) : ZMod p))) := by
  rw [← (zmodSplitEquiv hp3).sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type, zmodSplitEquiv, Equiv.ofBijective_apply]
  rw [← Finset.sum_add_distrib]

/-- Fundamental Jacobsthal / character orthogonality sum on `ZMod p`:
`∑ x : ZMod p, χ(x - a) * χ(x - b) = if a = b then p - 1 else -1`. -/
theorem jacobsthal_sum (hp3 : 3 < p) (a b : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x - a) * quadraticChar (ZMod p) (x - b) =
      if a = b then (p : ℤ) - 1 else -1 := by
  have : NeZero p := ⟨by omega⟩
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp3
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have hterm : ∀ y : ZMod p,
        quadraticChar (ZMod p) y * quadraticChar (ZMod p) y = if y = 0 then 0 else 1 := by
      intro y
      by_cases hy : y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte, ← sq]
        exact quadraticChar_sq_one hy
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun y : ZMod p => y ≠ 0)).card = p - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card]
    rw [hcard]
    omega
  · simp only [hab, ↓reduceIte]
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    let c : ZMod p := a - b
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hshift : ∀ y : ZMod p, y + a - b = y + c := fun y => by simp [c]; ring
    simp_rw [hshift]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [quadraticChar_zero, zero_mul, zero_add]
    have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) y * quadraticChar (ZMod p) (y + c) =
          quadraticChar (ZMod p) (1 + c * y⁻¹) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hinv : quadraticChar (ZMod p) y = quadraticChar (ZMod p) y⁻¹ := by
        have h1 : quadraticChar (ZMod p) y * quadraticChar (ZMod p) y⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
        rcases quadraticChar_dichotomy hy0 with h | h <;> rw [h] at h1 <;> omega
      rw [hinv, ← map_mul]
      congr 1
      field_simp [hy0]
    rw [Finset.sum_congr rfl hterm]
    let f : ZMod p → ZMod p := fun y => 1 + c * y⁻¹
    have hsum_eq : ∑ y ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (f y) =
        ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) t := by
      refine Finset.sum_nbij f ?_ ?_ ?_ ?_
      · intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hf
        have : c * y⁻¹ = 0 := by
          have := sub_eq_zero.mpr hf
          simpa [f] using this
        exact mul_ne_zero hc (inv_ne_zero hy0) this
      · intro y₁ _ y₂ _ hEq
        have h1 : c * y₁⁻¹ = c * y₂⁻¹ := add_left_cancel hEq
        have h2 : y₁⁻¹ = y₂⁻¹ := mul_left_cancel₀ hc h1
        exact inv_injective h2
      · intro t ht
        have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
        refine ⟨c * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc (inv_ne_zero (sub_ne_zero.mpr ht1)),
          Finset.mem_univ _⟩, ?_⟩
        simp only [f]
        have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        field_simp [hc, ht1']
        ring
      · intro _ _; rfl
    rw [hsum_eq]
    have hzero := quadraticChar_sum_zero (F := ZMod p) hchar
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)), map_one] at hzero
    linarith

/-- For any odd prime `p > 3`, `B *ᵥ u = -v`. -/
theorem matB_mulVec_u (hp3 : 3 < p) : matB p *ᵥ uVec p = -vVec p := by
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp3
  ext j
  simp only [Matrix.mulVec, dotProduct, matB, uVec, vVec, Matrix.of_apply, mul_one, Pi.neg_apply]
  have hsum0 : ∑ x : ZMod p, quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) + x) = 0 := by
    have h := Equiv.sum_comp (Equiv.addLeft (((idx j : ℤ) : ZMod p))) (quadraticChar (ZMod p))
    simpa [Equiv.addLeft] using h.trans (quadraticChar_sum_zero hchar)
  rw [sum_zmod_split hp3] at hsum0
  simp only [add_zero, ← sub_eq_add_neg] at hsum0
  have heq : ∀ k : Fin (halfSize p),
      legendreSym p (idx j + idx k) + legendreSym p (idx j - idx k) =
        quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) + ((idx k : ℤ) : ZMod p)) +
        quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) - ((idx k : ℤ) : ZMod p)) := by
    intro k
    simp [legendreSym]
  simp_rw [heq]
  have hv : legendreSym p (idx j) = quadraticChar (ZMod p) ((idx j : ℤ) : ZMod p) := rfl
  rw [hv]
  linarith

/-- For any odd prime `p > 3`, `Bᵀ *ᵥ v = -u`. -/
theorem matB_transpose_mulVec_v (hp3 : 3 < p) : (matB p)ᵀ *ᵥ vVec p = -uVec p := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, matB, uVec, vVec, Matrix.of_apply,
    Pi.neg_apply]
  have hjac := jacobsthal_sum hp3 (-((idx j : ℤ) : ZMod p)) (0 : ZMod p)
  have hne : -((idx j : ℤ) : ZMod p) ≠ 0 := neg_ne_zero.mpr (idx_zmod_ne_zero hp3 j)
  simp only [hne, ↓reduceIte, sub_neg_eq_add, sub_zero] at hjac
  rw [sum_zmod_split hp3] at hjac
  simp only [quadraticChar_zero, mul_zero, zero_add] at hjac
  have hneg_sq : quadraticChar (ZMod p) (-1 : ZMod p) * quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
    rw [← sq]; exact quadraticChar_sq_one (by
      intro h
      have : (1 : ZMod p) = 0 := by linear_combination -h
      exact one_ne_zero this)
  have hterm : ∀ k : Fin (halfSize p),
      (legendreSym p (idx k + idx j) + legendreSym p (idx k - idx j)) * legendreSym p (idx k) =
      quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) + ((idx j : ℤ) : ZMod p)) *
        quadraticChar (ZMod p) ((idx k : ℤ) : ZMod p) +
      quadraticChar (ZMod p) (-((idx k : ℤ) : ZMod p) + ((idx j : ℤ) : ZMod p)) *
        quadraticChar (ZMod p) (-((idx k : ℤ) : ZMod p)) := by
    intro k
    have h1 : -((idx k : ℤ) : ZMod p) + ((idx j : ℤ) : ZMod p) =
        (-1 : ZMod p) * (((idx k : ℤ) : ZMod p) - ((idx j : ℤ) : ZMod p)) := by ring
    have h2 : -((idx k : ℤ) : ZMod p) = (-1 : ZMod p) * ((idx k : ℤ) : ZMod p) := by ring
    rw [h1, h2, map_mul, map_mul]
    have hmul : (quadraticChar (ZMod p) (-1) *
          quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) - ((idx j : ℤ) : ZMod p))) *
        (quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) ((idx k : ℤ) : ZMod p)) =
        quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) - ((idx j : ℤ) : ZMod p)) *
        quadraticChar (ZMod p) ((idx k : ℤ) : ZMod p) := by
      calc _ = (quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (-1)) *
            (quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) - ((idx j : ℤ) : ZMod p)) *
            quadraticChar (ZMod p) ((idx k : ℤ) : ZMod p)) := by ring
        _ = _ := by rw [hneg_sq, one_mul]
    rw [hmul]
    simp only [legendreSym, Int.cast_add, Int.cast_sub]
    ring
  simp_rw [hterm]
  exact hjac

/-- Core two-sum identity connecting `B Bᵀ` and `D Dᵀ` to Jacobsthal sums. -/
private lemma two_jacobsthal_sums (hp3 : 3 < p) (i j : Fin (halfSize p)) :
    (∑ k : Fin (halfSize p),
      (legendreSym p (idx i + idx k) * legendreSym p (idx j + idx k) +
       legendreSym p (idx i - idx k) * legendreSym p (idx j - idx k))) =
      (if i = j then (p : ℤ) - 1 else -1) - vVec p i * vVec p j ∧
    (∑ k : Fin (halfSize p),
      (legendreSym p (idx i + idx k) * legendreSym p (idx j - idx k) +
       legendreSym p (idx i - idx k) * legendreSym p (idx j + idx k))) =
      -legendreSym p (-1) - vVec p i * vVec p j := by
  constructor
  · have hjac := jacobsthal_sum hp3 (-((idx i : ℤ) : ZMod p)) (-((idx j : ℤ) : ZMod p))
    have hij_iff : (-((idx i : ℤ) : ZMod p) = -((idx j : ℤ) : ZMod p)) ↔ i = j := by
      rw [neg_inj]
      exact (idx_zmod_injective hp3).eq_iff
    simp only [hij_iff, sub_neg_eq_add] at hjac
    rw [sum_zmod_split hp3] at hjac
    simp only [zero_add] at hjac
    have hterm : ∀ k : Fin (halfSize p),
        legendreSym p (idx i + idx k) * legendreSym p (idx j + idx k) +
          legendreSym p (idx i - idx k) * legendreSym p (idx j - idx k) =
        quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) + ((idx i : ℤ) : ZMod p)) *
          quadraticChar (ZMod p) (((idx k : ℤ) : ZMod p) + ((idx j : ℤ) : ZMod p)) +
        quadraticChar (ZMod p) (-((idx k : ℤ) : ZMod p) + ((idx i : ℤ) : ZMod p)) *
          quadraticChar (ZMod p) (-((idx k : ℤ) : ZMod p) + ((idx j : ℤ) : ZMod p)) := by
      intro k
      simp only [legendreSym, Int.cast_add, Int.cast_sub]
      ring_nf
    simp_rw [hterm]
    have hv : vVec p i * vVec p j =
        quadraticChar (ZMod p) ((idx i : ℤ) : ZMod p) *
        quadraticChar (ZMod p) ((idx j : ℤ) : ZMod p) := rfl
    rw [hv]
    linarith
  · have hjac := jacobsthal_sum hp3 (-((idx i : ℤ) : ZMod p)) ((idx j : ℤ) : ZMod p)
    have hne : -((idx i : ℤ) : ZMod p) ≠ ((idx j : ℤ) : ZMod p) := by
      intro h
      have hsum : ((idx i + idx j : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_add, ← h, add_neg_cancel]
      exact idx_add_zmod_ne_zero hp3 i j hsum
    simp only [hne, ↓reduceIte, sub_neg_eq_add] at hjac
    have hmul := congrArg (fun t => quadraticChar (ZMod p) (-1 : ZMod p) * t) hjac
    rw [Finset.mul_sum] at hmul
    have hneg_term : ∀ x : ZMod p,
        quadraticChar (ZMod p) (-1 : ZMod p) *
          (quadraticChar (ZMod p) (x + ((idx i : ℤ) : ZMod p)) *
           quadraticChar (ZMod p) (x - ((idx j : ℤ) : ZMod p))) =
        quadraticChar (ZMod p) (((idx i : ℤ) : ZMod p) + x) *
          quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) - x) := by
      intro x
      have hsub : ((idx j : ℤ) : ZMod p) - x = (-1 : ZMod p) * (x - ((idx j : ℤ) : ZMod p)) := by
        ring
      rw [hsub, map_mul, add_comm x]
      ring
    simp_rw [hneg_term] at hmul
    rw [sum_zmod_split hp3] at hmul
    simp only [add_zero, sub_zero, sub_neg_eq_add, ← sub_eq_add_neg] at hmul
    have hterm : ∀ k : Fin (halfSize p),
        legendreSym p (idx i + idx k) * legendreSym p (idx j - idx k) +
          legendreSym p (idx i - idx k) * legendreSym p (idx j + idx k) =
        quadraticChar (ZMod p) (((idx i : ℤ) : ZMod p) + ((idx k : ℤ) : ZMod p)) *
          quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) - ((idx k : ℤ) : ZMod p)) +
        quadraticChar (ZMod p) (((idx i : ℤ) : ZMod p) - ((idx k : ℤ) : ZMod p)) *
          quadraticChar (ZMod p) (((idx j : ℤ) : ZMod p) + ((idx k : ℤ) : ZMod p)) := by
      intro k
      simp [legendreSym]
    simp_rw [hterm]
    have hv : vVec p i * vVec p j =
        quadraticChar (ZMod p) ((idx i : ℤ) : ZMod p) *
        quadraticChar (ZMod p) ((idx j : ℤ) : ZMod p) := rfl
    have heps : legendreSym p (-1) = quadraticChar (ZMod p) (-1 : ZMod p) := by
      simp [legendreSym]
    rw [hv, heps]
    linarith

/-- `χ(-1) = -1` when `p ≡ 3 [MOD 4]`. -/
lemma legendreSym_neg_one_of_mod4_eq_3 (hp3 : 3 < p) (hmod : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  rw [legendreSym.at_neg_one (prime_ne_two hp3), ZMod.χ₄_nat_three_mod_four hmod]

/-- `χ(-1) = 1` when `p ≡ 1 [MOD 4]`. -/
lemma legendreSym_neg_one_of_mod4_eq_1 (hp3 : 3 < p) (hmod : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  rw [legendreSym.at_neg_one (prime_ne_two hp3), ZMod.χ₄_nat_one_mod_four hmod]

/-- `a = 0` when `p ≡ 3 [MOD 4]`. -/
lemma paramA_eq_zero (hp3 : 3 < p) (hmod : p % 4 = 3) : paramA p = 0 := by
  unfold paramA
  rw [legendreSym_neg_one_of_mod4_eq_3 hp3 hmod]
  ring

/-- `a = 2` when `p ≡ 1 [MOD 4]`. -/
lemma paramA_eq_two (hp3 : 3 < p) (hmod : p % 4 = 1) : paramA p = 2 := by
  unfold paramA
  rw [legendreSym_neg_one_of_mod4_eq_1 hp3 hmod]
  ring

/-- Equation (3) part 1: for `p ≡ 3 [MOD 4]`, `B * Bᵀ = p • 1 - 2 • v vᵀ`. -/
theorem matB_mul_transpose_odd (hp3 : 3 < p) (hmod : p % 4 = 3) :
    matB p * (matB p)ᵀ = (p : ℤ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ) -
      (2 : ℤ) • Matrix.vecMulVec (vVec p) (vVec p) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matB, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have ⟨h1, h2⟩ := two_jacobsthal_sums hp3 i j
  have heps := legendreSym_neg_one_of_mod4_eq_3 hp3 hmod
  have hexp : ∑ k : Fin (halfSize p),
      (legendreSym p (idx i + idx k) + legendreSym p (idx i - idx k)) *
      (legendreSym p (idx j + idx k) + legendreSym p (idx j - idx k)) =
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j + idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j - idx k))) +
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j - idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j + idx k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, h1, h2, heps]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Equation (3) part 2: for `p ≡ 3 [MOD 4]`, `B * (Bᵀ - 2 u vᵀ) = p • 1`. -/
theorem matB_mul_odd_inverse (hp3 : 3 < p) (hmod : p % 4 = 3) :
    matB p * ((matB p)ᵀ - (2 : ℤ) • Matrix.vecMulVec (uVec p) (vVec p)) =
      (p : ℤ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ) := by
  rw [Matrix.mul_sub, matB_mul_transpose_odd hp3 hmod, Matrix.mul_smul]
  have hmul : matB p * Matrix.vecMulVec (uVec p) (vVec p) =
      Matrix.vecMulVec (matB p *ᵥ uVec p) (vVec p) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmul, matB_mulVec_u hp3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- For `p ≡ 1 [MOD 4]`, `S = uᵀ v = 0`. -/
theorem imbalanceS_eq_zero_even (hp3 : 3 < p) (hmod : p % 4 = 1) : imbalanceS p = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp3
  have hsum0 : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := quadraticChar_sum_zero hchar
  rw [sum_zmod_split hp3] at hsum0
  simp only [quadraticChar_zero, zero_add] at hsum0
  have heps : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
    have h := legendreSym_neg_one_of_mod4_eq_1 hp3 hmod
    simpa [legendreSym] using h
  have hterm : ∀ j : Fin (halfSize p),
      quadraticChar (ZMod p) ((idx j : ℤ) : ZMod p) +
        quadraticChar (ZMod p) (-((idx j : ℤ) : ZMod p)) = 2 * vVec p j := by
    intro j
    have : -((idx j : ℤ) : ZMod p) = (-1 : ZMod p) * ((idx j : ℤ) : ZMod p) := by ring
    rw [this, map_mul, heps, one_mul]
    simp only [vVec, legendreSym]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hsum0
  unfold imbalanceS
  linarith

/-- For `p ≡ 1 [MOD 4]`, `B` is symmetric. -/
theorem matB_transpose_even (hp3 : 3 < p) (hmod : p % 4 = 1) : (matB p)ᵀ = matB p := by
  ext i j
  simp only [Matrix.transpose_apply, matB, Matrix.of_apply]
  rw [add_comm (idx j) (idx i)]
  have hsub : idx j - idx i = -(idx i - idx j) := by ring
  rw [hsub, legendreSym.at_neg (prime_ne_two hp3), ZMod.χ₄_nat_one_mod_four hmod, one_mul]

/-- For `p ≡ 1 [MOD 4]`, `D` is symmetric. -/
theorem matD_transpose_even (hp3 : 3 < p) (hmod : p % 4 = 1) : (matD p)ᵀ = matD p := by
  ext i j
  simp only [Matrix.transpose_apply, matD, Matrix.of_apply]
  rw [add_comm (idx j) (idx i)]
  have hsub : idx j - idx i = -(idx i - idx j) := by ring
  rw [hsub, legendreSym.at_neg (prime_ne_two hp3), ZMod.χ₄_nat_one_mod_four hmod, one_mul]

/-- For `p ≡ 1 [MOD 4]`, `B *ᵥ v = -u`. -/
theorem matB_mulVec_v_even (hp3 : 3 < p) (hmod : p % 4 = 1) : matB p *ᵥ vVec p = -uVec p := by
  rw [← matB_transpose_even hp3 hmod]
  exact matB_transpose_mulVec_v hp3

/-- For `p ≡ 1 [MOD 4]`, `B² = p • 1 - 2 • u uᵀ - 2 • v vᵀ`. -/
theorem matB_mul_self_even (hp3 : 3 < p) (hmod : p % 4 = 1) :
    matB p * matB p = (p : ℤ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ) -
      (2 : ℤ) • Matrix.vecMulVec (uVec p) (uVec p) -
      (2 : ℤ) • Matrix.vecMulVec (vVec p) (vVec p) := by
  conv_lhs => rw [← matB_transpose_even hp3 hmod]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, matB, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    uVec, smul_eq_mul]
  have ⟨h1, h2⟩ := two_jacobsthal_sums hp3 i j
  have heps := legendreSym_neg_one_of_mod4_eq_1 hp3 hmod
  have hexp : ∑ k : Fin (halfSize p),
      (legendreSym p (idx k + idx i) + legendreSym p (idx k - idx i)) *
      (legendreSym p (idx j + idx k) + legendreSym p (idx j - idx k)) =
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j + idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j - idx k))) +
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j - idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j + idx k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : idx k - idx i = -(idx i - idx k) := by ring
    rw [add_comm (idx k) (idx i), hki, legendreSym.at_neg (prime_ne_two hp3),
      ZMod.χ₄_nat_one_mod_four hmod, one_mul]
    ring
  rw [hexp, h1, h2, heps]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- For `p ≡ 1 [MOD 4]`, `B * (B - 2 u vᵀ - 2 v uᵀ) = p • 1`. -/
theorem matB_mul_even_inverse (hp3 : 3 < p) (hmod : p % 4 = 1) :
    matB p * (matB p - (2 : ℤ) • Matrix.vecMulVec (uVec p) (vVec p) -
      (2 : ℤ) • Matrix.vecMulVec (vVec p) (uVec p)) =
      (p : ℤ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ) := by
  have hmul : ∀ a b : Fin (halfSize p) → ℤ,
      matB p * Matrix.vecMulVec a b = Matrix.vecMulVec (matB p *ᵥ a) b := by
    intro a b; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    hmul, hmul, matB_mulVec_u hp3, matB_mulVec_v_even hp3 hmod, matB_mul_self_even hp3 hmod]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- For `p ≡ 1 [MOD 4]`, `D² = p • 1`. -/
theorem matD_mul_self_even (hp3 : 3 < p) (hmod : p % 4 = 1) :
    matD p * matD p = (p : ℤ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, matD, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have ⟨h1, h2⟩ := two_jacobsthal_sums hp3 i j
  have heps := legendreSym_neg_one_of_mod4_eq_1 hp3 hmod
  have hexp : ∑ k : Fin (halfSize p),
      (legendreSym p (idx i + idx k) - legendreSym p (idx i - idx k)) *
      (legendreSym p (idx k + idx j) - legendreSym p (idx k - idx j)) =
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j + idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j - idx k))) -
      (∑ k : Fin (halfSize p),
        (legendreSym p (idx i + idx k) * legendreSym p (idx j - idx k) +
         legendreSym p (idx i - idx k) * legendreSym p (idx j + idx k))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkj : idx k - idx j = -(idx j - idx k) := by ring
    rw [add_comm (idx k) (idx j), hkj, legendreSym.at_neg (prime_ne_two hp3),
      ZMod.χ₄_nat_one_mod_four hmod, one_mul]
    ring
  rw [hexp, h1, h2, heps]
  by_cases hij : i = j <;> simp [hij]

/-- Useful dot products: `v ⬝ᵥ v = m`. -/
lemma vVec_dot_vVec (hp3 : 3 < p) : vVec p ⬝ᵥ vVec p = (halfSize p : ℤ) := by
  simp only [dotProduct, vVec]
  have hterm : ∀ j : Fin (halfSize p), legendreSym p (idx j) * legendreSym p (idx j) = 1 := by
    intro j
    rw [← sq]
    exact quadraticChar_sq_one (idx_zmod_ne_zero hp3 j)
  simp_rw [hterm]
  simp

/-- For `p ≡ 3 [MOD 4]`, `(det B)^2 = p^((p - 3) / 2)`. -/
theorem matB_det_sq_odd (hp3 : 3 < p) (hmod : p % 4 = 3) :
    (matB p).det ^ 2 = (p : ℤ) ^ ((p - 3) / 2) := by
  have h2m := two_mul_halfSize_add_one hp3
  have hcast : ((matB p).det : ℚ) ^ 2 = ((p : ℚ) ^ ((p - 3) / 2)) := by
    let Bq : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ := (matB p).map Int.cast
    let vq : Fin (halfSize p) → ℚ := fun j => (vVec p j : ℚ)
    have hBBt : Bq * Bqᵀ = (p : ℚ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ) -
        (2 : ℚ) • Matrix.vecMulVec vq vq := by
      ext i j
      have hij := congrArg (Int.cast : ℤ → ℚ)
        (congrFun (congrFun (matB_mul_transpose_odd hp3 hmod) i) j)
      simp only [Bq, vq, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        smul_eq_mul] at hij ⊢
      by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact hij
    have hdet := congrArg Matrix.det hBBt
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hfactor : (p : ℚ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ) -
        (2 : ℚ) • Matrix.vecMulVec vq vq =
        (p : ℚ) • ((1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ) +
          (-(2 : ℚ) / p) • Matrix.vecMulVec vq vq) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      field_simp [hp0]
      ring
    rw [hfactor, Matrix.det_smul, Fintype.card_fin, det_add_smul_vecMulVec, Matrix.det_one,
      Matrix.adjugate_one, Matrix.one_mulVec] at hdet
    have hvq : vq ⬝ᵥ vq = (halfSize p : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) (vVec_dot_vVec hp3)
      simpa [vq, dotProduct] using this
    rw [hvq] at hdet
    have hBq_det : Bq.det = ((matB p).det : ℚ) := by
      simpa [Bq] using (RingHom.map_det (Int.castRingHom ℚ) (matB p)).symm
    rw [hBq_det] at hdet
    rw [hdet]
    have hexp : halfSize p = (p - 3) / 2 + 1 := by unfold halfSize; omega
    have h2m_q : 2 * (halfSize p : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h2m
    have hnum : (1 : ℚ) + -(2 : ℚ) / (p : ℚ) * (halfSize p : ℚ) = (p : ℚ)⁻¹ := by
      field_simp [hp0]; linarith
    rw [hnum, hexp, pow_succ, mul_assoc, mul_inv_cancel₀ hp0, mul_one]
  exact_mod_cast hcast

end JacobsthalAndFourier

/-! ## Section 1.2: Border Expansion (Equation (4)) -/

section BorderExpansion

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- `F_R(w) = F_R(0) + w * F_R'(w)` is affine linear in `w`. -/
theorem polyF_eq_linear (R : Finset (Fin (halfSize p))) (w : ℤ) :
    polyF p R w = polyF p R 0 + w * polyF_deriv p R := by
  unfold polyF polyF_deriv matH_ret
  have hsplit : (matH p w).submatrix Subtype.val Subtype.val =
      (matH p 0).submatrix Subtype.val Subtype.val +
        w • Matrix.vecMulVec (fun j : {j // j ∉ R} => vVec p j.1)
          (fun j : {j // j ∉ R} => vVec p j.1) := by
    ext i j
    simp only [matH, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, zero_mul, add_zero]
  rw [hsplit, det_add_smul_vecMulVec]

/-- Equation (4) (`eq:border`): for any prime `p > 3` and any deletion set `R ⊆ I`,
`det M_{\widehat R}(x, y, z, w) = x * F_R(w) - (y + 2) * (z + a) * F_R'`. -/
theorem det_matM_del_border (R : Finset (Fin (halfSize p))) (x y z w : ℤ) :
    (matM_del p R x y z w).det =
      x * polyF p R w - (y + 2) * (z + paramA p) * polyF_deriv p R := by
  rw [det_option_border_sub]
  have h00 : matM_del p R x y z w none none = x := by
    simp [matM_del, matM, optIdx]
  have h0k : ∀ k : {j : Fin (halfSize p) // j ∉ R},
      matM_del p R x y z w none (some k) - matM_del p R x y z w none none =
        (z + paramA p) * vVec p k.1 := by
    intro k
    simp only [matM_del, Matrix.submatrix_apply, Option.map_none, Option.map_some, matM,
      Matrix.of_apply, optIdx, zero_add, zero_sub, zero_mul, sub_zero, legendreSym.at_zero,
      mul_zero, add_zero, paramA, vVec]
    have hneg : legendreSym p (-idx k.1) = legendreSym p (-1) * legendreSym p (idx k.1) := by
      rw [← legendreSym.mul]; ring_nf
    rw [hneg]
    ring
  have hj0 : ∀ j : {j : Fin (halfSize p) // j ∉ R},
      matM_del p R x y z w (some j) none - matM_del p R x y z w none none =
        (y + 2) * vVec p j.1 := by
    intro j
    simp only [matM_del, Matrix.submatrix_apply, Option.map_none, Option.map_some, matM,
      Matrix.of_apply, optIdx, add_zero, sub_zero, mul_zero, legendreSym.at_zero, vVec]
    ring
  have hjk : ∀ j k : {j : Fin (halfSize p) // j ∉ R},
      matM_del p R x y z w (some j) (some k) - matM_del p R x y z w none (some k) -
        matM_del p R x y z w (some j) none + matM_del p R x y z w none none =
      matH_ret p R w j k := by
    intro j k
    simp only [matM_del, Matrix.submatrix_apply, Option.map_none, Option.map_some, matM,
      Matrix.of_apply, optIdx, zero_add, zero_sub, zero_mul, add_zero, sub_zero, mul_zero,
      legendreSym.at_zero, matH_ret, matH, matB, paramA, vVec, uVec,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, mul_one]
    have hneg : legendreSym p (-idx k.1) = legendreSym p (-1) * legendreSym p (idx k.1) := by
      rw [← legendreSym.mul]; ring_nf
    rw [hneg, legendreSym.mul]
    ring
  have hblk :
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit => matM_del p R x y z w none none)
        (Matrix.replicateRow Unit fun k =>
          matM_del p R x y z w none (some k) - matM_del p R x y z w none none)
        (Matrix.replicateCol Unit fun j =>
          matM_del p R x y z w (some j) none - matM_del p R x y z w none none)
        (Matrix.of fun j k =>
          matM_del p R x y z w (some j) (some k) - matM_del p R x y z w none (some k) -
          matM_del p R x y z w (some j) none + matM_del p R x y z w none none) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit => x)
        (Matrix.replicateRow Unit ((z + paramA p) • fun k : {j // j ∉ R} => vVec p k.1))
        (Matrix.replicateCol Unit ((y + 2) • fun j : {j // j ∉ R} => vVec p j.1))
        (matH_ret p R w) := by
    congr 1
    · ext _ _; exact h00
    · ext _ k; simp [h0k k]
    · ext j _; simp [hj0 j]
    · ext j k; exact hjk j k
  rw [hblk, det_fromBlocks_border]
  have hret_split : matH_ret p R w =
      matH_ret p R 0 + w • Matrix.vecMulVec (fun j : {j // j ∉ R} => vVec p j.1)
        (fun j : {j // j ∉ R} => vVec p j.1) := by
    ext i j
    simp only [matH_ret, matH, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, zero_mul, add_zero]
  have hcontr :
      ((z + paramA p) • fun k : {j // j ∉ R} => vVec p k.1) ⬝ᵥ
        (matH_ret p R w).adjugate *ᵥ ((y + 2) • fun j : {j // j ∉ R} => vVec p j.1) =
      (y + 2) * (z + paramA p) * polyF_deriv p R := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hret_split,
      adjugate_contraction_add_smul_vecMulVec]
    unfold polyF_deriv
    simp only [smul_eq_mul]
    ring
  rw [hcontr]
  rfl

end BorderExpansion

/-! ## Section 1.3: Proposition 2 (Complementary Principal Minors in Both Parities) -/

section PropositionComplement

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Rational inverse `T = (Bᵀ - 2 u vᵀ) / p` in odd parity (`p ≡ 3 [MOD 4]`). -/
def matTQ (p : ℕ) [Fact (Nat.Prime p)] : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ :=
  ((p : ℚ)⁻¹) • (((matB p)ᵀ - (2 : ℤ) • Matrix.vecMulVec (uVec p) (vVec p)).map Int.cast)

/-- Rational row vector `q(w)ᵀ = (2 uᵀ - w vᵀ) T` in odd parity. -/
def qVecQ (p : ℕ) [Fact (Nat.Prime p)] (w : ℚ) : Fin (halfSize p) → ℚ :=
  (fun j => 2 * (uVec p j : ℚ) - w * (vVec p j : ℚ)) ᵥ* matTQ p

private lemma matB_Q_mul_matTQ (hp3 : 3 < p) (hmod : p % 4 = 3) :
    ((matB p).map (Int.cast : ℤ → ℚ)) * matTQ p = 1 := by
  unfold matTQ
  rw [Matrix.mul_smul]
  have hmul : ((matB p).map (Int.cast : ℤ → ℚ)) *
      (((matB p)ᵀ - (2 : ℤ) • Matrix.vecMulVec (uVec p) (vVec p)).map (Int.cast : ℤ → ℚ)) =
      (p : ℚ) • (1 : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ) := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ)
      (congrFun (congrFun (matB_mul_odd_inverse hp3 hmod) i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact hij
  rw [hmul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma matH_Q_factor_odd (hp3 : 3 < p) (hmod : p % 4 = 3) (w : ℤ) :
    ((matH p w).map (Int.cast : ℤ → ℚ)) =
      ((matB p).map (Int.cast : ℤ → ℚ)) *
        (1 + Matrix.vecMulVec (fun j => (uVec p j : ℚ))
          (fun j => 2 * (uVec p j : ℚ) - (w : ℚ) * (vVec p j : ℚ))) := by
  have hBu : ((matB p).map (Int.cast : ℤ → ℚ)) *ᵥ (fun j => (uVec p j : ℚ)) =
      fun j => -(vVec p j : ℚ) := by
    ext j
    have h := congrArg (Int.cast : ℤ → ℚ) (congrFun (matB_mulVec_u hp3) j)
    simpa [Matrix.mulVec, dotProduct] using h
  rw [Matrix.mul_add, Matrix.mul_one]
  have hmv : ((matB p).map (Int.cast : ℤ → ℚ)) *
      Matrix.vecMulVec (fun j => (uVec p j : ℚ))
        (fun j => 2 * (uVec p j : ℚ) - (w : ℚ) * (vVec p j : ℚ)) =
      Matrix.vecMulVec (((matB p).map (Int.cast : ℤ → ℚ)) *ᵥ (fun j => (uVec p j : ℚ)))
        (fun j => 2 * (uVec p j : ℚ) - (w : ℚ) * (vVec p j : ℚ)) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hmv, hBu]
  ext i j
  simp only [Matrix.map_apply, matH, paramA_eq_zero hp3 hmod, zero_smul, sub_zero,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, smul_eq_mul]
  ring

private lemma matH_Q_det_odd (hp3 : 3 < p) (hmod : p % 4 = 3) (w : ℤ) :
    (((matH p w).map (Int.cast : ℤ → ℚ))).det =
      ((p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ)) * ((matB p).det : ℚ) := by
  rw [matH_Q_factor_odd hp3 hmod w, Matrix.det_mul, det_add_vecMulVec, Matrix.det_one,
    Matrix.adjugate_one, Matrix.one_mulVec]
  have hBdet : ((matB p).map (Int.cast : ℤ → ℚ)).det = ((matB p).det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) (matB p)).symm
  rw [hBdet]
  have hdot : (fun j => 2 * (uVec p j : ℚ) - (w : ℚ) * (vVec p j : ℚ)) ⬝ᵥ
      (fun j => (uVec p j : ℚ)) = 2 * (halfSize p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ) := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hu : ∑ x : Fin (halfSize p), (uVec p x : ℚ) * (uVec p x : ℚ) = (halfSize p : ℚ) := by
      simp [uVec]
    have hv : ∑ x : Fin (halfSize p), (vVec p x : ℚ) * (uVec p x : ℚ) = (imbalanceS p : ℚ) := by
      simp [uVec, imbalanceS]
    rw [hu, hv]
  rw [hdot]
  have h2m : 2 * (halfSize p : ℚ) + 1 = (p : ℚ) := by exact_mod_cast two_mul_halfSize_add_one hp3
  linear_combination ((matB p).det : ℚ) * h2m

private lemma matH_Q_inv_odd (hp3 : 3 < p) (hmod : p % 4 = 3) (w : ℤ)
    (hd : (p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ) ≠ 0) :
    ((matH p w).map (Int.cast : ℤ → ℚ)) *
      (matTQ p - ((p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ))⁻¹ •
        Matrix.vecMulVec (fun j => (uVec p j : ℚ)) (qVecQ p (w : ℚ))) = 1 := by
  let d : ℚ := (p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ)
  let r : Fin (halfSize p) → ℚ := fun j => 2 * (uVec p j : ℚ) - (w : ℚ) * (vVec p j : ℚ)
  let uq : Fin (halfSize p) → ℚ := fun j => (uVec p j : ℚ)
  have hru : r ⬝ᵥ uq = d - 1 := by
    simp only [r, uq, d, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hu : ∑ x : Fin (halfSize p), (uVec p x : ℚ) * (uVec p x : ℚ) = (halfSize p : ℚ) := by
      simp [uVec]
    have hv : ∑ x : Fin (halfSize p), (vVec p x : ℚ) * (uVec p x : ℚ) = (imbalanceS p : ℚ) := by
      simp [uVec, imbalanceS]
    have h2m : 2 * (halfSize p : ℚ) + 1 = (p : ℚ) := by exact_mod_cast two_mul_halfSize_add_one hp3
    rw [hu, hv]; linarith
  have hfac : matTQ p - d⁻¹ • Matrix.vecMulVec uq (qVecQ p (w : ℚ)) =
      (1 - d⁻¹ • Matrix.vecMulVec uq r) * matTQ p := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    congr 2
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, qVecQ, Matrix.vecMul, dotProduct,
      r, Finset.mul_sum, mul_assoc]
  rw [matH_Q_factor_odd hp3 hmod w, hfac, ← Matrix.mul_assoc, Matrix.mul_assoc ((matB p).map _)]
  have hmid : (1 + Matrix.vecMulVec uq r) * (1 - d⁻¹ • Matrix.vecMulVec uq r) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul]
    have hsq : Matrix.vecMulVec uq r * Matrix.vecMulVec uq r = (r ⬝ᵥ uq) • Matrix.vecMulVec uq r := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct]
      calc ∑ k : Fin (halfSize p), uq i * r k * (uq k * r j)
          = ∑ k : Fin (halfSize p), (r k * uq k) * (uq i * r j) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin (halfSize p), r k * uq k) * (uq i * r j) := by rw [← Finset.sum_mul]
    rw [hsq, smul_smul, hru]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hd' : d ≠ 0 := hd
    field_simp [hd']
    ring
  rw [hmid, Matrix.mul_one]
  exact matB_Q_mul_matTQ hp3 hmod

private lemma abs_imbalanceS_le_halfSize (hp3 : 3 < p) : |imbalanceS p| ≤ (halfSize p : ℤ) := by
  unfold imbalanceS
  calc |∑ j : Fin (halfSize p), vVec p j|
      ≤ ∑ j : Fin (halfSize p), |vVec p j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (halfSize p), (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hv : vVec p j = 1 ∨ vVec p j = -1 :=
          quadraticChar_dichotomy (idx_zmod_ne_zero hp3 j)
        rcases hv with h | h <;> simp [h]
    _ = (halfSize p : ℤ) := by simp

private lemma d_ne_zero_at_zero (hp3 : 3 < p) :
    (p : ℚ) - (0 : ℚ) * (imbalanceS p : ℚ) ≠ 0 := by
  simp only [zero_mul, sub_zero]
  positivity

private lemma d_ne_zero_at_one (hp3 : 3 < p) :
    (p : ℚ) - (1 : ℚ) * (imbalanceS p : ℚ) ≠ 0 := by
  have h2m := two_mul_halfSize_add_one hp3
  have habs := abs_imbalanceS_le_halfSize hp3
  have hle : imbalanceS p ≤ halfSize p := le_trans (le_abs_self _) habs
  have hlt : imbalanceS p < p := by omega
  have hlt_q : (imbalanceS p : ℚ) < (p : ℚ) := by exact_mod_cast hlt
  linarith

/-- Proposition 2 (`prop:complement`), odd parity (`p ≡ 3 [MOD 4]`):
for any `R ⊆ I` and any `w : ℤ`,
`F_R(w) = det B * ((p - w * S) * det T_R - q_Rᵀ adj(T_R) u_R)`. -/
theorem prop_complement_odd (hp3 : 3 < p) (hmod : p % 4 = 3)
    (R : Finset (Fin (halfSize p))) (w : ℤ) :
    (polyF p R w : ℚ) =
      ((matB p).det : ℚ) *
        (((p : ℚ) - (w : ℚ) * (imbalanceS p : ℚ)) *
          ((matTQ p).submatrix (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)).det -
         (fun i : {i // i ∈ R} => qVecQ p (w : ℚ) i.1) ⬝ᵥ
          ((matTQ p).submatrix (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)).adjugate *ᵥ
            (fun i : {i // i ∈ R} => (uVec p i.1 : ℚ))) := by
  let TR := (matTQ p).submatrix (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)
  let uR : {i // i ∈ R} → ℚ := fun i => (uVec p i.1 : ℚ)
  let rhs : ℚ → ℚ := fun t =>
    ((matB p).det : ℚ) *
      (((p : ℚ) - t * (imbalanceS p : ℚ)) * TR.det -
       (fun i : {i // i ∈ R} => qVecQ p t i.1) ⬝ᵥ TR.adjugate *ᵥ uR)
  have hgood : ∀ t : ℤ, (p : ℚ) - (t : ℚ) * (imbalanceS p : ℚ) ≠ 0 →
      (polyF p R t : ℚ) = rhs (t : ℚ) := by
    intro t hd
    have hinv := matH_Q_inv_odd hp3 hmod t hd
    have hjac := det_jacobi_complementary_principal_minor _ _ hinv R
    have hLHS : (((matH p t).map (Int.cast : ℤ → ℚ)).submatrix
        (fun i : {i // i ∉ R} => i.1) (fun j : {j // j ∉ R} => j.1)).det = (polyF p R t : ℚ) := by
      have hsubmap : ((matH p t).map (Int.cast : ℤ → ℚ)).submatrix
          (fun i : {i // i ∉ R} => i.1) (fun j : {j // j ∉ R} => j.1) =
          (matH_ret p R t).map (Int.castRingHom ℚ) := by
        ext i j; rfl
      rw [hsubmap]
      exact (RingHom.map_det (Int.castRingHom ℚ) (matH_ret p R t)).symm
    rw [hLHS, matH_Q_det_odd hp3 hmod t] at hjac
    rw [hjac]
    have hsub : (matTQ p - ((p : ℚ) - (t : ℚ) * (imbalanceS p : ℚ))⁻¹ •
        Matrix.vecMulVec (fun j => (uVec p j : ℚ)) (qVecQ p (t : ℚ))).submatrix
          (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1) =
        TR + (-((p : ℚ) - (t : ℚ) * (imbalanceS p : ℚ))⁻¹) •
          Matrix.vecMulVec uR (fun i : {i // i ∈ R} => qVecQ p (t : ℚ) i.1) := by
      ext i j
      simp [TR, uR, Matrix.vecMulVec_apply, sub_eq_add_neg]
    rw [hsub, det_add_smul_vecMulVec]
    simp only [rhs]
    field_simp [hd]
    ring
  have h0 : (polyF p R 0 : ℚ) = rhs 0 := by simpa using hgood 0 (d_ne_zero_at_zero hp3)
  have h1 : (polyF p R 1 : ℚ) = rhs 1 := by simpa using hgood 1 (d_ne_zero_at_one hp3)
  have hq_lin : ∀ t : ℚ, ∀ i : Fin (halfSize p),
      qVecQ p t i = qVecQ p 0 i + t * (qVecQ p 1 i - qVecQ p 0 i) := by
    intro t i
    simp only [qVecQ, Matrix.vecMul, dotProduct]
    have hsplit : ∀ k : Fin (halfSize p),
        (2 * (uVec p k : ℚ) - t * (vVec p k : ℚ)) * matTQ p k i =
        (2 * (uVec p k : ℚ) - 0 * (vVec p k : ℚ)) * matTQ p k i +
        t * ((2 * (uVec p k : ℚ) - 1 * (vVec p k : ℚ)) * matTQ p k i -
             (2 * (uVec p k : ℚ) - 0 * (vVec p k : ℚ)) * matTQ p k i) := by
      intro k; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hrhs_lin : ∀ t : ℚ, rhs t = rhs 0 + t * (rhs 1 - rhs 0) := by
    intro t
    simp only [rhs]
    have hdot_lin :
        (fun i : {i // i ∈ R} => qVecQ p t i.1) ⬝ᵥ TR.adjugate *ᵥ uR =
        (fun i : {i // i ∈ R} => qVecQ p 0 i.1) ⬝ᵥ TR.adjugate *ᵥ uR +
        t * ((fun i : {i // i ∈ R} => qVecQ p 1 i.1) ⬝ᵥ TR.adjugate *ᵥ uR -
             (fun i : {i // i ∈ R} => qVecQ p 0 i.1) ⬝ᵥ TR.adjugate *ᵥ uR) := by
      simp only [dotProduct]
      have hterm : ∀ i : {i // i ∈ R},
          qVecQ p t i.1 * (TR.adjugate *ᵥ uR) i =
          qVecQ p 0 i.1 * (TR.adjugate *ᵥ uR) i +
          t * (qVecQ p 1 i.1 * (TR.adjugate *ᵥ uR) i - qVecQ p 0 i.1 * (TR.adjugate *ᵥ uR) i) := by
        intro i; rw [hq_lin t i.1]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hdot_lin]
    ring
  have hF_lin : (polyF p R w : ℚ) =
      (polyF p R 0 : ℚ) + (w : ℚ) * ((polyF p R 1 : ℚ) - (polyF p R 0 : ℚ)) := by
    have hZ : polyF p R w = polyF p R 0 + w * (polyF p R 1 - polyF p R 0) := by
      rw [polyF_eq_linear R w, polyF_eq_linear R 1]
      ring
    exact_mod_cast hZ
  rw [hF_lin, h0, h1]
  exact (hrhs_lin (w : ℚ)).symm

private lemma matH_Q_even_factor_and_inv (hp3 : 3 < p) (hmod : p % 4 = 1) (w : ℤ) :
    (((matH p w).map (Int.cast : ℤ → ℚ))).det = (p : ℚ) ^ 2 * ((matB p).det : ℚ) ∧
    ((matH p w).map (Int.cast : ℤ → ℚ)) *
      ((p : ℚ)⁻¹ • ((matB p).map (Int.cast : ℤ → ℚ)) -
        ((w : ℚ) / (p : ℚ) ^ 2) •
          Matrix.vecMulVec (fun j => (uVec p j : ℚ)) (fun j => (uVec p j : ℚ))) = 1 := by
  let Bq : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ := (matB p).map Int.cast
  let Hq : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ := (matH p w).map Int.cast
  let uq : Fin (halfSize p) → ℚ := fun j => (uVec p j : ℚ)
  let vq : Fin (halfSize p) → ℚ := fun j => (vVec p j : ℚ)
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have h2m : 2 * (halfSize p : ℚ) + 1 = (p : ℚ) := by exact_mod_cast two_mul_halfSize_add_one hp3
  have huu : uq ⬝ᵥ uq = (halfSize p : ℚ) := by simp [uq, dotProduct, uVec]
  have hvv : vq ⬝ᵥ vq = (halfSize p : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) (vVec_dot_vVec hp3)
    simpa [vq, dotProduct] using this
  have huv : uq ⬝ᵥ vq = 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) (imbalanceS_eq_zero_even hp3 hmod)
    simpa [uq, vq, dotProduct, uVec, imbalanceS] using this
  have hvu : vq ⬝ᵥ uq = 0 := by rw [dotProduct_comm, huv]
  have hBu : Bq *ᵥ uq = -vq := by
    ext j
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun (matB_mulVec_u hp3) j)
    simpa [Bq, uq, vq, Matrix.mulVec, dotProduct] using this
  have hBv : Bq *ᵥ vq = -uq := by
    ext j
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun (matB_mulVec_v_even hp3 hmod) j)
    simpa [Bq, uq, vq, Matrix.mulVec, dotProduct] using this
  have hBt : Bqᵀ = Bq := by
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun (matB_transpose_even hp3 hmod) i) j)
    simpa [Bq] using this
  have huB : uq ᵥ* Bq = -vq := by rw [← Matrix.mulVec_transpose, hBt, hBu]
  have hvB : vq ᵥ* Bq = -uq := by rw [← Matrix.mulVec_transpose, hBt, hBv]
  have hBB : Bq * Bq = (p : ℚ) • 1 - (2 : ℚ) • Matrix.vecMulVec uq uq -
      (2 : ℚ) • Matrix.vecMulVec vq vq := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ)
      (congrFun (congrFun (matB_mul_self_even hp3 hmod) i) j)
    simp only [Bq, uq, vq, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_sub, Int.cast_ofNat] at hij ⊢
    by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact hij
  have hHq_def : Hq = Bq - (2 : ℚ) • Matrix.vecMulVec vq uq - (2 : ℚ) • Matrix.vecMulVec uq vq +
      (w : ℚ) • Matrix.vecMulVec vq vq := by
    ext i j
    simp only [Hq, Bq, uq, vq, matH, paramA_eq_two hp3 hmod, Matrix.map_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have hmul_vec : ∀ (M : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ) (a b : Fin (halfSize p) → ℚ),
      Matrix.vecMulVec a b * M = Matrix.vecMulVec a (b ᵥ* M) := by
    intro M a b; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hHB : Hq * Bq = (p : ℚ) • 1 - (w : ℚ) • Matrix.vecMulVec vq uq := by
    rw [hHq_def, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, hmul_vec, hmul_vec, hmul_vec, huB, hvB, hBB]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.neg_apply, smul_eq_mul]
    ring
  have hHu : Hq *ᵥ uq = -(p : ℚ) • vq := by
    have hvm : ∀ a b : Fin (halfSize p) → ℚ, Matrix.vecMulVec a b *ᵥ uq = (b ⬝ᵥ uq) • a := by
      intro a b; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hHq_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hBu, hvm, hvm, hvm,
      huu, hvu]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination -vq i * h2m
  have hHv : Hq *ᵥ vq = -(p : ℚ) • uq + ((w : ℚ) * (halfSize p : ℚ)) • vq := by
    have hvm : ∀ a b : Fin (halfSize p) → ℚ, Matrix.vecMulVec a b *ᵥ vq = (b ⬝ᵥ vq) • a := by
      intro a b; ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hHq_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hBv, hvm, hvm, hvm,
      huv, hvv]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination -uq i * h2m
  have hmul_left_vec : ∀ (a b : Fin (halfSize p) → ℚ),
      Hq * Matrix.vecMulVec a b = Matrix.vecMulVec (Hq *ᵥ a) b := by
    intro a b; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  constructor
  · let Binv : Matrix (Fin (halfSize p)) (Fin (halfSize p)) ℚ :=
      (p : ℚ)⁻¹ • (Bq - (2 : ℚ) • Matrix.vecMulVec uq vq - (2 : ℚ) • Matrix.vecMulVec vq uq)
    have hBBinv : Bq * Binv = 1 := by
      dsimp only [Binv]
      rw [Matrix.mul_smul]
      have h' : Bq * (Bq - (2 : ℚ) • Matrix.vecMulVec uq vq - (2 : ℚ) • Matrix.vecMulVec vq uq) =
          (p : ℚ) • 1 := by
        ext i j
        have hij := congrArg (Int.cast : ℤ → ℚ)
          (congrFun (congrFun (matB_mul_even_inverse hp3 hmod) i) j)
        simp only [Bq, uq, vq, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] at hij ⊢
        by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact hij
      rw [h', smul_smul, inv_mul_cancel₀ hp0, one_smul]
    have hHBinv : Hq * Binv =
        (1 + (2 : ℚ) • Matrix.vecMulVec uq uq) *
        (1 + Matrix.vecMulVec vq ((2 : ℚ) • vq - (w : ℚ) • uq)) := by
      dsimp only [Binv]
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        hHB, hmul_left_vec, hmul_left_vec, hHu, hHv]
      have hprod_rhs : (1 + (2 : ℚ) • Matrix.vecMulVec uq uq) *
          (1 + Matrix.vecMulVec vq ((2 : ℚ) • vq - (w : ℚ) • uq)) =
          1 + (2 : ℚ) • Matrix.vecMulVec uq uq +
            Matrix.vecMulVec vq ((2 : ℚ) • vq - (w : ℚ) • uq) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul]
        have hzero : Matrix.vecMulVec uq uq *
            Matrix.vecMulVec vq ((2 : ℚ) • vq - (w : ℚ) • uq) = 0 := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
          calc ∑ k : Fin (halfSize p), uq i * uq k * (vq k * ((2 : ℚ) • vq - (w : ℚ) • uq) j)
              = (uq ⬝ᵥ vq) * (uq i * ((2 : ℚ) • vq - (w : ℚ) • uq) j) := by
                  simp only [dotProduct, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by ring
            _ = 0 := by rw [huv, zero_mul]
        rw [hzero, smul_zero, add_zero, Matrix.one_mul]
        ext i j
        simp only [Matrix.add_apply]
        ring
      rw [hprod_rhs]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        field_simp [hp0]
        linear_combination -(w : ℚ) * vq i * uq i * h2m
      · simp only [h, ↓reduceIte]
        field_simp [hp0]
        linear_combination -(w : ℚ) * vq i * uq j * h2m
    have hdet_prod : (Hq * Binv).det = (p : ℚ) ^ 2 := by
      rw [hHBinv, Matrix.det_mul, det_add_smul_vecMulVec, det_add_vecMulVec,
        Matrix.det_one, Matrix.adjugate_one, Matrix.one_mulVec, Matrix.one_mulVec, huu]
      have hdot2 : ((2 : ℚ) • vq - (w : ℚ) • uq) ⬝ᵥ vq = 2 * (halfSize p : ℚ) := by
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hvv, huv, mul_zero, sub_zero]
      rw [hdot2]
      have hp1 : 1 + 2 * (halfSize p : ℚ) = (p : ℚ) := by linarith
      rw [hp1]; ring
    have hBdet : Bq.det = ((matB p).det : ℚ) := by
      simpa [Bq] using (RingHom.map_det (Int.castRingHom ℚ) (matB p)).symm
    have hBinv_det : Bq.det * Binv.det = 1 := by
      rw [← Matrix.det_mul, hBBinv, Matrix.det_one]
    have hHq_det : Hq.det * Binv.det = (p : ℚ) ^ 2 := by
      rwa [Matrix.det_mul] at hdet_prod
    have hfinal : Hq.det = (p : ℚ) ^ 2 * Bq.det := by
      calc Hq.det = Hq.det * (Binv.det * Bq.det) := by rw [mul_comm Binv.det, hBinv_det, mul_one]
        _ = (Hq.det * Binv.det) * Bq.det := by ring
        _ = (p : ℚ) ^ 2 * Bq.det := by rw [hHq_det]
    rw [hBdet] at hfinal
    exact hfinal
  · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hHB, hmul_left_vec, hHu]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hp0]
    ring

/-- Proposition 2 (`prop:complement`), even parity (`p ≡ 1 [MOD 4]`):
for any `R ⊆ I` and any `w : ℤ`,
`F_R(w) = p^(2 - |R|) * det B * (det B_R - (w / p) * u_Rᵀ adj(B_R) u_R)`. -/
theorem prop_complement_even (hp3 : 3 < p) (hmod : p % 4 = 1)
    (R : Finset (Fin (halfSize p))) (w : ℤ) :
    (polyF p R w : ℚ) =
      (p : ℚ) ^ (2 - (R.card : ℤ)) * ((matB p).det : ℚ) *
        ((((matB p).map (Int.cast : ℤ → ℚ)).submatrix
            (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)).det -
         ((w : ℚ) / (p : ℚ)) *
           ((fun i : {i // i ∈ R} => (uVec p i.1 : ℚ)) ⬝ᵥ
            (((matB p).map (Int.cast : ℤ → ℚ)).submatrix
              (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)).adjugate *ᵥ
              (fun i : {i // i ∈ R} => (uVec p i.1 : ℚ)))) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have ⟨hdetH, hinvH⟩ := matH_Q_even_factor_and_inv hp3 hmod w
  have hjac := det_jacobi_complementary_principal_minor _ _ hinvH R
  have hLHS : (((matH p w).map (Int.cast : ℤ → ℚ)).submatrix
      (fun i : {i // i ∉ R} => i.1) (fun j : {j // j ∉ R} => j.1)).det = (polyF p R w : ℚ) := by
    have hsubmap : ((matH p w).map (Int.cast : ℤ → ℚ)).submatrix
        (fun i : {i // i ∉ R} => i.1) (fun j : {j // j ∉ R} => j.1) =
        (matH_ret p R w).map (Int.castRingHom ℚ) := by
      ext i j; rfl
    rw [hsubmap]
    exact (RingHom.map_det (Int.castRingHom ℚ) (matH_ret p R w)).symm
  rw [hLHS, hdetH] at hjac
  rw [hjac]
  let BR := ((matB p).map (Int.cast : ℤ → ℚ)).submatrix
      (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1)
  let uR : {i // i ∈ R} → ℚ := fun i => (uVec p i.1 : ℚ)
  have hsub : ((p : ℚ)⁻¹ • ((matB p).map (Int.cast : ℤ → ℚ)) -
      ((w : ℚ) / (p : ℚ) ^ 2) •
        Matrix.vecMulVec (fun j => (uVec p j : ℚ)) (fun j => (uVec p j : ℚ))).submatrix
        (fun i : {i // i ∈ R} => i.1) (fun j : {j // j ∈ R} => j.1) =
      (p : ℚ)⁻¹ • (BR + (-((w : ℚ) / (p : ℚ))) • Matrix.vecMulVec uR uR) := by
    ext i j
    simp only [BR, uR, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    field_simp [hp0]
    ring
  rw [hsub, Matrix.det_smul, det_add_smul_vecMulVec]
  have hcard : Fintype.card {i // i ∈ R} = R.card := Fintype.card_coe R
  rw [hcard]
  have hzpow : (p : ℚ) ^ (2 : ℕ) * ((p : ℚ)⁻¹) ^ R.card = (p : ℚ) ^ (2 - (R.card : ℤ)) := by
    rw [zpow_sub₀ hp0, zpow_ofNat, zpow_natCast, inv_pow, div_eq_mul_inv]
  calc (p : ℚ) ^ 2 * ((matB p).det : ℚ) *
        ((p : ℚ)⁻¹ ^ R.card * (BR.det + -(w / (p : ℚ)) * (uR ⬝ᵥ BR.adjugate *ᵥ uR)))
      = ((p : ℚ) ^ 2 * (p : ℚ)⁻¹ ^ R.card) * ((matB p).det : ℚ) *
          (BR.det - (w / (p : ℚ)) * (uR ⬝ᵥ BR.adjugate *ᵥ uR)) := by ring
    _ = (p : ℚ) ^ (2 - (R.card : ℤ)) * ((matB p).det : ℚ) *
          (BR.det - (w / (p : ℚ)) * (uR ⬝ᵥ BR.adjugate *ᵥ uR)) := by rw [hzpow]

/-- Even-parity single-deletion specialization of Proposition 2 (`R = {r}`, `p ≡ 1 [MOD 4]`):
`det M_{\widehat r} = det B * ((p * χ(2r) - w) * x + (y + 2) * (z + 2))`. -/
theorem det_matM_single_even (hp3 : 3 < p) (hmod : p % 4 = 1)
    (r : Fin (halfSize p)) (x y z w : ℤ) :
    (matM_del p {r} x y z w).det =
      (matB p).det * (((p : ℤ) * legendreSym p (2 * idx r) - w) * x + (y + 2) * (z + 2)) := by
  have hF : ∀ t : ℤ, polyF p {r} t = (matB p).det * ((p : ℤ) * legendreSym p (2 * idx r) - t) := by
    intro t
    have hq := prop_complement_even hp3 hmod {r} t
    let : Unique {i : Fin (halfSize p) // i ∈ ({r} : Finset _)} :=
      ⟨⟨⟨r, Finset.mem_singleton_self r⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.mp a.2)⟩
    have hcard : ({r} : Finset (Fin (halfSize p))).card = 1 := Finset.card_singleton r
    have hdet1 : (((matB p).map (Int.cast : ℤ → ℚ)).submatrix
        (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
        (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).det =
        (legendreSym p (2 * idx r) : ℚ) := by
      rw [Matrix.det_unique]
      change (((legendreSym p (idx r + idx r) + legendreSym p (idx r - idx r) : ℤ) : ℚ)) =
        (legendreSym p (2 * idx r) : ℚ)
      simp only [sub_self, legendreSym.at_zero, add_zero]
      have : idx r + idx r = 2 * idx r := by ring
      rw [this]
    have hadj1 : (fun i : {i // i ∈ ({r} : Finset _)} => (uVec p i.1 : ℚ)) ⬝ᵥ
        (((matB p).map (Int.cast : ℤ → ℚ)).submatrix
          (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
          (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).adjugate *ᵥ
          (fun i : {i // i ∈ ({r} : Finset _)} => (uVec p i.1 : ℚ)) = 1 := by
      have hadj_one : (((matB p).map (Int.cast : ℤ → ℚ)).submatrix
          (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
          (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).adjugate = 1 := by
        ext i j
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
        simp [Matrix.adjugate_apply, Matrix.det_unique]
      rw [hadj_one, Matrix.one_mulVec]
      simp [dotProduct, uVec]
    rw [hcard, hdet1, hadj1] at hq
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hq' : (polyF p {r} t : ℚ) =
        ((matB p).det : ℚ) * ((p : ℚ) * (legendreSym p (2 * idx r) : ℚ) - (t : ℚ)) := by
      rw [hq]
      norm_num
      field_simp [hp0]
    exact_mod_cast hq'
  have hderiv : polyF_deriv p {r} = -(matB p).det := by
    have h1 := polyF_eq_linear ({r} : Finset (Fin (halfSize p))) 1
    rw [hF 1, hF 0] at h1
    linarith
  rw [det_matM_del_border {r} x y z w, hF w, hderiv, paramA_eq_two hp3 hmod]
  ring

end PropositionComplement

/-! ## Section 1.4: Theorem 1 (Correction of Sun's Conjecture 3.9 for `p ≡ 3 [MOD 4]`) -/

section TheoremCorrection

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Every off-diagonal entry of `B` is even. -/
private lemma two_dvd_matB_offdiag (hp3 : 3 < p) {j k : Fin (halfSize p)} (hne : j ≠ k) :
    (2 : ℤ) ∣ matB p j k := by
  simp only [matB, Matrix.of_apply]
  have h1 : legendreSym p (idx j + idx k) = 1 ∨ legendreSym p (idx j + idx k) = -1 :=
    quadraticChar_dichotomy (idx_add_zmod_ne_zero hp3 j k)
  have h2 : legendreSym p (idx j - idx k) = 1 ∨ legendreSym p (idx j - idx k) = -1 :=
    quadraticChar_dichotomy (idx_sub_zmod_ne_zero hp3 hne)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- Every off-diagonal entry of `D` is even. -/
private lemma two_dvd_matD_offdiag (hp3 : 3 < p) {j k : Fin (halfSize p)} (hne : j ≠ k) :
    (2 : ℤ) ∣ matD p j k := by
  simp only [matD, Matrix.of_apply]
  have h1 : legendreSym p (idx j + idx k) = 1 ∨ legendreSym p (idx j + idx k) = -1 :=
    quadraticChar_dichotomy (idx_add_zmod_ne_zero hp3 j k)
  have h2 : legendreSym p (idx j - idx k) = 1 ∨ legendreSym p (idx j - idx k) = -1 :=
    quadraticChar_dichotomy (idx_sub_zmod_ne_zero hp3 hne)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

/-- Integrality of `a_r` in Theorem 1: for `p ≡ 3 [MOD 4]` and any `r ∈ I`,
`2 ∣ (B v)_r - S * χ(2r)`. -/
theorem two_dvd_coeffA_num (hp3 : 3 < p) (hmod : p % 4 = 3) (r : Fin (halfSize p)) :
    (2 : ℤ) ∣ (matB p *ᵥ vVec p) r - imbalanceS p * legendreSym p (2 * idx r) := by
  have hBr : (matB p *ᵥ vVec p) r =
      matB p r r * vVec p r + ∑ k ∈ Finset.univ.erase r, matB p r k * vVec p k := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have hoff : (2 : ℤ) ∣ ∑ k ∈ Finset.univ.erase r, matB p r k * vVec p k := by
    refine Finset.dvd_sum fun k hk => ?_
    exact dvd_mul_of_dvd_left (two_dvd_matB_offdiag hp3 (Ne.symm (Finset.mem_erase.mp hk).1)) _
  have hdiag : matB p r r = legendreSym p (2 * idx r) := by
    simp only [matB, Matrix.of_apply, sub_self, legendreSym.at_zero, add_zero]
    congr 1; ring
  have hvr : (2 : ℤ) ∣ vVec p r - 1 := by
    have hv : vVec p r = 1 ∨ vVec p r = -1 :=
      quadraticChar_dichotomy (idx_zmod_ne_zero hp3 r)
    rcases hv with h | h <;> rw [h] <;> norm_num
  have hS : (2 : ℤ) ∣ imbalanceS p - (halfSize p : ℤ) := by
    unfold imbalanceS
    have : (∑ j : Fin (halfSize p), vVec p j) - (halfSize p : ℤ) =
        ∑ j : Fin (halfSize p), (vVec p j - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [this]
    refine Finset.dvd_sum fun j _ => ?_
    have hv : vVec p j = 1 ∨ vVec p j = -1 :=
      quadraticChar_dichotomy (idx_zmod_ne_zero hp3 j)
    rcases hv with h | h <;> rw [h] <;> norm_num
  have hm_odd : (2 : ℤ) ∣ (halfSize p : ℤ) - 1 := by
    have : halfSize p % 2 = 1 := by unfold halfSize; omega
    omega
  have hS1 : (2 : ℤ) ∣ imbalanceS p - 1 := by
    have : imbalanceS p - 1 = (imbalanceS p - (halfSize p : ℤ)) + ((halfSize p : ℤ) - 1) := by ring
    rw [this]
    exact dvd_add hS hm_odd
  rw [hBr, hdiag]
  have hrew : legendreSym p (2 * idx r) * vVec p r +
      (∑ k ∈ Finset.univ.erase r, matB p r k * vVec p k) -
      imbalanceS p * legendreSym p (2 * idx r) =
      legendreSym p (2 * idx r) * (vVec p r - 1) -
      (imbalanceS p - 1) * legendreSym p (2 * idx r) +
      ∑ k ∈ Finset.univ.erase r, matB p r k * vVec p k := by ring
  rw [hrew]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hvr _) (dvd_mul_of_dvd_left hS1 _)) hoff

lemma two_mul_coeffA (hp3 : 3 < p) (hmod : p % 4 = 3) (r : Fin (halfSize p)) :
    2 * coeffA p r = (matB p *ᵥ vVec p) r - imbalanceS p * legendreSym p (2 * idx r) :=
  Int.mul_ediv_cancel' (two_dvd_coeffA_num hp3 hmod r)

private lemma u_vecMul_matTQ (hp3 : 3 < p) :
    (fun j => (uVec p j : ℚ)) ᵥ* matTQ p = fun j => -(vVec p j : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have h2m : 2 * (halfSize p : ℚ) + 1 = (p : ℚ) := by exact_mod_cast two_mul_halfSize_add_one hp3
  ext j
  simp only [matTQ, Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have h1 : ∑ i : Fin (halfSize p), (uVec p i : ℚ) *
      ((p : ℚ)⁻¹ * (((matB p j i : ℤ) : ℚ) - 2 * ((uVec p i : ℚ) * (vVec p j : ℚ)))) =
      (p : ℚ)⁻¹ * ((∑ i : Fin (halfSize p), (matB p j i : ℚ) * (uVec p i : ℚ)) -
        2 * (∑ i : Fin (halfSize p), (uVec p i : ℚ) * (uVec p i : ℚ)) * (vVec p j : ℚ)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have hBu : ∑ i : Fin (halfSize p), (matB p j i : ℚ) * (uVec p i : ℚ) = -(vVec p j : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) (congrFun (matB_mulVec_u hp3) j)
    simpa [Matrix.mulVec, dotProduct] using this
  have huu : ∑ i : Fin (halfSize p), (uVec p i : ℚ) * (uVec p i : ℚ) = (halfSize p : ℚ) := by
    simp [uVec]
  rw [hBu, huu]
  field_simp [hp0]
  linear_combination -(vVec p j : ℚ) * h2m

private lemma v_vecMul_matTQ :
    (fun j => (vVec p j : ℚ)) ᵥ* matTQ p =
      fun j => (p : ℚ)⁻¹ * (((matB p *ᵥ vVec p) j : ℚ) - 2 * (imbalanceS p : ℚ) * (vVec p j : ℚ)) := by
  ext j
  simp only [matTQ, Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have h1 : ∑ i : Fin (halfSize p), (vVec p i : ℚ) *
      ((p : ℚ)⁻¹ * (((matB p j i : ℤ) : ℚ) - 2 * ((uVec p i : ℚ) * (vVec p j : ℚ)))) =
      (p : ℚ)⁻¹ * ((∑ i : Fin (halfSize p), (matB p j i : ℚ) * (vVec p i : ℚ)) -
        2 * (∑ i : Fin (halfSize p), (vVec p i : ℚ) * (uVec p i : ℚ)) * (vVec p j : ℚ)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have hBv : ∑ i : Fin (halfSize p), (matB p j i : ℚ) * (vVec p i : ℚ) =
      ((matB p *ᵥ vVec p) j : ℚ) := by
    simp [Matrix.mulVec, dotProduct]
  have hvu : ∑ i : Fin (halfSize p), (vVec p i : ℚ) * (uVec p i : ℚ) = (imbalanceS p : ℚ) := by
    simp [uVec, imbalanceS]
  rw [hBv, hvu]

/-- Theorem 1 (`thm:correction`, Equation (1)):
for `p ≡ 3 [MOD 4]` (`p > 3`) and any `r ∈ I`,
`p * det M_{\widehat r} = det B * (p * χ(2r) * x + 2 * a_r * (w * x - (y + 2) * z))`. -/
theorem theorem_correction_eq1 (hp3 : 3 < p) (hmod : p % 4 = 3)
    (r : Fin (halfSize p)) (x y z w : ℤ) :
    (p : ℤ) * (matM_del p {r} x y z w).det =
      (matB p).det *
        ((p : ℤ) * legendreSym p (2 * idx r) * x +
          2 * coeffA p r * (w * x - (y + 2) * z)) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hF : ∀ t : ℤ,
      (p : ℤ) * polyF p {r} t =
        (matB p).det * ((p : ℤ) * legendreSym p (2 * idx r) + 2 * coeffA p r * t) := by
    intro t
    have hq := prop_complement_odd hp3 hmod {r} t
    let : Unique {i : Fin (halfSize p) // i ∈ ({r} : Finset _)} :=
      ⟨⟨⟨r, Finset.mem_singleton_self r⟩⟩, fun a => Subtype.ext (Finset.mem_singleton.mp a.2)⟩
    have hdet1 : ((matTQ p).submatrix
        (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
        (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).det = matTQ p r r := by
      rw [Matrix.det_unique]; rfl
    have hadj1 : (fun i : {i // i ∈ ({r} : Finset _)} => qVecQ p (t : ℚ) i.1) ⬝ᵥ
        ((matTQ p).submatrix
          (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
          (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).adjugate *ᵥ
          (fun i : {i // i ∈ ({r} : Finset _)} => (uVec p i.1 : ℚ)) = qVecQ p (t : ℚ) r := by
      have hadj_one : ((matTQ p).submatrix
          (fun i : {i // i ∈ ({r} : Finset _)} => i.1)
          (fun j : {j // j ∈ ({r} : Finset _)} => j.1)).adjugate = 1 := by
        ext i j
        rw [Subsingleton.elim i default, Subsingleton.elim j default]
        simp [Matrix.adjugate_apply, Matrix.det_unique]
      rw [hadj_one, Matrix.one_mulVec]
      simp [dotProduct, uVec]
    rw [hdet1, hadj1] at hq
    have hTrr : matTQ p r r =
        (p : ℚ)⁻¹ * ((legendreSym p (2 * idx r) : ℚ) - 2 * (vVec p r : ℚ)) := by
      simp only [matTQ, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.transpose_apply, Matrix.vecMulVec_apply, matB, Matrix.of_apply, uVec,
        sub_self, legendreSym.at_zero, add_zero, one_mul, smul_eq_mul]
      have : idx r + idx r = 2 * idx r := by ring
      rw [this]
      push_cast; ring
    have hqr : qVecQ p (t : ℚ) r =
        -2 * (vVec p r : ℚ) - (t : ℚ) * (p : ℚ)⁻¹ *
          (((matB p *ᵥ vVec p) r : ℚ) - 2 * (imbalanceS p : ℚ) * (vVec p r : ℚ)) := by
      have hsplit : qVecQ p (t : ℚ) =
          (2 : ℚ) • ((fun j => (uVec p j : ℚ)) ᵥ* matTQ p) -
            (t : ℚ) • ((fun j => (vVec p j : ℚ)) ᵥ* matTQ p) := by
        ext j
        simp only [qVecQ, Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, u_vecMul_matTQ hp3, v_vecMul_matTQ]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hTrr, hqr] at hq
    have h2a : (2 : ℚ) * (coeffA p r : ℚ) =
        ((matB p *ᵥ vVec p) r : ℚ) - (imbalanceS p : ℚ) * (legendreSym p (2 * idx r) : ℚ) := by
      exact_mod_cast two_mul_coeffA hp3 hmod r
    have hq' : (p : ℚ) * (polyF p {r} t : ℚ) =
        ((matB p).det : ℚ) *
          ((p : ℚ) * (legendreSym p (2 * idx r) : ℚ) + 2 * (coeffA p r : ℚ) * (t : ℚ)) := by
      rw [hq]
      field_simp [hp0]
      linear_combination -((matB p).det : ℚ) * (t : ℚ) * h2a
    exact_mod_cast hq'
  have hderiv : (p : ℤ) * polyF_deriv p {r} = (matB p).det * (2 * coeffA p r) := by
    have h1 := congrArg (fun t => (p : ℤ) * t) (polyF_eq_linear ({r} : Finset (Fin (halfSize p))) 1)
    rw [mul_add, hF 1, hF 0] at h1
    linarith
  have hborder := congrArg (fun t => (p : ℤ) * t) (det_matM_del_border {r} x y z w)
  rw [paramA_eq_zero hp3 hmod, add_zero] at hborder
  calc (p : ℤ) * (matM_del p {r} x y z w).det
      = x * ((p : ℤ) * polyF p {r} w) - (y + 2) * z * ((p : ℤ) * polyF_deriv p {r}) := by
          linarith [hborder]
    _ = x * ((matB p).det * ((p : ℤ) * legendreSym p (2 * idx r) + 2 * coeffA p r * w)) -
          (y + 2) * z * ((matB p).det * (2 * coeffA p r)) := by rw [hF w, hderiv]
    _ = (matB p).det *
          ((p : ℤ) * legendreSym p (2 * idx r) * x + 2 * coeffA p r * (w * x - (y + 2) * z)) := by
          ring

/-- Last index `m ∈ I` (represented as `⟨m - 1, _⟩ : Fin m`). -/
def lastIdx (p : ℕ) (hp3 : 3 < p) : Fin (halfSize p) :=
  ⟨halfSize p - 1, by unfold halfSize; omega⟩

/-- At `r = m` with `p ≡ 3 [MOD 4]`, `χ(2m) = χ(-1) = -1`. -/
lemma legendreSym_two_lastIdx (hp3 : 3 < p) (hmod : p % 4 = 3) :
    legendreSym p (2 * idx (lastIdx p hp3)) = -1 := by
  have h2m := two_mul_halfSize_add_one hp3
  have hm : 1 ≤ halfSize p := by unfold halfSize; omega
  have hval : 2 * idx (lastIdx p hp3) = (p : ℤ) - 1 := by
    dsimp only [idx, lastIdx]
    omega
  rw [hval]
  have hmod_eq : (((p : ℤ) - 1 : ℤ) : ZMod p) = (-1 : ZMod p) := by
    push_cast; simp
  have : legendreSym p ((p : ℤ) - 1) = legendreSym p (-1) := by
    simp only [legendreSym, hmod_eq, Int.cast_neg, Int.cast_one]
  rw [this, legendreSym_neg_one_of_mod4_eq_3 hp3 hmod]

/-- The integer `m_p = ((B v)_m + S) / 2` from Theorem 1. -/
def coeffMp (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 < p) : ℤ :=
  ((matB p *ᵥ vVec p) (lastIdx p hp3) + imbalanceS p) / 2

lemma coeffA_lastIdx_eq_coeffMp (hp3 : 3 < p) (hmod : p % 4 = 3) :
    coeffA p (lastIdx p hp3) = coeffMp p hp3 := by
  unfold coeffA coeffMp
  rw [legendreSym_two_lastIdx hp3 hmod]
  ring_nf

/-- Theorem 1 specialization at `r = m` (in terms of `det B`). -/
theorem theorem_correction_eq2_via_detB (hp3 : 3 < p) (hmod : p % 4 = 3) (x y z w : ℤ) :
    (p : ℤ) * (matM_del p {lastIdx p hp3} x y z w).det =
      -(matB p).det * ((p : ℤ) * x - 2 * coeffMp p hp3 * (w * x - (y + 2) * z)) := by
  rw [theorem_correction_eq1 hp3 hmod (lastIdx p hp3) x y z w,
    legendreSym_two_lastIdx hp3 hmod, coeffA_lastIdx_eq_coeffMp hp3 hmod]
  ring

/-- Theorem 1, Equation (2) (`eq:sun`, corrected Sun equation (3.25)):
inserting the Chen–Sun evaluation `det B = (-1)^((h-1)/2) * p^((p-3)/4)` for odd class number `h`. -/
theorem theorem_correction_eq2 (hp3 : 3 < p) (hmod : p % 4 = 3) (h : ℕ) (hodd : h % 2 = 1)
    (hdetB : (matB p).det = (-1 : ℤ) ^ ((h - 1) / 2) * (p : ℤ) ^ ((p - 3) / 4))
    (x y z w : ℤ) :
    (matM_del p {lastIdx p hp3} x y z w).det =
      (-1 : ℤ) ^ ((h + 1) / 2) * (p : ℤ) ^ ((p - 7) / 4) *
        ((p : ℤ) * x - 2 * coeffMp p hp3 * (w * x - (y + 2) * z)) := by
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  have h1 := theorem_correction_eq2_via_detB hp3 hmod x y z w
  rw [hdetB] at h1
  have hexp_p : (p - 3) / 4 = (p - 7) / 4 + 1 := by omega
  have hexp_h : (h + 1) / 2 = (h - 1) / 2 + 1 := by omega
  rw [hexp_p, pow_succ] at h1
  rw [hexp_h, pow_succ]
  have h2 : (p : ℤ) * (matM_del p {lastIdx p hp3} x y z w).det =
      (p : ℤ) * ((-1 : ℤ) ^ ((h - 1) / 2) * (-1) * (p : ℤ) ^ ((p - 7) / 4) *
        ((p : ℤ) * x - 2 * coeffMp p hp3 * (w * x - (y + 2) * z))) := by
    linarith
  exact mul_left_cancel₀ hp_ne h2

end TheoremCorrection

/-! ## Section 2: Theorem 3 (Sun's Conjecture 3.7(ii) for `p ≡ 1 [MOD 4]`) -/

section TheoremDivisibility

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Trace of `D` vanishes for `p ≡ 1 [MOD 4]`. -/
lemma trace_matD_even (hp3 : 3 < p) (hmod : p % 4 = 1) : (matD p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, matD, Matrix.of_apply, sub_self, legendreSym.at_zero,
    sub_zero]
  have hterm : ∀ j : Fin (halfSize p),
      legendreSym p (idx j + idx j) = legendreSym p 2 * vVec p j := by
    intro j
    have : idx j + idx j = 2 * idx j := by ring
    rw [this, legendreSym.mul]; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  change legendreSym p 2 * imbalanceS p = 0
  rw [imbalanceS_eq_zero_even hp3 hmod, mul_zero]

/-- Exact evaluation of `det D = (-p)^((p-1)/4)` for all `p ≡ 1 [MOD 4]`.
Proved via the complementary spectral idempotents `P₊ = (rI + D)/(2r)` and `P₋ = (rI - D)/(2r)`
over `ℝ` with `r = √p`. -/
theorem det_matD_even (hp3 : 3 < p) (hmod : p % 4 = 1) :
    (matD p).det = (-(p : ℤ)) ^ ((p - 1) / 4) := by
  set m := halfSize p
  set k := (p - 1) / 4
  have hmk : m = 2 * k := by unfold m k halfSize; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  set r : ℝ := Real.sqrt (p : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hp_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
  let DR : Matrix (Fin m) (Fin m) ℝ := (matD p).map Int.cast
  have hDR_sq : DR * DR = (p : ℝ) • 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℝ)
      (congrFun (congrFun (matD_mul_self_even hp3 hmod) i) j)
    simp only [DR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    by_cases h : i = j <;> simp [h] at hij ⊢ <;> exact hij
  have hDR_tr : DR.trace = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (trace_matD_even hp3 hmod)
    simpa [DR, Matrix.trace] using h
  let PposM : Matrix (Fin m) (Fin m) ℝ := (2 * r)⁻¹ • (r • 1 + DR)
  let PnegM : Matrix (Fin m) (Fin m) ℝ := (2 * r)⁻¹ • (r • 1 - DR)
  have hsumP : PposM + PnegM = 1 := by
    ext i j
    simp only [PposM, PnegM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    field_simp [hr_ne]
    ring
  have hPpos_idem : PposM * PposM = PposM := by
    dsimp only [PposM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hDR_sq, ← hr_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hr_ne]
    ring
  have hPneg_idem : PnegM * PnegM = PnegM := by
    dsimp only [PnegM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hDR_sq, ← hr_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hr_ne]
    ring
  have hPpos_Pneg : PposM * PnegM = 0 := by
    dsimp only [PposM, PnegM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hDR_sq, ← hr_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hPneg_Ppos : PnegM * PposM = 0 := by
    dsimp only [PposM, PnegM]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hDR_sq, ← hr_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hDR_eq : DR = r • PposM - r • PnegM := by
    ext i j
    simp only [PposM, PnegM, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    field_simp [hr_ne]
    ring
  have htr_pos : PposM.trace = (k : ℝ) := by
    dsimp only [PposM]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hDR_tr,
      Fintype.card_fin, add_zero, smul_eq_mul, smul_eq_mul, hmk]
    push_cast
    field_simp [hr_ne]
  have htr_neg : PnegM.trace = (k : ℝ) := by
    dsimp only [PnegM]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hDR_tr,
      Fintype.card_fin, sub_zero, smul_eq_mul, smul_eq_mul, hmk]
    push_cast
    field_simp [hr_ne]
  let fPos : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' PposM
  let fNeg : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' PnegM
  let fD : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' DR
  have hfPos_idem : ∀ x, fPos (fPos x) = fPos x := by
    intro x
    change PposM *ᵥ (PposM *ᵥ x) = PposM *ᵥ x
    rw [Matrix.mulVec_mulVec, hPpos_idem]
  have hfNeg_idem : ∀ x, fNeg (fNeg x) = fNeg x := by
    intro x
    change PnegM *ᵥ (PnegM *ᵥ x) = PnegM *ᵥ x
    rw [Matrix.mulVec_mulVec, hPneg_idem]
  have hfPos_Neg : ∀ x, fPos (fNeg x) = 0 := by
    intro x
    change PposM *ᵥ (PnegM *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hPpos_Pneg, Matrix.zero_mulVec]
  have hfNeg_Pos : ∀ x, fNeg (fPos x) = 0 := by
    intro x
    change PnegM *ᵥ (PposM *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hPneg_Ppos, Matrix.zero_mulVec]
  have hfSum : ∀ x, fPos x + fNeg x = x := by
    intro x
    change PposM *ᵥ x + PnegM *ᵥ x = x
    rw [← Matrix.add_mulVec, hsumP, Matrix.one_mulVec]
  have hfD_eq : ∀ x, fD x = r • fPos x - r • fNeg x := by
    intro x
    change DR *ᵥ x = r • (PposM *ᵥ x) - r • (PnegM *ᵥ x)
    simp only [hDR_eq, Matrix.sub_mulVec, Matrix.smul_mulVec]
  let splitEquiv : (LinearMap.range fPos × LinearMap.range fNeg) ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x => x.1.1 + x.2.1
      map_add' := fun x y => by simp [add_add_add_comm]
      map_smul' := fun c x => by simp [smul_add]
      invFun := fun x => (⟨fPos x, ⟨x, rfl⟩⟩, ⟨fNeg x, ⟨x, rfl⟩⟩)
      left_inv := fun x => by
        rcases x with ⟨⟨v1, a, ha⟩, ⟨v2, b, hb⟩⟩
        apply Prod.ext <;> apply Subtype.ext <;> dsimp
        · rw [map_add, ← ha, ← hb, hfPos_idem, hfPos_Neg, add_zero]
        · rw [map_add, ← ha, ← hb, hfNeg_Pos, hfNeg_idem, zero_add]
      right_inv := fun x => hfSum x }
  let bPos := Module.finBasis ℝ (LinearMap.range fPos)
  let bNeg := Module.finBasis ℝ (LinearMap.range fNeg)
  let dPos := Module.finrank ℝ (LinearMap.range fPos)
  let dNeg := Module.finrank ℝ (LinearMap.range fNeg)
  let b : Module.Basis (Fin dPos ⊕ Fin dNeg) ℝ (Fin m → ℝ) :=
    (bPos.prod bNeg).map splitEquiv
  have hb_inl : ∀ i : Fin dPos, b (Sum.inl i) = (bPos i : Fin m → ℝ) := by
    intro i
    simp [b, splitEquiv]
  have hb_inr : ∀ j : Fin dNeg, b (Sum.inr j) = (bNeg j : Fin m → ℝ) := by
    intro j
    simp [b, splitEquiv]
  have hfPos_inl : ∀ i : Fin dPos, fPos (b (Sum.inl i)) = b (Sum.inl i) := by
    intro i
    rw [hb_inl]
    rcases (bPos i).2 with ⟨a, ha⟩
    rw [← ha, hfPos_idem]
  have hfPos_inr : ∀ j : Fin dNeg, fPos (b (Sum.inr j)) = 0 := by
    intro j
    rw [hb_inr]
    rcases (bNeg j).2 with ⟨a, ha⟩
    rw [← ha, hfPos_Neg]
  have hfNeg_inl : ∀ i : Fin dPos, fNeg (b (Sum.inl i)) = 0 := by
    intro i
    rw [hb_inl]
    rcases (bPos i).2 with ⟨a, ha⟩
    rw [← ha, hfNeg_Pos]
  have hfNeg_inr : ∀ j : Fin dNeg, fNeg (b (Sum.inr j)) = b (Sum.inr j) := by
    intro j
    rw [hb_inr]
    rcases (bNeg j).2 with ⟨a, ha⟩
    rw [← ha, hfNeg_idem]
  have hMpos : LinearMap.toMatrix b b fPos = Matrix.fromBlocks 1 0 0 0 := by
    ext s t
    rw [LinearMap.toMatrix_apply]
    cases t with
    | inl i =>
      rw [hfPos_inl, b.repr_self]
      cases s with
      | inl i' => by_cases h : i' = i <;> simp [h]
      | inr j' => simp
    | inr j =>
      rw [hfPos_inr, map_zero]
      cases s <;> simp
  have hMneg : LinearMap.toMatrix b b fNeg = Matrix.fromBlocks 0 0 0 1 := by
    ext s t
    rw [LinearMap.toMatrix_apply]
    cases t with
    | inl i =>
      rw [hfNeg_inl, map_zero]
      cases s <;> simp
    | inr j =>
      rw [hfNeg_inr, b.repr_self]
      cases s with
      | inl i' => simp
      | inr j' => by_cases h : j' = j <;> simp [h]
  have hMD : LinearMap.toMatrix b b fD = Matrix.fromBlocks (r • 1) 0 0 ((-r) • 1) := by
    ext s t
    rw [LinearMap.toMatrix_apply, hfD_eq]
    cases t with
    | inl i =>
      rw [hfPos_inl, hfNeg_inl, smul_zero, sub_zero, map_smul, b.repr_self]
      cases s with
      | inl i' => by_cases h : i' = i <;> simp [h]
      | inr j' => simp
    | inr j =>
      rw [hfPos_inr, hfNeg_inr, smul_zero, zero_sub, map_neg, map_smul, b.repr_self]
      cases s with
      | inl i' => simp
      | inr j' => by_cases h : j' = j <;> simp [h]
  have hdPos : dPos = k := by
    have h1 := LinearMap.trace_eq_matrix_trace ℝ b fPos
    have h2 := LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m)) fPos
    rw [hMpos] at h1
    have htoM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) fPos = PposM := by
      ext i j; simp [fPos, Matrix.mulVec_single]
    rw [htoM, htr_pos] at h2
    have htr1 : (Matrix.fromBlocks (1 : Matrix (Fin dPos) (Fin dPos) ℝ) 0 0
        (0 : Matrix (Fin dNeg) (Fin dNeg) ℝ)).trace = (dPos : ℝ) := by
      simp [Matrix.trace]
    rw [htr1] at h1
    have : (dPos : ℝ) = (k : ℝ) := by linarith
    exact_mod_cast this
  have hdNeg : dNeg = k := by
    have h1 := LinearMap.trace_eq_matrix_trace ℝ b fNeg
    have h2 := LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m)) fNeg
    rw [hMneg] at h1
    have htoM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) fNeg = PnegM := by
      ext i j; simp [fNeg, Matrix.mulVec_single]
    rw [htoM, htr_neg] at h2
    have htr1 : (Matrix.fromBlocks (0 : Matrix (Fin dPos) (Fin dPos) ℝ) 0 0
        (1 : Matrix (Fin dNeg) (Fin dNeg) ℝ)).trace = (dNeg : ℝ) := by
      simp [Matrix.trace]
    rw [htr1] at h1
    have : (dNeg : ℝ) = (k : ℝ) := by linarith
    exact_mod_cast this
  have hdet_eq : DR.det = (Matrix.fromBlocks (r • (1 : Matrix (Fin dPos) (Fin dPos) ℝ)) 0 0
      ((-r) • (1 : Matrix (Fin dNeg) (Fin dNeg) ℝ))).det := by
    have h1 := LinearMap.det_toMatrix b fD
    have h2 := LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin m)) fD
    have htoM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m)) fD = DR := by
      ext i j; simp [fD, Matrix.mulVec_single]
    rw [hMD] at h1
    rw [htoM] at h2
    exact h2.trans h1.symm
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_smul,
    Matrix.det_one, Matrix.det_one, mul_one, mul_one, Fintype.card_fin, Fintype.card_fin,
    hdPos, hdNeg] at hdet_eq
  have hDR_det : DR.det = ((matD p).det : ℝ) := by
    simpa [DR] using (RingHom.map_det (Int.castRingHom ℝ) (matD p)).symm
  rw [hDR_det] at hdet_eq
  have hrk : r ^ k * (-r) ^ k = (-(p : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    calc r * -r = -(r ^ 2) := by ring
      _ = -(p : ℝ) := by rw [hr_sq]
  rw [hrk] at hdet_eq
  exact_mod_cast hdet_eq

/-- Divisibility `4 ∣ vᵀ D v` for every prime `p ≡ 1 [MOD 4]`. -/
theorem four_dvd_vDv_even (hp3 : 3 < p) (hmod : p % 4 = 1) :
    (4 : ℤ) ∣ vVec p ⬝ᵥ matD p *ᵥ vVec p := by
  have hsum : vVec p ⬝ᵥ matD p *ᵥ vVec p =
      ∑ j : Fin (halfSize p), ∑ k : Fin (halfSize p), vVec p j * matD p j k * vVec p k := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have hdiag : ∑ j : Fin (halfSize p), vVec p j * matD p j j * vVec p j = 0 := by
    have hterm : ∀ j : Fin (halfSize p),
        vVec p j * matD p j j * vVec p j = legendreSym p 2 * vVec p j := by
      intro j
      have hv2 : vVec p j * vVec p j = 1 := by
        rw [← sq]
        exact quadraticChar_sq_one (idx_zmod_ne_zero hp3 j)
      have hDjj : matD p j j = legendreSym p 2 * vVec p j := by
        simp only [matD, Matrix.of_apply, sub_self, legendreSym.at_zero, sub_zero]
        have : idx j + idx j = 2 * idx j := by ring
        rw [this, legendreSym.mul]; rfl
      calc vVec p j * matD p j j * vVec p j
          = (vVec p j * vVec p j) * matD p j j := by ring
        _ = legendreSym p 2 * vVec p j := by rw [hv2, one_mul, hDjj]
    simp_rw [hterm, ← Finset.mul_sum]
    change legendreSym p 2 * imbalanceS p = 0
    rw [imbalanceS_eq_zero_even hp3 hmod, mul_zero]
  let f : Fin (halfSize p) × Fin (halfSize p) → ℤ :=
    fun x => vVec p x.1 * matD p x.1 x.2 * vVec p x.2
  have hpair : ∑ j : Fin (halfSize p), ∑ k : Fin (halfSize p), f (j, k) =
      (∑ j : Fin (halfSize p), f (j, j)) +
        2 * ∑ x ∈ Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 < x.2),
          f x := by
    rw [← Fintype.sum_prod_type']
    have hpart : (Finset.univ : Finset (Fin (halfSize p) × Fin (halfSize p))) =
        Finset.univ.filter (fun x => x.1 = x.2) ∪
          (Finset.univ.filter (fun x => x.1 < x.2) ∪ Finset.univ.filter (fun x => x.2 < x.1)) := by
      ext ⟨j, k⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy j k with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 = x.2))
        (Finset.univ.filter (fun x => x.1 < x.2) ∪ Finset.univ.filter (fun x => x.2 < x.1)) := by
      rw [Finset.disjoint_left]
      intro ⟨j, k⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hdisj2 : Disjoint (Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 < x.2))
        (Finset.univ.filter (fun x => x.2 < x.1)) := by
      rw [Finset.disjoint_left]
      intro ⟨j, k⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hdiag_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 = x.2), f x =
        ∑ j : Fin (halfSize p), f (j, j) := by
      refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        dsimp at heq
        subst heq; subst h₁; subst h₂; rfl
      · intro j _
        exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        subst h; rfl
    have hgt_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.2 < x.1), f x =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 < x.2), f x := by
      refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro ⟨j, k⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at h ⊢
        exact h
      · intro _ _ _ _ h; exact Prod.swap_injective h
      · intro ⟨j, k⟩ h
        exact ⟨(k, j), by simpa using h, rfl⟩
      · intro ⟨j, k⟩ _
        have hsym := congrFun (congrFun (matD_transpose_even hp3 hmod) j) k
        simp only [f, Prod.swap]
        rw [Matrix.transpose_apply] at hsym
        rw [← hsym]; ring
    rw [hdiag_eq, hgt_eq, two_mul]
  change (4 : ℤ) ∣ ∑ j : Fin (halfSize p), ∑ k : Fin (halfSize p), f (j, k)
  rw [hpair, hdiag, zero_add]
  have hdvd2 : (2 : ℤ) ∣
      ∑ x ∈ Finset.univ.filter (fun x : Fin (halfSize p) × Fin (halfSize p) => x.1 < x.2), f x := by
    refine Finset.dvd_sum fun x hx => ?_
    have hne : x.1 ≠ x.2 := ne_of_lt (Finset.mem_filter.mp hx).2
    have h2D := two_dvd_matD_offdiag hp3 hne
    dsimp only [f]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2D _) _
  rcases hdvd2 with ⟨c, hc⟩
  rw [hc]
  exact ⟨c, by ring⟩

/-- Theorem 3 (`thm:divisibility`, Sun's Conjecture 3.7(ii)):
for every prime `p ≡ 1 [MOD 4]` and all `y, z : ℤ`,
`det M_{3.20}(y, z) = 4 * p^((p - 5) / 4) * x_p * y * z`, where
`x_p = -(-1)^((p - 1) / 4) * (vᵀ D v) / 4 ∈ ℤ`. -/
theorem theorem_divisibility (hp3 : 3 < p) (hmod : p % 4 = 1) (y z : ℤ) :
    (matSun320 p y z).det = 4 * (p : ℤ) ^ ((p - 5) / 4) * coeffX p * y * z := by
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  have hborder : (matSun320 p y z).det = -(y * z) * (vVec p ⬝ᵥ (matD p).adjugate *ᵥ vVec p) := by
    rw [det_option_border_sub]
    have h00 : matSun320 p y z none none = 0 := by
      simp [matSun320, optIdx]
    have h0k : ∀ k : Fin (halfSize p),
        matSun320 p y z none (some k) - matSun320 p y z none none = z * vVec p k := by
      intro k
      simp only [matSun320, Matrix.of_apply, optIdx, zero_add, zero_sub, legendreSym.at_zero,
        mul_zero, add_zero, sub_zero, vVec]
      rw [legendreSym.at_neg (prime_ne_two hp3), ZMod.χ₄_nat_one_mod_four hmod, one_mul]
      ring
    have hj0 : ∀ j : Fin (halfSize p),
        matSun320 p y z (some j) none - matSun320 p y z none none = y * vVec p j := by
      intro j
      simp only [matSun320, Matrix.of_apply, optIdx, add_zero, sub_zero, legendreSym.at_zero,
        mul_zero, vVec]
      ring
    have hjk : ∀ j k : Fin (halfSize p),
        matSun320 p y z (some j) (some k) - matSun320 p y z none (some k) -
          matSun320 p y z (some j) none + matSun320 p y z none none = matD p j k := by
      intro j k
      simp only [matSun320, Matrix.of_apply, optIdx, zero_add, zero_sub, add_zero, sub_zero,
        legendreSym.at_zero, mul_zero, matD]
      rw [legendreSym.at_neg (prime_ne_two hp3), ZMod.χ₄_nat_one_mod_four hmod, one_mul]
      ring
    have hblk :
        Matrix.fromBlocks
          (Matrix.of fun _ _ : Unit => matSun320 p y z none none)
          (Matrix.replicateRow Unit fun k =>
            matSun320 p y z none (some k) - matSun320 p y z none none)
          (Matrix.replicateCol Unit fun j =>
            matSun320 p y z (some j) none - matSun320 p y z none none)
          (Matrix.of fun j k =>
            matSun320 p y z (some j) (some k) - matSun320 p y z none (some k) -
            matSun320 p y z (some j) none + matSun320 p y z none none) =
        Matrix.fromBlocks
          (Matrix.of fun _ _ : Unit => (0 : ℤ))
          (Matrix.replicateRow Unit (z • vVec p))
          (Matrix.replicateCol Unit (y • vVec p))
          (matD p) := by
      congr 1
      · ext _ _; exact h00
      · ext _ k; simp [h0k k]
      · ext j _; simp [hj0 j]
      · ext j k; exact hjk j k
    rw [hblk, det_fromBlocks_border, zero_mul, zero_sub, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  have hadjD : (p : ℤ) • (matD p).adjugate = (matD p).det • matD p := by
    calc (p : ℤ) • (matD p).adjugate
        = (matD p).adjugate * ((p : ℤ) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (matD p).adjugate * (matD p * matD p) := by rw [matD_mul_self_even hp3 hmod]
      _ = ((matD p).adjugate * matD p) * matD p := by rw [Matrix.mul_assoc]
      _ = ((matD p).det • 1) * matD p := by rw [Matrix.adjugate_mul]
      _ = (matD p).det • matD p := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hpdet : (p : ℤ) * (matSun320 p y z).det =
      -(y * z) * (matD p).det * (vVec p ⬝ᵥ matD p *ᵥ vVec p) := by
    rw [hborder]
    have hsmul : (p : ℤ) * (vVec p ⬝ᵥ (matD p).adjugate *ᵥ vVec p) =
        (matD p).det * (vVec p ⬝ᵥ matD p *ᵥ vVec p) := by
      calc (p : ℤ) * (vVec p ⬝ᵥ (matD p).adjugate *ᵥ vVec p)
          = vVec p ⬝ᵥ ((p : ℤ) • (matD p).adjugate) *ᵥ vVec p := by
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        _ = vVec p ⬝ᵥ ((matD p).det • matD p) *ᵥ vVec p := by rw [hadjD]
        _ = (matD p).det * (vVec p ⬝ᵥ matD p *ᵥ vVec p) := by
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc (p : ℤ) * (-(y * z) * (vVec p ⬝ᵥ (matD p).adjugate *ᵥ vVec p))
        = -(y * z) * ((p : ℤ) * (vVec p ⬝ᵥ (matD p).adjugate *ᵥ vVec p)) := by ring
      _ = -(y * z) * ((matD p).det * (vVec p ⬝ᵥ matD p *ᵥ vVec p)) := by rw [hsmul]
      _ = -(y * z) * (matD p).det * (vVec p ⬝ᵥ matD p *ᵥ vVec p) := by ring
  have h4 := Int.mul_ediv_cancel' (four_dvd_vDv_even hp3 hmod)
  have hvDv : vVec p ⬝ᵥ matD p *ᵥ vVec p =
      -4 * (-1 : ℤ) ^ ((p - 1) / 4) * coeffX p := by
    unfold coeffX
    have hsign : (-1 : ℤ) ^ ((p - 1) / 4) * (-1 : ℤ) ^ ((p - 1) / 4) = 1 := by
      rw [← mul_pow]; norm_num
    calc vVec p ⬝ᵥ matD p *ᵥ vVec p
        = 4 * ((vVec p ⬝ᵥ matD p *ᵥ vVec p) / 4) := h4.symm
      _ = 4 * ((-1 : ℤ) ^ ((p - 1) / 4) * (-1 : ℤ) ^ ((p - 1) / 4)) *
            ((vVec p ⬝ᵥ matD p *ᵥ vVec p) / 4) := by rw [hsign, mul_one]
      _ = -4 * (-1 : ℤ) ^ ((p - 1) / 4) *
            (-((-1 : ℤ) ^ ((p - 1) / 4)) * ((vVec p ⬝ᵥ matD p *ᵥ vVec p) / 4)) := by ring
  have hdetD : (matD p).det = (-1 : ℤ) ^ ((p - 1) / 4) * (p : ℤ) ^ ((p - 1) / 4) := by
    rw [det_matD_even hp3 hmod, ← mul_pow]; simp
  rw [hdetD, hvDv] at hpdet
  have hsign : (-1 : ℤ) ^ ((p - 1) / 4) * (-1 : ℤ) ^ ((p - 1) / 4) = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : (p - 1) / 4 = (p - 5) / 4 + 1 := by omega
  have hp_pow : (p : ℤ) ^ ((p - 1) / 4) = (p : ℤ) ^ ((p - 5) / 4) * (p : ℤ) := by
    rw [hexp, pow_succ]
  rw [hp_pow] at hpdet
  have hpdet' : (p : ℤ) * (matSun320 p y z).det =
      (p : ℤ) * (4 * (p : ℤ) ^ ((p - 5) / 4) * coeffX p * y * z) := by
    calc (p : ℤ) * (matSun320 p y z).det
        = -(y * z) * ((-1 : ℤ) ^ ((p - 1) / 4) * ((p : ℤ) ^ ((p - 5) / 4) * (p : ℤ))) *
            (-4 * (-1 : ℤ) ^ ((p - 1) / 4) * coeffX p) := hpdet
      _ = (p : ℤ) * (4 * (p : ℤ) ^ ((p - 5) / 4) *
            ((-1 : ℤ) ^ ((p - 1) / 4) * (-1 : ℤ) ^ ((p - 1) / 4)) * coeffX p * y * z) := by ring
      _ = (p : ℤ) * (4 * (p : ℤ) ^ ((p - 5) / 4) * coeffX p * y * z) := by rw [hsign, mul_one]
  exact mul_left_cancel₀ hp_ne hpdet'

end TheoremDivisibility

/-! ## Section 3: Explicit Kernel-Verified Evaluations (`p = 7` and `p = 41`) -/

section ConcreteEvaluations

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- At `p = 7`, `m_7 = 2`. -/
theorem coeffMp_at_seven : coeffMp 7 (by decide) = 2 := by
  unfold coeffMp matB imbalanceS vVec lastIdx halfSize idx
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  norm_num

/-- At `p = 7`, `det B = 7`. -/
theorem det_matB_at_seven : (matB 7).det = 7 := by
  unfold matB halfSize idx
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

/-- At `p = 7` and `(x, y, z, w) = (0, 0, 1, 0)`, `det M_{\widehat 3} = -8`
(matching `SunTruncationCounterexample.determinant_at_seven` and refuting Sun's printed (3.25)). -/
theorem det_matM_del_at_seven :
    (matM_del 7 {lastIdx 7 (by decide)} 0 0 1 0).det = -8 := by
  have h := theorem_correction_eq2_via_detB (p := 7) (by decide) (by decide) 0 0 1 0
  rw [det_matB_at_seven, coeffMp_at_seven] at h
  norm_num at h
  linarith

/-- Fast decidable Legendre symbol mod 41, verified against Mathlib's `legendreSym 41`. -/
private def chi41 (a : ZMod 41) : ℤ :=
  if a = 0 then 0
  else if (List.range 21).any (fun s => (s : ZMod 41) * (s : ZMod 41) == a) then 1
  else -1

private lemma legendreSym_41_eq_chi41 (a : ℤ) :
    legendreSym 41 a = chi41 (a : ZMod 41) := by
  change quadraticChar (ZMod 41) (a : ZMod 41) = chi41 (a : ZMod 41)
  generalize (a : ZMod 41) = r
  have hall : ∀ x : ZMod 41,
      (x = 0 → quadraticChar (ZMod 41) x = 0) ∧
      (x ≠ 0 → (List.range 21).any (fun s => (s : ZMod 41) * (s : ZMod 41) == x) = true →
        IsSquare x) ∧
      (x ≠ 0 → (List.range 21).any (fun s => (s : ZMod 41) * (s : ZMod 41) == x) = false →
        ¬IsSquare x) := by
    intro x
    refine ⟨fun hx => by rw [hx, quadraticChar_zero], ?_, ?_⟩
    · intro _ h
      rw [List.any_eq_true] at h
      rcases h with ⟨s, _, hs⟩
      exact ⟨(s : ZMod 41), (beq_iff_eq.mp hs).symm⟩
    · intro _ h ⟨y, hy⟩
      have hex : ∃ s ∈ List.range 21, (s : ZMod 41) * (s : ZMod 41) == x := by
        by_cases hle : y.val ≤ 20
        · refine ⟨y.val, List.mem_range.mpr (by omega), beq_iff_eq.mpr ?_⟩
          simpa [ZMod.natCast_zmod_val] using hy.symm
        · refine ⟨41 - y.val, List.mem_range.mpr (by omega), beq_iff_eq.mpr ?_⟩
          have hcast : ((41 - y.val : ℕ) : ZMod 41) = -y := by
            have hle41 : y.val ≤ 41 := le_of_lt y.val_lt
            rw [Nat.cast_sub hle41, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          rw [hcast, neg_mul_neg]
          exact hy.symm
      rw [← List.any_eq_true] at hex
      rw [hex] at h
      cases h
  unfold chi41
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    cases hsq : (List.range 21).any (fun s => (s : ZMod 41) * (s : ZMod 41) == r)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (quadraticChar_neg_one_iff_not_isSquare).mpr ((hall r).2.2 hr hsq)
    · simp only [↓reduceIte]
      exact (quadraticChar_one_iff_isSquare hr).mpr ((hall r).2.1 hr hsq)

/-- At `p = 41`, `vᵀ D v = -32` (verified purely in the Lean kernel). -/
theorem vDv_at_41 : vVec 41 ⬝ᵥ matD 41 *ᵥ vVec 41 = -32 := by
  have hrew : vVec 41 ⬝ᵥ matD 41 *ᵥ vVec 41 =
      ∑ j : Fin 20, chi41 ((j.val + 1 : ℕ) : ZMod 41) *
        ∑ k : Fin 20,
          (chi41 (((j.val + 1 : ℕ) : ZMod 41) + ((k.val + 1 : ℕ) : ZMod 41)) -
           chi41 (((j.val + 1 : ℕ) : ZMod 41) - ((k.val + 1 : ℕ) : ZMod 41))) *
          chi41 ((k.val + 1 : ℕ) : ZMod 41) := by
    simp only [dotProduct, Matrix.mulVec, vVec, matD, idx, halfSize]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [legendreSym_41_eq_chi41]
    have hj : (((j.val : ℤ) + 1 : ℤ) : ZMod 41) = ((j.val + 1 : ℕ) : ZMod 41) := by
      push_cast; rfl
    rw [hj]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    change (legendreSym 41 ((j.val : ℤ) + 1 + ((k.val : ℤ) + 1)) -
        legendreSym 41 ((j.val : ℤ) + 1 - ((k.val : ℤ) + 1))) *
      legendreSym 41 ((k.val : ℤ) + 1) = _
    rw [legendreSym_41_eq_chi41, legendreSym_41_eq_chi41, legendreSym_41_eq_chi41]
    congr 1
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hrew]
  decide

/-- At `p = 41`, `x_41 = 8` (refuting Sun's Remark 3.5 value `x_41 = 6`). -/
theorem coeffX_at_41 : coeffX 41 = 8 := by
  unfold coeffX
  rw [vDv_at_41]
  norm_num

/-- At `p = 41` and `y = z = 1`, Sun's equation (3.20) determinant equals `32 * 41^9`. -/
theorem det_matSun320_at_41 : (matSun320 41 1 1).det = 32 * 41 ^ 9 := by
  rw [theorem_divisibility (p := 41) (by decide) (by decide) 1 1, coeffX_at_41]
  norm_num

end ConcreteEvaluations

end SunLegendreDeterminants
