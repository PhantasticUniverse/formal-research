import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# Exact D = 2 Collisions, General-Rank Obstruction, and Rank-6 Tensor-Product Counterexample

This file formalizes the `G_λ`-level identities, strict purity inequalities,
and collision-polynomial root-existence results behind the `D = 2` non-injectivity theorems
(the equivalence between `G_λ` and the Born-weighted matrix law `B_2(λ)` is analytic):

1. `exists_rank4_root`: Existence of `q > 1` solving `q^6 = q^2 + q + 1`
   (and minimal polynomial `q^5 - q^4 + q^3 - q^2 - 1 = 0`).
2. `rank4_collision_G_eq`: For any `q > 1` with `q^6 = q^2 + q + 1`, the two
   normalized single-qubit Pauli-channel spectra `norm(1, q, q^2, q^4)` and
   `norm(1, q, q^3, q^4)` satisfy `G_A(s) = G_B(s)` for EVERY `s : ℝ`.
3. `rank4_collision_purity_gt`: Their Choi purities satisfy `purity_A > purity_B`
   strictly (and in particular the spectra are distinct).
4. `exists_rank6_root`, `nodes6_tensor_identities`, `rank6_tensor_collision_purity_lt`:
   Existence of `q > 1` with `q^8 = q^2 + 1`, exact tensor-product structure of
   `norm(1, q, q^2) ⊗ norm(1, q^4)` and `norm(1, q^2, q^5) ⊗ norm(1, q)`,
   and strict inequality of their joint Choi purities.
5. `general_rank_deleted_node_root`: For every `r ≥ 4`, there exists `q > 1`
   solving the deleted-node collision equation `f_r(q) = 0`.
-/

namespace ChoiSpectrumInference

open scoped BigOperators

/-- Unnormalized residue coefficient `c_i = x_i^(r-1) / ∏_{j ≠ i} (x_i - x_j)`
for a finite list of distinct positive nodes `x : Fin r → ℝ`. -/
noncomputable def residueCoeff {r : ℕ} (x : Fin r → ℝ) (i : Fin r) : ℝ :=
  (x i) ^ (r - 1) / ∏ j ∈ Finset.univ.erase i, (x i - x j)

/-- Entire exponential polynomial `H_λ(s) = S^(-s) ∑_i c_i x_i^s` for normalized
spectrum `λ_i = x_i / S` with distinct positive nodes `x : Fin r → ℝ`. -/
noncomputable def H_spec {r : ℕ} (x : Fin r → ℝ) (s : ℝ) : ℝ :=
  (∑ i : Fin r, x i) ^ (-s) * ∑ i : Fin r, residueCoeff x i * (x i) ^ s

/-- Symmetrized Mellin exponential polynomial `G_λ(s) = H_λ(s) * H_λ(1 - s)`. -/
noncomputable def G_spec {r : ℕ} (x : Fin r → ℝ) (s : ℝ) : ℝ :=
  H_spec x s * H_spec x (1 - s)

/-- Normalized Choi purity `∑_i (x_i / S)^2 = (∑_i x_i^2) / (∑_i x_i)^2`. -/
noncomputable def choiPurity {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  (∑ i : Fin r, (x i) ^ 2) / (∑ i : Fin r, x i) ^ 2

/-! ### 1. Rank-4 D = 2 Collision (`q^6 = q^2 + q + 1`) -/

/-- Existence of a real root `q > 1` of `q^6 = q^2 + q + 1` (and of its
irreducible factor `q^5 - q^4 + q^3 - q^2 - 1 = 0`). -/
theorem exists_rank4_root :
    ∃ q : ℝ, 1 < q ∧ q ^ 6 = q ^ 2 + q + 1 ∧ q ^ 5 - q ^ 4 + q ^ 3 - q ^ 2 - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 5 - x ^ 4 + x ^ 3 - x ^ 2 - 1
  have hcont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by fun_prop
  have h1 : f 1 = -1 := by norm_num [f]
  have h2 : f 2 = 19 := by norm_num [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by rw [h1, h2]; constructor <;> norm_num
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem with ⟨q, hqI, hfq⟩
  have hq1 : 1 < q := lt_of_le_of_ne hqI.1 (by intro heq; rw [← heq, h1] at hfq; norm_num at hfq)
  refine ⟨q, hq1, ?_, hfq⟩
  have hfac : q ^ 6 - q ^ 2 - q - 1 = (q + 1) * f q := by ring
  linarith [show q ^ 6 - q ^ 2 - q - 1 = 0 by rw [hfac, hfq, mul_zero]]

/-- Nodes `(1, q, q^2, q^4)` for Spectrum A at rank 4. -/
def nodes4A (q : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => q
  | 2 => q ^ 2
  | 3 => q ^ 4

/-- Nodes `(1, q, q^3, q^4)` for Spectrum B at rank 4. -/
def nodes4B (q : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => q
  | 2 => q ^ 3
  | 3 => q ^ 4

private lemma rpow_nat_eq {q : ℝ} (hq : 0 < q) (n : ℕ) (s : ℝ) :
    (q ^ n) ^ s = (q ^ s) ^ n := by
  rw [← Real.rpow_natCast q n, ← Real.rpow_mul (le_of_lt hq), mul_comm,
      Real.rpow_mul (le_of_lt hq), Real.rpow_natCast]

private lemma rpow_one_sub {x : ℝ} (hx : 0 < x) (s : ℝ) :
    x ^ (1 - s) = x / x ^ s := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg (le_of_lt hx), div_eq_mul_inv]

private lemma prod_erase_fin4 (f : Fin 4 → ℝ) :
    (∏ j ∈ Finset.univ.erase (0 : Fin 4), f j = f 1 * f 2 * f 3) ∧
    (∏ j ∈ Finset.univ.erase (1 : Fin 4), f j = f 0 * f 2 * f 3) ∧
    (∏ j ∈ Finset.univ.erase (2 : Fin 4), f j = f 0 * f 1 * f 3) ∧
    (∏ j ∈ Finset.univ.erase (3 : Fin 4), f j = f 0 * f 1 * f 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]; simp [mul_assoc]
  · rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]; simp [mul_assoc]
  · rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]; simp [mul_assoc]
  · rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]; simp [mul_assoc]

private lemma pow_sub_ne_zero {q : ℝ} (hq : 1 < q) {a b : ℕ} (hab : a ≠ b) :
    q ^ a - q ^ b ≠ 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact sub_ne_zero.mpr (ne_of_lt (pow_lt_pow_right₀ hq h))
  · exact sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ hq h))

/-- **Exact Rank-4 Collision Theorem:** At any `q > 1` with `q^6 = q^2 + q + 1`,
`G_A(s) = G_B(s)` holds identically for every `s : ℝ`. -/
theorem rank4_collision_G_eq {q : ℝ} (hq : 1 < q) (hroot : q ^ 6 = q ^ 2 + q + 1) (s : ℝ) :
    G_spec (nodes4A q) s = G_spec (nodes4B q) s := by
  have hq0 : 0 < q := by linarith
  have hmin : q ^ 5 - q ^ 4 + q ^ 3 - q ^ 2 - 1 = 0 := by
    have hfac : (q + 1) * (q ^ 5 - q ^ 4 + q ^ 3 - q ^ 2 - 1) = q ^ 6 - q ^ 2 - q - 1 := by ring
    have hq1 : q + 1 ≠ 0 := by linarith
    have h0 : (q + 1) * (q ^ 5 - q ^ 4 + q ^ 3 - q ^ 2 - 1) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hq1
  have hSA : 0 < 1 + q + q ^ 2 + q ^ 4 := by positivity
  have hSB : 0 < 1 + q + q ^ 3 + q ^ 4 := by positivity
  unfold G_spec H_spec residueCoeff
  simp only [Fin.sum_univ_four, nodes4A, nodes4B]
  have hA0 : (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4A q 0 - nodes4A q j)) =
      (1 - q) * (1 - q ^ 2) * (1 - q ^ 4) := by
    simpa [nodes4A] using (prod_erase_fin4 (fun j => nodes4A q 0 - nodes4A q j)).1
  have hA1 : (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4A q 1 - nodes4A q j)) =
      (q - 1) * (q - q ^ 2) * (q - q ^ 4) := by
    simpa [nodes4A] using (prod_erase_fin4 (fun j => nodes4A q 1 - nodes4A q j)).2.1
  have hA2 : (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4A q 2 - nodes4A q j)) =
      (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 - q ^ 4) := by
    simpa [nodes4A] using (prod_erase_fin4 (fun j => nodes4A q 2 - nodes4A q j)).2.2.1
  have hA3 : (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4A q 3 - nodes4A q j)) =
      (q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 2) := by
    simpa [nodes4A] using (prod_erase_fin4 (fun j => nodes4A q 3 - nodes4A q j)).2.2.2
  have hB0 : (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4B q 0 - nodes4B q j)) =
      (1 - q) * (1 - q ^ 3) * (1 - q ^ 4) := by
    simpa [nodes4B] using (prod_erase_fin4 (fun j => nodes4B q 0 - nodes4B q j)).1
  have hB1 : (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4B q 1 - nodes4B q j)) =
      (q - 1) * (q - q ^ 3) * (q - q ^ 4) := by
    simpa [nodes4B] using (prod_erase_fin4 (fun j => nodes4B q 1 - nodes4B q j)).2.1
  have hB2 : (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4B q 2 - nodes4B q j)) =
      (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 4) := by
    simpa [nodes4B] using (prod_erase_fin4 (fun j => nodes4B q 2 - nodes4B q j)).2.2.1
  have hB3 : (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4B q 3 - nodes4B q j)) =
      (q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 3) := by
    simpa [nodes4B] using (prod_erase_fin4 (fun j => nodes4B q 3 - nodes4B q j)).2.2.2
  change ((1 + q + q ^ 2 + q ^ 4) ^ (-s) *
      (1 ^ 3 / (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4A q 0 - nodes4A q j)) * 1 ^ s +
       q ^ 3 / (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4A q 1 - nodes4A q j)) * q ^ s +
       (q ^ 2) ^ 3 / (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4A q 2 - nodes4A q j)) * (q ^ 2) ^ s +
       (q ^ 4) ^ 3 / (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4A q 3 - nodes4A q j)) * (q ^ 4) ^ s)) *
    ((1 + q + q ^ 2 + q ^ 4) ^ (-(1 - s)) *
      (1 ^ 3 / (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4A q 0 - nodes4A q j)) * 1 ^ (1 - s) +
       q ^ 3 / (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4A q 1 - nodes4A q j)) * q ^ (1 - s) +
       (q ^ 2) ^ 3 / (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4A q 2 - nodes4A q j)) * (q ^ 2) ^ (1 - s) +
       (q ^ 4) ^ 3 / (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4A q 3 - nodes4A q j)) * (q ^ 4) ^ (1 - s))) =
    ((1 + q + q ^ 3 + q ^ 4) ^ (-s) *
      (1 ^ 3 / (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4B q 0 - nodes4B q j)) * 1 ^ s +
       q ^ 3 / (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4B q 1 - nodes4B q j)) * q ^ s +
       (q ^ 3) ^ 3 / (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4B q 2 - nodes4B q j)) * (q ^ 3) ^ s +
       (q ^ 4) ^ 3 / (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4B q 3 - nodes4B q j)) * (q ^ 4) ^ s)) *
    ((1 + q + q ^ 3 + q ^ 4) ^ (-(1 - s)) *
      (1 ^ 3 / (∏ j ∈ Finset.univ.erase (0 : Fin 4), (nodes4B q 0 - nodes4B q j)) * 1 ^ (1 - s) +
       q ^ 3 / (∏ j ∈ Finset.univ.erase (1 : Fin 4), (nodes4B q 1 - nodes4B q j)) * q ^ (1 - s) +
       (q ^ 3) ^ 3 / (∏ j ∈ Finset.univ.erase (2 : Fin 4), (nodes4B q 2 - nodes4B q j)) * (q ^ 3) ^ (1 - s) +
       (q ^ 4) ^ 3 / (∏ j ∈ Finset.univ.erase (3 : Fin 4), (nodes4B q 3 - nodes4B q j)) * (q ^ 4) ^ (1 - s)))
  rw [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
  have hSAprod : (1 + q + q ^ 2 + q ^ 4) ^ (-s) * (1 + q + q ^ 2 + q ^ 4) ^ (-(1 - s)) =
      (1 + q + q ^ 2 + q ^ 4)⁻¹ := by
    rw [← Real.rpow_add hSA]; ring_nf; exact Real.rpow_neg_one _
  have hSBprod : (1 + q + q ^ 3 + q ^ 4) ^ (-s) * (1 + q + q ^ 3 + q ^ 4) ^ (-(1 - s)) =
      (1 + q + q ^ 3 + q ^ 4)⁻¹ := by
    rw [← Real.rpow_add hSB]; ring_nf; exact Real.rpow_neg_one _
  have h_rearr : ∀ (a b c d : ℝ), (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
  rw [h_rearr, hSAprod, h_rearr, hSBprod]
  rw [Real.one_rpow, Real.one_rpow, rpow_one_sub hq0, rpow_one_sub (pow_pos hq0 2),
      rpow_one_sub (pow_pos hq0 3), rpow_one_sub (pow_pos hq0 4),
      rpow_nat_eq hq0 2 s, rpow_nat_eq hq0 3 s, rpow_nat_eq hq0 4 s]
  set t := q ^ s
  have htne : t ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq0 s)
  set Dc := q ^ 3 * (q - 1) ^ 3 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1)
  have hDcne : Dc ≠ 0 := by
    have hqm1 : 0 < q - 1 := by linarith
    positivity
  have hSAne : 1 + q + q ^ 2 + q ^ 4 ≠ 0 := ne_of_gt hSA
  have hSBne : 1 + q + q ^ 3 + q ^ 4 ≠ 0 := ne_of_gt hSB
  have hne : ∀ {a b : ℕ}, a ≠ b → q ^ a - q ^ b ≠ 0 := fun hab => pow_sub_ne_zero hq hab
  have hcA0 : 1 ^ 3 / ((1 - q) * (1 - q ^ 2) * (1 - q ^ 4)) = -q ^ 3 * (q ^ 2 + q + 1) / Dc := by
    have h1 : (1 - q) * (1 - q ^ 2) * (1 - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (0 : ℕ) ≠ 1))
        (by simpa using hne (by decide : (0 : ℕ) ≠ 2)))
        (by simpa using hne (by decide : (0 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcA1 : q ^ 3 / ((q - 1) * (q - q ^ 2) * (q - q ^ 4)) = q ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) / Dc := by
    have h1 : (q - 1) * (q - q ^ 2) * (q - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (1 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (1 : ℕ) ≠ 2)))
        (by simpa using hne (by decide : (1 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcA2 : (q ^ 2) ^ 3 / ((q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 - q ^ 4)) =
      -q ^ 6 * (q ^ 2 + 1) * (q ^ 2 + q + 1) / Dc := by
    have h1 : (q ^ 2 - 1) * (q ^ 2 - q) * (q ^ 2 - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (2 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (2 : ℕ) ≠ 1)))
        (by simpa using hne (by decide : (2 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcA3 : (q ^ 4) ^ 3 / ((q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 2)) = q ^ 12 / Dc := by
    have h1 : (q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (4 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (4 : ℕ) ≠ 1)))
        (by simpa using hne (by decide : (4 : ℕ) ≠ 2))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcB0 : 1 ^ 3 / ((1 - q) * (1 - q ^ 3) * (1 - q ^ 4)) = -q ^ 3 * (q + 1) / Dc := by
    have h1 : (1 - q) * (1 - q ^ 3) * (1 - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (0 : ℕ) ≠ 1))
        (by simpa using hne (by decide : (0 : ℕ) ≠ 3)))
        (by simpa using hne (by decide : (0 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcB1 : q ^ 3 / ((q - 1) * (q - q ^ 3) * (q - q ^ 4)) = q ^ 4 * (q + 1) * (q ^ 2 + 1) / Dc := by
    have h1 : (q - 1) * (q - q ^ 3) * (q - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (1 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (1 : ℕ) ≠ 3)))
        (by simpa using hne (by decide : (1 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcB2 : (q ^ 3) ^ 3 / ((q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 4)) =
      -q ^ 8 * (q + 1) * (q ^ 2 + 1) / Dc := by
    have h1 : (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (3 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (3 : ℕ) ≠ 1)))
        (by simpa using hne (by decide : (3 : ℕ) ≠ 4))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  have hcB3 : (q ^ 4) ^ 3 / ((q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 3)) = q ^ 11 * (q + 1) / Dc := by
    have h1 : (q ^ 4 - 1) * (q ^ 4 - q) * (q ^ 4 - q ^ 3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by simpa using hne (by decide : (4 : ℕ) ≠ 0))
        (by simpa using hne (by decide : (4 : ℕ) ≠ 1)))
        (by simpa using hne (by decide : (4 : ℕ) ≠ 3))
    rw [div_eq_div_iff h1 hDcne]; dsimp [Dc]; ring
  rw [hcA0, hcA1, hcA2, hcA3, hcB0, hcB1, hcB2, hcB3]
  set NA1 := -q ^ 3 * (q ^ 2 + q + 1) + q ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) * t +
    -q ^ 6 * (q ^ 2 + 1) * (q ^ 2 + q + 1) * t ^ 2 + q ^ 12 * t ^ 4
  set NA2 := -q ^ 3 * (q ^ 2 + q + 1) * t ^ 4 + q ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q * t ^ 3) +
    -q ^ 6 * (q ^ 2 + 1) * (q ^ 2 + q + 1) * (q ^ 2 * t ^ 2) + q ^ 12 * q ^ 4
  set NB1 := -q ^ 3 * (q + 1) + q ^ 4 * (q + 1) * (q ^ 2 + 1) * t +
    -q ^ 8 * (q + 1) * (q ^ 2 + 1) * t ^ 3 + q ^ 11 * (q + 1) * t ^ 4
  set NB2 := -q ^ 3 * (q + 1) * t ^ 4 + q ^ 4 * (q + 1) * (q ^ 2 + 1) * (q * t ^ 3) +
    -q ^ 8 * (q + 1) * (q ^ 2 + 1) * (q ^ 3 * t) + q ^ 11 * (q + 1) * q ^ 4
  have hLHS : (1 + q + q ^ 2 + q ^ 4)⁻¹ *
      ((-q ^ 3 * (q ^ 2 + q + 1) / Dc * 1 + q ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) / Dc * t +
        -q ^ 6 * (q ^ 2 + 1) * (q ^ 2 + q + 1) / Dc * t ^ 2 + q ^ 12 / Dc * t ^ 4) *
       (-q ^ 3 * (q ^ 2 + q + 1) / Dc * 1 + q ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) / Dc * (q / t) +
        -q ^ 6 * (q ^ 2 + 1) * (q ^ 2 + q + 1) / Dc * (q ^ 2 / t ^ 2) + q ^ 12 / Dc * (q ^ 4 / t ^ 4))) =
      NA1 * NA2 / ((1 + q + q ^ 2 + q ^ 4) * Dc ^ 2 * t ^ 4) := by
    dsimp only [NA1, NA2]; field_simp [hDcne, hSAne, htne]
  have hRHS : (1 + q + q ^ 3 + q ^ 4)⁻¹ *
      ((-q ^ 3 * (q + 1) / Dc * 1 + q ^ 4 * (q + 1) * (q ^ 2 + 1) / Dc * t +
        -q ^ 8 * (q + 1) * (q ^ 2 + 1) / Dc * t ^ 3 + q ^ 11 * (q + 1) / Dc * t ^ 4) *
       (-q ^ 3 * (q + 1) / Dc * 1 + q ^ 4 * (q + 1) * (q ^ 2 + 1) / Dc * (q / t) +
        -q ^ 8 * (q + 1) * (q ^ 2 + 1) / Dc * (q ^ 3 / t ^ 3) + q ^ 11 * (q + 1) / Dc * (q ^ 4 / t ^ 4))) =
      NB1 * NB2 / ((1 + q + q ^ 3 + q ^ 4) * Dc ^ 2 * t ^ 4) := by
    dsimp only [NB1, NB2]; field_simp [hDcne, hSBne, htne]
  rw [hLHS, hRHS, div_eq_div_iff (by positivity) (by positivity)]
  have hpoly : (1 + q + q ^ 3 + q ^ 4) * NA1 * NA2 - (1 + q + q ^ 2 + q ^ 4) * NB1 * NB2 =
      (q ^ 5 - q ^ 4 + q ^ 3 - q ^ 2 - 1) *
        (-q ^ 18 * (q + 1) ^ 2 +
         q ^ 14 * (q + 1) ^ 3 * (q ^ 2 + 1) * (q ^ 4 + 1) * t -
         q ^ 11 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * t ^ 2 +
         q ^ 9 * (q + 1) ^ 3 * (q ^ 2 + 1) * (q ^ 4 + 1) * (q ^ 2 - q + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * t ^ 3 -
         q ^ 8 * (q + 1) ^ 2 * (q ^ 4 + 1) * (q ^ 2 - q + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * t ^ 4 +
         q ^ 8 * (q + 1) ^ 3 * (q ^ 2 + 1) * (q ^ 4 + 1) * (q ^ 2 - q + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * t ^ 5 -
         q ^ 9 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * t ^ 6 +
         q ^ 11 * (q + 1) ^ 3 * (q ^ 2 + 1) * (q ^ 4 + 1) * t ^ 7 -
         q ^ 14 * (q + 1) ^ 2 * t ^ 8) := by
    dsimp only [NA1, NA2, NB1, NB2]; ring
  rw [hmin, zero_mul] at hpoly
  linear_combination (Dc ^ 2 * t ^ 4) * hpoly

/-- **Strict Choi Purity Separation at Rank 4:**
At any `q > 1` with `q^6 = q^2 + q + 1`, `choiPurity (nodes4A q) > choiPurity (nodes4B q)`. -/
theorem rank4_collision_purity_gt {q : ℝ} (hq : 1 < q) (hroot : q ^ 6 = q ^ 2 + q + 1) :
    choiPurity (nodes4B q) < choiPurity (nodes4A q) := by
  unfold choiPurity
  simp only [Fin.sum_univ_four, nodes4A, nodes4B]
  have hSA : 0 < 1 + q + q ^ 2 + q ^ 4 := by positivity
  have hSB : 0 < 1 + q + q ^ 3 + q ^ 4 := by positivity
  rw [div_lt_div_iff₀ (sq_pos_of_pos hSB) (sq_pos_of_pos hSA)]
  have hfac : (1 ^ 2 + q ^ 2 + (q ^ 2) ^ 2 + (q ^ 4) ^ 2) * (1 + q + q ^ 3 + q ^ 4) ^ 2 -
      (1 ^ 2 + q ^ 2 + (q ^ 3) ^ 2 + (q ^ 4) ^ 2) * (1 + q + q ^ 2 + q ^ 4) ^ 2 =
      2 * q ^ 2 * (q - 1) ^ 2 * (q ^ 7 - q ^ 2 - q - 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    ring
  have hq7 : q ^ 7 - q ^ 2 - q - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    have : q ^ 7 = q * q ^ 6 := by ring
    rw [this, hroot]; ring
  have hpos : 0 < 2 * q ^ 2 * (q - 1) ^ 2 * (q ^ 7 - q ^ 2 - q - 1) *
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    rw [hq7]
    have hqm1 : 0 < q - 1 := by linarith
    positivity
  linarith

/-! ### 2. Rank-6 Tensor-Product Joint-Error Collision (`q^8 = q^2 + 1`) -/

/-- Existence of a real root `q > 1` of `q^8 = q^2 + 1`. -/
theorem exists_rank6_root : ∃ q : ℝ, 1 < q ∧ q ^ 8 = q ^ 2 + 1 := by
  let f : ℝ → ℝ := fun x => x ^ 8 - x ^ 2 - 1
  have hcont : ContinuousOn f (Set.Icc (1 : ℝ) 2) := by fun_prop
  have h1 : f 1 = -1 := by norm_num [f]
  have h2 : f 2 = 251 := by norm_num [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by rw [h1, h2]; constructor <;> norm_num
  rcases intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem with ⟨q, hqI, hfq⟩
  have hq1 : 1 < q := lt_of_le_of_ne hqI.1 (by intro heq; rw [← heq, h1] at hfq; norm_num at hfq)
  exact ⟨q, hq1, by linarith [show q ^ 8 - q ^ 2 - 1 = 0 from hfq]⟩

/-- Tensor-product nodes `(1, q, q^2) ⊗ (1, q^4) = (1, q, q^2, q^4, q^5, q^6)`. -/
def nodes6A (q : ℝ) : Fin 6 → ℝ
  | 0 => 1
  | 1 => q
  | 2 => q ^ 2
  | 3 => q ^ 4
  | 4 => q ^ 5
  | 5 => q ^ 6

/-- Tensor-product nodes `(1, q^2, q^5) ⊗ (1, q) = (1, q, q^2, q^3, q^5, q^6)`. -/
def nodes6B (q : ℝ) : Fin 6 → ℝ
  | 0 => 1
  | 1 => q
  | 2 => q ^ 2
  | 3 => q ^ 3
  | 4 => q ^ 5
  | 5 => q ^ 6

/-- Exact tensor-product factorization of the sum and sum of squares for `nodes6A` and `nodes6B`. -/
theorem nodes6_tensor_identities (q : ℝ) :
    (∑ i : Fin 6, nodes6A q i) = (1 + q + q ^ 2) * (1 + q ^ 4) ∧
    (∑ i : Fin 6, nodes6B q i) = (1 + q ^ 2 + q ^ 5) * (1 + q) ∧
    (∑ i : Fin 6, (nodes6A q i) ^ 2) = (1 + q ^ 2 + q ^ 4) * (1 + q ^ 8) ∧
    (∑ i : Fin 6, (nodes6B q i) ^ 2) = (1 + q ^ 4 + q ^ 10) * (1 + q ^ 2) := by
  simp only [Fin.sum_univ_six, nodes6A, nodes6B]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Strict Joint Choi Purity Separation at Rank 6:**
At any `q > 1` with `q^8 = q^2 + 1`, `choiPurity (nodes6A q) < choiPurity (nodes6B q)`. -/
theorem rank6_tensor_collision_purity_lt {q : ℝ} (hq : 1 < q) (hroot : q ^ 8 = q ^ 2 + 1) :
    choiPurity (nodes6A q) < choiPurity (nodes6B q) := by
  unfold choiPurity
  rcases nodes6_tensor_identities q with ⟨hSA, hSB, hQ2A, hQ2B⟩
  rw [hSA, hSB, hQ2A, hQ2B]
  have h1 : 0 < (1 + q + q ^ 2) * (1 + q ^ 4) := by positivity
  have h2 : 0 < (1 + q ^ 2 + q ^ 5) * (1 + q) := by positivity
  rw [div_lt_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]
  have hfac :
      (1 + q ^ 4 + q ^ 10) * (1 + q ^ 2) * ((1 + q + q ^ 2) * (1 + q ^ 4)) ^ 2 -
      (1 + q ^ 2 + q ^ 4) * (1 + q ^ 8) * ((1 + q ^ 2 + q ^ 5) * (1 + q)) ^ 2 =
      2 * q ^ 3 * (q - 1) ^ 2 * (q ^ 2 + q + 1) * (q ^ 9 - q ^ 2 - 1) *
        (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    ring
  have hq9 : q ^ 9 - q ^ 2 - 1 = (q - 1) * (q ^ 2 + 1) := by
    have : q ^ 9 = q * q ^ 8 := by ring
    rw [this, hroot]; ring
  have hpos : 0 < 2 * q ^ 3 * (q - 1) ^ 2 * (q ^ 2 + q + 1) * (q ^ 9 - q ^ 2 - 1) *
      (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    rw [hq9]
    have hqm1 : 0 < q - 1 := by linarith
    positivity
  linarith

/-! ### 3. General-Rank `r ≥ 4` Deleted-Node Collision Root Existence -/

/-- The deleted-node collision polynomial `f_r(q)` for deletions `(r - 2, r - 1)`
from the geometric grid `{1, q, ..., q^r}`. -/
def deletedNodePoly (r : ℕ) (q : ℝ) : ℝ :=
  (q ^ r + 1 - q ^ (r - 2) - q ^ (r - 1)) * (∑ i ∈ Finset.range (r + 1), q ^ i) +
    q ^ (2 * r - 3) - q ^ r

/-- **General-Rank `r ≥ 4` Collision Root Existence:**
For every `r ≥ 4`, there exists `q > 1` with `deletedNodePoly r q = 0`. -/
theorem general_rank_deleted_node_root {r : ℕ} (hr : 4 ≤ r) :
    ∃ q : ℝ, 1 < q ∧ deletedNodePoly r q = 0 := by
  have hderiv : HasDerivAt (deletedNodePoly r) ((r : ℝ) * (3 - (r : ℝ))) 1 := by
    have h1 : HasDerivAt (fun q : ℝ => q ^ r + 1 - q ^ (r - 2) - q ^ (r - 1))
        ((r : ℝ) * 1 ^ (r - 1) + 0 - ((r - 2 : ℕ) : ℝ) * 1 ^ (r - 2 - 1) -
          ((r - 1 : ℕ) : ℝ) * 1 ^ (r - 1 - 1)) 1 :=
      (((hasDerivAt_pow r (1 : ℝ)).add (hasDerivAt_const (1 : ℝ) (1 : ℝ))).sub
        (hasDerivAt_pow (r - 2) (1 : ℝ))).sub (hasDerivAt_pow (r - 1) (1 : ℝ))
    have h2 : HasDerivAt (fun q : ℝ => ∑ i ∈ Finset.range (r + 1), q ^ i)
        (∑ i ∈ Finset.range (r + 1), (i : ℝ) * 1 ^ (i - 1)) 1 :=
      HasDerivAt.fun_sum (u := Finset.range (r + 1)) (fun i _ => hasDerivAt_pow i (1 : ℝ))
    have h3 : HasDerivAt (fun q : ℝ => q ^ (2 * r - 3))
        (((2 * r - 3 : ℕ) : ℝ) * 1 ^ (2 * r - 3 - 1)) 1 :=
      hasDerivAt_pow (2 * r - 3) (1 : ℝ)
    have h4 : HasDerivAt (fun q : ℝ => q ^ r) ((r : ℝ) * 1 ^ (r - 1)) 1 :=
      hasDerivAt_pow r (1 : ℝ)
    have hprod := ((h1.mul h2).add h3).sub h4
    have hcast1 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast3 : ((2 * r - 3 : ℕ) : ℝ) = 2 * (r : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
    have hval : ((r : ℝ) * 1 ^ (r - 1) + 0 - ((r - 2 : ℕ) : ℝ) * 1 ^ (r - 2 - 1) -
          ((r - 1 : ℕ) : ℝ) * 1 ^ (r - 1 - 1)) * (∑ i ∈ Finset.range (r + 1), (1 : ℝ) ^ i) +
        ((1 : ℝ) ^ r + 1 - (1 : ℝ) ^ (r - 2) - (1 : ℝ) ^ (r - 1)) *
          (∑ i ∈ Finset.range (r + 1), (i : ℝ) * 1 ^ (i - 1)) +
        ((2 * r - 3 : ℕ) : ℝ) * 1 ^ (2 * r - 3 - 1) - (r : ℝ) * 1 ^ (r - 1) =
        (r : ℝ) * (3 - (r : ℝ)) := by
      simp only [one_pow, mul_one, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        hcast1, hcast2, hcast3, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hval]
    exact hprod
  have hf1 : deletedNodePoly r 1 = 0 := by
    unfold deletedNodePoly; simp
  have hdneg : (r : ℝ) * (3 - (r : ℝ)) < 0 := by
    have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hev : ∃ a : ℝ, 1 < a ∧ deletedNodePoly r a < 0 := by
    have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hright : Filter.Tendsto (fun t : ℝ => t⁻¹ • (deletedNodePoly r (1 + t) - deletedNodePoly r 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((r : ℝ) * (3 - (r : ℝ)))) :=
      hlim.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
    have hlt := (hright.eventually (gt_mem_nhds hdneg)).and self_mem_nhdsWithin
    rcases hlt.exists with ⟨t, hslope, htpos⟩
    refine ⟨1 + t, by linarith, ?_⟩
    rw [hf1, sub_zero, smul_eq_mul] at hslope
    have htinv : 0 < t⁻¹ := inv_pos.mpr htpos
    nlinarith
  rcases hev with ⟨a, ha1, hfa⟩
  let M : ℝ := max (a + 1) 4
  have hMa : a ≤ M := le_trans (by linarith) (le_max_left _ _)
  have hM4 : 4 ≤ M := le_max_right _ _
  have hMpos : 0 < M := by linarith
  have hfM : 0 < deletedNodePoly r M := by
    unfold deletedNodePoly
    have hlead : M ^ (r - 2) * (M ^ 2 - M - 1) ≤ M ^ r + 1 - M ^ (r - 2) - M ^ (r - 1) := by
      have h1 : M ^ r = M ^ (r - 2) * M ^ 2 := by rw [← pow_add]; congr 1; omega
      have h2 : M ^ (r - 1) = M ^ (r - 2) * M := by rw [← pow_succ]; congr 1; omega
      rw [h1, h2]; linarith
    have hq2 : (11 : ℝ) ≤ M ^ 2 - M - 1 := by nlinarith
    have hmr2 : (1 : ℝ) ≤ M ^ (r - 2) := one_le_pow₀ (by linarith)
    have hlead_ge : (11 : ℝ) ≤ M ^ (r - 2) * (M ^ 2 - M - 1) := by nlinarith
    have hsum_ge : M ^ r ≤ ∑ i ∈ Finset.range (r + 1), M ^ i := by
      have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
      exact Finset.single_le_sum (fun i _ => pow_nonneg (le_of_lt hMpos) i) hmem
    have hmr_pos : 0 < M ^ r := pow_pos hMpos r
    have hterm1 : 11 * M ^ r ≤
        (M ^ r + 1 - M ^ (r - 2) - M ^ (r - 1)) * (∑ i ∈ Finset.range (r + 1), M ^ i) := by
      have hA : (11 : ℝ) ≤ M ^ r + 1 - M ^ (r - 2) - M ^ (r - 1) := le_trans hlead_ge hlead
      exact mul_le_mul hA hsum_ge (le_of_lt hmr_pos) (by linarith)
    have h2r3 : 0 ≤ M ^ (2 * r - 3) := pow_nonneg (le_of_lt hMpos) _
    linarith
  have hcont : ContinuousOn (deletedNodePoly r) (Set.Icc a M) := by
    unfold deletedNodePoly; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (deletedNodePoly r a) (deletedNodePoly r M) :=
    ⟨le_of_lt hfa, le_of_lt hfM⟩
  rcases intermediate_value_Icc hMa hcont hmem with ⟨q, hqI, hfq⟩
  exact ⟨q, lt_of_lt_of_le ha1 hqI.1, hfq⟩

end ChoiSpectrumInference
