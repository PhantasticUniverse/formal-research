import Mathlib

/-!
# Generalized Finite-Displacement Coupled-KL Cardinality Reduction

This file formalizes a zero-second-derivative, purely algebraic finite-displacement proof of
auxiliary-variable cardinality reduction and determinism for generalized Marton-type
broadcast-channel functionals over **arbitrary finite alphabets** (`Fin m`, `Fin kY`, `Fin kZ`,
`m ≥ 1`) and **arbitrary row-stochastic channels** (without any strict-positivity assumption).

## Main Results

- `G_gen_cardinality_reduction`: For any `m ≥ 1`, `kY`, `kZ`, any row-stochastic channels
  `TY : Fin m → Fin kY → ℝ`, `TZ : Fin m → Fin kZ → ℝ` with combined channel rank
  `r = channelRank TY TZ ≤ m`, any weights satisfying
  `1 ≤ β₁`, `1 ≤ β₂`, `0 ≤ δ₁`, `0 ≤ δ₂`, `cY ≤ β₁`, `cZ ≤ β₂`, and the **additive**
  sufficient threshold `1 ≤ (β₁ - cY) + (β₂ - cZ)` (sharp for singleton subsets), and any linear
  shaping vector `a : Fin m → ℝ`, the supremum of
  ```
  G_gen(q) = cY * H(Y) + cZ * H(Z) + H(U, V) + δ₁ * H(U) + δ₂ * H(V)
             - (β₁ + δ₁) * H(U, Y) - (β₂ + δ₂) * H(V, Z) + ∑ x, q_X(x) * a(x)
  ```
  over all finite auxiliary alphabets `(kU, kV)` and all joint PMFs `q` is attained by a
  deterministic mapping `X = f(U, V)` with `1 ≤ kU'`, `1 ≤ kV'`, `kU' ≤ r`, `kV' ≤ r`, and
  `kU' + kV' ≤ r + 1` (hence in particular `kU' + kV' ≤ m + 1`).
- `G_T_cardinality_reduction`: Specialization to Marton's dual sum-rate functional `G_T`
  (`cY = 1 - α`, `cZ = α`, `β₁ = β₂ = 1`, `δ₁ = δ₂ = 0`, `α ∈ (0, 1)`), with rank bound `r + 1`.
- `AGN_2019_theorem3`: Specialization to Anantharam–Gohari–Nair (2019), Theorem 3, sharpened
  to the channel-rank bound `r + 1 ≤ m + 1`.
-/

open scoped BigOperators

namespace CoupledKLCardinality

/-! ### 1. Entropy, `rFun`, and Exact Perturbation Identity -/

/-- Shannon entropy in nats: `∑ a, -p(a) log p(a)`. -/
noncomputable def entN {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- Concavity of `entN` on nonnegative functions. -/
lemma entN_convex_comb_ge {α : Type*} [Fintype α] (p q : α → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    t * entN p + (1 - t) * entN q ≤ entN (fun a => t * p a + (1 - t) * q a) := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsum : t + (1 - t) = 1 := by ring
  simp only [entN, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact Real.concaveOn_negMulLog.2 (hp a) (hq a) ht0 h1 hsum

/-- Scaling `Real.negMulLog (c * x) = c * Real.negMulLog x + Real.negMulLog c * x`
for `c ≥ 0, x ≥ 0`. -/
lemma negMulLog_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.negMulLog (c * x) = c * Real.negMulLog x + Real.negMulLog c * x := by
  simp only [Real.negMulLog]
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  rw [Real.log_mul (ne_of_gt hc') (ne_of_gt hx')]
  ring

/-- The KL-divergence remainder function `r(t) = (1 + t) * log (1 + t) - t`. -/
noncomputable def rFun (t : ℝ) : ℝ :=
  -Real.negMulLog (1 + t) - t

lemma rFun_zero : rFun 0 = 0 := by
  simp [rFun, Real.negMulLog]

lemma rFun_convexOn : ConvexOn ℝ (Set.Ici (-1 : ℝ)) rFun := by
  refine ⟨convex_Ici (-1 : ℝ), ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 ≤ 1 + x := by linarith [Set.mem_Ici.mp hx]
  have hy' : 0 ≤ 1 + y := by linarith [Set.mem_Ici.mp hy]
  have heq : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by
    have : a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
    rw [this, hab]
  have hconv := Real.concaveOn_negMulLog.neg.2 hx' hy' ha hb hab
  simp only [Pi.neg_apply, smul_eq_mul] at hconv
  rw [← heq] at hconv
  simp only [rFun, smul_eq_mul]
  linarith

lemma rFun_nonneg {t : ℝ} (ht : -1 ≤ t) : 0 ≤ rFun t := by
  simp only [rFun, Real.negMulLog, neg_mul, neg_neg]
  rcases eq_or_lt_of_le (show 0 ≤ 1 + t by linarith) with h0 | hpos
  · rw [← h0]; simp; linarith
  · have hlog : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    have hne : 1 + t ≠ 0 := ne_of_gt hpos
    have hrhs : (1 + t) * ((1 + t)⁻¹ - 1) = -t := by field_simp [hne]; ring
    linarith

lemma rFun_le_sq {t : ℝ} (ht : -1 ≤ t) : rFun t ≤ t ^ 2 := by
  simp only [rFun, Real.negMulLog, neg_mul, neg_neg]
  rcases eq_or_lt_of_le (show 0 ≤ 1 + t by linarith) with h0 | hpos
  · have ht1 : t = -1 := by linarith
    rw [ht1]; norm_num
  · have hlog : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    nlinarith

/-- Exact finite-displacement entropy perturbation identity: for `p ≥ 0` and `1 + t_i ≥ 0`
with `∑ p_i t_i = 0`,
`entN (fun i => p i * (1 + t i)) = entN p + ∑ i, p i * t i * (-Real.log (p i)) - ∑ i, p i * rFun (t i)`. -/
lemma entN_perturb {α : Type*} [Fintype α] (p t : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ 1 + t i) (hzero : ∑ i, p i * t i = 0) :
    entN (fun i => p i * (1 + t i)) =
      entN p + ∑ i, p i * t i * (-Real.log (p i)) - ∑ i, p i * rFun (t i) := by
  have hterm : ∀ i, Real.negMulLog (p i * (1 + t i)) =
      Real.negMulLog (p i) + p i * t i * (-Real.log (p i)) - p i * rFun (t i) - p i * t i := by
    intro i
    rw [mul_comm (p i) (1 + t i), negMulLog_mul_nonneg (ht i) (hp i)]
    simp only [rFun, Real.negMulLog]
    ring
  simp only [entN, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hzero, sub_zero]

/-! ### 2. PMFs, Row-Stochastic Channels, Marginals, and `G_gen` -/

/-- Valid probability distribution on a finite type. -/
def IsPmf {α : Type*} [Fintype α] (q : α → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

/-- Row-stochastic channel `T : Fin m → Fin k → ℝ` (allows zero transition probabilities). -/
def IsStoch {m k : ℕ} (T : Fin m → Fin k → ℝ) : Prop :=
  (∀ x y, 0 ≤ T x y) ∧ ∀ x, ∑ y, T x y = 1

def margX {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (x : Fin m) : ℝ :=
  ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x)

def margU {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (u : Fin kU) : ℝ :=
  ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x)

def margV {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (v : Fin kV) : ℝ :=
  ∑ u : Fin kU, ∑ x : Fin m, q (u, v, x)

def margUV {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (uv : Fin kU × Fin kV) : ℝ :=
  ∑ x : Fin m, q (uv.1, uv.2, x)

def margY {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (y : Fin kY) : ℝ :=
  ∑ x : Fin m, margX q x * TY x y

def margZ {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (z : Fin kZ) : ℝ :=
  ∑ x : Fin m, margX q x * TZ x z

def margUY {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (uy : Fin kU × Fin kY) : ℝ :=
  ∑ v : Fin kV, ∑ x : Fin m, q (uy.1, v, x) * TY x uy.2

def margVZ {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (vz : Fin kV × Fin kZ) : ℝ :=
  ∑ u : Fin kU, ∑ x : Fin m, q (u, vz.1, x) * TZ x vz.2

/-- Generalized dual Marton functional in nats. -/
noncomputable def G_gen {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ)
    {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) : ℝ :=
  cY * entN (margY TY q) + cZ * entN (margZ TZ q) +
    entN (margUV q) + δ₁ * entN (margU q) + δ₂ * entN (margV q) -
    (β₁ + δ₁) * entN (margUY TY q) - (β₂ + δ₂) * entN (margVZ TZ q) +
    ∑ x : Fin m, margX q x * a x

/-- Standard dual Marton functional `G_T` in nats. -/
noncomputable def G_T {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (α : ℝ) (a : Fin m → ℝ) {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) : ℝ :=
  (1 - α) * entN (margY TY q) + α * entN (margZ TZ q) +
    entN (margUV q) - entN (margUY TY q) - entN (margVZ TZ q) +
    ∑ x : Fin m, margX q x * a x

lemma G_T_eq_G_gen {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (α : ℝ) (a : Fin m → ℝ) {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) :
    G_T TY TZ α a q = G_gen TY TZ (1 - α) α 1 1 0 0 a q := by
  simp [G_T, G_gen]

/-! ### 3. Marginal Helper Lemmas (No Strict Positivity Needed) -/

lemma margX_nonneg {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (x : Fin m) :
    0 ≤ margX q x :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hq.1 (u, v, x)

lemma margU_nonneg {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (u : Fin kU) :
    0 ≤ margU q u :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => hq.1 (u, v, x)

lemma margV_nonneg {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (v : Fin kV) :
    0 ≤ margV q v :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => hq.1 (u, v, x)

lemma margUV_nonneg {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q)
    (uv : Fin kU × Fin kV) : 0 ≤ margUV q uv :=
  Finset.sum_nonneg fun x _ => hq.1 (uv.1, uv.2, x)

lemma margY_nonneg {kU kV m kY : ℕ} {TY : Fin m → Fin kY → ℝ} (hTY : IsStoch TY)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (y : Fin kY) : 0 ≤ margY TY q y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (margX_nonneg hq x) (hTY.1 x y)

lemma margZ_nonneg {kU kV m kZ : ℕ} {TZ : Fin m → Fin kZ → ℝ} (hTZ : IsStoch TZ)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (z : Fin kZ) : 0 ≤ margZ TZ q z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (margX_nonneg hq x) (hTZ.1 x z)

lemma margUY_nonneg {kU kV m kY : ℕ} {TY : Fin m → Fin kY → ℝ} (hTY : IsStoch TY)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (uy : Fin kU × Fin kY) :
    0 ≤ margUY TY q uy :=
  Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 (uy.1, v, x)) (hTY.1 x uy.2)

lemma margVZ_nonneg {kU kV m kZ : ℕ} {TZ : Fin m → Fin kZ → ℝ} (hTZ : IsStoch TZ)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) (vz : Fin kV × Fin kZ) :
    0 ≤ margVZ TZ q vz :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 (u, vz.1, x)) (hTZ.1 x vz.2)

lemma sum_margUY_y {kU kV m kY : ℕ} {TY : Fin m → Fin kY → ℝ} (hTY : IsStoch TY)
    (q : Fin kU × Fin kV × Fin m → ℝ) (u : Fin kU) :
    ∑ y : Fin kY, margUY TY q (u, y) = margU q u := by
  simp only [margUY, margU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, hTY.2 x, mul_one]

lemma sum_margUY_u {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (y : Fin kY) :
    ∑ u : Fin kU, margUY TY q (u, y) = margY TY q y := by
  simp only [margUY, margY, margX, Finset.sum_mul]
  calc
    ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TY x y
        = ∑ u : Fin kU, ∑ x : Fin m, ∑ v : Fin kV, q (u, v, x) * TY x y :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * TY x y := Finset.sum_comm

lemma sum_margVZ_z {kU kV m kZ : ℕ} {TZ : Fin m → Fin kZ → ℝ} (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (v : Fin kV) :
    ∑ z : Fin kZ, margVZ TZ q (v, z) = margV q v := by
  simp only [margVZ, margV]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, hTZ.2 x, mul_one]

lemma sum_margVZ_v {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (z : Fin kZ) :
    ∑ v : Fin kV, margVZ TZ q (v, z) = margZ TZ q z := by
  simp only [margVZ, margZ, margX, Finset.sum_mul]
  calc
    ∑ v : Fin kV, ∑ u : Fin kU, ∑ x : Fin m, q (u, v, x) * TZ x z
        = ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TZ x z := Finset.sum_comm
    _ = ∑ u : Fin kU, ∑ x : Fin m, ∑ v : Fin kV, q (u, v, x) * TZ x z :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * TZ x z := Finset.sum_comm

lemma q_mul_TY_eq_zero_of_margY_zero {kU kV m kY : ℕ} {TY : Fin m → Fin kY → ℝ} (hTY : IsStoch TY)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) {y : Fin kY} (h0 : margY TY q y = 0)
    (u : Fin kU) (v : Fin kV) (x : Fin m) : q (u, v, x) * TY x y = 0 := by
  have hx : margX q x * TY x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => mul_nonneg (margX_nonneg hq x') (hTY.1 x' y)).mp
      h0 x (Finset.mem_univ x)
  rcases mul_eq_zero.mp hx with hx0 | hty0
  · have hu : ∑ v' : Fin kV, q (u, v', x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
        Finset.sum_nonneg fun v' _ => hq.1 (u', v', x)).mp hx0 u (Finset.mem_univ u)
    have hq0 : q (u, v, x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => hq.1 (u, v', x)).mp hu v (Finset.mem_univ v)
    simp [hq0]
  · simp [hty0]

lemma q_mul_TZ_eq_zero_of_margVZ_zero {kU kV m kZ : ℕ} {TZ : Fin m → Fin kZ → ℝ} (hTZ : IsStoch TZ)
    {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) {v : Fin kV} {z : Fin kZ}
    (h0 : margVZ TZ q (v, z) = 0) (u : Fin kU) (x : Fin m) : q (u, v, x) * TZ x z = 0 := by
  have hu : ∑ x' : Fin m, q (u, v, x') * TZ x' z = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
      Finset.sum_nonneg fun x' _ => mul_nonneg (hq.1 (u', v, x')) (hTZ.1 x' z)).mp
      h0 u (Finset.mem_univ u)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
    mul_nonneg (hq.1 (u, v, x')) (hTZ.1 x' z)).mp hu x (Finset.mem_univ x)

lemma q_eq_zero_of_margV_zero {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q)
    {v : Fin kV} (h0 : margV q v = 0) (u : Fin kU) (x : Fin m) : q (u, v, x) = 0 := by
  have hu : ∑ x' : Fin m, q (u, v, x') = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
      Finset.sum_nonneg fun x' _ => hq.1 (u', v, x')).mp h0 u (Finset.mem_univ u)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq.1 (u, v, x')).mp hu x (Finset.mem_univ x)

/-! ### 4. Determinism `X = f(U, V)` via Log-Sum Convexity (General `m`, Zero-Safe) -/

/-- Two-point log-sum inequality allowing zero denominators when the corresponding numerator is zero. -/
lemma kl_term_convex (a1 a2 b1 b2 t : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (h01 : b1 = 0 → a1 = 0) (h02 : b2 = 0 → a2 = 0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * a1 + (1 - t) * a2) * Real.log ((t * a1 + (1 - t) * a2) / (t * b1 + (1 - t) * b2)) ≤
      t * (a1 * Real.log (a1 / b1)) + (1 - t) * (a2 * Real.log (a2 / b2)) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases eq_or_lt_of_le hb1 with rfl | hb1'
  · have ha10 : a1 = 0 := h01 rfl
    subst ha10
    rcases eq_or_lt_of_le hb2 with rfl | hb2'
    · have ha20 : a2 = 0 := h02 rfl; subst ha20; simp
    · rcases eq_or_lt_of_le h1t with h10 | h1pos
      · have : 1 - t = 0 := h10.symm; simp [this]
      · simp only [mul_zero, zero_add, zero_mul, zero_div]
        have hcancel : ((1 - t) * a2) / ((1 - t) * b2) = a2 / b2 :=
          mul_div_mul_left a2 b2 (ne_of_gt h1pos)
        rw [hcancel]; ring_nf; exact le_refl _
  · rcases eq_or_lt_of_le hb2 with rfl | hb2'
    · have ha20 : a2 = 0 := h02 rfl; subst ha20
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp
      · simp only [mul_zero, add_zero, zero_mul, zero_div]
        have hcancel : (t * a1) / (t * b1) = a1 / b1 :=
          mul_div_mul_left a1 b1 (ne_of_gt ht0')
        rw [hcancel]; ring_nf; exact le_refl _
    · have hb_pos : 0 < t * b1 + (1 - t) * b2 := by
        rcases eq_or_lt_of_le ht0 with rfl | ht0'
        · simpa using hb2'
        · linarith [mul_pos ht0' hb1', mul_nonneg h1t (le_of_lt hb2')]
      let b := t * b1 + (1 - t) * b2
      let w1 := t * b1 / b
      let w2 := (1 - t) * b2 / b
      have hw1 : 0 ≤ w1 := div_nonneg (mul_nonneg ht0 (le_of_lt hb1')) (le_of_lt hb_pos)
      have hw2 : 0 ≤ w2 := div_nonneg (mul_nonneg h1t (le_of_lt hb2')) (le_of_lt hb_pos)
      have hw_sum : w1 + w2 = 1 := by
        dsimp [w1, w2, b]; rw [← add_div, div_self (ne_of_gt hb_pos)]
      have hx1 : 0 ≤ a1 / b1 := div_nonneg ha1 (le_of_lt hb1')
      have hx2 : 0 ≤ a2 / b2 := div_nonneg ha2 (le_of_lt hb2')
      have hconv := Real.concaveOn_negMulLog.neg.2 hx1 hx2 hw1 hw2 hw_sum
      have hcomb : w1 * (a1 / b1) + w2 * (a2 / b2) = (t * a1 + (1 - t) * a2) / b := by
        dsimp [w1, w2]; field_simp [ne_of_gt hb1', ne_of_gt hb2', ne_of_gt hb_pos]
      simp only [Pi.neg_apply, smul_eq_mul, hcomb, Real.negMulLog, neg_mul, neg_neg] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hb_pos)
      have hlhs : b * ((t * a1 + (1 - t) * a2) / b * Real.log ((t * a1 + (1 - t) * a2) / b)) =
          (t * a1 + (1 - t) * a2) * Real.log ((t * a1 + (1 - t) * a2) / b) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hb_pos)]
      have hrhs : b * (w1 * (a1 / b1 * Real.log (a1 / b1)) + w2 * (a2 / b2 * Real.log (a2 / b2))) =
          t * (a1 * Real.log (a1 / b1)) + (1 - t) * (a2 * Real.log (a2 / b2)) := by
        dsimp [w1, w2]
        have hbne : b ≠ 0 := ne_of_gt hb_pos
        have hb1ne : b1 ≠ 0 := ne_of_gt hb1'
        have hb2ne : b2 ≠ 0 := ne_of_gt hb2'
        rw [mul_add]
        congr 1
        · calc b * (t * b1 / b * (a1 / b1 * Real.log (a1 / b1)))
              = (b * (t * b1 / b)) * (a1 / b1) * Real.log (a1 / b1) := by ring
            _ = (t * b1) * (a1 / b1) * Real.log (a1 / b1) := by rw [mul_div_cancel₀ _ hbne]
            _ = t * (b1 * (a1 / b1)) * Real.log (a1 / b1) := by ring
            _ = t * (a1 * Real.log (a1 / b1)) := by rw [mul_div_cancel₀ _ hb1ne]; ring
        · calc b * ((1 - t) * b2 / b * (a2 / b2 * Real.log (a2 / b2)))
              = (b * ((1 - t) * b2 / b)) * (a2 / b2) * Real.log (a2 / b2) := by ring
            _ = ((1 - t) * b2) * (a2 / b2) * Real.log (a2 / b2) := by rw [mul_div_cancel₀ _ hbne]
            _ = (1 - t) * (b2 * (a2 / b2)) * Real.log (a2 / b2) := by ring
            _ = (1 - t) * (a2 * Real.log (a2 / b2)) := by rw [mul_div_cancel₀ _ hb2ne]; ring
      change b * ((t * a1 + (1 - t) * a2) / b * Real.log ((t * a1 + (1 - t) * a2) / b)) ≤
        b * (w1 * (a1 / b1 * Real.log (a1 / b1)) + w2 * (a2 / b2 * Real.log (a2 / b2))) at hmul
      rw [hlhs, hrhs] at hmul
      exact hmul

/-- Mutual information identity for `(U, Y)` under any row-stochastic channel `TY`. -/
lemma mi_UY_eq_kl {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    entN (margU q) + entN (margY TY q) - entN (margUY TY q) =
      ∑ u : Fin kU, ∑ y : Fin kY,
        margUY TY q (u, y) * Real.log (margUY TY q (u, y) / (margU q u * margY TY q y)) := by
  have hUY_sum_y := sum_margUY_y hTY q
  have hUY_sum_u := sum_margUY_u TY q
  have hsplit : ∀ u y,
      margUY TY q (u, y) * Real.log (margUY TY q (u, y) / (margU q u * margY TY q y)) =
      -Real.negMulLog (margUY TY q (u, y)) - margUY TY q (u, y) * Real.log (margU q u) -
        margUY TY q (u, y) * Real.log (margY TY q y) := by
    intro u y
    rcases eq_or_lt_of_le (margUY_nonneg hTY hq (u, y)) with h0 | hpos
    · rw [← h0]; simp [Real.negMulLog]
    · have hUpos : 0 < margU q u := by
        rw [← hUY_sum_y u]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => margUY_nonneg hTY hq (u, y')) (Finset.mem_univ y))
      have hYpos : 0 < margY TY q y := by
        rw [← hUY_sum_u y]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun u' _ => margUY_nonneg hTY hq (u', y)) (Finset.mem_univ u))
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos hUpos hYpos)),
        Real.log_mul (ne_of_gt hUpos) (ne_of_gt hYpos)]
      simp only [Real.negMulLog]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ u : Fin kU, ∑ y : Fin kY, -Real.negMulLog (margUY TY q (u, y)) = -entN (margUY TY q) := by
    simp [entN, Fintype.sum_prod_type, Finset.sum_neg_distrib]
  have h2 : ∑ u : Fin kU, ∑ y : Fin kY, margUY TY q (u, y) * Real.log (margU q u) = -entN (margU q) := by
    simp only [← Finset.sum_mul, hUY_sum_y, entN, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
  have h3 : ∑ u : Fin kU, ∑ y : Fin kY, margUY TY q (u, y) * Real.log (margY TY q y) = -entN (margY TY q) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hUY_sum_u, entN, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
  rw [h1, h2, h3]; ring

/-- Swap `U` and `V` coordinates of `q`. -/
def swapUV {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) : Fin kV × Fin kU × Fin m → ℝ :=
  fun z => q (z.2.1, z.1, z.2.2)

lemma isPmf_swapUV {kU kV m : ℕ} {q : Fin kU × Fin kV × Fin m → ℝ} (hq : IsPmf q) :
    IsPmf (swapUV q) := by
  refine ⟨fun z => hq.1 _, ?_⟩
  let e : (Fin kV × Fin kU × Fin m) ≃ (Fin kU × Fin kV × Fin m) :=
    { toFun := fun z => (z.2.1, z.1, z.2.2)
      invFun := fun z => (z.2.1, z.1, z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.sum_equiv e (swapUV q) q (fun _ => rfl)).trans hq.2

lemma margX_swapUV {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) :
    margX (swapUV q) = margX q := by
  ext x; simp [margX, swapUV]; exact Finset.sum_comm

lemma G_gen_swapUV {kU kV m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ) (q : Fin kU × Fin kV × Fin m → ℝ) :
    G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (swapUV q) = G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q := by
  have hmX := margX_swapUV q
  have hmY : margY TZ (swapUV q) = margZ TZ q := by ext z; simp [margY, margZ, hmX]
  have hmZ : margZ TY (swapUV q) = margY TY q := by ext y; simp [margY, margZ, hmX]
  have hmUV : entN (margUV (swapUV q)) = entN (margUV q) := by
    simp only [entN]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin kV) (Fin kU)) _ _ fun _ => rfl
  have hmU : margU (swapUV q) = margV q := rfl
  have hmV : margV (swapUV q) = margU q := rfl
  have hmUY : margUY TZ (swapUV q) = margVZ TZ q := rfl
  have hmVZ : margVZ TY (swapUV q) = margUY TY q := rfl
  simp only [G_gen, hmX, hmY, hmZ, hmUV, hmU, hmV, hmUY, hmVZ]; ring

/-- Symmetric mutual information identity for `(V, Z)`. -/
lemma mi_VZ_eq_kl {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    entN (margV q) + entN (margZ TZ q) - entN (margVZ TZ q) =
      ∑ v : Fin kV, ∑ z : Fin kZ,
        margVZ TZ q (v, z) * Real.log (margVZ TZ q (v, z) / (margV q v * margZ TZ q z)) := by
  have h := mi_UY_eq_kl TZ hTZ (swapUV q) (isPmf_swapUV hq)
  have h1 : margU (swapUV q) = margV q := rfl
  have h2 : margY TZ (swapUV q) = margZ TZ q := by ext z; simp [margY, margZ, margX_swapUV]
  have h3 : margUY TZ (swapUV q) = margVZ TZ q := rfl
  simpa [h1, h2, h3] using h

/-- Two-point convexity of `G_gen` along mixtures preserving `margUV`. -/
lemma G_gen_convex_fixed_UV {kU kV m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 0 ≤ β₁ + δ₁) (hβ₂ : 0 ≤ β₂ + δ₂) (hcY : cY ≤ β₁ + δ₁) (hcZ : cZ ≤ β₂ + δ₂)
    (a : Fin m → ℝ)
    (q1 q2 : Fin kU × Fin kV × Fin m → ℝ) (hq1 : IsPmf q1) (hq2 : IsPmf q2)
    (hUV : margUV q1 = margUV q2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => t * q1 z + (1 - t) * q2 z) ≤
      t * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q1 + (1 - t) * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q2 := by
  let qt : Fin kU × Fin kV × Fin m → ℝ := fun z => t * q1 z + (1 - t) * q2 z
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hqt : IsPmf qt := by
    refine ⟨fun z => add_nonneg (mul_nonneg ht0 (hq1.1 z)) (mul_nonneg h1t (hq2.1 z)), ?_⟩
    simp only [qt, Finset.sum_add_distrib, ← Finset.mul_sum, hq1.2, hq2.2]; ring
  have hmUV : margUV qt = margUV q1 := by
    ext uv; simp only [margUV, qt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h := congr_fun hUV uv; simp only [margUV] at h; rw [← h]; ring
  have hmU1 : margU q2 = margU q1 := by
    ext u; exact congrArg (fun f => ∑ v : Fin kV, f (u, v)) hUV.symm
  have hmUt : margU qt = margU q1 := by
    ext u; exact congrArg (fun f => ∑ v : Fin kV, f (u, v)) hmUV
  have hmV1 : margV q2 = margV q1 := by
    ext v; exact congrArg (fun f => ∑ u : Fin kU, f (u, v)) hUV.symm
  have hmVt : margV qt = margV q1 := by
    ext v; exact congrArg (fun f => ∑ u : Fin kU, f (u, v)) hmUV
  have hmX : ∀ x, margX qt x = t * margX q1 x + (1 - t) * margX q2 x := fun x => by
    simp only [margX, qt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmY : ∀ y, margY TY qt y = t * margY TY q1 y + (1 - t) * margY TY q2 y := fun y => by
    simp only [margY, hmX, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hmZ : ∀ z, margZ TZ qt z = t * margZ TZ q1 z + (1 - t) * margZ TZ q2 z := fun z => by
    simp only [margZ, hmX, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hmUY : ∀ uy, margUY TY qt uy = t * margUY TY q1 uy + (1 - t) * margUY TY q2 uy := fun uy => by
    simp only [margUY, qt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hmVZ : ∀ vz, margVZ TZ qt vz = t * margVZ TZ q1 vz + (1 - t) * margVZ TZ q2 vz := fun vz => by
    simp only [margVZ, qt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  -- 1. Concavity of H(Y) and H(Z)
  have hHY : t * entN (margY TY q1) + (1 - t) * entN (margY TY q2) ≤ entN (margY TY qt) := by
    have h := entN_convex_comb_ge (margY TY q1) (margY TY q2) t ht0 ht1
      (margY_nonneg hTY hq1) (margY_nonneg hTY hq2)
    simpa only [show (fun y => t * margY TY q1 y + (1 - t) * margY TY q2 y) = margY TY qt from
      funext (fun y => (hmY y).symm)] using h
  have hHZ : t * entN (margZ TZ q1) + (1 - t) * entN (margZ TZ q2) ≤ entN (margZ TZ qt) := by
    have h := entN_convex_comb_ge (margZ TZ q1) (margZ TZ q2) t ht0 ht1
      (margZ_nonneg hTZ hq1) (margZ_nonneg hTZ hq2)
    simpa only [show (fun z => t * margZ TZ q1 z + (1 - t) * margZ TZ q2 z) = margZ TZ qt from
      funext (fun z => (hmZ z).symm)] using h
  -- 2. Convexity of I(U; Y)
  have hIUY : entN (margU qt) + entN (margY TY qt) - entN (margUY TY qt) ≤
      t * (entN (margU q1) + entN (margY TY q1) - entN (margUY TY q1)) +
      (1 - t) * (entN (margU q2) + entN (margY TY q2) - entN (margUY TY q2)) := by
    rw [mi_UY_eq_kl TY hTY qt hqt, mi_UY_eq_kl TY hTY q1 hq1, mi_UY_eq_kl TY hTY q2 hq2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => ?_
    have h0_imp : ∀ (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        margU q u * margY TY q y = 0 → margUY TY q (u, y) = 0 := by
      intro q hq hmul0
      rcases mul_eq_zero.mp hmul0 with hU0 | hY0
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => margUY_nonneg hTY hq (u, y')).mp
          ((sum_margUY_y hTY q u).trans hU0) y (Finset.mem_univ y)
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => margUY_nonneg hTY hq (u', y)).mp
          ((sum_margUY_u TY q y).trans hY0) u (Finset.mem_univ u)
    have hbt : t * (margU q1 u * margY TY q1 y) + (1 - t) * (margU q2 u * margY TY q2 y) =
        margU qt u * margY TY qt y := by
      rw [hmUt, hmU1, hmY]; ring
    have hkl := kl_term_convex (margUY TY q1 (u, y)) (margUY TY q2 (u, y))
      (margU q1 u * margY TY q1 y) (margU q2 u * margY TY q2 y) t
      (margUY_nonneg hTY hq1 _) (margUY_nonneg hTY hq2 _)
      (mul_nonneg (margU_nonneg hq1 u) (margY_nonneg hTY hq1 y))
      (mul_nonneg (margU_nonneg hq2 u) (margY_nonneg hTY hq2 y))
      (h0_imp q1 hq1) (h0_imp q2 hq2) ht0 ht1
    rw [← hmUY (u, y), hbt] at hkl
    exact hkl
  -- 3. Convexity of I(V; Z)
  have hIVZ : entN (margV qt) + entN (margZ TZ qt) - entN (margVZ TZ qt) ≤
      t * (entN (margV q1) + entN (margZ TZ q1) - entN (margVZ TZ q1)) +
      (1 - t) * (entN (margV q2) + entN (margZ TZ q2) - entN (margVZ TZ q2)) := by
    rw [mi_VZ_eq_kl TZ hTZ qt hqt, mi_VZ_eq_kl TZ hTZ q1 hq1, mi_VZ_eq_kl TZ hTZ q2 hq2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
    have h0_imp : ∀ (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        margV q v * margZ TZ q z = 0 → margVZ TZ q (v, z) = 0 := by
      intro q hq hmul0
      rcases mul_eq_zero.mp hmul0 with hV0 | hZ0
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => margVZ_nonneg hTZ hq (v, z')).mp
          ((sum_margVZ_z hTZ q v).trans hV0) z (Finset.mem_univ z)
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => margVZ_nonneg hTZ hq (v', z)).mp
          ((sum_margVZ_v TZ q z).trans hZ0) v (Finset.mem_univ v)
    have hbt : t * (margV q1 v * margZ TZ q1 z) + (1 - t) * (margV q2 v * margZ TZ q2 z) =
        margV qt v * margZ TZ qt z := by
      rw [hmVt, hmV1, hmZ]; ring
    have hkl := kl_term_convex (margVZ TZ q1 (v, z)) (margVZ TZ q2 (v, z))
      (margV q1 v * margZ TZ q1 z) (margV q2 v * margZ TZ q2 z) t
      (margVZ_nonneg hTZ hq1 _) (margVZ_nonneg hTZ hq2 _)
      (mul_nonneg (margV_nonneg hq1 v) (margZ_nonneg hTZ hq1 z))
      (mul_nonneg (margV_nonneg hq2 v) (margZ_nonneg hTZ hq2 z))
      (h0_imp q1 hq1) (h0_imp q2 hq2) ht0 ht1
    rw [← hmVZ (v, z), hbt] at hkl
    exact hkl
  -- 4. Combine all terms!
  have hlin : ∑ x : Fin m, margX qt x * a x =
      t * (∑ x : Fin m, margX q1 x * a x) + (1 - t) * (∑ x : Fin m, margX q2 x * a x) := by
    simp only [hmX, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hcY' : 0 ≤ (β₁ + δ₁) - cY := sub_nonneg.mpr hcY
  have hcZ' : 0 ≤ (β₂ + δ₂) - cZ := sub_nonneg.mpr hcZ
  have h1 := mul_le_mul_of_nonneg_left hHY hcY'
  have h2 := mul_le_mul_of_nonneg_left hHZ hcZ'
  have h3 := mul_le_mul_of_nonneg_left hIUY hβ₁
  have h4 := mul_le_mul_of_nonneg_left hIVZ hβ₂
  change G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a qt ≤
    t * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q1 + (1 - t) * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q2
  simp only [G_gen, hmUV, hUV, hmUt, hmU1, hmVt, hmV1, hlin]
  rw [hmUt, hmU1] at h3
  rw [hmVt, hmV1] at h4
  linarith

/-- Finite weighted convexity of `G_gen` for mixtures preserving `margUV`. -/
lemma G_gen_convex_sum_fixed_UV {ι : Type*} [DecidableEq ι] {kU kV m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 0 ≤ β₁ + δ₁) (hβ₂ : 0 ≤ β₂ + δ₂) (hcY : cY ≤ β₁ + δ₁) (hcZ : cZ ≤ β₂ + δ₂)
    (a : Fin m → ℝ) (baseUV : Fin kU × Fin kV → ℝ)
    (s : Finset ι) (w : ι → ℝ) (qs : ι → Fin kU × Fin kV × Fin m → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hqs_pmf : ∀ i ∈ s, IsPmf (qs i)) (hqs_uv : ∀ i ∈ s, margUV (qs i) = baseUV) :
    G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => ∑ i ∈ s, w i * qs i z) ≤
      ∑ i ∈ s, w i * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (qs i) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hw_sum
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hw_sum
    have hwj_nn : 0 ≤ w j := hw_nn j (Finset.mem_insert_self j s)
    have hws_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw_nn i (Finset.mem_insert_of_mem hi)
    have hsum_s_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hws_nn
    rcases eq_or_lt_of_le hsum_s_nn with h0 | hpos
    · have hwj1 : w j = 1 := by linarith
      have hwi0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hws_nn).mp h0.symm
      have hfn : (fun z => ∑ i ∈ insert j s, w i * qs i z) = qs j := by
        ext z; rw [Finset.sum_insert hj, hwj1, one_mul,
          Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul], add_zero]
      rw [hfn, Finset.sum_insert hj, hwj1, one_mul,
        Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul], add_zero]
    · let S : ℝ := ∑ i ∈ s, w i
      let w' : ι → ℝ := fun i => w i / S
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hws_nn i hi) (le_of_lt hpos)
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]; exact div_self (ne_of_gt hpos)
      let q_rest : Fin kU × Fin kV × Fin m → ℝ := fun z => ∑ i ∈ s, w' i * qs i z
      have hq_rest_pmf : IsPmf q_rest := by
        refine ⟨fun z => Finset.sum_nonneg fun i hi =>
          mul_nonneg (hw'_nn i hi) ((hqs_pmf i (Finset.mem_insert_of_mem hi)).1 z), ?_⟩
        simp only [q_rest]
        rw [Finset.sum_comm]
        have h1 : ∀ i ∈ s, ∑ z, w' i * qs i z = w' i := fun i hi => by
          rw [← Finset.mul_sum, (hqs_pmf i (Finset.mem_insert_of_mem hi)).2, mul_one]
        rw [Finset.sum_congr rfl h1, hw'_sum]
      have hq_rest_uv : margUV q_rest = baseUV := by
        ext uv; simp only [margUV, q_rest]
        rw [Finset.sum_comm]
        have h1 : ∀ i ∈ s, ∑ x : Fin m, w' i * qs i (uv.1, uv.2, x) = w' i * baseUV uv := fun i hi => by
          rw [← Finset.mul_sum]
          have huv := congr_fun (hqs_uv i (Finset.mem_insert_of_mem hi)) uv
          simp only [margUV] at huv; rw [huv]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hw'_sum, one_mul]
      have h1wj : 1 - w j = S := by linarith
      have hwj_le1 : w j ≤ 1 := by linarith
      have hcomb : (fun z => ∑ i ∈ insert j s, w i * qs i z) =
          (fun z => w j * qs j z + (1 - w j) * q_rest z) := by
        ext z; rw [Finset.sum_insert hj, h1wj]
        congr 1; simp only [q_rest, Finset.mul_sum, w']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [hcomb]
      have hstep := G_gen_convex_fixed_UV TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ hβ₂ hcY hcZ a
        (qs j) q_rest (hqs_pmf j (Finset.mem_insert_self j s)) hq_rest_pmf
        ((hqs_uv j (Finset.mem_insert_self j s)).trans hq_rest_uv.symm) (w j) hwj_nn hwj_le1
      have hih := ih w' hw'_nn hw'_sum
        (fun i hi => hqs_pmf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hqs_uv i (Finset.mem_insert_of_mem hi))
      have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt hpos)
      have hrhs : S * (∑ i ∈ s, w' i * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (qs i)) =
          ∑ i ∈ s, w i * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (qs i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [w']; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [hrhs] at hmul
      rw [Finset.sum_insert hj]
      rw [h1wj] at hstep
      change G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => w j * qs j z + (1 - w j) * q_rest z) ≤ _
      rw [h1wj]
      linarith [hstep, hmul]

/-- One-pair deterministic replacement for arbitrary `m ≥ 1`. -/
lemma G_gen_det_step {kU kV m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 0 ≤ β₁ + δ₁) (hβ₂ : 0 ≤ β₂ + δ₂) (hcY : cY ≤ β₁ + δ₁) (hcZ : cZ ≤ β₂ + δ₂)
    (a : Fin m → ℝ) (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (u0 : Fin kU) (v0 : Fin kV) :
    ∃ x0 : Fin m,
      let q' : Fin kU × Fin kV × Fin m → ℝ := fun z =>
        if z.1 = u0 ∧ z.2.1 = v0 then (if z.2.2 = x0 then margUV q (u0, v0) else 0) else q z
      IsPmf q' ∧ margUV q' = margUV q ∧
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  let x_def : Fin m := ⟨0, hm⟩
  let rep : Fin m → (Fin kU × Fin kV × Fin m → ℝ) := fun x0 z =>
    if z.1 = u0 ∧ z.2.1 = v0 then (if z.2.2 = x0 then margUV q (u0, v0) else 0) else q z
  have hrep_mUV : ∀ x0, margUV (rep x0) = margUV q := by
    intro x0; ext uv
    by_cases h : uv.1 = u0 ∧ uv.2 = v0
    · rcases h with ⟨rfl, rfl⟩; simp [margUV, rep]
    · simp [margUV, rep, h]
  have hrep_pmf : ∀ x0, IsPmf (rep x0) := by
    intro x0
    refine ⟨fun z => ?_, ?_⟩
    · dsimp [rep]; split_ifs
      · exact margUV_nonneg hq (u0, v0)
      · exact le_refl 0
      · exact hq.1 z
    · have hsum : ∀ p : Fin kU × Fin kV × Fin m → ℝ,
          ∑ z, p z = ∑ uv : Fin kU × Fin kV, margUV p uv := fun p => by
        simp only [margUV, Fintype.sum_prod_type]
      rw [hsum (rep x0), hrep_mUV x0, ← hsum q, hq.2]
  rcases eq_or_lt_of_le (margUV_nonneg hq (u0, v0)) with hm0 | hmpos
  · refine ⟨x_def, hrep_pmf x_def, hrep_mUV x_def, ?_⟩
    have hq_eq : rep x_def = q := by
      ext ⟨u, v, x⟩; dsimp [rep]; split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩
        have hx0 : q (u, v, x) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq.1 (u, v, x')).mp hm0.symm x (Finset.mem_univ x)
        rw [← hm0, hx0]
      · rcases h1 with ⟨rfl, rfl⟩
        have hx0 : q (u, v, x) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq.1 (u, v, x')).mp hm0.symm x (Finset.mem_univ x)
        exact hx0.symm
      · rfl
    change G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (rep x_def)
    rw [hq_eq]
  · let w : Fin m → ℝ := fun x => q (u0, v0, x) / margUV q (u0, v0)
    have hw_nn : ∀ x ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w x := fun x _ =>
      div_nonneg (hq.1 (u0, v0, x)) (le_of_lt hmpos)
    have hw_sum : ∑ x : Fin m, w x = 1 := by
      simp only [w, ← Finset.sum_div]; exact div_self (ne_of_gt hmpos)
    have hcomb : q = fun z => ∑ x : Fin m, w x * rep x z := by
      ext ⟨u, v, x⟩
      by_cases h : u = u0 ∧ v = v0
      · rcases h with ⟨rfl, rfl⟩
        simp only [rep, and_self, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, w]
        exact (div_mul_cancel₀ (q (u, v, x)) (ne_of_gt hmpos)).symm
      · simp only [rep, h, ↓reduceIte, ← Finset.sum_mul, hw_sum, one_mul]
    have hconv := G_gen_convex_sum_fixed_UV TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ hβ₂ hcY hcZ a
      (margUV q) Finset.univ w rep hw_nn hw_sum (fun x _ => hrep_pmf x) (fun x _ => hrep_mUV x)
    rw [← hcomb] at hconv
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun x => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (rep x)) ⟨x_def, Finset.mem_univ x_def⟩ with
      ⟨x0, _, hx0⟩
    refine ⟨x0, hrep_pmf x0, hrep_mUV x0, ?_⟩
    have hbound : ∑ x : Fin m, w x * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (rep x) ≤
        (∑ x : Fin m, w x) * G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (rep x0) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx0 x (Finset.mem_univ x))
        (hw_nn x (Finset.mem_univ x))
    rw [hw_sum, one_mul] at hbound
    exact hconv.trans hbound

/-- Determinism `X = f(U, V)` for arbitrary `m ≥ 1`. -/
lemma G_gen_deterministic_reduction {kU kV m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 0 ≤ β₁ + δ₁) (hβ₂ : 0 ≤ β₂ + δ₂) (hcY : cY ≤ β₁ + δ₁) (hcZ : cZ ≤ β₂ + δ₂)
    (a : Fin m → ℝ) (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    ∃ f : Fin kU × Fin kV → Fin m,
      let q' : Fin kU × Fin kV × Fin m → ℝ := fun z =>
        if z.2.2 = f (z.1, z.2.1) then margUV q (z.1, z.2.1) else 0
      IsPmf q' ∧ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  suffices h : ∀ S : Finset (Fin kU × Fin kV),
      ∃ (q' : Fin kU × Fin kV × Fin m → ℝ) (f : Fin kU × Fin kV → Fin m),
        IsPmf q' ∧ margUV q' = margUV q ∧
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' ∧
        ∀ uv ∈ S, ∀ x, q' (uv.1, uv.2, x) = if x = f uv then margUV q uv else 0 by
    rcases h Finset.univ with ⟨q', f, hq', _, hle, hdet⟩
    have hq'_eq : q' = fun z => if z.2.2 = f (z.1, z.2.1) then margUV q (z.1, z.2.1) else 0 := by
      ext ⟨u, v, x⟩; exact hdet (u, v) (Finset.mem_univ (u, v)) x
    refine ⟨f, ?_, ?_⟩
    · simpa only [← hq'_eq] using hq'
    · simpa only [← hq'_eq] using hle
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨q, fun _ => ⟨0, hm⟩, hq, rfl, le_refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert uv0 S hnot ih =>
    rcases ih with ⟨q1, f1, hq1, hm1, hle1, hdet1⟩
    rcases G_gen_det_step hm TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ hβ₂ hcY hcZ a q1 hq1 uv0.1 uv0.2 with
      ⟨x0, hq2, hm2, hle2⟩
    let q2 : Fin kU × Fin kV × Fin m → ℝ := fun z =>
      if z.1 = uv0.1 ∧ z.2.1 = uv0.2 then (if z.2.2 = x0 then margUV q1 (uv0.1, uv0.2) else 0) else q1 z
    let f2 : Fin kU × Fin kV → Fin m := fun uv => if uv = uv0 then x0 else f1 uv
    refine ⟨q2, f2, hq2, hm2.trans hm1, hle1.trans hle2, ?_⟩
    intro uv huv x
    rcases Finset.mem_insert.mp huv with rfl | hS
    · simp [q2, f2, hm1]
    · have hne : uv ≠ uv0 := fun h => hnot (h ▸ hS)
      have hne' : ¬ (uv.1 = uv0.1 ∧ uv.2 = uv0.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp only [q2, f2, hne', hne, ↓reduceIte]
      exact hdet1 uv hS x

/-! ### 5. Dropping Zero Marginals & Exact Finite-Displacement Perturbation -/

def dropU {kU kV m : ℕ} (q : Fin (kU + 1) × Fin kV × Fin m → ℝ) (u0 : Fin (kU + 1)) :
    Fin kU × Fin kV × Fin m → ℝ :=
  fun z => q (u0.succAbove z.1, z.2.1, z.2.2)

lemma dropU_preserves {kU kV m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ)
    (q : Fin (kU + 1) × Fin kV × Fin m → ℝ) (hq : IsPmf q) (u0 : Fin (kU + 1))
    (h0 : margU q u0 = 0) :
    IsPmf (dropU q u0) ∧
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (dropU q u0) = G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q := by
  have hq0 : ∀ v x, q (u0, v, x) = 0 := by
    have hv : ∀ v ∈ (Finset.univ : Finset (Fin kV)), ∑ x : Fin m, q (u0, v, x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => Finset.sum_nonneg fun x _ => hq.1 (u0, v, x)).mp h0
    intro v x
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq.1 (u0, v, x')).mp
      (hv v (Finset.mem_univ v)) x (Finset.mem_univ x)
  have hsum_drop : ∀ (f : Fin (kU + 1) → ℝ), f u0 = 0 →
      ∑ u : Fin kU, f (u0.succAbove u) = ∑ u : Fin (kU + 1), f u := fun f hf0 => by
    have h := Fin.sum_univ_succAbove f u0; linarith
  have hpmf : IsPmf (dropU q u0) := by
    refine ⟨fun z => hq.1 _, ?_⟩
    simp only [dropU, Fintype.sum_prod_type]
    rw [hsum_drop (fun u => ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x)) h0]
    simpa [Fintype.sum_prod_type] using hq.2
  have hmX : margX (dropU q u0) = margX q := by
    ext x; simp only [margX, dropU]
    exact hsum_drop (fun u => ∑ v : Fin kV, q (u, v, x)) (Finset.sum_eq_zero fun v _ => hq0 v x)
  have hmY : margY TY (dropU q u0) = margY TY q := by ext y; simp [margY, hmX]
  have hmZ : margZ TZ (dropU q u0) = margZ TZ q := by ext z; simp [margZ, hmX]
  have hmV : margV (dropU q u0) = margV q := by
    ext v; simp only [margV, dropU]
    exact hsum_drop (fun u => ∑ x : Fin m, q (u, v, x)) (Finset.sum_eq_zero fun x _ => hq0 v x)
  have hmVZ : margVZ TZ (dropU q u0) = margVZ TZ q := by
    ext ⟨v, z⟩; simp only [margVZ, dropU]
    exact hsum_drop (fun u => ∑ x : Fin m, q (u, v, x) * TZ x z)
      (Finset.sum_eq_zero fun x _ => by simp [hq0 v x])
  have hmU : entN (margU (dropU q u0)) = entN (margU q) := by
    simp only [entN, margU, dropU]
    exact hsum_drop (fun u => Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (u, v, x)))
      (by simp [show (∑ v : Fin kV, ∑ x : Fin m, q (u0, v, x)) = 0 from h0])
  have hmUV : entN (margUV (dropU q u0)) = entN (margUV q) := by
    simp only [entN, Fintype.sum_prod_type, margUV, dropU]
    exact hsum_drop (fun u => ∑ v : Fin kV, Real.negMulLog (∑ x : Fin m, q (u, v, x)))
      (Finset.sum_eq_zero fun v _ => by simp [hq0 v])
  have hmUY : entN (margUY TY (dropU q u0)) = entN (margUY TY q) := by
    simp only [entN, Fintype.sum_prod_type, margUY, dropU]
    exact hsum_drop (fun u => ∑ y : Fin kY, Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TY x y))
      (Finset.sum_eq_zero fun y _ => by
        have : ∑ v : Fin kV, ∑ x : Fin m, q (u0, v, x) * TY x y = 0 :=
          Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x _ => by simp [hq0 v x]
        rw [this, Real.negMulLog_zero])
  exact ⟨hpmf, by simp only [G_gen, hmX, hmY, hmZ, hmV, hmVZ, hmU, hmUV, hmUY]⟩

/-- Zero-safe conditional expectations of `φ(U)` given `Y`, `Z`, `V`, and `(V, Z)`. -/
noncomputable def condPhiY {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (φ : Fin kU → ℝ) (y : Fin kY) : ℝ :=
  if margY TY q y = 0 then 0 else (∑ u : Fin kU, margUY TY q (u, y) * φ u) / margY TY q y

noncomputable def condPhiZ {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (φ : Fin kU → ℝ) (z : Fin kZ) : ℝ :=
  if margZ TZ q z = 0 then 0 else (∑ u : Fin kU, margUY TZ q (u, z) * φ u) / margZ TZ q z

noncomputable def condPhiV {kU kV m : ℕ}
    (q : Fin kU × Fin kV × Fin m → ℝ) (φ : Fin kU → ℝ) (v : Fin kV) : ℝ :=
  if margV q v = 0 then 0 else (∑ u : Fin kU, margUV q (u, v) * φ u) / margV q v

noncomputable def condPhiVZ {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (φ : Fin kU → ℝ) (vz : Fin kV × Fin kZ) : ℝ :=
  if margVZ TZ q vz = 0 then 0
  else (∑ u : Fin kU, (∑ x : Fin m, q (u, vz.1, x) * TZ x vz.2) * φ u) / margVZ TZ q vz

/-- First-order directional derivative of `G_gen` along `q_ε(u, v, x) = q(u, v, x) * (1 + ε * φ u)`. -/
noncomputable def dG_gen_U {kU kV m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (φ : Fin kU → ℝ) : ℝ :=
  cY * (∑ y : Fin kY, (margY TY q y * condPhiY TY q φ y) * (-Real.log (margY TY q y))) +
  cZ * (∑ z : Fin kZ, (margZ TZ q z * condPhiZ TZ q φ z) * (-Real.log (margZ TZ q z))) +
  (∑ uv : Fin kU × Fin kV, (margUV q uv * φ uv.1) * (-Real.log (margUV q uv))) +
  δ₁ * (∑ u : Fin kU, (margU q u * φ u) * (-Real.log (margU q u))) +
  δ₂ * (∑ v : Fin kV, (margV q v * condPhiV q φ v) * (-Real.log (margV q v))) -
  (β₁ + δ₁) * (∑ uy : Fin kU × Fin kY, (margUY TY q uy * φ uy.1) * (-Real.log (margUY TY q uy))) -
  (β₂ + δ₂) * (∑ vz : Fin kV × Fin kZ, (margVZ TZ q vz * condPhiVZ TZ q φ vz) * (-Real.log (margVZ TZ q vz))) +
  ∑ x : Fin m, (∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u) * a x

lemma margY_perturb_U {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) (φ : Fin kU → ℝ) (ε : ℝ) (y : Fin kY) :
    margY TY (fun z => q z * (1 + ε * φ z.1)) y =
      margY TY q y * (1 + ε * condPhiY TY q φ y) := by
  by_cases h0 : margY TY q y = 0
  · rw [h0, zero_mul]
    simp only [margY, margX, Finset.sum_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    have hq0 := q_mul_TY_eq_zero_of_margY_zero hTY hq h0 u v x
    calc q (u, v, x) * (1 + ε * φ u) * TY x y = (q (u, v, x) * TY x y) * (1 + ε * φ u) := by ring
      _ = 0 := by rw [hq0, zero_mul]
  · simp only [condPhiY, h0, ↓reduceIte]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (margY TY q y) ε, mul_assoc,
      mul_div_cancel₀ _ h0, Finset.mul_sum]
    have h1 : margY TY (fun z => q z * (1 + ε * φ z.1)) y =
        ∑ u : Fin kU, margUY TY q (u, y) * (1 + ε * φ u) := by
      rw [← sum_margUY_u TY]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [margUY, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring
    rw [h1, ← sum_margUY_u TY q y]
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ => by ring

lemma margZ_perturb_U {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) (φ : Fin kU → ℝ) (ε : ℝ) (z : Fin kZ) :
    margZ TZ (fun w => q w * (1 + ε * φ w.1)) z =
      margZ TZ q z * (1 + ε * condPhiZ TZ q φ z) :=
  margY_perturb_U TZ hTZ q hq φ ε z

lemma margV_perturb_U {kU kV m : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin kU → ℝ) (ε : ℝ) (v : Fin kV) :
    margV (fun w => q w * (1 + ε * φ w.1)) v = margV q v * (1 + ε * condPhiV q φ v) := by
  by_cases h0 : margV q v = 0
  · rw [h0, zero_mul]
    exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => by
      simp [q_eq_zero_of_margV_zero hq h0 u x]
  · simp only [condPhiV, h0, ↓reduceIte]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (margV q v) ε, mul_assoc,
      mul_div_cancel₀ _ h0, Finset.mul_sum]
    simp only [margV, margUV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring

lemma margVZ_perturb_U {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) (φ : Fin kU → ℝ) (ε : ℝ)
    (vz : Fin kV × Fin kZ) :
    margVZ TZ (fun w => q w * (1 + ε * φ w.1)) vz =
      margVZ TZ q vz * (1 + ε * condPhiVZ TZ q φ vz) := by
  rcases vz with ⟨v, z⟩
  by_cases h0 : margVZ TZ q (v, z) = 0
  · rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun x _ => ?_
    have hq0 := q_mul_TZ_eq_zero_of_margVZ_zero hTZ hq h0 u x
    calc q (u, v, x) * (1 + ε * φ u) * TZ x z = (q (u, v, x) * TZ x z) * (1 + ε * φ u) := by ring
      _ = 0 := by rw [hq0, zero_mul]
  · simp only [condPhiVZ, h0, ↓reduceIte]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (margVZ TZ q (v, z)) ε, mul_assoc,
      mul_div_cancel₀ _ h0, Finset.mul_sum]
    simp only [margVZ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring

/-- Master exact finite-displacement perturbation identity for `G_gen`. -/
lemma G_gen_perturb_U {kU kV m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin kU → ℝ) (hφ_zero : ∑ u : Fin kU, margU q u * φ u = 0)
    (ε : ℝ) (hε : ∀ u : Fin kU, 0 ≤ 1 + ε * φ u) :
    let qε : Fin kU × Fin kV × Fin m → ℝ := fun z => q z * (1 + ε * φ z.1)
    IsPmf qε ∧
    G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a qε =
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q + ε * dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ +
      (β₁ - 1) * (∑ u : Fin kU, margU q u * rFun (ε * φ u)) +
      β₂ * (∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * rFun (ε * condPhiVZ TZ q φ vz)) +
      δ₂ * ((∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * rFun (ε * condPhiVZ TZ q φ vz)) -
            (∑ v : Fin kV, margV q v * rFun (ε * condPhiV q φ v))) -
      cY * (∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y)) -
      cZ * (∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z)) := by
  intro qε
  have hpmf : IsPmf qε := by
    refine ⟨fun z => mul_nonneg (hq.1 z) (hε z.1), ?_⟩
    have h1 : ∑ z : Fin kU × Fin kV × Fin m, qε z =
        (∑ z, q z) + ε * (∑ u : Fin kU, margU q u * φ u) := by
      simp only [qε, mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      simp only [Fintype.sum_prod_type, margU, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hq.2, hφ_zero, mul_zero, add_zero]
  have hmU : ∀ u, margU qε u = margU q u * (1 + ε * φ u) := fun u => by
    simp only [margU, qε, Finset.sum_mul]
  have hmUV : ∀ uv, margUV qε uv = margUV q uv * (1 + ε * φ uv.1) := fun uv => by
    simp only [margUV, qε, Finset.sum_mul]
  have hmUY : ∀ uy, margUY TY qε uy = margUY TY q uy * (1 + ε * φ uy.1) := fun uy => by
    simp only [margUY, qε, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring
  have hmY := margY_perturb_U TY hTY q hq φ ε
  have hmZ := margZ_perturb_U TZ hTZ q hq φ ε
  have hmV := margV_perturb_U q hq φ ε
  have hmVZ := margVZ_perturb_U TZ hTZ q hq φ ε
  -- Nonnegativity of `1 + ε * condPhi*`
  have h1Y : ∀ y, 0 ≤ 1 + ε * condPhiY TY q φ y := fun y => by
    by_cases h0 : margY TY q y = 0
    · simp [condPhiY, h0]
    · have hpos := lt_of_le_of_ne (margY_nonneg hTY hq y) (Ne.symm h0)
      have hnn := margY_nonneg hTY hpmf y; rw [hmY y] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  have h1Z : ∀ z, 0 ≤ 1 + ε * condPhiZ TZ q φ z := fun z => by
    by_cases h0 : margZ TZ q z = 0
    · simp [condPhiZ, h0]
    · have hpos := lt_of_le_of_ne (margZ_nonneg hTZ hq z) (Ne.symm h0)
      have hnn := margZ_nonneg hTZ hpmf z; rw [hmZ z] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  have h1V : ∀ v, 0 ≤ 1 + ε * condPhiV q φ v := fun v => by
    by_cases h0 : margV q v = 0
    · simp [condPhiV, h0]
    · have hpos := lt_of_le_of_ne (margV_nonneg hq v) (Ne.symm h0)
      have hnn := margV_nonneg hpmf v; rw [hmV v] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  have h1VZ : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q φ vz := fun vz => by
    by_cases h0 : margVZ TZ q vz = 0
    · simp [condPhiVZ, h0]
    · have hpos := lt_of_le_of_ne (margVZ_nonneg hTZ hq vz) (Ne.symm h0)
      have hnn := margVZ_nonneg hTZ hpmf vz; rw [hmVZ vz] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  -- Zero-mean conditions for `entN_perturb`
  have hzU : ∑ u : Fin kU, margU q u * (ε * φ u) = 0 := by
    have : ∑ u : Fin kU, margU q u * (ε * φ u) = ε * ∑ u : Fin kU, margU q u * φ u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, hφ_zero, mul_zero]
  have hzUV : ∑ uv : Fin kU × Fin kV, margUV q uv * (ε * φ uv.1) = 0 := by
    have : ∑ uv : Fin kU × Fin kV, margUV q uv * (ε * φ uv.1) = ∑ u : Fin kU, margU q u * (ε * φ u) := by
      simp only [Fintype.sum_prod_type, margUV, margU, Finset.sum_mul]
    rw [this, hzU]
  have hzUY : ∑ uy : Fin kU × Fin kY, margUY TY q uy * (ε * φ uy.1) = 0 := by
    have : ∑ uy : Fin kU × Fin kY, margUY TY q uy * (ε * φ uy.1) = ∑ u : Fin kU, margU q u * (ε * φ u) := by
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul, sum_margUY_y hTY q]
    rw [this, hzU]
  have hzUZ : ∑ uz : Fin kU × Fin kZ, margUY TZ q uz * (ε * φ uz.1) = 0 := by
    have : ∑ uz : Fin kU × Fin kZ, margUY TZ q uz * (ε * φ uz.1) = ∑ u : Fin kU, margU q u * (ε * φ u) := by
      simp only [Fintype.sum_prod_type, ← Finset.sum_mul, sum_margUY_y hTZ q]
    rw [this, hzU]
  have hzY : ∑ y : Fin kY, margY TY q y * (ε * condPhiY TY q φ y) = 0 := by
    have hterm : ∀ y, margY TY q y * (ε * condPhiY TY q φ y) = ∑ u : Fin kU, margUY TY q (u, y) * (ε * φ u) := by
      intro y; by_cases h0 : margY TY q y = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          have : margUY TY q (u, y) = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x _ =>
            q_mul_TY_eq_zero_of_margY_zero hTY hq h0 u v x
          simp [this]).symm
      · simp only [condPhiY, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margY TY q y) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hzUY
  have hzZ : ∑ z : Fin kZ, margZ TZ q z * (ε * condPhiZ TZ q φ z) = 0 := by
    have hterm : ∀ z, margZ TZ q z * (ε * condPhiZ TZ q φ z) = ∑ u : Fin kU, margUY TZ q (u, z) * (ε * φ u) := by
      intro z; by_cases h0 : margZ TZ q z = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          have : margUY TZ q (u, z) = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun x _ =>
            q_mul_TY_eq_zero_of_margY_zero hTZ hq h0 u v x
          simp [this]).symm
      · simp only [condPhiZ, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margZ TZ q z) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hzUZ
  have hzV : ∑ v : Fin kV, margV q v * (ε * condPhiV q φ v) = 0 := by
    have hterm : ∀ v, margV q v * (ε * condPhiV q φ v) = ∑ u : Fin kU, margUV q (u, v) * (ε * φ u) := by
      intro v; by_cases h0 : margV q v = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          have : margUV q (u, v) = 0 := Finset.sum_eq_zero fun x _ => q_eq_zero_of_margV_zero hq h0 u x
          simp [this]).symm
      · simp only [condPhiV, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margV q v) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hzUV
  have hzVZ : ∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * (ε * condPhiVZ TZ q φ vz) = 0 := by
    have hterm : ∀ vz : Fin kV × Fin kZ, margVZ TZ q vz * (ε * condPhiVZ TZ q φ vz) =
        ∑ u : Fin kU, (∑ x : Fin m, q (u, vz.1, x) * TZ x vz.2) * (ε * φ u) := by
      intro ⟨v, z⟩; by_cases h0 : margVZ TZ q (v, z) = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          have : ∑ x : Fin m, q (u, v, x) * TZ x z = 0 :=
            Finset.sum_eq_zero fun x _ => q_mul_TZ_eq_zero_of_margVZ_zero hTZ hq h0 u x
          simp [this]).symm
      · simp only [condPhiVZ, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margVZ TZ q (v, z)) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm, Fintype.sum_prod_type]
    calc
      ∑ v : Fin kV, ∑ z : Fin kZ, ∑ u : Fin kU, (∑ x : Fin m, q (u, v, x) * TZ x z) * (ε * φ u)
          = ∑ v : Fin kV, ∑ u : Fin kU, ∑ z : Fin kZ, (∑ x : Fin m, q (u, v, x) * TZ x z) * (ε * φ u) :=
            Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ u : Fin kU, ∑ v : Fin kV, ∑ z : Fin kZ, (∑ x : Fin m, q (u, v, x) * TZ x z) * (ε * φ u) :=
            Finset.sum_comm
      _ = ∑ u : Fin kU, ∑ z : Fin kZ, margUY TZ q (u, z) * (ε * φ u) := by
            refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => by simp only [margUY, Finset.sum_mul]
      _ = 0 := by simpa [Fintype.sum_prod_type] using hzUZ
  -- Apply `entN_perturb` to all 7 entropies
  have hEY := entN_perturb (margY TY q) (fun y => ε * condPhiY TY q φ y) (margY_nonneg hTY hq) h1Y hzY
  have hEZ := entN_perturb (margZ TZ q) (fun z => ε * condPhiZ TZ q φ z) (margZ_nonneg hTZ hq) h1Z hzZ
  have hEU := entN_perturb (margU q) (fun u => ε * φ u) (margU_nonneg hq) hε hzU
  have hEV := entN_perturb (margV q) (fun v => ε * condPhiV q φ v) (margV_nonneg hq) h1V hzV
  have hEUV := entN_perturb (margUV q) (fun uv => ε * φ uv.1) (margUV_nonneg hq) (fun uv => hε uv.1) hzUV
  have hEUY := entN_perturb (margUY TY q) (fun uy => ε * φ uy.1) (margUY_nonneg hTY hq) (fun uy => hε uy.1) hzUY
  have hEVZ := entN_perturb (margVZ TZ q) (fun vz => ε * condPhiVZ TZ q φ vz) (margVZ_nonneg hTZ hq) h1VZ hzVZ
  -- Collapse `rFun (ε * φ u)` sums in `H(U, V)` and `H(U, Y)` to `margU`
  have hrUV : ∑ uv : Fin kU × Fin kV, margUV q uv * rFun (ε * φ uv.1) =
      ∑ u : Fin kU, margU q u * rFun (ε * φ u) := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul]; rfl
  have hrUY : ∑ uy : Fin kU × Fin kY, margUY TY q uy * rFun (ε * φ uy.1) =
      ∑ u : Fin kU, margU q u * rFun (ε * φ u) := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, sum_margUY_y hTY q]
  have hlin : ∑ x : Fin m, margX qε x * a x =
      (∑ x : Fin m, margX q x * a x) + ε * ∑ x : Fin m, (∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u) * a x := by
    simp only [margX, qε, mul_add, mul_one, Finset.sum_add_distrib, add_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hpull : ∀ {ι : Type} [Fintype ι] (p g : ι → ℝ),
      ∑ i : ι, p i * (ε * g i) * -Real.log (p i) = ε * ∑ i : ι, (p i * g i) * -Real.log (p i) := by
    intro ι _ p g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hpmf, ?_⟩
  have hEY' : entN (margY TY qε) = entN (fun y => margY TY q y * (1 + ε * condPhiY TY q φ y)) := by
    congr 1; exact funext hmY
  have hEZ' : entN (margZ TZ qε) = entN (fun z => margZ TZ q z * (1 + ε * condPhiZ TZ q φ z)) := by
    congr 1; exact funext hmZ
  have hEU' : entN (margU qε) = entN (fun u => margU q u * (1 + ε * φ u)) := by
    congr 1; exact funext hmU
  have hEV' : entN (margV qε) = entN (fun v => margV q v * (1 + ε * condPhiV q φ v)) := by
    congr 1; exact funext hmV
  have hEUV' : entN (margUV qε) = entN (fun uv => margUV q uv * (1 + ε * φ uv.1)) := by
    congr 1; exact funext hmUV
  have hEUY' : entN (margUY TY qε) = entN (fun uy => margUY TY q uy * (1 + ε * φ uy.1)) := by
    congr 1; exact funext hmUY
  have hEVZ' : entN (margVZ TZ qε) = entN (fun vz => margVZ TZ q vz * (1 + ε * condPhiVZ TZ q φ vz)) := by
    congr 1; exact funext hmVZ
  have hpullY : ∑ i : Fin kY, margY TY q i * (ε * condPhiY TY q φ i) * -Real.log (margY TY q i) =
      ε * ∑ i : Fin kY, (margY TY q i * condPhiY TY q φ i) * -Real.log (margY TY q i) :=
    hpull (margY TY q) (condPhiY TY q φ)
  have hpullZ : ∑ i : Fin kZ, margZ TZ q i * (ε * condPhiZ TZ q φ i) * -Real.log (margZ TZ q i) =
      ε * ∑ i : Fin kZ, (margZ TZ q i * condPhiZ TZ q φ i) * -Real.log (margZ TZ q i) :=
    hpull (margZ TZ q) (condPhiZ TZ q φ)
  have hpullU : ∑ i : Fin kU, margU q i * (ε * φ i) * -Real.log (margU q i) =
      ε * ∑ i : Fin kU, (margU q i * φ i) * -Real.log (margU q i) :=
    hpull (margU q) φ
  have hpullV : ∑ i : Fin kV, margV q i * (ε * condPhiV q φ i) * -Real.log (margV q i) =
      ε * ∑ i : Fin kV, (margV q i * condPhiV q φ i) * -Real.log (margV q i) :=
    hpull (margV q) (condPhiV q φ)
  have hpullUV : ∑ i : Fin kU × Fin kV, margUV q i * (ε * φ i.1) * -Real.log (margUV q i) =
      ε * ∑ i : Fin kU × Fin kV, (margUV q i * φ i.1) * -Real.log (margUV q i) :=
    hpull (margUV q) (fun uv => φ uv.1)
  have hpullUY : ∑ i : Fin kU × Fin kY, margUY TY q i * (ε * φ i.1) * -Real.log (margUY TY q i) =
      ε * ∑ i : Fin kU × Fin kY, (margUY TY q i * φ i.1) * -Real.log (margUY TY q i) :=
    hpull (margUY TY q) (fun uy => φ uy.1)
  have hpullVZ : ∑ i : Fin kV × Fin kZ, margVZ TZ q i * (ε * condPhiVZ TZ q φ i) * -Real.log (margVZ TZ q i) =
      ε * ∑ i : Fin kV × Fin kZ, (margVZ TZ q i * condPhiVZ TZ q φ i) * -Real.log (margVZ TZ q i) :=
    hpull (margVZ TZ q) (condPhiVZ TZ q φ)
  rw [G_gen, hEY', hEZ', hEU', hEV', hEUV', hEUY', hEVZ', hEY, hEZ, hEU, hEV, hEUV, hEUY, hEVZ,
    hpullY, hpullZ, hpullU, hpullV, hpullUV, hpullUY, hpullVZ, hrUV, hrUY, hlin]
  simp only [G_gen, dG_gen_U]; ring

/-! ### 6. Jensen / Data-Processing Inequalities on `rFun` -/

/-- Data-processing inequality for KL remainder: `(V, Z) → Z`. -/
lemma jensen_rFun_VZ {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin kU → ℝ) (ε : ℝ) (h1VZ : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q φ vz) :
    ∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z) ≤
      ∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * rFun (ε * condPhiVZ TZ q φ vz) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rcases eq_or_lt_of_le (margZ_nonneg hTZ hq z) with h0 | hZ_pos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (margVZ_nonneg hTZ hq (v, z))
      (rFun_nonneg (by linarith [h1VZ (v, z)]))
  · have hVZ_sum := sum_margVZ_v TZ q z
    let w : Fin kV → ℝ := fun v => margVZ TZ q (v, z) / margZ TZ q z
    have hw_nn : ∀ v ∈ (Finset.univ : Finset (Fin kV)), 0 ≤ w v := fun v _ =>
      div_nonneg (margVZ_nonneg hTZ hq (v, z)) (le_of_lt hZ_pos)
    have hw_sum : ∑ v : Fin kV, w v = 1 := by
      simp only [w, ← Finset.sum_div, hVZ_sum, div_self (ne_of_gt hZ_pos)]
    have hmem : ∀ v ∈ (Finset.univ : Finset (Fin kV)), ε * condPhiVZ TZ q φ (v, z) ∈ Set.Ici (-1 : ℝ) :=
      fun v _ => Set.mem_Ici.mpr (by linarith [h1VZ (v, z)])
    have hj := rFun_convexOn.map_sum_le hw_nn hw_sum hmem
    have havg : ∑ v : Fin kV, w v * (ε * condPhiVZ TZ q φ (v, z)) = ε * condPhiZ TZ q φ z := by
      have hnum : ∑ v : Fin kV, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z) =
          ∑ u : Fin kU, margUY TZ q (u, z) * φ u := by
        have hterm : ∀ v : Fin kV, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z) =
            ∑ u : Fin kU, (∑ x : Fin m, q (u, v, x) * TZ x z) * φ u := by
          intro v; by_cases h0 : margVZ TZ q (v, z) = 0
          · rw [h0, zero_mul]
            exact (Finset.sum_eq_zero fun u _ => by
              have : ∑ x : Fin m, q (u, v, x) * TZ x z = 0 :=
                Finset.sum_eq_zero fun x _ => q_mul_TZ_eq_zero_of_margVZ_zero hTZ hq h0 u x
              simp [this]).symm
          · simp only [condPhiVZ, h0, ↓reduceIte, mul_div_cancel₀ _ h0]
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp only [margUY, Finset.sum_mul]
      simp only [w, condPhiZ, ne_of_gt hZ_pos, ↓reduceIte]
      have : ∑ v : Fin kV, margVZ TZ q (v, z) / margZ TZ q z * (ε * condPhiVZ TZ q φ (v, z)) =
          ε * ((∑ v : Fin kV, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z)) / margZ TZ q z) := by
        rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [this, hnum]
    simp only [smul_eq_mul] at hj; rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hZ_pos)
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun v _ => ?_)
    dsimp [w]; field_simp [ne_of_gt hZ_pos]

/-- Data-processing inequality for KL remainder: `(V, Z) → V`. -/
lemma jensen_rFun_VZ_to_V {kU kV m kZ : ℕ} (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin kU → ℝ) (ε : ℝ) (h1VZ : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q φ vz) :
    ∑ v : Fin kV, margV q v * rFun (ε * condPhiV q φ v) ≤
      ∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * rFun (ε * condPhiVZ TZ q φ vz) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun v _ => ?_
  rcases eq_or_lt_of_le (margV_nonneg hq v) with h0 | hV_pos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (margVZ_nonneg hTZ hq (v, z))
      (rFun_nonneg (by linarith [h1VZ (v, z)]))
  · have hVZ_sum := sum_margVZ_z hTZ q v
    let w : Fin kZ → ℝ := fun z => margVZ TZ q (v, z) / margV q v
    have hw_nn : ∀ z ∈ (Finset.univ : Finset (Fin kZ)), 0 ≤ w z := fun z _ =>
      div_nonneg (margVZ_nonneg hTZ hq (v, z)) (le_of_lt hV_pos)
    have hw_sum : ∑ z : Fin kZ, w z = 1 := by
      simp only [w, ← Finset.sum_div, hVZ_sum, div_self (ne_of_gt hV_pos)]
    have hmem : ∀ z ∈ (Finset.univ : Finset (Fin kZ)), ε * condPhiVZ TZ q φ (v, z) ∈ Set.Ici (-1 : ℝ) :=
      fun z _ => Set.mem_Ici.mpr (by linarith [h1VZ (v, z)])
    have hj := rFun_convexOn.map_sum_le hw_nn hw_sum hmem
    have havg : ∑ z : Fin kZ, w z * (ε * condPhiVZ TZ q φ (v, z)) = ε * condPhiV q φ v := by
      have hnum : ∑ z : Fin kZ, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z) =
          ∑ u : Fin kU, margUV q (u, v) * φ u := by
        have hterm : ∀ z : Fin kZ, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z) =
            ∑ u : Fin kU, (∑ x : Fin m, q (u, v, x) * TZ x z) * φ u := by
          intro z; by_cases h0 : margVZ TZ q (v, z) = 0
          · rw [h0, zero_mul]
            exact (Finset.sum_eq_zero fun u _ => by
              have : ∑ x : Fin m, q (u, v, x) * TZ x z = 0 :=
                Finset.sum_eq_zero fun x _ => q_mul_TZ_eq_zero_of_margVZ_zero hTZ hq h0 u x
              simp [this]).symm
          · simp only [condPhiVZ, h0, ↓reduceIte, mul_div_cancel₀ _ h0]
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [← Finset.sum_mul, margUV]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hTZ.2 x, mul_one]
      simp only [w, condPhiV, ne_of_gt hV_pos, ↓reduceIte]
      have : ∑ z : Fin kZ, margVZ TZ q (v, z) / margV q v * (ε * condPhiVZ TZ q φ (v, z)) =
          ε * ((∑ z : Fin kZ, margVZ TZ q (v, z) * condPhiVZ TZ q φ (v, z)) / margV q v) := by
        rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [this, hnum]
    simp only [smul_eq_mul] at hj; rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hV_pos)
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
    dsimp [w]; field_simp [ne_of_gt hV_pos]

/-- Single-receiver channel linear operator `T : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ)`. -/
def receiverMap {m k : ℕ} (T : Fin m → Fin k → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun δ y := ∑ x : Fin m, δ x * T x y
  map_add' δ₁ δ₂ := by ext y; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c δ := by ext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Effective single-receiver rank `r_T = rank T ≤ m`. -/
noncomputable def receiverRank {m k : ℕ} (T : Fin m → Fin k → ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (receiverMap T))

lemma receiverRank_le_m {m k : ℕ} (T : Fin m → Fin k → ℝ) :
    receiverRank T ≤ m := by
  have h := LinearMap.finrank_range_le (receiverMap T)
  simpa only [receiverRank, Module.finrank_fin_fun] using h

/-- Combined channel linear operator `T = [TY | TZ] : (Fin m → ℝ) →ₗ[ℝ] (Fin kY ⊕ Fin kZ → ℝ)`. -/
def channelMap {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin kY ⊕ Fin kZ → ℝ) where
  toFun δ := fun s => match s with
    | Sum.inl y => ∑ x : Fin m, δ x * TY x y
    | Sum.inr z => ∑ x : Fin m, δ x * TZ x z
  map_add' δ₁ δ₂ := by
    ext s; cases s <;> simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c δ := by
    ext s; cases s <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- Effective channel rank `r = rank [TY | TZ] ≤ m`. -/
noncomputable def channelRank {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ) : ℕ :=
  Module.finrank ℝ (LinearMap.range (channelMap TY TZ))

lemma channelRank_le_m {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ) :
    channelRank TY TZ ≤ m := by
  have h := LinearMap.finrank_range_le (channelMap TY TZ)
  simpa only [channelRank, Module.finrank_fin_fun] using h

lemma channelRank_swap {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ) :
    channelRank TZ TY = channelRank TY TZ := by
  let e : (Fin kZ ⊕ Fin kY → ℝ) ≃ₗ[ℝ] (Fin kY ⊕ Fin kZ → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm (Fin kY) (Fin kZ))
  have hcomp : e.toLinearMap.comp (channelMap TZ TY) = channelMap TY TZ := by
    ext δ s; cases s <;> rfl
  dsimp [channelRank]
  rw [← hcomp, LinearMap.range_comp]
  exact (LinearEquiv.finrank_map_eq e (LinearMap.range (channelMap TZ TY))).symm

/-- Data-processing inequality for KL remainder: `U → Y` (since `q_ε^U` preserves `p(y | u)`). -/
lemma jensen_rFun_U_to_Y {kU kV m kY : ℕ} (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin kU → ℝ) (ε : ℝ) (hε : ∀ u : Fin kU, 0 ≤ 1 + ε * φ u) :
    ∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y) ≤
      ∑ u : Fin kU, margU q u * rFun (ε * φ u) := by
  have hrhs : ∑ u : Fin kU, margU q u * rFun (ε * φ u) =
      ∑ y : Fin kY, ∑ u : Fin kU, margUY TY q (u, y) * rFun (ε * φ u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, sum_margUY_y hTY q u]
  rw [hrhs]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_lt_of_le (margY_nonneg hTY hq y) with h0 | hY_pos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (margUY_nonneg hTY hq (u, y))
      (rFun_nonneg (by linarith [hε u]))
  · let w : Fin kU → ℝ := fun u => margUY TY q (u, y) / margY TY q y
    have hw_nn : ∀ u ∈ (Finset.univ : Finset (Fin kU)), 0 ≤ w u := fun u _ =>
      div_nonneg (margUY_nonneg hTY hq (u, y)) (le_of_lt hY_pos)
    have hw_sum : ∑ u : Fin kU, w u = 1 := by
      simp only [w, ← Finset.sum_div, sum_margUY_u TY q y, div_self (ne_of_gt hY_pos)]
    have hmem : ∀ u ∈ (Finset.univ : Finset (Fin kU)), ε * φ u ∈ Set.Ici (-1 : ℝ) :=
      fun u _ => Set.mem_Ici.mpr (by linarith [hε u])
    have hj := rFun_convexOn.map_sum_le hw_nn hw_sum hmem
    have havg : ∑ u : Fin kU, w u * (ε * φ u) = ε * condPhiY TY q φ y := by
      simp only [w, condPhiY, ne_of_gt hY_pos, ↓reduceIte]
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp only [smul_eq_mul] at hj; rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hY_pos)
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
    dsimp [w]; field_simp [ne_of_gt hY_pos]

/-! ### 7. Individual Receiver-Rank Reduction (`kU ≤ r_Y`, `kV ≤ r_Z`) and Zero-Calculus Stationarity -/

lemma G_gen_reduce_U_of_dep {kU kV m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (hβ₁ : 1 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hδ₂ : 0 ≤ δ₂) (hbcZ : cZ ≤ β₂) (a : Fin m → ℝ)
    (q : Fin (kU + 1) × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (φ : Fin (kU + 1) → ℝ) (hφ_ne : ∃ u, margU q u > 0 ∧ φ u ≠ 0)
    (hφ_Y : ∀ y : Fin kY, ∑ u : Fin (kU + 1), margUY TY q (u, y) * φ u = 0) :
    ∃ q' : Fin kU × Fin kV × Fin m → ℝ,
      IsPmf q' ∧ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  by_cases hzero : ∃ u0 : Fin (kU + 1), margU q u0 = 0
  · rcases hzero with ⟨u0, hu0⟩
    rcases dropU_preserves TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q hq u0 hu0 with ⟨hpmf', heq⟩
    exact ⟨dropU q u0, hpmf', le_of_eq heq.symm⟩
  push Not at hzero
  have hU_pos : ∀ u : Fin (kU + 1), 0 < margU q u := fun u =>
    lt_of_le_of_ne (margU_nonneg hq u) (Ne.symm (hzero u))
  have hφ_zero : ∑ u : Fin (kU + 1), margU q u * φ u = 0 := by
    have h1 : ∑ u : Fin (kU + 1), margU q u * φ u =
        ∑ y : Fin kY, ∑ u : Fin (kU + 1), margUY TY q (u, y) * φ u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul, sum_margUY_y hTY q u]
    rw [h1]; exact Finset.sum_eq_zero fun y _ => hφ_Y y
  have hneg : ∃ u : Fin (kU + 1), φ u < 0 := by
    by_contra h; push Not at h
    rcases hφ_ne with ⟨u1, hu1_pos, hφ1_ne⟩
    have hsum_pos : 0 < ∑ u : Fin (kU + 1), margU q u * φ u :=
      lt_of_lt_of_le (mul_pos hu1_pos (lt_of_le_of_ne (h u1) (Ne.symm hφ1_ne)))
        (Finset.single_le_sum (fun u _ => mul_nonneg (le_of_lt (hU_pos u)) (h u)) (Finset.mem_univ u1))
    linarith
  have hpos : ∃ u : Fin (kU + 1), 0 < φ u := by
    by_contra h; push Not at h
    rcases hφ_ne with ⟨u1, hu1_pos, hφ1_ne⟩
    have hsum_neg : ∑ u : Fin (kU + 1), margU q u * φ u < 0 := by
      have := Finset.single_le_sum (f := fun u => -(margU q u * φ u))
        (fun u _ => by nlinarith [hU_pos u, h u]) (Finset.mem_univ u1)
      simp only [Finset.sum_neg_distrib] at this
      nlinarith [mul_neg_of_pos_of_neg hu1_pos (lt_of_le_of_ne (h u1) hφ1_ne)]
    linarith
  have hstep : ∀ (ψ : Fin (kU + 1) → ℝ),
      (∑ u, margU q u * ψ u = 0) →
      (∀ y : Fin kY, ∑ u, margUY TY q (u, y) * ψ u = 0) →
      (∃ u, ψ u < 0) →
      0 ≤ dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ψ →
      ∃ q' : Fin kU × Fin kV × Fin m → ℝ,
        IsPmf q' ∧ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
    intro ψ hψ_zero hψ_Y hψ_neg hdG
    let Sneg : Finset (Fin (kU + 1)) := Finset.univ.filter (fun u => ψ u < 0)
    have hSne : Sneg.Nonempty := by
      rcases hψ_neg with ⟨u, hu⟩; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    rcases Finset.exists_min_image Sneg (fun u => -(ψ u)⁻¹) hSne with ⟨u0, hu0_mem, hu0_min⟩
    have hψ0_neg : ψ u0 < 0 := (Finset.mem_filter.mp hu0_mem).2
    let ε : ℝ := -(ψ u0)⁻¹
    have hε_pos : 0 < ε := neg_pos.mpr (inv_lt_zero.mpr hψ0_neg)
    have h1ε : ∀ u : Fin (kU + 1), 0 ≤ 1 + ε * ψ u := by
      intro u; by_cases hu : ψ u < 0
      · have hle := hu0_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hu)
        have hrhs : -(ψ u)⁻¹ * ψ u = -1 := by field_simp [ne_of_lt hu]
        linarith
      · push Not at hu; linarith [mul_nonneg (le_of_lt hε_pos) hu]
    have hhit0 : 1 + ε * ψ u0 = 0 := by dsimp [ε]; field_simp [ne_of_lt hψ0_neg]; ring
    rcases G_gen_perturb_U TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ a q hq ψ hψ_zero ε h1ε with
      ⟨hpmfε, hGε⟩
    have hcY : ∀ y, condPhiY TY q ψ y = 0 := by
      intro y; dsimp [condPhiY]; split_ifs with h0
      · rfl
      · rw [hψ_Y y, zero_div]
    have h1Z : ∀ z, 0 ≤ 1 + ε * condPhiZ TZ q ψ z := fun z => by
      by_cases h0 : margZ TZ q z = 0
      · simp [condPhiZ, h0]
      · have hpos' := lt_of_le_of_ne (margZ_nonneg hTZ hq z) (Ne.symm h0)
        have hnn := margZ_nonneg hTZ hpmfε z
        rw [margZ_perturb_U TZ hTZ q hq ψ ε z] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have h1VZ : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q ψ vz := fun vz => by
      by_cases h0 : margVZ TZ q vz = 0
      · simp [condPhiVZ, h0]
      · have hpos' := lt_of_le_of_ne (margVZ_nonneg hTZ hq vz) (Ne.symm h0)
        have hnn := margVZ_nonneg hTZ hpmfε vz
        rw [margVZ_perturb_U TZ hTZ q hq ψ ε vz] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have hrU_nn : 0 ≤ ∑ u : Fin (kU + 1), margU q u * rFun (ε * ψ u) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (margU_nonneg hq u) (rFun_nonneg (by linarith [h1ε u]))
    have hrZ_nn : 0 ≤ ∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q ψ z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (margZ_nonneg hTZ hq z) (rFun_nonneg (by linarith [h1Z z]))
    have hjZ := jensen_rFun_VZ TZ hTZ q hq ψ ε h1VZ
    have hjV := jensen_rFun_VZ_to_V TZ hTZ q hq ψ ε h1VZ
    have hGe_ge : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * ψ z.1)) := by
      rw [hGε]
      simp only [hcY, mul_zero, rFun_zero, Finset.sum_const_zero, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hjZ hβ₂
      nlinarith [mul_nonneg (le_of_lt hε_pos) hdG, mul_nonneg (sub_nonneg.mpr hβ₁) hrU_nn,
        mul_nonneg (sub_nonneg.mpr hbcZ) hrZ_nn, mul_nonneg hδ₂ (sub_nonneg.mpr hjV)]
    have hmU0 : margU (fun z => q z * (1 + ε * ψ z.1)) u0 = 0 := by
      simp only [margU, hhit0, mul_zero, Finset.sum_const_zero]
    rcases dropU_preserves TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * ψ z.1)) hpmfε u0 hmU0 with
      ⟨hpmf', heq'⟩
    exact ⟨dropU (fun z => q z * (1 + ε * ψ z.1)) u0, hpmf', hGe_ge.trans (le_of_eq heq'.symm)⟩
  by_cases hd : 0 ≤ dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ
  · exact hstep φ hφ_zero hφ_Y hneg hd
  · push Not at hd
    have hneg_zero : ∑ u : Fin (kU + 1), margU q u * (-φ u) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, hφ_zero, neg_zero]
    have hneg_Y : ∀ y : Fin kY, ∑ u : Fin (kU + 1), margUY TY q (u, y) * (-φ u) = 0 := fun y => by
      simp only [mul_neg, Finset.sum_neg_distrib, hφ_Y y, neg_zero]
    have hneg_neg : ∃ u, -φ u < 0 := by rcases hpos with ⟨u, hu⟩; exact ⟨u, neg_lt_zero.mpr hu⟩
    have hd_neg : 0 ≤ dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q (fun u => -φ u) := by
      have hlin : dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q (fun u => -φ u) =
          -dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ := by
        have hcY : ∀ y, condPhiY TY q (fun u => -φ u) y = -condPhiY TY q φ y := fun y => by
          dsimp [condPhiY]; split_ifs <;> simp [mul_neg, Finset.sum_neg_distrib, neg_div]
        have hcZ : ∀ z, condPhiZ TZ q (fun u => -φ u) z = -condPhiZ TZ q φ z := fun z => by
          dsimp [condPhiZ]; split_ifs <;> simp [mul_neg, Finset.sum_neg_distrib, neg_div]
        have hcV : ∀ v, condPhiV q (fun u => -φ u) v = -condPhiV q φ v := fun v => by
          dsimp [condPhiV]; split_ifs <;> simp [mul_neg, Finset.sum_neg_distrib, neg_div]
        have hcVZ : ∀ vz, condPhiVZ TZ q (fun u => -φ u) vz = -condPhiVZ TZ q φ vz := fun vz => by
          dsimp [condPhiVZ]; split_ifs <;> simp [mul_neg, Finset.sum_neg_distrib, neg_div]
        simp only [dG_gen_U, hcY, hcZ, hcV, hcVZ, mul_neg, neg_mul, Finset.sum_neg_distrib]; ring
      linarith
    exact hstep (fun u => -φ u) hneg_zero hneg_Y hneg_neg hd_neg

lemma exists_ker_ne_zero_of_finrank_lt {M N : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N]
    (h : Module.finrank ℝ N < Module.finrank ℝ M) (f : M →ₗ[ℝ] N) :
    ∃ x : M, x ≠ 0 ∧ f x = 0 := by
  by_contra h0; push Not at h0
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; by_contra hne; exact h0 x hne hx
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  omega

lemma G_gen_reduce_U_le_receiverRank {m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (hβ₁ : 1 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hδ₂ : 0 ≤ δ₂) (hbcZ : cZ ≤ β₂) (a : Fin m → ℝ) :
    ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
      ∃ (kU' : ℕ) (q' : Fin kU' × Fin kV × Fin m → ℝ),
        kU' ≤ receiverRank TY ∧ IsPmf q' ∧
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  intro kU
  induction kU with
  | zero => intro kV q hq; exact ⟨0, q, by omega, hq, le_refl _⟩
  | succ kU ih =>
    intro kV q hq
    by_cases hle : kU + 1 ≤ receiverRank TY
    · exact ⟨kU + 1, q, hle, hq, le_refl _⟩
    · have hlt : receiverRank TY < kU + 1 := by omega
      by_cases hz : ∃ u0 : Fin (kU + 1), margU q u0 = 0
      · rcases hz with ⟨u0, hu0⟩
        rcases dropU_preserves TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q hq u0 hu0 with ⟨hq1, heq1⟩
        rcases ih kV (dropU q u0) hq1 with ⟨kU', q', hkU', hq', hG'⟩
        exact ⟨kU', q', hkU', hq', heq1.symm.le.trans hG'⟩
      · push Not at hz
        let dX : (Fin (kU + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
          { toFun := fun φ x => ∑ u : Fin (kU + 1), ∑ v : Fin kV, q (u, v, x) * φ u
            map_add' := fun φ₁ φ₂ => by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c φ => by
              ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring }
        let F : (Fin (kU + 1) → ℝ) →ₗ[ℝ] LinearMap.range (receiverMap TY) :=
          (receiverMap TY).rangeRestrict.comp dX
        have hlt' : Module.finrank ℝ (LinearMap.range (receiverMap TY)) <
            Module.finrank ℝ (Fin (kU + 1) → ℝ) := by
          simpa only [receiverRank, Module.finrank_fin_fun] using hlt
        rcases exists_ker_ne_zero_of_finrank_lt hlt' F with ⟨φ, hφ_ne, hφ_ker⟩
        have hF0 : receiverMap TY (dX φ) = 0 := congrArg Subtype.val hφ_ker
        have hφ_Y : ∀ y : Fin kY, ∑ u : Fin (kU + 1), margUY TY q (u, y) * φ u = 0 := by
          intro y
          have h := congr_fun hF0 y
          simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, dX, Pi.zero_apply] at h
          rw [← h]
          simp only [margUY, Finset.sum_mul]
          calc
            ∑ u : Fin (kU + 1), ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TY x y * φ u
                = ∑ u : Fin (kU + 1), ∑ x : Fin m, ∑ v : Fin kV, q (u, v, x) * TY x y * φ u :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = ∑ x : Fin m, ∑ u : Fin (kU + 1), ∑ v : Fin kV, q (u, v, x) * TY x y * φ u := Finset.sum_comm
            _ = ∑ x : Fin m, ∑ u : Fin (kU + 1), ∑ v : Fin kV, q (u, v, x) * φ u * TY x y :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
                    Finset.sum_congr rfl fun v _ => by ring
        have hex_u : ∃ u, margU q u > 0 ∧ φ u ≠ 0 := by
          rcases Function.ne_iff.mp hφ_ne with ⟨u, hu⟩
          exact ⟨u, lt_of_le_of_ne (margU_nonneg hq u) (Ne.symm (hz u)), hu⟩
        rcases G_gen_reduce_U_of_dep TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ hβ₂ hδ₂ hbcZ a q hq φ hex_u
            hφ_Y with ⟨q1, hq1, hG1⟩
        rcases ih kV q1 hq1 with ⟨kU', q', hkU', hq', hG'⟩
        exact ⟨kU', q', hkU', hq', hG1.trans hG'⟩

lemma G_gen_reduce_le_m {m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (hβ₁ : 1 ≤ β₁) (hβ₂ : 1 ≤ β₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hbcY : cY ≤ β₁) (hbcZ : cZ ≤ β₂)
    (a : Fin m → ℝ) {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    ∃ (kU' kV' : ℕ) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      kU' ≤ m ∧ kV' ≤ m ∧ IsPmf q' ∧
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  rcases G_gen_reduce_U_le_receiverRank TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ (by linarith) hδ₂ hbcZ a kU kV q hq with
    ⟨kU', q1, hkU', hq1, hG1⟩
  rcases G_gen_reduce_U_le_receiverRank TZ hTZ TY hTY cZ cY β₂ β₁ δ₂ δ₁ hβ₂ (by linarith) hδ₁ hbcY a kV kU'
      (swapUV q1) (isPmf_swapUV hq1) with ⟨kV', q2, hkV', hq2, hG2⟩
  refine ⟨kU', kV', swapUV q2, hkU'.trans (receiverRank_le_m TY),
    hkV'.trans (receiverRank_le_m TZ), isPmf_swapUV hq2, ?_⟩
  rw [G_gen_swapUV] at hG2
  have hback := G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a q2
  linarith

/-- Zero-calculus first-order stationarity via `0 ≤ rFun t ≤ t ^ 2`. -/
lemma dG_gen_U_eq_zero_of_max {kU kV m kY kZ : ℕ}
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (hβ₁ : 1 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hδ₂ : 0 ≤ δ₂) (a : Fin m → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q)
    (hmax : ∀ q' : Fin kU × Fin kV × Fin m → ℝ, IsPmf q' →
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q)
    (φ : Fin kU → ℝ) (hφ_zero : ∑ u : Fin kU, margU q u * φ u = 0) :
    dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ = 0 := by
  let M : ℝ := 1 + ∑ u : Fin kU, |φ u|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ u : Fin kU, |φ u| := Finset.sum_nonneg fun u _ => abs_nonneg _
    linarith
  have hφ_le : ∀ u, |φ u| ≤ M := fun u => by
    have := Finset.single_le_sum (f := fun i => |φ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ u)
    linarith
  let C : ℝ := 1 + |cY| * (∑ y : Fin kY, margY TY q y * (condPhiY TY q φ y) ^ 2) +
    |cZ| * (∑ z : Fin kZ, margZ TZ q z * (condPhiZ TZ q φ z) ^ 2)
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ y : Fin kY, margY TY q y * (condPhiY TY q φ y) ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (margY_nonneg hTY hq y) (sq_nonneg _)
    have h2 : 0 ≤ ∑ z : Fin kZ, margZ TZ q z * (condPhiZ TZ q φ z) ^ 2 :=
      Finset.sum_nonneg fun z _ => mul_nonneg (margZ_nonneg hTZ hq z) (sq_nonneg _)
    nlinarith [abs_nonneg cY, abs_nonneg cZ]
  have hbound : ∀ ε : ℝ, |ε| ≤ (2 * M)⁻¹ → ε * dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ ≤ C * ε ^ 2 := by
    intro ε hε_abs
    have h1ε : ∀ u : Fin kU, 0 ≤ 1 + ε * φ u := fun u => by
      have h1 : |ε * φ u| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |ε| * |φ u| ≤ (2 * M)⁻¹ * M := mul_le_mul hε_abs (hφ_le u) (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      linarith [(abs_le.mp h1).1]
    rcases G_gen_perturb_U TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ a q hq φ hφ_zero ε h1ε with
      ⟨hpmfε, hGε⟩
    have hle := hmax _ hpmfε
    have h1Y : ∀ y, 0 ≤ 1 + ε * condPhiY TY q φ y := fun y => by
      by_cases h0 : margY TY q y = 0
      · simp [condPhiY, h0]
      · have hpos := lt_of_le_of_ne (margY_nonneg hTY hq y) (Ne.symm h0)
        have hnn := margY_nonneg hTY hpmfε y; rw [margY_perturb_U TY hTY q hq φ ε y] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos
    have h1Z : ∀ z, 0 ≤ 1 + ε * condPhiZ TZ q φ z := fun z => by
      by_cases h0 : margZ TZ q z = 0
      · simp [condPhiZ, h0]
      · have hpos := lt_of_le_of_ne (margZ_nonneg hTZ hq z) (Ne.symm h0)
        have hnn := margZ_nonneg hTZ hpmfε z; rw [margZ_perturb_U TZ hTZ q hq φ ε z] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos
    have h1VZ : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q φ vz := fun vz => by
      by_cases h0 : margVZ TZ q vz = 0
      · simp [condPhiVZ, h0]
      · have hpos := lt_of_le_of_ne (margVZ_nonneg hTZ hq vz) (Ne.symm h0)
        have hnn := margVZ_nonneg hTZ hpmfε vz; rw [margVZ_perturb_U TZ hTZ q hq φ ε vz] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos
    have hDY_nn : 0 ≤ ∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (margY_nonneg hTY hq y) (rFun_nonneg (by linarith [h1Y y]))
    have hDZ_nn : 0 ≤ ∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (margZ_nonneg hTZ hq z) (rFun_nonneg (by linarith [h1Z z]))
    have hDY_le : ∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y) ≤
        ε ^ 2 * ∑ y : Fin kY, margY TY q y * (condPhiY TY q φ y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have hsq := mul_le_mul_of_nonneg_left
        (rFun_le_sq (t := ε * condPhiY TY q φ y) (by linarith [h1Y y])) (margY_nonneg hTY hq y)
      calc margY TY q y * rFun (ε * condPhiY TY q φ y)
          ≤ margY TY q y * (ε * condPhiY TY q φ y) ^ 2 := hsq
        _ = ε ^ 2 * (margY TY q y * (condPhiY TY q φ y) ^ 2) := by ring
    have hDZ_le : ∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z) ≤
        ε ^ 2 * ∑ z : Fin kZ, margZ TZ q z * (condPhiZ TZ q φ z) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      have hsq := mul_le_mul_of_nonneg_left
        (rFun_le_sq (t := ε * condPhiZ TZ q φ z) (by linarith [h1Z z])) (margZ_nonneg hTZ hq z)
      calc margZ TZ q z * rFun (ε * condPhiZ TZ q φ z)
          ≤ margZ TZ q z * (ε * condPhiZ TZ q φ z) ^ 2 := hsq
        _ = ε ^ 2 * (margZ TZ q z * (condPhiZ TZ q φ z) ^ 2) := by ring
    have hrU_nn : 0 ≤ ∑ u : Fin kU, margU q u * rFun (ε * φ u) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (margU_nonneg hq u) (rFun_nonneg (by linarith [h1ε u]))
    have hrVZ_nn : 0 ≤ ∑ vz : Fin kV × Fin kZ, margVZ TZ q vz * rFun (ε * condPhiVZ TZ q φ vz) :=
      Finset.sum_nonneg fun vz _ => mul_nonneg (margVZ_nonneg hTZ hq vz) (rFun_nonneg (by linarith [h1VZ vz]))
    have hjV := jensen_rFun_VZ_to_V TZ hTZ q hq φ ε h1VZ
    have hcY_bd : cY * (∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y)) ≤
        |cY| * (ε ^ 2 * ∑ y : Fin kY, margY TY q y * (condPhiY TY q φ y) ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self cY) hDY_nn).trans
        (mul_le_mul_of_nonneg_left hDY_le (abs_nonneg cY))
    have hcZ_bd : cZ * (∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z)) ≤
        |cZ| * (ε ^ 2 * ∑ z : Fin kZ, margZ TZ q z * (condPhiZ TZ q φ z) ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self cZ) hDZ_nn).trans
        (mul_le_mul_of_nonneg_left hDZ_le (abs_nonneg cZ))
    nlinarith [hGε, hle, mul_nonneg (sub_nonneg.mpr hβ₁) hrU_nn,
      mul_nonneg hβ₂ hrVZ_nn, mul_nonneg hδ₂ (sub_nonneg.mpr hjV), sq_nonneg ε]
  by_contra hne
  let d := dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ
  have hd_pos : 0 < |d| := abs_pos.mpr hne
  let δ : ℝ := min (2 * M)⁻¹ (|d| / (2 * C))
  have hδ_pos : 0 < δ := lt_min (inv_pos.mpr (by linarith)) (div_pos hd_pos (by linarith))
  have hδ_le1 : δ ≤ (2 * M)⁻¹ := min_le_left _ _
  have hδ_le2 : δ ≤ |d| / (2 * C) := min_le_right _ _
  rcases lt_or_gt_of_ne hne with hd_neg | hd_pos'
  · have hε := hbound (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le1)
    have h1 : (-δ) * d = δ * |d| := by rw [abs_of_neg hd_neg]; ring
    have h2 : C * (-δ) ^ 2 = C * δ ^ 2 := by ring
    rw [h1, h2] at hε
    have h3 : C * δ ≤ |d| / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt hC_pos)
      have hrhs : C * (|d| / (2 * C)) = |d| / 2 := by field_simp [ne_of_gt hC_pos]
      linarith
    nlinarith
  · have hε := hbound δ (by rw [abs_of_pos hδ_pos]; exact hδ_le1)
    have h1 : δ * d = δ * |d| := by rw [abs_of_pos hd_pos']
    rw [h1] at hε
    have h3 : C * δ ≤ |d| / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt hC_pos)
      have hrhs : C * (|d| / (2 * C)) = |d| / 2 := by field_simp [ne_of_gt hC_pos]
      linarith
    nlinarith

/-! ### 8. Padding to `Fin m × Fin m × Fin m`, Continuity, and Compactness -/

def padToM {kU kV m : ℕ} (_hkU : kU ≤ m) (_hkV : kV ≤ m)
    (q : Fin kU × Fin kV × Fin m → ℝ) : Fin m × Fin m × Fin m → ℝ :=
  fun z => if hu : (z.1 : ℕ) < kU then
    if hv : (z.2.1 : ℕ) < kV then q (⟨z.1, hu⟩, ⟨z.2.1, hv⟩, z.2.2) else 0 else 0

lemma sum_pad_fin {k m : ℕ} (hk : k ≤ m) (f : Fin k → ℝ) :
    ∑ i : Fin m, (if hi : (i : ℕ) < k then f ⟨i, hi⟩ else 0) = ∑ i : Fin k, f i := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)
  have hsub : ∑ i : Fin m, (if hi : (i : ℕ) < k then f ⟨i, hi⟩ else 0) =
      ∑ i ∈ S, (if hi : (i : ℕ) < k then f ⟨i, hi⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hnot : ¬ (i : ℕ) < k := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    simp [hnot]
  rw [hsub]
  refine Finset.sum_bij (fun (i : Fin m) hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab))
    (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun i hi => by simp [(Finset.mem_filter.mp hi).2])

lemma padToM_preserves {kU kV m kY kZ : ℕ} (hkU : kU ≤ m) (hkV : kV ≤ m)
    (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ)
    (q : Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    IsPmf (padToM hkU hkV q) ∧
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (padToM hkU hkV q) = G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q := by
  have hpmf : IsPmf (padToM hkU hkV q) := by
    refine ⟨fun z => by dsimp [padToM]; split_ifs <;> [exact hq.1 _; exact le_refl 0; exact le_refl 0], ?_⟩
    simp only [padToM, Fintype.sum_prod_type]
    have h1 : ∀ u : Fin m, ∑ v : Fin m, ∑ x : Fin m,
        (if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) =
        if hu : (u : ℕ) < kU then ∑ v : Fin kV, ∑ x : Fin m, q (⟨u, hu⟩, v, x) else 0 := by
      intro u; by_cases hu : (u : ℕ) < kU
      · simp only [hu, ↓reduceDIte]
        have h2 : ∀ v : Fin m, ∑ x : Fin m, (if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) =
            if hv : (v : ℕ) < kV then ∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 := by
          intro v; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkV (fun v => ∑ x : Fin m, q (⟨u, hu⟩, v, x))
      · simp [hu]
    simp_rw [h1]; rw [sum_pad_fin hkU (fun u => ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x))]
    simpa [Fintype.sum_prod_type] using hq.2
  have hmX : margX (padToM hkU hkV q) = margX q := by
    ext x; simp only [margX, padToM]
    have h1 : ∀ u : Fin m, ∑ v : Fin m,
        (if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) =
        if hu : (u : ℕ) < kU then ∑ v : Fin kV, q (⟨u, hu⟩, v, x) else 0 := by
      intro u; by_cases hu : (u : ℕ) < kU
      · simp only [hu, ↓reduceDIte]; exact sum_pad_fin hkV (fun v => q (⟨u, hu⟩, v, x))
      · simp [hu]
    simp_rw [h1]; exact sum_pad_fin hkU (fun u => ∑ v : Fin kV, q (u, v, x))
  have hmY : margY TY (padToM hkU hkV q) = margY TY q := by ext y; simp [margY, hmX]
  have hmZ : margZ TZ (padToM hkU hkV q) = margZ TZ q := by ext z; simp [margZ, hmX]
  have hmU : entN (margU (padToM hkU hkV q)) = entN (margU q) := by
    simp only [entN, margU, padToM]
    have h1 : ∀ u : Fin m, Real.negMulLog (∑ v : Fin m, ∑ x : Fin m,
        if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) =
        if hu : (u : ℕ) < kU then Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (⟨u, hu⟩, v, x)) else 0 := by
      intro u; by_cases hu : (u : ℕ) < kU
      · simp only [hu, ↓reduceDIte]; congr 1
        have h2 : ∀ v : Fin m, ∑ x : Fin m, (if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) =
            if hv : (v : ℕ) < kV then ∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 := by
          intro v; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkV (fun v => ∑ x : Fin m, q (⟨u, hu⟩, v, x))
      · simp [hu]
    simp_rw [h1]; exact sum_pad_fin hkU (fun u => Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (u, v, x)))
  have hmV : entN (margV (padToM hkU hkV q)) = entN (margV q) := by
    simp only [entN, margV, padToM]
    have h1 : ∀ v : Fin m, Real.negMulLog (∑ u : Fin m, ∑ x : Fin m,
        if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) =
        if hv : (v : ℕ) < kV then Real.negMulLog (∑ u : Fin kU, ∑ x : Fin m, q (u, ⟨v, hv⟩, x)) else 0 := by
      intro v; by_cases hv : (v : ℕ) < kV
      · simp only [hv, ↓reduceDIte]; congr 1
        have h2 : ∀ u : Fin m, ∑ x : Fin m, (if hu : (u : ℕ) < kU then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) =
            if hu : (u : ℕ) < kU then ∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 := by
          intro u; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkU (fun u => ∑ x : Fin m, q (u, ⟨v, hv⟩, x))
      · simp [hv]
    simp_rw [h1]; exact sum_pad_fin hkV (fun v => Real.negMulLog (∑ u : Fin kU, ∑ x : Fin m, q (u, v, x)))
  have hmUV : entN (margUV (padToM hkU hkV q)) = entN (margUV q) := by
    simp only [entN, Fintype.sum_prod_type, margUV, padToM]
    have h1 : ∀ u : Fin m, ∑ v : Fin m, Real.negMulLog (∑ x : Fin m,
        if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) =
        if hu : (u : ℕ) < kU then ∑ v : Fin kV, Real.negMulLog (∑ x : Fin m, q (⟨u, hu⟩, v, x)) else 0 := by
      intro u; by_cases hu : (u : ℕ) < kU
      · simp only [hu, ↓reduceDIte]
        have h2 : ∀ v : Fin m, Real.negMulLog (∑ x : Fin m,
            if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) =
            if hv : (v : ℕ) < kV then Real.negMulLog (∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x)) else 0 := by
          intro v; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkV (fun v => Real.negMulLog (∑ x : Fin m, q (⟨u, hu⟩, v, x)))
      · simp [hu]
    simp_rw [h1]; exact sum_pad_fin hkU (fun u => ∑ v : Fin kV, Real.negMulLog (∑ x : Fin m, q (u, v, x)))
  have hmUY : entN (margUY TY (padToM hkU hkV q)) = entN (margUY TY q) := by
    simp only [entN, Fintype.sum_prod_type, margUY, padToM]
    have h1 : ∀ u : Fin m, ∑ y : Fin kY, Real.negMulLog (∑ v : Fin m, ∑ x : Fin m,
        (if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) * TY x y) =
        if hu : (u : ℕ) < kU then ∑ y : Fin kY, Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (⟨u, hu⟩, v, x) * TY x y) else 0 := by
      intro u; by_cases hu : (u : ℕ) < kU
      · simp only [hu, ↓reduceDIte]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        have h2 : ∀ v : Fin m, ∑ x : Fin m, (if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) * TY x y =
            if hv : (v : ℕ) < kV then ∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x) * TY x y else 0 := by
          intro v; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkV (fun v => ∑ x : Fin m, q (⟨u, hu⟩, v, x) * TY x y)
      · simp [hu]
    simp_rw [h1]; exact sum_pad_fin hkU (fun u => ∑ y : Fin kY, Real.negMulLog (∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TY x y))
  have hmVZ : entN (margVZ TZ (padToM hkU hkV q)) = entN (margVZ TZ q) := by
    simp only [entN, Fintype.sum_prod_type, margVZ, padToM]
    have h1 : ∀ v : Fin m, ∑ z : Fin kZ, Real.negMulLog (∑ u : Fin m, ∑ x : Fin m,
        (if hu : (u : ℕ) < kU then if hv : (v : ℕ) < kV then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0 else 0) * TZ x z) =
        if hv : (v : ℕ) < kV then ∑ z : Fin kZ, Real.negMulLog (∑ u : Fin kU, ∑ x : Fin m, q (u, ⟨v, hv⟩, x) * TZ x z) else 0 := by
      intro v; by_cases hv : (v : ℕ) < kV
      · simp only [hv, ↓reduceDIte]
        refine Finset.sum_congr rfl fun z _ => congrArg Real.negMulLog ?_
        have h2 : ∀ u : Fin m, ∑ x : Fin m, (if hu : (u : ℕ) < kU then q (⟨u, hu⟩, ⟨v, hv⟩, x) else 0) * TZ x z =
            if hu : (u : ℕ) < kU then ∑ x : Fin m, q (⟨u, hu⟩, ⟨v, hv⟩, x) * TZ x z else 0 := by
          intro u; split_ifs <;> simp
        simp_rw [h2]; exact sum_pad_fin hkU (fun u => ∑ x : Fin m, q (u, ⟨v, hv⟩, x) * TZ x z)
      · simp [hv]
    simp_rw [h1]; exact sum_pad_fin hkV (fun v => ∑ z : Fin kZ, Real.negMulLog (∑ u : Fin kU, ∑ x : Fin m, q (u, v, x) * TZ x z))
  exact ⟨hpmf, by simp only [G_gen, hmX, hmY, hmZ, hmU, hmV, hmUV, hmUY, hmVZ]⟩

lemma continuous_G_gen {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ) :
    Continuous (fun q : Fin m × Fin m × Fin m → ℝ => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q) := by
  have hc_ent : ∀ {ι : Type} [Fintype ι] (F : (Fin m × Fin m × Fin m → ℝ) → ι → ℝ),
      (∀ i, Continuous (fun q => F q i)) → Continuous (fun q => entN (F q)) := fun F hF =>
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (hF i)
  have hc_margX : ∀ x : Fin m, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margX q x) := fun x =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => continuous_apply (u, v, x)
  have hc_margY : ∀ y : Fin kY, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margY TY q y) := fun y =>
    continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const
  have hc_margZ : ∀ z : Fin kZ, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margZ TZ q z) := fun z =>
    continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const
  have hc_margU : ∀ u : Fin m, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margU q u) := fun u =>
    continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun x _ => continuous_apply (u, v, x)
  have hc_margV : ∀ v : Fin m, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margV q v) := fun v =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun x _ => continuous_apply (u, v, x)
  have hc_margUV : ∀ uv : Fin m × Fin m, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margUV q uv) := fun uv =>
    continuous_finsetSum _ fun x _ => continuous_apply (uv.1, uv.2, x)
  have hc_margUY : ∀ uy : Fin m × Fin kY, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margUY TY q uy) := fun uy =>
    continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun x _ => (continuous_apply (uy.1, v, x)).mul continuous_const
  have hc_margVZ : ∀ vz : Fin m × Fin kZ, Continuous (fun q : Fin m × Fin m × Fin m → ℝ => margVZ TZ q vz) := fun vz =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun x _ => (continuous_apply (u, vz.1, x)).mul continuous_const
  unfold G_gen
  refine (((((((continuous_const.mul (hc_ent (margY TY) hc_margY)).add
    (continuous_const.mul (hc_ent (margZ TZ) hc_margZ))).add
    (hc_ent margUV hc_margUV)).add
    (continuous_const.mul (hc_ent margU hc_margU))).add
    (continuous_const.mul (hc_ent margV hc_margV))).sub
    (continuous_const.mul (hc_ent (margUY TY) hc_margUY))).sub
    (continuous_const.mul (hc_ent (margVZ TZ) hc_margVZ))).add
    (continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const)

lemma isCompact_isPmf {α : Type*} [Fintype α] : IsCompact {q : α → ℝ | IsPmf q} := by
  have hsub : {q : α → ℝ | IsPmf q} ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro q hq i _
    refine ⟨hq.1 i, ?_⟩
    rw [← hq.2]; exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
  have hclosed : IsClosed {q : α → ℝ | IsPmf q} := by
    have h1 : IsClosed {q : α → ℝ | ∀ i, 0 ≤ q i} := by
      have : {q : α → ℝ | ∀ i, 0 ≤ q i} = ⋂ i : α, {q : α → ℝ | 0 ≤ q i} := by ext q; simp
      rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {q : α → ℝ | ∑ i, q i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-! ### 9. Main Theorem: Generalized Coupled-KL Cardinality Reduction -/

/-- **Main Theorem (`G_gen_cardinality_reduction`)**:
For arbitrary finite alphabets `(m, kY, kZ)` with `m ≥ 1`, arbitrary row-stochastic channels
`TY, TZ` (zero transition probabilities allowed) with combined channel rank `r = channelRank TY TZ ≤ m`,
and arbitrary weights satisfying `1 ≤ β₁`, `1 ≤ β₂`, `0 ≤ δ₁`, `0 ≤ δ₂`, `cY < β₁`, `cZ < β₂`,
and the sharp additive threshold `1 ≤ (β₁ - cY) + (β₂ - cZ)`, the global supremum of `G_gen`
over all finite `(kU, kV)` and all joint PMFs `q` is attained by a deterministic mapping
`X = f(U, V)` with `1 ≤ kU'`, `1 ≤ kV'`, `kU' ≤ r`, `kV' ≤ r`, and `kU' + kV' ≤ r + 1`. -/
theorem G_gen_cardinality_reduction_strict {m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 1 ≤ β₁) (hβ₂ : 1 ≤ β₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hcY : cY < β₁) (hcZ : cZ < β₂) (hadd : 1 ≤ (β₁ - cY) + (β₂ - cZ))
    (a : Fin m → ℝ) :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ receiverRank TY ∧ kV' ≤ receiverRank TZ ∧
      kU' + kV' ≤ channelRank TY TZ + 1 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  classical
  -- Step 1: Global maximum M on `Fin m × Fin m × Fin m`
  let x0 : Fin m := ⟨0, hm⟩
  have hne : ({q : Fin m × Fin m × Fin m → ℝ | IsPmf q}).Nonempty := by
    refine ⟨fun z => if z = (x0, x0, x0) then 1 else 0, ?_, ?_⟩
    · intro z; dsimp; split_ifs <;> norm_num
    · simp
  rcases isCompact_isPmf.exists_isMaxOn hne (continuous_G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a).continuousOn with
    ⟨q0, hq0_pmf, hq0_max⟩
  let M : ℝ := G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q0
  have hglobal : ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
      G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ M := by
    intro kU kV q hq
    rcases G_gen_reduce_le_m TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ hβ₂ hδ₁ hδ₂ (le_of_lt hcY) (le_of_lt hcZ) a q hq with
      ⟨kU1, kV1, q1, hkU1, hkV1, hq1, hle1⟩
    rcases padToM_preserves hkU1 hkV1 TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q1 hq1 with ⟨hq1p, heq1p⟩
    exact hle1.trans (heq1p.symm.le.trans (hq0_max hq1p))
  -- Step 2: Minimize `kU + kV` among all global maximizers attaining `M`
  let P : ℕ → Prop := fun s =>
    ∃ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ),
      kU + kV = s ∧ IsPmf q ∧ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q = M
  have hP2m : P (m + m) := ⟨m, m, q0, rfl, hq0_pmf, rfl⟩
  let s0 : ℕ := Nat.find ⟨m + m, hP2m⟩
  have hs0 : P s0 := Nat.find_spec ⟨m + m, hP2m⟩
  have hs0_min : ∀ s < s0, ¬ P s := fun s hs => Nat.find_min ⟨m + m, hP2m⟩ hs
  rcases hs0 with ⟨kU, kV, q, hsum_s0, hq_pmf, hq_eqM⟩
  have hkU_pos : 1 ≤ kU := by
    by_contra h; have hkU0 : kU = 0 := by omega
    subst hkU0; have h0 := hq_pmf.2; simp at h0
  have hkV_pos : 1 ≤ kV := by
    by_contra h; have hkV0 : kV = 0 := by omega
    subst hkV0; have h0 := hq_pmf.2; simp at h0
  -- Step 3: Prove `kU + kV ≤ channelRank TY TZ + 1` by coupled finite-displacement KL perturbation!
  have hs0_ler1 : kU + kV ≤ channelRank TY TZ + 1 := by
    by_contra hgt
    have hrlt : channelRank TY TZ + 1 < kU + kV := by omega
    have hU_pos : ∀ u : Fin kU, 0 < margU q u := by
      intro u
      rcases eq_or_lt_of_le (margU_nonneg hq_pmf u) with h0 | hpos
      · obtain ⟨kU', rfl⟩ : ∃ kU', kU = kU' + 1 := ⟨kU - 1, by omega⟩
        rcases dropU_preserves TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q hq_pmf u h0.symm with ⟨hq', heq'⟩
        exfalso
        exact hs0_min (kU' + kV) (by omega) ⟨kU', kV, dropU q u, rfl, hq', heq'.trans hq_eqM⟩
      · exact hpos
    have hV_pos : ∀ v : Fin kV, 0 < margV q v := by
      intro v
      rcases eq_or_lt_of_le (margV_nonneg hq_pmf v) with h0 | hpos
      · obtain ⟨kV', rfl⟩ : ∃ kV', kV = kV' + 1 := ⟨kV - 1, by omega⟩
        rcases dropU_preserves TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (swapUV q) (isPmf_swapUV hq_pmf) v h0.symm with
          ⟨hq', heq'⟩
        have hGback : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (swapUV (dropU (swapUV q) v)) = M := by
          rw [G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (dropU (swapUV q) v), heq', G_gen_swapUV, hq_eqM]
        exfalso
        exact hs0_min (kU + kV') (by omega)
          ⟨kU, kV', swapUV (dropU (swapUV q) v), rfl, isPmf_swapUV hq', hGback⟩
      · exact hpos
    -- Coupled channel-output linear map `L : (Fin (kU + kV) → ℝ) →ₗ[ℝ] (range (channelMap TY TZ) × ℝ)`
    let toPhi : (Fin (kU + kV) → ℝ) → (Fin kU → ℝ) := fun vec u => vec (finSumFinEquiv (Sum.inl u))
    let toPsi : (Fin (kU + kV) → ℝ) → (Fin kV → ℝ) := fun vec v => vec (finSumFinEquiv (Sum.inr v))
    let diffX : (Fin (kU + kV) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun vec x =>
          (∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * toPhi vec u) -
          (∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * toPsi vec v)
        map_add' := fun v1 v2 => by
          ext x; dsimp [toPhi, toPsi]; simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c vec => by
          ext x; dsimp [toPhi, toPsi]; simp only [Finset.mul_sum, mul_sub]
          congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) }
    let sumPhi : (Fin (kU + kV) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun vec => ∑ u : Fin kU, margU q u * toPhi vec u
        map_add' := fun v1 v2 => by dsimp [toPhi]; simp only [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c vec => by
          dsimp [toPhi]; simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring }
    let L : (Fin (kU + kV) → ℝ) →ₗ[ℝ] (LinearMap.range (channelMap TY TZ) × ℝ) :=
      ((channelMap TY TZ).rangeRestrict.comp diffX).prod sumPhi
    have hfin_lt : Module.finrank ℝ (LinearMap.range (channelMap TY TZ) × ℝ) <
        Module.finrank ℝ (Fin (kU + kV) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
      exact hrlt
    rcases exists_ker_ne_zero_of_finrank_lt hfin_lt L with ⟨vec, hvec_ne, hvec_ker⟩
    let φ : Fin kU → ℝ := toPhi vec
    let ψ : Fin kV → ℝ := toPsi vec
    have hL_ch : channelMap TY TZ (diffX vec) = 0 := congrArg (fun p => p.1.val) hvec_ker
    have hφ_zero : ∑ u : Fin kU, margU q u * φ u = 0 := congrArg Prod.snd hvec_ker
    have hmatchY : ∀ y : Fin kY,
        (∑ u : Fin kU, margUY TY q (u, y) * φ u) =
        (∑ v : Fin kV, margUY TY (swapUV q) (v, y) * ψ v) := by
      intro y
      have h := congr_fun hL_ch (Sum.inl y)
      simp only [channelMap, LinearMap.coe_mk, AddHom.coe_mk, diffX, Pi.zero_apply,
        sub_mul, Finset.sum_sub_distrib] at h
      have h1 : ∑ x : Fin m, (∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u) * TY x y =
          ∑ u : Fin kU, margUY TY q (u, y) * φ u := by
        simp only [margUY, Finset.sum_mul]
        symm
        calc
          ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TY x y * φ u
              = ∑ u : Fin kU, ∑ x : Fin m, ∑ v : Fin kV, q (u, v, x) * TY x y * φ u :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * TY x y * φ u := Finset.sum_comm
          _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u * TY x y :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
                  Finset.sum_congr rfl fun v _ => by ring
      have h2 : ∑ x : Fin m, (∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * ψ v) * TY x y =
          ∑ v : Fin kV, margUY TY (swapUV q) (v, y) * ψ v := by
        simp only [margUY, swapUV, Finset.sum_mul]
        symm
        calc
          ∑ v : Fin kV, ∑ u : Fin kU, ∑ x : Fin m, q (u, v, x) * TY x y * ψ v
              = ∑ v : Fin kV, ∑ x : Fin m, ∑ u : Fin kU, q (u, v, x) * TY x y * ψ v :=
                Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = ∑ x : Fin m, ∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * TY x y * ψ v := Finset.sum_comm
          _ = ∑ x : Fin m, ∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * ψ v * TY x y :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ =>
                  Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hmatchZ : ∀ z : Fin kZ,
        (∑ u : Fin kU, margUY TZ q (u, z) * φ u) =
        (∑ v : Fin kV, margUY TZ (swapUV q) (v, z) * ψ v) := by
      intro z
      have h := congr_fun hL_ch (Sum.inr z)
      simp only [channelMap, LinearMap.coe_mk, AddHom.coe_mk, diffX, Pi.zero_apply,
        sub_mul, Finset.sum_sub_distrib] at h
      have h1 : ∑ x : Fin m, (∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u) * TZ x z =
          ∑ u : Fin kU, margUY TZ q (u, z) * φ u := by
        simp only [margUY, Finset.sum_mul]
        symm
        calc
          ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin m, q (u, v, x) * TZ x z * φ u
              = ∑ u : Fin kU, ∑ x : Fin m, ∑ v : Fin kV, q (u, v, x) * TZ x z * φ u :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * TZ x z * φ u := Finset.sum_comm
          _ = ∑ x : Fin m, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * φ u * TZ x z :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
                  Finset.sum_congr rfl fun v _ => by ring
      have h2 : ∑ x : Fin m, (∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * ψ v) * TZ x z =
          ∑ v : Fin kV, margUY TZ (swapUV q) (v, z) * ψ v := by
        simp only [margUY, swapUV, Finset.sum_mul]
        symm
        calc
          ∑ v : Fin kV, ∑ u : Fin kU, ∑ x : Fin m, q (u, v, x) * TZ x z * ψ v
              = ∑ v : Fin kV, ∑ x : Fin m, ∑ u : Fin kU, q (u, v, x) * TZ x z * ψ v :=
                Finset.sum_congr rfl fun v _ => Finset.sum_comm
          _ = ∑ x : Fin m, ∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * TZ x z * ψ v := Finset.sum_comm
          _ = ∑ x : Fin m, ∑ v : Fin kV, ∑ u : Fin kU, q (u, v, x) * ψ v * TZ x z :=
                Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ =>
                  Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hψ_zero : ∑ v : Fin kV, margV q v * ψ v = 0 := by
      have h1 : ∑ v : Fin kV, margV q v * ψ v =
          ∑ y : Fin kY, ∑ v : Fin kV, margUY TY (swapUV q) (v, y) * ψ v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul, sum_margUY_y hTY (swapUV q) v]; rfl
      have h2 : ∑ u : Fin kU, margU q u * φ u =
          ∑ y : Fin kY, ∑ u : Fin kU, margUY TY q (u, y) * φ u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_mul, sum_margUY_y hTY q u]
      rw [h1]; simp_rw [← hmatchY]; rw [← h2, hφ_zero]
    -- Neither `φ = 0` nor `ψ = 0`
    have hφ_ne : φ ≠ 0 := by
      intro hφ0
      have hψ_ne : ψ ≠ 0 := by
        intro hψ0; apply hvec_ne; ext idx
        rcases finSumFinEquiv.surjective idx with ⟨s, rfl⟩
        rcases s with u | v
        · exact congr_fun hφ0 u
        · exact congr_fun hψ0 v
      obtain ⟨kV', rfl⟩ : ∃ kV', kV = kV' + 1 := ⟨kV - 1, by omega⟩
      have hψ_Z : ∀ z : Fin kZ, ∑ v : Fin (kV' + 1), margUY TZ (swapUV q) (v, z) * ψ v = 0 := fun z => by
        have := (hmatchZ z).symm
        simp only [hφ0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this; exact this
      have hψ_Y : ∀ y : Fin kY, ∑ v : Fin (kV' + 1), margUY TY (swapUV q) (v, y) * ψ v = 0 := fun y => by
        have := (hmatchY y).symm
        simp only [hφ0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this; exact this
      have hex_v : ∃ v, margU (swapUV q) v > 0 ∧ ψ v ≠ 0 := by
        rcases Function.ne_iff.mp hψ_ne with ⟨v, hv⟩; exact ⟨v, hV_pos v, hv⟩
      rcases G_gen_reduce_U_of_dep TZ hTZ TY hTY cZ cY β₂ β₁ δ₂ δ₁ hβ₂ (by linarith) hδ₁ (le_of_lt hcY) a
          (swapUV q) (isPmf_swapUV hq_pmf) ψ hex_v hψ_Z with ⟨q', hq', hGe⟩
      have hGback : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (swapUV q') = M := by
        have hle := hglobal kU kV' (swapUV q') (isPmf_swapUV hq')
        have h1 := G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a q'
        rw [G_gen_swapUV, hq_eqM] at hGe; linarith
      exact hs0_min (kU + kV') (by omega) ⟨kU, kV', swapUV q', rfl, isPmf_swapUV hq', hGback⟩
    have hψ_ne : ψ ≠ 0 := by
      intro hψ0
      obtain ⟨kU', rfl⟩ : ∃ kU', kU = kU' + 1 := ⟨kU - 1, by omega⟩
      have hφ_Y : ∀ y : Fin kY, ∑ u : Fin (kU' + 1), margUY TY q (u, y) * φ u = 0 := fun y => by
        have := hmatchY y
        simp only [hψ0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this; exact this
      have hex_u : ∃ u, margU q u > 0 ∧ φ u ≠ 0 := by
        rcases Function.ne_iff.mp hφ_ne with ⟨u, hu⟩; exact ⟨u, hU_pos u, hu⟩
      rcases G_gen_reduce_U_of_dep TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ (by linarith) hδ₂ (le_of_lt hcZ) a
          q hq_pmf φ hex_u hφ_Y with ⟨q', hq', hGe⟩
      have hGeq : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' = M :=
        le_antisymm (hglobal kU' kV q' hq') (hq_eqM.symm.le.trans hGe)
      exact hs0_min (kU' + kV) (by omega) ⟨kU', kV, q', rfl, hq', hGeq⟩
    -- Both `φ` and `ψ` take strictly negative values
    have hφ_neg : ∃ u : Fin kU, φ u < 0 := by
      by_contra h; push Not at h
      rcases Function.ne_iff.mp hφ_ne with ⟨u1, hu1⟩
      have hsum : 0 < ∑ u : Fin kU, margU q u * φ u :=
        lt_of_lt_of_le (mul_pos (hU_pos u1) (lt_of_le_of_ne (h u1) (Ne.symm hu1)))
          (Finset.single_le_sum (fun u _ => mul_nonneg (le_of_lt (hU_pos u)) (h u)) (Finset.mem_univ u1))
      linarith
    have hψ_neg : ∃ v : Fin kV, ψ v < 0 := by
      by_contra h; push Not at h
      rcases Function.ne_iff.mp hψ_ne with ⟨v1, hv1⟩
      have hsum : 0 < ∑ v : Fin kV, margV q v * ψ v :=
        lt_of_lt_of_le (mul_pos (hV_pos v1) (lt_of_le_of_ne (h v1) (Ne.symm hv1)))
          (Finset.single_le_sum (fun v _ => mul_nonneg (le_of_lt (hV_pos v)) (h v)) (Finset.mem_univ v1))
      linarith
    -- Step to the first simplex boundary `ε = min ε1 ε2 > 0`
    let Sφ : Finset (Fin kU) := Finset.univ.filter (fun u => φ u < 0)
    let Sψ : Finset (Fin kV) := Finset.univ.filter (fun v => ψ v < 0)
    have hSφ_ne : Sφ.Nonempty := by rcases hφ_neg with ⟨u, hu⟩; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hSψ_ne : Sψ.Nonempty := by rcases hψ_neg with ⟨v, hv⟩; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    rcases Finset.exists_min_image Sφ (fun u => -(φ u)⁻¹) hSφ_ne with ⟨u0, hu0_mem, hu0_min⟩
    rcases Finset.exists_min_image Sψ (fun v => -(ψ v)⁻¹) hSψ_ne with ⟨v0, hv0_mem, hv0_min⟩
    have hφ0_neg : φ u0 < 0 := (Finset.mem_filter.mp hu0_mem).2
    have hψ0_neg : ψ v0 < 0 := (Finset.mem_filter.mp hv0_mem).2
    let ε1 : ℝ := -(φ u0)⁻¹
    let ε2 : ℝ := -(ψ v0)⁻¹
    let ε : ℝ := min ε1 ε2
    have hε1_pos : 0 < ε1 := neg_pos.mpr (inv_lt_zero.mpr hφ0_neg)
    have hε2_pos : 0 < ε2 := neg_pos.mpr (inv_lt_zero.mpr hψ0_neg)
    have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
    have h1φ : ∀ u : Fin kU, 0 ≤ 1 + ε * φ u := fun u => by
      by_cases hu : φ u < 0
      · have hle := (min_le_left ε1 ε2).trans (hu0_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hu)
        have hrhs : -(φ u)⁻¹ * φ u = -1 := by field_simp [ne_of_lt hu]
        linarith
      · push Not at hu; linarith [mul_nonneg (le_of_lt hε_pos) hu]
    have h1ψ : ∀ v : Fin kV, 0 ≤ 1 + ε * ψ v := fun v => by
      by_cases hv : ψ v < 0
      · have hle := (min_le_right ε1 ε2).trans (hv0_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hv)
        have hrhs : -(ψ v)⁻¹ * ψ v = -1 := by field_simp [ne_of_lt hv]
        linarith
      · push Not at hv; linarith [mul_nonneg (le_of_lt hε_pos) hv]
    -- Apply Master Perturbation Identity to both sides
    rcases G_gen_perturb_U TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ a q hq_pmf φ hφ_zero ε h1φ with
      ⟨hq1_pmf, hG1⟩
    rcases G_gen_perturb_U TZ hTZ TY hTY cZ cY β₂ β₁ δ₂ δ₁ a (swapUV q) (isPmf_swapUV hq_pmf)
      ψ hψ_zero ε h1ψ with ⟨hq2_pmf, hG2⟩
    -- First-order stationarity (zero calculus!)
    have hd1 : dG_gen_U TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q φ = 0 :=
      dG_gen_U_eq_zero_of_max TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ (by linarith) hδ₂ a
        q hq_pmf (fun q' hq' => (hglobal kU kV q' hq').trans_eq hq_eqM.symm) φ hφ_zero
    have hd2 : dG_gen_U TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (swapUV q) ψ = 0 := by
      refine dG_gen_U_eq_zero_of_max TZ hTZ TY hTY cZ cY β₂ β₁ δ₂ δ₁ hβ₂ (by linarith) hδ₁ a
        (swapUV q) (isPmf_swapUV hq_pmf) ?_ ψ hψ_zero
      intro q' hq'
      rw [G_gen_swapUV, ← G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a q']
      exact (hglobal kU kV (swapUV q') (isPmf_swapUV hq')).trans_eq hq_eqM.symm
    -- Nonnegativity of `1 + ε * condPhi*` for Jensen
    have h1VZ1 : ∀ vz, 0 ≤ 1 + ε * condPhiVZ TZ q φ vz := fun vz => by
      by_cases h0 : margVZ TZ q vz = 0
      · simp [condPhiVZ, h0]
      · have hpos' := lt_of_le_of_ne (margVZ_nonneg hTZ hq_pmf vz) (Ne.symm h0)
        have hnn := margVZ_nonneg hTZ hq1_pmf vz
        rw [margVZ_perturb_U TZ hTZ q hq_pmf φ ε vz] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have h1VZ2 : ∀ uy, 0 ≤ 1 + ε * condPhiVZ TY (swapUV q) ψ uy := fun uy => by
      by_cases h0 : margVZ TY (swapUV q) uy = 0
      · simp [condPhiVZ, h0]
      · have hpos' := lt_of_le_of_ne (margVZ_nonneg hTY (isPmf_swapUV hq_pmf) uy) (Ne.symm h0)
        have hnn := margVZ_nonneg hTY hq2_pmf uy
        rw [margVZ_perturb_U TY hTY (swapUV q) (isPmf_swapUV hq_pmf) ψ ε uy] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have h1Y1 : ∀ y, 0 ≤ 1 + ε * condPhiY TY q φ y := fun y => by
      by_cases h0 : margY TY q y = 0
      · simp [condPhiY, h0]
      · have hpos' := lt_of_le_of_ne (margY_nonneg hTY hq_pmf y) (Ne.symm h0)
        have hnn := margY_nonneg hTY hq1_pmf y
        rw [margY_perturb_U TY hTY q hq_pmf φ ε y] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have h1Z1 : ∀ z, 0 ≤ 1 + ε * condPhiZ TZ q φ z := fun z => by
      by_cases h0 : margZ TZ q z = 0
      · simp [condPhiZ, h0]
      · have hpos' := lt_of_le_of_ne (margZ_nonneg hTZ hq_pmf z) (Ne.symm h0)
        have hnn := margZ_nonneg hTZ hq1_pmf z
        rw [margZ_perturb_U TZ hTZ q hq_pmf φ ε z] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have hj1 := jensen_rFun_VZ TZ hTZ q hq_pmf φ ε h1VZ1
    have hj1V := jensen_rFun_VZ_to_V TZ hTZ q hq_pmf φ ε h1VZ1
    have hj1U := jensen_rFun_U_to_Y TY hTY q hq_pmf φ ε h1φ
    have hj2 := jensen_rFun_VZ TY hTY (swapUV q) (isPmf_swapUV hq_pmf) ψ ε h1VZ2
    have hj2U := jensen_rFun_VZ_to_V TY hTY (swapUV q) (isPmf_swapUV hq_pmf) ψ ε h1VZ2
    have hj2V := jensen_rFun_U_to_Y TZ hTZ (swapUV q) (isPmf_swapUV hq_pmf) ψ ε h1ψ
    -- Match `condPhiY` and `condPhiZ` across the coupled perturbations!
    have hmY_swap : margZ TY (swapUV q) = margY TY q := by ext y; simp [margY, margZ, margX_swapUV]
    have hmZ_swap : margY TZ (swapUV q) = margZ TZ q := by ext z; simp [margY, margZ, margX_swapUV]
    have hcY_eq : ∀ y, condPhiZ TY (swapUV q) ψ y = condPhiY TY q φ y := by
      intro y; dsimp [condPhiZ, condPhiY]; rw [hmY_swap]
      split_ifs with h0
      · rfl
      · rw [hmatchY y]
    have hcZ_eq : ∀ z, condPhiY TZ (swapUV q) ψ z = condPhiZ TZ q φ z := by
      intro z; dsimp [condPhiY, condPhiZ]; rw [hmZ_swap]
      split_ifs with h0
      · rfl
      · rw [hmatchZ z]
    -- Weighted combination with `b₁ = β₁ - cY > 0` and `b₂ = β₂ - cZ > 0` (sharp additive threshold!)
    have hG1_le : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) ≤ M :=
      hglobal kU kV _ hq1_pmf
    have hG2_le : G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) ≤ M := by
      rw [← G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a _]
      exact hglobal kU kV _ (isPmf_swapUV hq2_pmf)
    rw [hd1, mul_zero, add_zero, hq_eqM] at hG1
    rw [hd2, mul_zero, add_zero, G_gen_swapUV, hq_eqM, hmY_swap, hmZ_swap] at hG2
    simp_rw [hcY_eq, hcZ_eq] at hG2
    rw [hmY_swap] at hj2; simp_rw [hcY_eq] at hj2
    rw [hmZ_swap] at hj2V; simp_rw [hcZ_eq] at hj2V
    let DY := ∑ y : Fin kY, margY TY q y * rFun (ε * condPhiY TY q φ y)
    let DZ := ∑ z : Fin kZ, margZ TZ q z * rFun (ε * condPhiZ TZ q φ z)
    have hDY_nn : 0 ≤ DY := Finset.sum_nonneg fun y _ =>
      mul_nonneg (margY_nonneg hTY hq_pmf y) (rFun_nonneg (by linarith [h1Y1 y]))
    have hDZ_nn : 0 ≤ DZ := Finset.sum_nonneg fun z _ =>
      mul_nonneg (margZ_nonneg hTZ hq_pmf z) (rFun_nonneg (by linarith [h1Z1 z]))
    let b1 : ℝ := β₁ - cY
    let b2 : ℝ := β₂ - cZ
    have hb1 : 0 < b1 := sub_pos.mpr hcY
    have hb2 : 0 < b2 := sub_pos.mpr hcZ
    have hΔ1 : (b1 - 1) * DY + b2 * DZ ≤
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) - M := by
      have h1 := mul_le_mul_of_nonneg_left hj1 (by linarith : 0 ≤ β₂)
      have h2 := mul_le_mul_of_nonneg_left hj1U (sub_nonneg.mpr hβ₁)
      have h3 := mul_nonneg hδ₂ (sub_nonneg.mpr hj1V)
      dsimp [b1, b2]; linarith
    have hΔ2 : b1 * DY + (b2 - 1) * DZ ≤
        G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) - M := by
      have h1 := mul_le_mul_of_nonneg_left hj2 (by linarith : 0 ≤ β₁)
      have h2 := mul_le_mul_of_nonneg_left hj2V (sub_nonneg.mpr hβ₂)
      have h3 := mul_nonneg hδ₁ (sub_nonneg.mpr hj2U)
      dsimp [b1, b2]; linarith
    have hsum_ge0 : 0 ≤ b1 * (G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) - M) +
        b2 * (G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) - M) := by
      have hcomb_eq : b1 * ((b1 - 1) * DY + b2 * DZ) + b2 * (b1 * DY + (b2 - 1) * DZ) =
          (b1 + b2 - 1) * (b1 * DY + b2 * DZ) := by ring
      have hrhs_nn : 0 ≤ (b1 + b2 - 1) * (b1 * DY + b2 * DZ) :=
        mul_nonneg (by dsimp [b1, b2]; linarith)
          (add_nonneg (mul_nonneg (le_of_lt hb1) hDY_nn) (mul_nonneg (le_of_lt hb2) hDZ_nn))
      have hmul1 := mul_le_mul_of_nonneg_left hΔ1 (le_of_lt hb1)
      have hmul2 := mul_le_mul_of_nonneg_left hΔ2 (le_of_lt hb2)
      linarith
    have hG1_eqM : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) = M := by
      have h1 : b1 * (G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb1) (sub_nonpos.mpr hG1_le)
      have h2 : b2 * (G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb2) (sub_nonpos.mpr hG2_le)
      have h1_zero : b1 * (G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) - M) = 0 := by
        linarith
      rcases mul_eq_zero.mp h1_zero with hb0 | hsub0
      · exact absurd hb0 (ne_of_gt hb1)
      · exact sub_eq_zero.mp hsub0
    have hG2_eqM : G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) = M := by
      have h1 : b1 * (G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb1) (sub_nonpos.mpr hG1_le)
      have h2 : b2 * (G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb2) (sub_nonpos.mpr hG2_le)
      have h2_zero : b2 * (G_gen TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) - M) = 0 := by
        linarith
      rcases mul_eq_zero.mp h2_zero with hb0 | hsub0
      · exact absurd hb0 (ne_of_gt hb2)
      · exact sub_eq_zero.mp hsub0
    -- Drop whichever symbol `u0` or `v0` hits the simplex boundary first!
    rcases min_cases ε1 ε2 with ⟨hε_eq, _⟩ | ⟨hε_eq, _⟩
    · obtain ⟨kU', rfl⟩ : ∃ kU', kU = kU' + 1 := ⟨kU - 1, by omega⟩
      have hhit : 1 + ε * φ u0 = 0 := by dsimp [ε]; rw [hε_eq]; dsimp [ε1]; field_simp [ne_of_lt hφ0_neg]; ring
      have hmU0 : margU (fun z => q z * (1 + ε * φ z.1)) u0 = 0 := by
        simp only [margU, hhit, mul_zero, Finset.sum_const_zero]
      rcases dropU_preserves TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (fun z => q z * (1 + ε * φ z.1)) hq1_pmf u0 hmU0 with
        ⟨hq', heq'⟩
      exact hs0_min (kU' + kV) (by omega) ⟨kU', kV, dropU _ u0, rfl, hq', heq'.trans hG1_eqM⟩
    · obtain ⟨kV', rfl⟩ : ∃ kV', kV = kV' + 1 := ⟨kV - 1, by omega⟩
      have hhit : 1 + ε * ψ v0 = 0 := by dsimp [ε]; rw [hε_eq]; dsimp [ε2]; field_simp [ne_of_lt hψ0_neg]; ring
      have hmV0 : margU (fun z => swapUV q z * (1 + ε * ψ z.1)) v0 = 0 := by
        simp only [margU, hhit, mul_zero, Finset.sum_const_zero]
      rcases dropU_preserves TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (fun z => swapUV q z * (1 + ε * ψ z.1)) hq2_pmf v0 hmV0 with
        ⟨hq', heq'⟩
      have hGback : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a
          (swapUV (dropU (fun z => swapUV q z * (1 + ε * ψ z.1)) v0)) = M := by
        rw [G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a (dropU _ v0), heq', hG2_eqM]
      exact hs0_min (kU + kV') (by omega)
        ⟨kU, kV', swapUV (dropU (fun z => swapUV q z * (1 + ε * ψ z.1)) v0), rfl, isPmf_swapUV hq', hGback⟩
  -- Step 3b: Individual receiver-rank bounds `kU ≤ receiverRank TY` and `kV ≤ receiverRank TZ`
  have hkU_le_rY : kU ≤ receiverRank TY := by
    by_contra hgt
    rcases G_gen_reduce_U_le_receiverRank TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂ hβ₁ (by linarith) hδ₂
        (le_of_lt hcZ) a kU kV q hq_pmf with ⟨kU', q1, hkU', hq1, hG1⟩
    have hGeq : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q1 = M :=
      le_antisymm (hglobal kU' kV q1 hq1) (hq_eqM.symm.le.trans hG1)
    exact hs0_min (kU' + kV) (by omega) ⟨kU', kV, q1, rfl, hq1, hGeq⟩
  have hkV_le_rZ : kV ≤ receiverRank TZ := by
    by_contra hgt
    rcases G_gen_reduce_U_le_receiverRank TZ hTZ TY hTY cZ cY β₂ β₁ δ₂ δ₁ hβ₂ (by linarith) hδ₁
        (le_of_lt hcY) a kV kU (swapUV q) (isPmf_swapUV hq_pmf) with ⟨kV', q1, hkV', hq1, hG1⟩
    have hGback : G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (swapUV q1) = M := by
      have hle := hglobal kU kV' (swapUV q1) (isPmf_swapUV hq1)
      have h1 := G_gen_swapUV TZ TY cZ cY β₂ β₁ δ₂ δ₁ a q1
      rw [G_gen_swapUV, hq_eqM] at hG1; linarith
    exact hs0_min (kU + kV') (by omega) ⟨kU, kV', swapUV q1, rfl, isPmf_swapUV hq1, hGback⟩
  -- Step 4: Determinism `X = f(U, V)`
  rcases G_gen_deterministic_reduction hm TY hTY TZ hTZ cY cZ β₁ β₂ δ₁ δ₂
      (by linarith) (by linarith) (by linarith) (by linarith) a q hq_pmf with ⟨f, hq'_pmf, hq'_ge⟩
  let q' : Fin kU × Fin kV × Fin m → ℝ := fun z =>
    if z.2.2 = f (z.1, z.2.1) then margUV q (z.1, z.2.1) else 0
  have hmUV' : margUV q' = margUV q := by ext uv; simp [margUV, q']
  refine ⟨kU, kV, f, q', hkU_pos, hkV_pos, hkU_le_rY, hkV_le_rZ, hs0_ler1, hq'_pmf, ?_, ?_⟩
  · intro u v x; simp [q', hmUV']
  · intro kU1 kV1 q1 hq1
    exact (hglobal kU1 kV1 q1 hq1).trans (hq_eqM.symm.le.trans hq'_ge)

/-- Compactness limit lemma for deterministic maximizers: if a sequence of functionals `F n`
converges to `F_lim` (jointly continuously on fixed `(kU, kV)`) and each `F n` admits a
deterministic global maximizer within fixed finite cardinality bounds `(R1, R2, R12)`, then
`F_lim` also admits a deterministic global maximizer within `(R1, R2, R12)`. -/
lemma compact_limit_det_maximizer {m : ℕ} (R1 R2 R12 : ℕ)
    (F : ℕ → ∀ {kU kV : ℕ}, (Fin kU × Fin kV × Fin m → ℝ) → ℝ)
    (F_lim : ∀ {kU kV : ℕ}, (Fin kU × Fin kV × Fin m → ℝ) → ℝ)
    (hcast : ∀ (n kU1 kV1 kU2 kV2 : ℕ) (hU : kU1 = kU2) (hV : kV1 = kV2)
      (q : Fin kU1 × Fin kV1 × Fin m → ℝ),
      F n (fun z : Fin kU2 × Fin kV2 × Fin m => q (Fin.cast hU.symm z.1, Fin.cast hV.symm z.2.1, z.2.2)) = F n q)
    (hpt : ∀ {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ),
      Filter.Tendsto (fun n => F n q) Filter.atTop (nhds (F_lim q)))
    (hjoint : ∀ {kU kV : ℕ} (φ : ℕ → ℕ) (p : ℕ → Fin kU × Fin kV × Fin m → ℝ)
      (p0 : Fin kU × Fin kV × Fin m → ℝ),
      Filter.Tendsto φ Filter.atTop Filter.atTop →
      Filter.Tendsto p Filter.atTop (nhds p0) →
      Filter.Tendsto (fun j => F (φ j) (p j)) Filter.atTop (nhds (F_lim p0)))
    (hseq : ∀ n : ℕ, ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ R1 ∧ kV' ≤ R2 ∧ kU' + kV' ≤ R12 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q → F n q ≤ F n q') :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ R1 ∧ kV' ≤ R2 ∧ kU' + kV' ≤ R12 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q → F_lim q ≤ F_lim q' := by
  classical
  choose kU_n kV_n f_n q_n h1_n h2_n h3_n h4_n h5_n hpmf_n hdet_n hmax_n using hseq
  -- Step 1: Pigeonhole on `(kU_n, kV_n) ∈ Fin (R1 + 1) × Fin (R2 + 1)`
  let g1 : ℕ → Fin (R1 + 1) × Fin (R2 + 1) := fun n =>
    (⟨kU_n n, Nat.lt_succ_of_le (h3_n n)⟩, ⟨kV_n n, Nat.lt_succ_of_le (h4_n n)⟩)
  rcases Finite.exists_infinite_fiber g1 with ⟨⟨⟨kU', hkU'_lt⟩, ⟨kV', hkV'_lt⟩⟩, hinf1⟩
  have hS1_inf : {n : ℕ | kU_n n = kU' ∧ kV_n n = kV'}.Infinite := by
    refine (Set.infinite_coe_iff.mp hinf1).mono ?_
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g1, Prod.mk.injEq, Fin.mk.injEq] at hn
    exact hn
  -- Step 2: Reindex `f_n` on `S1` to a single type `Fin kU' × Fin kV' → Fin m` and apply pigeonhole
  let eCast : ∀ n : ℕ, kU_n n = kU' → kV_n n = kV' → (Fin kU' × Fin kV' → Fin m) :=
    fun n hU hV uv => f_n n (Fin.cast hU.symm uv.1, Fin.cast hV.symm uv.2)
  let g2 : {n : ℕ // kU_n n = kU' ∧ kV_n n = kV'} → (Fin kU' × Fin kV' → Fin m) :=
    fun n => eCast n.1 n.2.1 n.2.2
  have : Infinite {n : ℕ // kU_n n = kU' ∧ kV_n n = kV'} := hS1_inf.to_subtype
  rcases Finite.exists_infinite_fiber g2 with ⟨f, hinf2⟩
  let S2 : Set ℕ := {n : ℕ | ∃ h : kU_n n = kU' ∧ kV_n n = kV', eCast n h.1 h.2 = f}
  have hS2_inf : S2.Infinite := by
    have hinj : Set.InjOn Subtype.val (g2 ⁻¹' {f}) := fun _ _ _ _ h => Subtype.ext h
    refine ((Set.infinite_coe_iff.mp hinf2).image hinj).mono ?_
    rintro _ ⟨⟨n, h⟩, hn, rfl⟩
    exact ⟨h, hn⟩
  -- Enumerate `S2` by a strictly increasing subsequence `φ : ℕ → ℕ`
  let φ : ℕ → ℕ := Nat.nth (· ∈ S2)
  have hφ_mem : ∀ j : ℕ, φ j ∈ S2 := fun j => Nat.nth_mem_of_infinite hS2_inf j
  have hφ_strict : StrictMono φ := Nat.nth_strictMono hS2_inf
  have hφ_tendsto : Filter.Tendsto φ Filter.atTop Filter.atTop := hφ_strict.tendsto_atTop
  have h0_mem : ∃ h : kU_n (φ 0) = kU' ∧ kV_n (φ 0) = kV', eCast (φ 0) h.1 h.2 = f := hφ_mem 0
  rcases h0_mem with ⟨⟨hU0, hV0⟩, _⟩
  have hkU'_ge1 : 1 ≤ kU' := hU0 ▸ h1_n (φ 0)
  have hkV'_ge1 : 1 ≤ kV' := hV0 ▸ h2_n (φ 0)
  have hkU'_le : kU' ≤ R1 := hU0 ▸ h3_n (φ 0)
  have hkV'_le : kV' ≤ R2 := hV0 ▸ h4_n (φ 0)
  have hsum_le : kU' + kV' ≤ R12 := hU0 ▸ hV0 ▸ h5_n (φ 0)
  -- Cast `q_n (φ j)` to `Fin kU' × Fin kV' × Fin m → ℝ`
  let p_seq : ℕ → (Fin kU' × Fin kV' × Fin m → ℝ) := fun j z =>
    let h := (hφ_mem j).choose
    q_n (φ j) (Fin.cast h.1.symm z.1, Fin.cast h.2.symm z.2.1, z.2.2)
  have hp_pmf : ∀ j : ℕ, IsPmf (p_seq j) := fun j => by
    have h := (hφ_mem j).choose
    have hU := h.1; have hV := h.2
    refine ⟨fun z => (hpmf_n (φ j)).1 _, ?_⟩
    let e : (Fin kU' × Fin kV' × Fin m) ≃ (Fin (kU_n (φ j)) × Fin (kV_n (φ j)) × Fin m) :=
      Equiv.prodCongr (finCongr hU.symm) (Equiv.prodCongr (finCongr hV.symm) (Equiv.refl _))
    exact (Equiv.sum_comp e (q_n (φ j))).trans (hpmf_n (φ j)).2
  have hp_det : ∀ j : ℕ, ∀ u v x, p_seq j (u, v, x) = if x = f (u, v) then margUV (p_seq j) (u, v) else 0 := by
    intro j u v x
    have h := (hφ_mem j).choose
    have hf_eq : eCast (φ j) h.1 h.2 = f := (hφ_mem j).choose_spec
    have hmUV : margUV (p_seq j) (u, v) = margUV (q_n (φ j)) (Fin.cast h.1.symm u, Fin.cast h.2.symm v) := rfl
    rw [hmUV]
    have hd := hdet_n (φ j) (Fin.cast h.1.symm u) (Fin.cast h.2.symm v) x
    have hf_pt : f_n (φ j) (Fin.cast h.1.symm u, Fin.cast h.2.symm v) = f (u, v) := congr_fun hf_eq (u, v)
    simpa [p_seq, hf_pt] using hd
  have hp_max : ∀ j : ℕ, ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
      F (φ j) q ≤ F (φ j) (p_seq j) := by
    intro j kU kV q hq
    have h := (hφ_mem j).choose
    rw [hcast (φ j) (kU_n (φ j)) (kV_n (φ j)) kU' kV' h.1 h.2 (q_n (φ j))]
    exact hmax_n (φ j) kU kV q hq
  -- Step 3: Compactness of deterministic PMF set gives a convergent subsequence `p_seq (ψ j) → q'`
  let Kdet : Set (Fin kU' × Fin kV' × Fin m → ℝ) :=
    {q | IsPmf q ∧ ∀ u v x, q (u, v, x) = if x = f (u, v) then margUV q (u, v) else 0}
  have hKdet_compact : IsCompact Kdet := by
    have hclosed : IsClosed {q : Fin kU' × Fin kV' × Fin m → ℝ |
        ∀ u v x, q (u, v, x) = if x = f (u, v) then margUV q (u, v) else 0} := by
      have hset : {q : Fin kU' × Fin kV' × Fin m → ℝ |
          ∀ u v x, q (u, v, x) = if x = f (u, v) then margUV q (u, v) else 0} =
          ⋂ u, ⋂ v, ⋂ x, {q | q (u, v, x) = if x = f (u, v) then margUV q (u, v) else 0} := by
        ext q; simp
      rw [hset]
      refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun x => ?_
      refine isClosed_eq (continuous_apply (u, v, x)) ?_
      by_cases hx : x = f (u, v)
      · simp only [hx, ↓reduceIte]
        exact continuous_finsetSum _ fun x' _ => continuous_apply (u, v, x')
      · simp only [hx, ↓reduceIte]; exact continuous_const
    exact isCompact_isPmf.inter_right hclosed
  rcases hKdet_compact.tendsto_subseq (fun j => ⟨hp_pmf j, hp_det j⟩) with ⟨q', ⟨hq'_pmf, hq'_det⟩, ψ, hψ_strict, hψ_tendsto⟩
  refine ⟨kU', kV', f, q', hkU'_ge1, hkV'_ge1, hkU'_le, hkV'_le, hsum_le, hq'_pmf, hq'_det, ?_⟩
  intro kU kV q hq
  have hcomp_tendsto : Filter.Tendsto (φ ∘ ψ) Filter.atTop Filter.atTop := hφ_tendsto.comp hψ_strict.tendsto_atTop
  have hL : Filter.Tendsto (fun j => F (φ (ψ j)) q) Filter.atTop (nhds (F_lim q)) :=
    (hpt q).comp hcomp_tendsto
  have hR : Filter.Tendsto (fun j => F (φ (ψ j)) (p_seq (ψ j))) Filter.atTop (nhds (F_lim q')) :=
    hjoint (φ ∘ ψ) (p_seq ∘ ψ) q' hcomp_tendsto hψ_tendsto
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun j => hp_max (ψ j) kU kV q hq)

lemma continuous_G_gen_any {m kY kZ kU kV : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ) (a : Fin m → ℝ) :
    Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q) := by
  have hc_ent : ∀ {ι : Type} [Fintype ι] (F : (Fin kU × Fin kV × Fin m → ℝ) → ι → ℝ),
      (∀ i, Continuous (fun q => F q i)) → Continuous (fun q => entN (F q)) := fun F hF =>
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (hF i)
  have hc_margX : ∀ x : Fin m, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margX q x) := fun x =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => continuous_apply (u, v, x)
  have hc_margY : ∀ y : Fin kY, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margY TY q y) := fun y =>
    continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const
  have hc_margZ : ∀ z : Fin kZ, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margZ TZ q z) := fun z =>
    continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const
  have hc_margU : ∀ u : Fin kU, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margU q u) := fun u =>
    continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun x _ => continuous_apply (u, v, x)
  have hc_margV : ∀ v : Fin kV, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margV q v) := fun v =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun x _ => continuous_apply (u, v, x)
  have hc_margUV : ∀ uv : Fin kU × Fin kV, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margUV q uv) := fun uv =>
    continuous_finsetSum _ fun x _ => continuous_apply (uv.1, uv.2, x)
  have hc_margUY : ∀ uy : Fin kU × Fin kY, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margUY TY q uy) := fun uy =>
    continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun x _ => (continuous_apply (uy.1, v, x)).mul continuous_const
  have hc_margVZ : ∀ vz : Fin kV × Fin kZ, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margVZ TZ q vz) := fun vz =>
    continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun x _ => (continuous_apply (u, vz.1, x)).mul continuous_const
  unfold G_gen
  exact ((((((continuous_const.mul (hc_ent _ hc_margY)).add (continuous_const.mul (hc_ent _ hc_margZ))).add
    (hc_ent _ hc_margUV)).add (continuous_const.mul (hc_ent _ hc_margU))).add
    (continuous_const.mul (hc_ent _ hc_margV))).sub (continuous_const.mul (hc_ent _ hc_margUY))).sub
    (continuous_const.mul (hc_ent _ hc_margVZ)) |>.add
    (continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const)

/-- **Theorem 1 (Generalized Receiver-Rank and Channel-Rank Cardinality Reduction — Non-Strict Endpoint Form):**
Extends `G_gen_cardinality_reduction_strict` by compactness to non-strict `cY ≤ β₁`, `cZ ≤ β₂`
whenever `1 ≤ (β₁ - cY) + (β₂ - cZ)`. -/
theorem G_gen_cardinality_reduction {m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (cY cZ β₁ β₂ δ₁ δ₂ : ℝ)
    (hβ₁ : 1 ≤ β₁) (hβ₂ : 1 ≤ β₂) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hcY : cY ≤ β₁) (hcZ : cZ ≤ β₂) (hadd : 1 ≤ (β₁ - cY) + (β₂ - cZ))
    (a : Fin m → ℝ) :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ receiverRank TY ∧ kV' ≤ receiverRank TZ ∧
      kU' + kV' ≤ channelRank TY TZ + 1 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q ≤ G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q' := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by positivity
  have heps_tendsto : Filter.Tendsto eps Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine compact_limit_det_maximizer (receiverRank TY) (receiverRank TZ) (channelRank TY TZ + 1)
    (fun n {_ _} q => G_gen TY TZ (cY - eps n) (cZ - eps n) β₁ β₂ δ₁ δ₂ a q)
    (fun {_ _} q => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q)
    (fun n _ _ _ _ hU hV q => by subst hU; subst hV; rfl) ?_ ?_ ?_
  · intro kU kV q
    have hrew : (fun n => G_gen TY TZ (cY - eps n) (cZ - eps n) β₁ β₂ δ₁ δ₂ a q) =
        fun n => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q - eps n * (entN (margY TY q) + entN (margZ TZ q)) := by
      funext n; simp only [G_gen]; ring
    rw [hrew]
    have h0 : Filter.Tendsto (fun n => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q -
        eps n * (entN (margY TY q) + entN (margZ TZ q))) Filter.atTop
        (nhds (G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a q - 0 * (entN (margY TY q) + entN (margZ TZ q)))) :=
      tendsto_const_nhds.sub (heps_tendsto.mul tendsto_const_nhds)
    simpa using h0
  · intro kU kV φ p p0 hφ hp
    have hrew : (fun j => G_gen TY TZ (cY - eps (φ j)) (cZ - eps (φ j)) β₁ β₂ δ₁ δ₂ a (p j)) =
        fun j => G_gen TY TZ cY cZ β₁ β₂ δ₁ δ₂ a (p j) -
          eps (φ j) * (entN (margY TY (p j)) + entN (margZ TZ (p j))) := by
      funext j; simp only [G_gen]; ring
    rw [hrew]
    have hc_margX : ∀ x : Fin m, Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => margX q x) := fun x =>
      continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => continuous_apply (u, v, x)
    have hcont_Y : Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => entN (margY TY q)) :=
      continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp
        (continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const)
    have hcont_Z : Continuous (fun q : Fin kU × Fin kV × Fin m → ℝ => entN (margZ TZ q)) :=
      continuous_finsetSum _ fun z _ => Real.continuous_negMulLog.comp
        (continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const)
    have h1 := ((continuous_G_gen_any TY TZ cY cZ β₁ β₂ δ₁ δ₂ a).tendsto p0).comp hp
    have h2 := (heps_tendsto.comp hφ).mul (((hcont_Y.add hcont_Z).tendsto p0).comp hp)
    simpa using h1.sub h2
  · intro n
    exact G_gen_cardinality_reduction_strict hm TY hTY TZ hTZ (cY - eps n) (cZ - eps n) β₁ β₂ δ₁ δ₂
      hβ₁ hβ₂ hδ₁ hδ₂ (by linarith [heps_pos n]) (by linarith [heps_pos n]) (by linarith [heps_pos n]) a

/-! ### 10. Corollaries: Marton's `G_T` and Anantharam–Gohari–Nair (2019), Theorem 3 -/

/-- Corollary 1: Sharp channel-rank and receiver-rank cardinality reduction and determinism for
Marton's dual functional `G_T` over arbitrary finite alphabets `(m, kY, kZ)` and arbitrary
row-stochastic channels `(TY, TZ)`. -/
theorem G_T_cardinality_reduction {m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : Fin m → ℝ) :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ receiverRank TY ∧ kV' ≤ receiverRank TZ ∧
      kU' + kV' ≤ channelRank TY TZ + 1 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        G_T TY TZ α a q ≤ G_T TY TZ α a q' := by
  rcases G_gen_cardinality_reduction hm TY hTY TZ hTZ (1 - α) α 1 1 0 0
      (le_refl 1) (le_refl 1) (le_refl 0) (le_refl 0) (by linarith) (le_of_lt hα1) (by linarith) a with
    ⟨kU', kV', f, q', h1, h2, h3, h4, h5, hpmf, hdet, hmax⟩
  refine ⟨kU', kV', f, q', h1, h2, h3, h4, h5, hpmf, hdet, ?_⟩
  intro kU kV q hq
  rw [G_T_eq_G_gen, G_T_eq_G_gen]
  exact hmax kU kV q hq

/-- The Anantharam–Gohari–Nair (2019), Theorem 3 functional `S(p)` in nats:
`S(p) = -(δ₁ + λ*(δ₀+γ₂)) I(X; Y) - (1-λ)*(δ₀+γ₂) I(X; Z) + (δ₁+γ₂) I(U; Y) + γ₂ I(V; Z) - γ₂ I(U; V) - ∑ x, d(x) p(x)`. -/
noncomputable def AGN_S {m kY kZ : ℕ} (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (δ₁ δ₀ γ₂ l : ℝ) (d : Fin m → ℝ) {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ) : ℝ :=
  -(δ₁ + l * (δ₀ + γ₂)) * (entN (margY TY q) - ∑ x : Fin m, margX q x * entN (TY x)) -
  (1 - l) * (δ₀ + γ₂) * (entN (margZ TZ q) - ∑ x : Fin m, margX q x * entN (TZ x)) +
  (δ₁ + γ₂) * (entN (margU q) + entN (margY TY q) - entN (margUY TY q)) +
  γ₂ * (entN (margV q) + entN (margZ TZ q) - entN (margVZ TZ q)) -
  γ₂ * (entN (margU q) + entN (margV q) - entN (margUV q)) -
  ∑ x : Fin m, margX q x * d x

/-- Corollary 2 (Anantharam–Gohari–Nair 2019, Theorem 3, sharpened to channel & receiver ranks):
for arbitrary `m ≥ 1`, `kY`, `kZ`, arbitrary row-stochastic channels `(TY, TZ)`, `δ₁, δ₀ ≥ 0`,
`γ₂ > 0`, `l ∈ (0, 1)`, and `d : Fin m → ℝ`, the supremum of `AGN_S` is attained by a deterministic
mapping `X = f(U, V)` with `|U| ≤ r_Y`, `|V| ≤ r_Z`, and `|U| + |V| ≤ channelRank TY TZ + 1 ≤ m + 1`. -/
theorem AGN_2019_theorem3 {m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (δ₁ δ₀ γ₂ l : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₀ : 0 ≤ δ₀) (hγ₂ : 0 < γ₂)
    (hl0 : 0 < l) (hl1 : l < 1) (d : Fin m → ℝ) :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ receiverRank TY ∧ kV' ≤ receiverRank TZ ∧
      kU' + kV' ≤ channelRank TY TZ + 1 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        AGN_S TY TZ δ₁ δ₀ γ₂ l d q ≤ AGN_S TY TZ δ₁ δ₀ γ₂ l d q' := by
  let cY : ℝ := 1 - l * (1 + δ₀ / γ₂)
  let cZ : ℝ := 1 - (1 - l) * (1 + δ₀ / γ₂)
  let δ₁' : ℝ := δ₁ / γ₂
  let a : Fin m → ℝ := fun x =>
    ((δ₁ + l * (δ₀ + γ₂)) * entN (TY x) + (1 - l) * (δ₀ + γ₂) * entN (TZ x) - d x) / γ₂
  have hrel : ∀ {kU kV : ℕ} (q : Fin kU × Fin kV × Fin m → ℝ),
      AGN_S TY TZ δ₁ δ₀ γ₂ l d q = γ₂ * G_gen TY TZ cY cZ 1 1 δ₁' 0 a q := by
    intro kU kV q
    have hγne : γ₂ ≠ 0 := ne_of_gt hγ₂
    have hlin : γ₂ * (∑ x : Fin m, margX q x * a x) =
        (δ₁ + l * (δ₀ + γ₂)) * (∑ x : Fin m, margX q x * entN (TY x)) +
        (1 - l) * (δ₀ + γ₂) * (∑ x : Fin m, margX q x * entN (TZ x)) -
        ∑ x : Fin m, margX q x * d x := by
      simp only [a, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp [hγne]
    simp only [AGN_S, G_gen, cY, cZ, δ₁']
    rw [mul_add (a := γ₂), hlin]
    field_simp [hγne]; ring
  have hδ₀_div : 0 ≤ δ₀ / γ₂ := div_nonneg hδ₀ (le_of_lt hγ₂)
  have hcY : cY < 1 := by dsimp [cY]; nlinarith
  have hcZ : cZ < 1 := by dsimp [cZ]; nlinarith
  have hadd : 1 ≤ (1 - cY) + (1 - cZ) := by dsimp [cY, cZ]; linarith
  rcases G_gen_cardinality_reduction hm TY hTY TZ hTZ cY cZ 1 1 δ₁' 0
      (le_refl 1) (le_refl 1) (div_nonneg hδ₁ (le_of_lt hγ₂)) (le_refl 0) (le_of_lt hcY) (le_of_lt hcZ) hadd a with
    ⟨kU', kV', f, q', h1, h2, h3, h4, h5, hpmf, hdet, hmax⟩
  refine ⟨kU', kV', f, q', h1, h2, h3, h4, h5, hpmf, hdet, ?_⟩
  intro kU kV q hq
  rw [hrel q, hrel q']
  exact mul_le_mul_of_nonneg_left (hmax kU kV q hq) (le_of_lt hγ₂)

lemma tendsto_AGN_S {m kY kZ kU kV : ℕ}
    (TY : Fin m → Fin kY → ℝ) (TZ : Fin m → Fin kZ → ℝ)
    (δ₁ δ₀ γ₂ l : ℝ) (d : Fin m → ℝ)
    (γSeq lSeq : ℕ → ℝ) (p : ℕ → Fin kU × Fin kV × Fin m → ℝ) (p0 : Fin kU × Fin kV × Fin m → ℝ)
    (hγ : Filter.Tendsto γSeq Filter.atTop (nhds γ₂))
    (hl : Filter.Tendsto lSeq Filter.atTop (nhds l))
    (hp : Filter.Tendsto p Filter.atTop (nhds p0)) :
    Filter.Tendsto (fun n => AGN_S TY TZ δ₁ δ₀ (γSeq n) (lSeq n) d (p n)) Filter.atTop
      (nhds (AGN_S TY TZ δ₁ δ₀ γ₂ l d p0)) := by
  have hp_pt : ∀ z : Fin kU × Fin kV × Fin m, Filter.Tendsto (fun n => p n z) Filter.atTop (nhds (p0 z)) :=
    tendsto_pi_nhds.mp hp
  have ht_ent : ∀ {ι : Type} [Fintype ι] (F : ℕ → ι → ℝ) (F0 : ι → ℝ),
      (∀ i, Filter.Tendsto (fun n => F n i) Filter.atTop (nhds (F0 i))) →
      Filter.Tendsto (fun n => entN (F n)) Filter.atTop (nhds (entN F0)) := fun F F0 hF =>
    tendsto_finsetSum _ fun i _ => (Real.continuous_negMulLog.tendsto (F0 i)).comp (hF i)
  have hX : ∀ x : Fin m, Filter.Tendsto (fun n => margX (p n) x) Filter.atTop (nhds (margX p0 x)) := fun x =>
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => hp_pt (u, v, x)
  have hY : Filter.Tendsto (fun n => entN (margY TY (p n))) Filter.atTop (nhds (entN (margY TY p0))) :=
    ht_ent _ _ fun y => tendsto_finsetSum _ fun x _ => (hX x).mul tendsto_const_nhds
  have hZ : Filter.Tendsto (fun n => entN (margZ TZ (p n))) Filter.atTop (nhds (entN (margZ TZ p0))) :=
    ht_ent _ _ fun z => tendsto_finsetSum _ fun x _ => (hX x).mul tendsto_const_nhds
  have hU : Filter.Tendsto (fun n => entN (margU (p n))) Filter.atTop (nhds (entN (margU p0))) :=
    ht_ent _ _ fun u => tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun x _ => hp_pt (u, v, x)
  have hV : Filter.Tendsto (fun n => entN (margV (p n))) Filter.atTop (nhds (entN (margV p0))) :=
    ht_ent _ _ fun v => tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun x _ => hp_pt (u, v, x)
  have hUV : Filter.Tendsto (fun n => entN (margUV (p n))) Filter.atTop (nhds (entN (margUV p0))) :=
    ht_ent _ _ fun uv => tendsto_finsetSum _ fun x _ => hp_pt (uv.1, uv.2, x)
  have hUY : Filter.Tendsto (fun n => entN (margUY TY (p n))) Filter.atTop (nhds (entN (margUY TY p0))) :=
    ht_ent _ _ fun uy => tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun x _ => (hp_pt (uy.1, v, x)).mul tendsto_const_nhds
  have hVZ : Filter.Tendsto (fun n => entN (margVZ TZ (p n))) Filter.atTop (nhds (entN (margVZ TZ p0))) :=
    ht_ent _ _ fun vz => tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun x _ => (hp_pt (u, vz.1, x)).mul tendsto_const_nhds
  have hTY_lin : Filter.Tendsto (fun n => ∑ x : Fin m, margX (p n) x * entN (TY x)) Filter.atTop
      (nhds (∑ x : Fin m, margX p0 x * entN (TY x))) :=
    tendsto_finsetSum _ fun x _ => (hX x).mul tendsto_const_nhds
  have hTZ_lin : Filter.Tendsto (fun n => ∑ x : Fin m, margX (p n) x * entN (TZ x)) Filter.atTop
      (nhds (∑ x : Fin m, margX p0 x * entN (TZ x))) :=
    tendsto_finsetSum _ fun x _ => (hX x).mul tendsto_const_nhds
  have hd_lin : Filter.Tendsto (fun n => ∑ x : Fin m, margX (p n) x * d x) Filter.atTop
      (nhds (∑ x : Fin m, margX p0 x * d x)) :=
    tendsto_finsetSum _ fun x _ => (hX x).mul tendsto_const_nhds
  unfold AGN_S
  exact (((((((tendsto_const_nhds.add (hl.mul (tendsto_const_nhds.add hγ))).neg).mul (hY.sub hTY_lin)).sub
    (((tendsto_const_nhds.sub hl).mul (tendsto_const_nhds.add hγ)).mul (hZ.sub hTZ_lin))).add
    ((tendsto_const_nhds.add hγ).mul ((hU.add hY).sub hUY))).add
    (hγ.mul ((hV.add hZ).sub hVZ))).sub
    (hγ.mul ((hU.add hV).sub hUV))).sub hd_lin

/-- **Corollary 2 (Full Endpoint Closure — `AGN_2019_theorem3_full`):**
Extends `AGN_2019_theorem3` by compactness to ALL `γ₂ ≥ 0` and ALL `l ∈ [0, 1]`
(including the boundary/degenerate endpoints `γ₂ = 0` and `l ∈ {0, 1}`). -/
theorem AGN_2019_theorem3_full {m kY kZ : ℕ} (hm : 0 < m)
    (TY : Fin m → Fin kY → ℝ) (hTY : IsStoch TY)
    (TZ : Fin m → Fin kZ → ℝ) (hTZ : IsStoch TZ)
    (δ₁ δ₀ γ₂ l : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₀ : 0 ≤ δ₀) (hγ₂ : 0 ≤ γ₂)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (d : Fin m → ℝ) :
    ∃ (kU' kV' : ℕ) (f : Fin kU' × Fin kV' → Fin m) (q' : Fin kU' × Fin kV' × Fin m → ℝ),
      1 ≤ kU' ∧ 1 ≤ kV' ∧ kU' ≤ receiverRank TY ∧ kV' ≤ receiverRank TZ ∧
      kU' + kV' ≤ channelRank TY TZ + 1 ∧ IsPmf q' ∧
      (∀ u v x, q' (u, v, x) = if x = f (u, v) then margUV q' (u, v) else 0) ∧
      ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
        AGN_S TY TZ δ₁ δ₀ γ₂ l d q ≤ AGN_S TY TZ δ₁ δ₀ γ₂ l d q' := by
  let γSeq : ℕ → ℝ := fun n => γ₂ + 1 / ((n : ℝ) + 1)
  let lSeq : ℕ → ℝ := fun n => (l * ((n : ℝ) + 1) + 1 / 2) / ((n : ℝ) + 2)
  have hγ_pos : ∀ n : ℕ, 0 < γSeq n := fun n => by dsimp [γSeq]; positivity
  have hl_pos : ∀ n : ℕ, 0 < lSeq n := fun n => by
    dsimp [lSeq]; refine div_pos ?_ (by positivity); nlinarith
  have hl_lt1 : ∀ n : ℕ, lSeq n < 1 := fun n => by
    dsimp [lSeq]; rw [div_lt_one (by positivity)]; nlinarith
  have hγ_tendsto : Filter.Tendsto γSeq Filter.atTop (nhds γ₂) := by
    simpa [γSeq] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hl_tendsto : Filter.Tendsto lSeq Filter.atTop (nhds l) := by
    have hrew : lSeq = fun n : ℕ => l + (1 / 2 - l) * (1 / ((n : ℝ) + 2)) := by
      funext n; dsimp [lSeq]; field_simp; ring
    rw [hrew]
    have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) = (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
        funext n; push_cast; ring
      rw [heq]; exact h
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hdiv)
  refine compact_limit_det_maximizer (receiverRank TY) (receiverRank TZ) (channelRank TY TZ + 1)
    (fun n {_ _} q => AGN_S TY TZ δ₁ δ₀ (γSeq n) (lSeq n) d q)
    (fun {_ _} q => AGN_S TY TZ δ₁ δ₀ γ₂ l d q)
    (fun n _ _ _ _ hU hV q => by subst hU; subst hV; rfl) ?_ ?_ ?_
  · intro kU kV q
    exact tendsto_AGN_S TY TZ δ₁ δ₀ γ₂ l d γSeq lSeq (fun _ => q) q hγ_tendsto hl_tendsto tendsto_const_nhds
  · intro kU kV φ p p0 hφ hp
    exact tendsto_AGN_S TY TZ δ₁ δ₀ γ₂ l d (γSeq ∘ φ) (lSeq ∘ φ) p p0
      (hγ_tendsto.comp hφ) (hl_tendsto.comp hφ) hp
  · intro n
    exact AGN_2019_theorem3 hm TY hTY TZ hTZ δ₁ δ₀ (γSeq n) (lSeq n) hδ₁ hδ₀ (hγ_pos n) (hl_pos n) (hl_lt1 n) d

/-! ### 11. Exact Optimality (Sharpness) of `|U| + |V| ≤ r + 1` (`two_receiver_rank_bound_sharp`) -/

/-- Upper bound `entN p ≤ log |α|` for any PMF `p` on a nonempty finite type `α`. -/
lemma entN_le_log_card {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ) (hp : IsPmf p) :
    entN p ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : α, Real.negMulLog (p i) - p i * Real.log (Fintype.card α : ℝ) ≤
      (Fintype.card α : ℝ)⁻¹ - p i := by
    intro i
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, sub_zero]; positivity
    · have harg_pos : 0 < (Fintype.card α : ℝ)⁻¹ / p i := div_pos (inv_pos.mpr hcard_pos) hpos
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      rw [Real.log_div (ne_of_gt (inv_pos.mpr hcard_pos)) (ne_of_gt hpos), Real.log_inv] at hmul
      have hrhs : p i * ((Fintype.card α : ℝ)⁻¹ / p i - 1) = (Fintype.card α : ℝ)⁻¹ - p i := by
        field_simp [ne_of_gt hpos]
      rw [hrhs] at hmul
      simp only [Real.negMulLog]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hcancel : (Fintype.card α : ℝ) * (Fintype.card α : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt hcard_pos)
  change entN p - Real.log (Fintype.card α : ℝ) ≤
    (Fintype.card α : ℝ) * (Fintype.card α : ℝ)⁻¹ - 1 at hsum
  linarith

/-- Monotonicity of discrete entropy under marginalization: `H(A) ≤ H(A, B)`. -/
lemma entN_marg_fst_le {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ)
    (hp : ∀ ab, 0 ≤ p ab) :
    entN (fun a => ∑ b : β, p (a, b)) ≤ entN p := by
  simp only [entN, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum_nn : 0 ≤ ∑ b : β, p (a, b) := Finset.sum_nonneg fun b _ => hp (a, b)
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · rw [← h0, Real.negMulLog_zero]
    have hb0 : ∀ b : β, p (a, b) = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hp (a, b')).mp h0.symm b (Finset.mem_univ b)
    simp [hb0]
  · simp only [Real.negMulLog, neg_mul]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases eq_or_lt_of_le (hp (a, b)) with hb0 | hbpos
    · rw [← hb0]; simp
    · have hle : p (a, b) ≤ ∑ b' : β, p (a, b') :=
        Finset.single_le_sum (fun b' _ => hp (a, b')) (Finset.mem_univ b)
      have hlog : Real.log (p (a, b)) ≤ Real.log (∑ b' : β, p (a, b')) :=
        Real.log_le_log hbpos hle
      nlinarith

/-- Subadditivity of discrete entropy: `H(A, B) ≤ H(A) + H(B)` for any PMF `p` on `α × β`. -/
lemma entN_le_add_margs {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) (hp : IsPmf p) :
    entN p ≤ entN (fun a => ∑ b : β, p (a, b)) + entN (fun b => ∑ a : α, p (a, b)) := by
  let pA : α → ℝ := fun a => ∑ b : β, p (a, b)
  let pB : β → ℝ := fun b => ∑ a : α, p (a, b)
  have hterm : ∀ ab : α × β,
      Real.negMulLog (p ab) + p ab * Real.log (pA ab.1) + p ab * Real.log (pB ab.2) ≤
      pA ab.1 * pB ab.2 - p ab := by
    intro ⟨a, b⟩
    rcases eq_or_lt_of_le (hp.1 (a, b)) with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => hp.1 _) (Finset.sum_nonneg fun _ _ => hp.1 _)
    · have hApos : 0 < pA a := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun b' _ => hp.1 (a, b')) (Finset.mem_univ b))
      have hBpos : 0 < pB b := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun a' _ => hp.1 (a', b)) (Finset.mem_univ a))
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hApos hBpos) hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      rw [Real.log_div (ne_of_gt (mul_pos hApos hBpos)) (ne_of_gt hpos),
        Real.log_mul (ne_of_gt hApos) (ne_of_gt hBpos)] at hmul
      have hrhs : p (a, b) * (pA a * pB b / p (a, b) - 1) = pA a * pB b - p (a, b) := by
        field_simp [ne_of_gt hpos]
      rw [hrhs] at hmul
      simp only [Real.negMulLog]; linarith
  have hsum := Finset.sum_le_sum fun ab (_ : ab ∈ Finset.univ) => hterm ab
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2] at hsum
  have h1 : ∑ ab : α × β, p ab * Real.log (pA ab.1) = -entN pA := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, entN, Real.negMulLog,
      Finset.sum_neg_distrib, neg_mul, neg_neg]
    rfl
  have h2 : ∑ ab : α × β, p ab * Real.log (pB ab.2) = -entN pB := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [← Finset.sum_mul, entN, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
    rfl
  have h3 : ∑ ab : α × β, pA ab.1 * pB ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hA1 : ∑ a : α, pA a = 1 := by simpa [pA, Fintype.sum_prod_type] using hp.2
    have hB1 : ∑ b : β, pB b = 1 := by
      have : ∑ b : β, ∑ a : α, p (a, b) = ∑ a : α, ∑ b : β, p (a, b) := Finset.sum_comm
      rw [show (∑ b : β, pB b) = ∑ b : β, ∑ a : α, p (a, b) from rfl, this]
      simpa [Fintype.sum_prod_type] using hp.2
    simp only [← Finset.mul_sum, hB1, mul_one, hA1]
  change entN p + (∑ ab : α × β, p ab * Real.log (pA ab.1)) +
    (∑ ab : α × β, p ab * Real.log (pB ab.2)) ≤ (∑ ab : α × β, pA ab.1 * pB ab.2) - 1 at hsum
  rw [h1, h2, h3] at hsum
  linarith

/-- Deterministic product broadcast channel `X = Fin nA × Fin nB`, `Y = A`, `Z = B`. -/
def prodTY (nA nB : ℕ) : Fin (nA * nB) → Fin nA → ℝ :=
  fun x a => if (finProdFinEquiv.symm x).1 = a then 1 else 0

def prodTZ (nA nB : ℕ) : Fin (nA * nB) → Fin nB → ℝ :=
  fun x b => if (finProdFinEquiv.symm x).2 = b then 1 else 0

lemma isStoch_prodTY (nA nB : ℕ) : IsStoch (prodTY nA nB) := by
  refine ⟨fun x a => by dsimp [prodTY]; split_ifs <;> norm_num, fun x => ?_⟩
  simp [prodTY]

lemma isStoch_prodTZ (nA nB : ℕ) : IsStoch (prodTZ nA nB) := by
  refine ⟨fun x b => by dsimp [prodTZ]; split_ifs <;> norm_num, fun x => ?_⟩
  simp [prodTZ]

/-- Exact combined channel rank of the deterministic product channel: `r = nA + nB - 1`. -/
lemma channelRank_prod (nA nB : ℕ) (hnA : 0 < nA) (hnB : 0 < nB) :
    channelRank (prodTY nA nB) (prodTZ nA nB) = nA + nB - 1 := by
  let a0 : Fin nA := ⟨0, hnA⟩
  let b0 : Fin nB := ⟨0, hnB⟩
  let ℓ : (Fin nA ⊕ Fin nB → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => (∑ a : Fin nA, w (Sum.inl a)) - (∑ b : Fin nB, w (Sum.inr b))
      map_add' := fun w1 w2 => by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c w => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
  have hrange_eq_ker : LinearMap.range (channelMap (prodTY nA nB) (prodTZ nA nB)) = LinearMap.ker ℓ := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨δ, rfl⟩
      simp only [ℓ, channelMap, LinearMap.coe_mk, AddHom.coe_mk, prodTY, prodTZ]
      have hA : ∑ a : Fin nA, ∑ x : Fin (nA * nB), δ x * (if (finProdFinEquiv.symm x).1 = a then 1 else 0) =
          ∑ x : Fin (nA * nB), δ x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by simp
      have hB : ∑ b : Fin nB, ∑ x : Fin (nA * nB), δ x * (if (finProdFinEquiv.symm x).2 = b then 1 else 0) =
          ∑ x : Fin (nA * nB), δ x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by simp
      rw [hA, hB, sub_self]
    · intro hw
      have hsum_eq : ∑ a : Fin nA, w (Sum.inl a) = ∑ b : Fin nB, w (Sum.inr b) := sub_eq_zero.mp hw
      let δ : Fin (nA * nB) → ℝ := fun x =>
        let ab := finProdFinEquiv.symm x
        if ab.1 = a0 ∧ ab.2 = b0 then
          w (Sum.inl a0) - ∑ b ∈ Finset.univ.erase b0, w (Sum.inr b)
        else if ab.2 = b0 then w (Sum.inl ab.1)
        else if ab.1 = a0 then w (Sum.inr ab.2)
        else 0
      have hδ : ∀ a b, δ (finProdFinEquiv (a, b)) =
          if a = a0 ∧ b = b0 then
            w (Sum.inl a0) - ∑ b' ∈ Finset.univ.erase b0, w (Sum.inr b')
          else if b = b0 then w (Sum.inl a)
          else if a = a0 then w (Sum.inr b)
          else 0 := fun a b => by simp only [δ, Equiv.symm_apply_apply]
      refine ⟨δ, ?_⟩
      ext s
      cases s with
      | inl a =>
        simp only [channelMap, LinearMap.coe_mk, AddHom.coe_mk, prodTY]
        have hreidx : ∑ x : Fin (nA * nB), δ x * (if (finProdFinEquiv.symm x).1 = a then 1 else 0) =
            ∑ ab : Fin nA × Fin nB, δ (finProdFinEquiv ab) * (if ab.1 = a then 1 else 0) :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun x => by rw [Equiv.apply_symm_apply])
        rw [hreidx, Fintype.sum_prod_type]
        have hinner : ∀ a' : Fin nA,
            ∑ b : Fin nB, δ (finProdFinEquiv (a', b)) * (if a' = a then 1 else 0) =
            if a' = a then ∑ b : Fin nB, δ (finProdFinEquiv (a', b)) else 0 := fun a' => by
          split_ifs <;> simp
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases ha : a = a0
        · subst ha
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
          have h0 : δ (finProdFinEquiv (a0, b0)) = w (Sum.inl a0) - ∑ b ∈ Finset.univ.erase b0, w (Sum.inr b) := by
            simp [hδ]
          have hrest : ∑ b ∈ Finset.univ.erase b0, δ (finProdFinEquiv (a0, b)) =
              ∑ b ∈ Finset.univ.erase b0, w (Sum.inr b) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hne : b ≠ b0 := (Finset.mem_erase.mp hb).1
            simp [hδ, hne]
          rw [h0, hrest]; ring
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
          have h0 : δ (finProdFinEquiv (a, b0)) = w (Sum.inl a) := by simp [hδ, ha]
          have hrest : ∑ b ∈ Finset.univ.erase b0, δ (finProdFinEquiv (a, b)) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have hne : b ≠ b0 := (Finset.mem_erase.mp hb).1
            simp [hδ, ha, hne]
          rw [h0, hrest, add_zero]
      | inr b =>
        simp only [channelMap, LinearMap.coe_mk, AddHom.coe_mk, prodTZ]
        have hreidx : ∑ x : Fin (nA * nB), δ x * (if (finProdFinEquiv.symm x).2 = b then 1 else 0) =
            ∑ ab : Fin nA × Fin nB, δ (finProdFinEquiv ab) * (if ab.2 = b then 1 else 0) :=
          Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun x => by rw [Equiv.apply_symm_apply])
        rw [hreidx, Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ b' : Fin nB,
            ∑ a : Fin nA, δ (finProdFinEquiv (a, b')) * (if b' = b then 1 else 0) =
            if b' = b then ∑ a : Fin nA, δ (finProdFinEquiv (a, b')) else 0 := fun b' => by
          split_ifs <;> simp
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hb : b = b0
        · subst hb
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
          have h0 : δ (finProdFinEquiv (a0, b0)) = w (Sum.inl a0) - ∑ b' ∈ Finset.univ.erase b0, w (Sum.inr b') := by
            simp [hδ]
          have hrest : ∑ a ∈ Finset.univ.erase a0, δ (finProdFinEquiv (a, b0)) =
              ∑ a ∈ Finset.univ.erase a0, w (Sum.inl a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
            simp [hδ, hne]
          have hA_split := Finset.add_sum_erase Finset.univ (fun a => w (Sum.inl a)) (Finset.mem_univ a0)
          have hB_split := Finset.add_sum_erase Finset.univ (fun b' => w (Sum.inr b')) (Finset.mem_univ b0)
          rw [h0, hrest]; linarith
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
          have h0 : δ (finProdFinEquiv (a0, b)) = w (Sum.inr b) := by simp [hδ, hb]
          have hrest : ∑ a ∈ Finset.univ.erase a0, δ (finProdFinEquiv (a, b)) = 0 := by
            refine Finset.sum_eq_zero fun a ha => ?_
            have hne : a ≠ a0 := (Finset.mem_erase.mp ha).1
            simp [hδ, hb, hne]
          rw [h0, hrest, add_zero]
  have hℓ_surj : Function.Surjective ℓ := by
    intro r
    refine ⟨fun s => if s = Sum.inl a0 then r else 0, ?_⟩
    simp [ℓ]
  have hrange_ℓ : Module.finrank ℝ (LinearMap.range ℓ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
  have hdom : Module.finrank ℝ (Fin nA ⊕ Fin nB → ℝ) = nA + nB := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  dsimp [channelRank]
  rw [hrange_eq_ker]
  omega

/-- **Theorem 2 (`two_receiver_rank_bound_sharp`)**: Exact optimality of the channel-rank bound
`|U| + |V| ≤ r + 1`. For every `nA, nB ≥ 1` and `α ∈ (0, 1)`, the deterministic product channel
`X = Fin nA × Fin nB`, `Y = A`, `Z = B` has combined channel rank `r = nA + nB - 1`, global maximum
`(1 - α) log nA + α log nB` attained at `U = A, V = B`, and EVERY global maximizer satisfies
`kU ≥ nA`, `kV ≥ nB`, and hence `kU + kV ≥ nA + nB = r + 1`. -/
theorem two_receiver_rank_bound_sharp (nA nB : ℕ) (hnA : 0 < nA) (hnB : 0 < nB)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    receiverRank (prodTY nA nB) = nA ∧
    receiverRank (prodTZ nA nB) = nB ∧
    channelRank (prodTY nA nB) (prodTZ nA nB) = nA + nB - 1 ∧
    (∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin (nA * nB) → ℝ), IsPmf q →
      G_T (prodTY nA nB) (prodTZ nA nB) α 0 q ≤ (1 - α) * Real.log nA + α * Real.log nB) ∧
    (∃ q_opt : Fin nA × Fin nB × Fin (nA * nB) → ℝ, IsPmf q_opt ∧
      G_T (prodTY nA nB) (prodTZ nA nB) α 0 q_opt = (1 - α) * Real.log nA + α * Real.log nB) ∧
    (∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin (nA * nB) → ℝ), IsPmf q →
      G_T (prodTY nA nB) (prodTZ nA nB) α 0 q = (1 - α) * Real.log nA + α * Real.log nB →
      nA ≤ kU ∧ nB ≤ kV ∧ channelRank (prodTY nA nB) (prodTZ nA nB) + 1 ≤ kU + kV) := by
  have : Nonempty (Fin nA) := ⟨⟨0, hnA⟩⟩
  have : Nonempty (Fin nB) := ⟨⟨0, hnB⟩⟩
  have hrY : receiverRank (prodTY nA nB) = nA := by
    have hsurj : Function.Surjective (receiverMap (prodTY nA nB)) := by
      intro w
      refine ⟨fun x => if (finProdFinEquiv.symm x).2 = ⟨0, hnB⟩ then w (finProdFinEquiv.symm x).1 else 0, ?_⟩
      ext a
      simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, prodTY]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun b _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ a) h)]
      rw [Finset.sum_eq_single ⟨0, hnB⟩ (fun b _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [receiverRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hrZ : receiverRank (prodTZ nA nB) = nB := by
    have hsurj : Function.Surjective (receiverMap (prodTZ nA nB)) := by
      intro w
      refine ⟨fun x => if (finProdFinEquiv.symm x).1 = ⟨0, hnA⟩ then w (finProdFinEquiv.symm x).2 else 0, ?_⟩
      ext b
      simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, prodTZ]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single ⟨0, hnA⟩ (fun a _ hne => Finset.sum_eq_zero fun b' _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single b (fun b' _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp
    rw [receiverRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hr := channelRank_prod nA nB hnA hnB
  have hTY := isStoch_prodTY nA nB
  have hTZ := isStoch_prodTZ nA nB
  have haux : ∀ (kU kV : ℕ) (q : Fin kU × Fin kV × Fin (nA * nB) → ℝ), IsPmf q →
      entN (margY (prodTY nA nB) q) ≤ Real.log nA ∧
      entN (margZ (prodTZ nA nB) q) ≤ Real.log nB ∧
      entN (margUV q) ≤ entN (margU q) + entN (margV q) ∧
      entN (margU q) ≤ entN (margUY (prodTY nA nB) q) ∧
      entN (margV q) ≤ entN (margVZ (prodTZ nA nB) q) ∧
      entN (margY (prodTY nA nB) q) ≤ entN (margUY (prodTY nA nB) q) ∧
      entN (margZ (prodTZ nA nB) q) ≤ entN (margVZ (prodTZ nA nB) q) := by
    intro kU kV q hq
    have hmY_pmf : IsPmf (margY (prodTY nA nB) q) := by
      refine ⟨margY_nonneg hTY hq, ?_⟩
      simp only [margY, margX, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∑ x : Fin (nA * nB), ∑ y : Fin nA, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * prodTY nA nB x y =
          ∑ x : Fin (nA * nB), ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, hTY.2 x, mul_one]
      rw [this, Finset.sum_comm]
      have h2 : ∑ u : Fin kU, ∑ x : Fin (nA * nB), ∑ v : Fin kV, q (u, v, x) =
          ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin (nA * nB), q (u, v, x) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [h2]; simpa [Fintype.sum_prod_type] using hq.2
    have hmZ_pmf : IsPmf (margZ (prodTZ nA nB) q) := by
      refine ⟨margZ_nonneg hTZ hq, ?_⟩
      simp only [margZ, margX, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∑ x : Fin (nA * nB), ∑ z : Fin nB, ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) * prodTZ nA nB x z =
          ∑ x : Fin (nA * nB), ∑ u : Fin kU, ∑ v : Fin kV, q (u, v, x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, hTZ.2 x, mul_one]
      rw [this, Finset.sum_comm]
      have h2 : ∑ u : Fin kU, ∑ x : Fin (nA * nB), ∑ v : Fin kV, q (u, v, x) =
          ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin (nA * nB), q (u, v, x) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [h2]; simpa [Fintype.sum_prod_type] using hq.2
    have hmUV_pmf : IsPmf (margUV q) := ⟨margUV_nonneg hq, by simpa [margUV, Fintype.sum_prod_type] using hq.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Fintype.card_fin] using entN_le_log_card (margY (prodTY nA nB) q) hmY_pmf
    · simpa [Fintype.card_fin] using entN_le_log_card (margZ (prodTZ nA nB) q) hmZ_pmf
    · exact entN_le_add_margs (margUV q) hmUV_pmf
    · have h := entN_marg_fst_le (margUY (prodTY nA nB) q) (margUY_nonneg hTY hq)
      simpa only [sum_margUY_y hTY q] using h
    · have h := entN_marg_fst_le (margVZ (prodTZ nA nB) q) (margVZ_nonneg hTZ hq)
      simpa only [sum_margVZ_z hTZ q] using h
    · let pSwap : Fin nA × Fin kU → ℝ := fun yu => margUY (prodTY nA nB) q (yu.2, yu.1)
      have h := entN_marg_fst_le pSwap (fun yu => margUY_nonneg hTY hq (yu.2, yu.1))
      have h1 : (fun y => ∑ u : Fin kU, pSwap (y, u)) = margY (prodTY nA nB) q := by
        ext y; exact sum_margUY_u (prodTY nA nB) q y
      have h2 : entN pSwap = entN (margUY (prodTY nA nB) q) :=
        Fintype.sum_equiv (Equiv.prodComm (Fin nA) (Fin kU)) _ _ fun _ => rfl
      rw [h1, h2] at h; exact h
    · let pSwap : Fin nB × Fin kV → ℝ := fun zv => margVZ (prodTZ nA nB) q (zv.2, zv.1)
      have h := entN_marg_fst_le pSwap (fun zv => margVZ_nonneg hTZ hq (zv.2, zv.1))
      have h1 : (fun z => ∑ v : Fin kV, pSwap (z, v)) = margZ (prodTZ nA nB) q := by
        ext z; exact sum_margVZ_v (prodTZ nA nB) q z
      have h2 : entN pSwap = entN (margVZ (prodTZ nA nB) q) :=
        Fintype.sum_equiv (Equiv.prodComm (Fin nB) (Fin kV)) _ _ fun _ => rfl
      rw [h1, h2] at h; exact h
  refine ⟨hrY, hrZ, hr, ?_, ?_, ?_⟩
  · intro kU kV q hq
    rcases haux kU kV q hq with ⟨hY, hZ, hUV, hU, hV, _, _⟩
    simp only [G_T, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    nlinarith
  · -- Construct uniform independent `(A, B)` with `U = A, V = B`
    let N : ℝ := (nA : ℝ) * (nB : ℝ)
    have hN_pos : 0 < N := mul_pos (Nat.cast_pos.mpr hnA) (Nat.cast_pos.mpr hnB)
    let q_opt : Fin nA × Fin nB × Fin (nA * nB) → ℝ := fun z =>
      if z.2.2 = finProdFinEquiv (z.1, z.2.1) then N⁻¹ else 0
    have hq_pmf : IsPmf q_opt := by
      refine ⟨fun z => by dsimp [q_opt]; split_ifs <;> positivity, ?_⟩
      simp only [q_opt, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [N]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnA), ne_of_gt (Nat.cast_pos.mpr hnB)]
    have hmUV : ∀ uv : Fin nA × Fin nB, margUV q_opt uv = N⁻¹ := fun ⟨u, v⟩ => by
      simp [margUV, q_opt]
    have hmY : ∀ a : Fin nA, margY (prodTY nA nB) q_opt a = (nA : ℝ)⁻¹ := by
      intro a
      rw [← sum_margUY_u]
      have hUY : ∀ u : Fin nA, margUY (prodTY nA nB) q_opt (u, a) = if u = a then (nA : ℝ)⁻¹ else 0 := by
        intro u; simp only [margUY, q_opt, prodTY, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
        by_cases hu : u = a
        · subst hu
          simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [N]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnA), ne_of_gt (Nat.cast_pos.mpr hnB)]
        · simp [hu]
      simp [hUY]
    have hmZ : ∀ b : Fin nB, margZ (prodTZ nA nB) q_opt b = (nB : ℝ)⁻¹ := by
      intro b
      rw [← sum_margVZ_v]
      have hVZ : ∀ v : Fin nB, margVZ (prodTZ nA nB) q_opt (v, b) = if v = b then (nB : ℝ)⁻¹ else 0 := by
        intro v; simp only [margVZ, q_opt, prodTZ, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
        by_cases hv : v = b
        · subst hv
          simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [N]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnA), ne_of_gt (Nat.cast_pos.mpr hnB)]
        · simp [hv]
      simp [hVZ]
    have hmUY : ∀ ua : Fin nA × Fin nA, margUY (prodTY nA nB) q_opt ua = if ua.1 = ua.2 then (nA : ℝ)⁻¹ else 0 := by
      intro ⟨u, a⟩; simp only [margUY, q_opt, prodTY, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
      by_cases hu : u = a
      · subst hu
        simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [N]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnA), ne_of_gt (Nat.cast_pos.mpr hnB)]
      · simp [hu]
    have hmVZ : ∀ vb : Fin nB × Fin nB, margVZ (prodTZ nA nB) q_opt vb = if vb.1 = vb.2 then (nB : ℝ)⁻¹ else 0 := by
      intro ⟨v, b⟩; simp only [margVZ, q_opt, prodTZ, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
      by_cases hv : v = b
      · subst hv
        simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [N]; field_simp [ne_of_gt (Nat.cast_pos.mpr hnA), ne_of_gt (Nat.cast_pos.mpr hnB)]
      · simp [hv]
    have hnA_ne : (nA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnA)
    have hnB_ne : (nB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnB)
    have hEY : entN (margY (prodTY nA nB) q_opt) = Real.log nA := by
      simp only [entN, hmY, Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnA_ne]
    have hEZ : entN (margZ (prodTZ nA nB) q_opt) = Real.log nB := by
      simp only [entN, hmZ, Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnB_ne]
    have hEUV : entN (margUV q_opt) = Real.log nA + Real.log nB := by
      simp only [entN, hmUV, Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      have h1 : (nA : ℝ) * (nB : ℝ) * (-N⁻¹ * -Real.log N) = Real.log N := by
        dsimp [N]; field_simp [hnA_ne, hnB_ne]
      rw [h1]
      exact Real.log_mul hnA_ne hnB_ne
    have hEUY : entN (margUY (prodTY nA nB) q_opt) = Real.log nA := by
      simp only [entN, Fintype.sum_prod_type, hmUY]
      have : ∀ u : Fin nA, ∑ a : Fin nA, Real.negMulLog (if u = a then (nA : ℝ)⁻¹ else 0) =
          Real.negMulLog ((nA : ℝ)⁻¹) := fun u => by
        rw [Finset.sum_eq_single u (fun a _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ u) h)]
        simp
      simp_rw [this]
      simp only [Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnA_ne]
    have hEVZ : entN (margVZ (prodTZ nA nB) q_opt) = Real.log nB := by
      simp only [entN, Fintype.sum_prod_type, hmVZ]
      have : ∀ v : Fin nB, ∑ b : Fin nB, Real.negMulLog (if v = b then (nB : ℝ)⁻¹ else 0) =
          Real.negMulLog ((nB : ℝ)⁻¹) := fun v => by
        rw [Finset.sum_eq_single v (fun b _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ v) h)]
        simp
      simp_rw [this]
      simp only [Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnB_ne]
    refine ⟨q_opt, hq_pmf, ?_⟩
    simp only [G_T, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hEY, hEZ, hEUV, hEUY, hEVZ]
    ring
  · intro kU kV q hq hopt
    rcases haux kU kV q hq with ⟨hY, hZ, hUV, hU, hV, hYUY, hZVZ⟩
    simp only [G_T, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hopt
    have hkU_pos : 0 < kU := by
      by_contra h; have h0 : kU = 0 := by omega
      subst h0; have h1 := hq.2; simp at h1
    have hkV_pos : 0 < kV := by
      by_contra h; have h0 : kV = 0 := by omega
      subst h0; have h1 := hq.2; simp at h1
    have : Nonempty (Fin kU) := ⟨⟨0, hkU_pos⟩⟩
    have : Nonempty (Fin kV) := ⟨⟨0, hkV_pos⟩⟩
    have hU_pmf : IsPmf (margU q) := ⟨margU_nonneg hq, by simpa [margU, Fintype.sum_prod_type] using hq.2⟩
    have hV_pmf : IsPmf (margV q) := by
      refine ⟨margV_nonneg hq, ?_⟩
      have h1 : ∑ v : Fin kV, margV q v = ∑ u : Fin kU, ∑ v : Fin kV, ∑ x : Fin (nA * nB), q (u, v, x) := by
        simp only [margV]; exact Finset.sum_comm
      rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
    have hU_log : entN (margU q) ≤ Real.log kU := by simpa [Fintype.card_fin] using entN_le_log_card (margU q) hU_pmf
    have hV_log : entN (margV q) ≤ Real.log kV := by simpa [Fintype.card_fin] using entN_le_log_card (margV q) hV_pmf
    have hY_eq : entN (margY (prodTY nA nB) q) = Real.log nA := by nlinarith
    have hZ_eq : entN (margZ (prodTZ nA nB) q) = Real.log nB := by nlinarith
    have hU_eq : entN (margU q) = entN (margUY (prodTY nA nB) q) := by nlinarith
    have hV_eq : entN (margV q) = entN (margVZ (prodTZ nA nB) q) := by nlinarith
    have hlogA : Real.log nA ≤ Real.log kU := by linarith
    have hlogB : Real.log nB ≤ Real.log kV := by linarith
    have hnA_le : nA ≤ kU := by
      have h := (Real.log_le_log_iff (Nat.cast_pos.mpr hnA) (Nat.cast_pos.mpr hkU_pos)).mp hlogA
      exact_mod_cast h
    have hnB_le : nB ≤ kV := by
      have h := (Real.log_le_log_iff (Nat.cast_pos.mpr hnB) (Nat.cast_pos.mpr hkV_pos)).mp hlogB
      exact_mod_cast h
    exact ⟨hnA_le, hnB_le, by omega⟩

/-! ### 12. Multi-Receiver Weighted-Average Coupling & Common-Observable Dimension Bound -/

/-- Zero-sum hyperplane `Z_m = {δ : Fin m → ℝ | ∑ x, δ x = 0}`. -/
def zeroSumSubspace (m : ℕ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {δ | ∑ x : Fin m, δ x = 0}
  add_mem' := fun {a b} ha hb => by
    change ∑ x : Fin m, a x = 0 at ha
    change ∑ x : Fin m, b x = 0 at hb
    change ∑ x : Fin m, (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {a} ha => by
    change ∑ x : Fin m, a x = 0 at ha
    change ∑ x : Fin m, c * a x = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Channel map restricted to the zero-sum hyperplane `Z_m`. -/
def obsMap {m k : ℕ} (T : Fin m → Fin k → ℝ) : zeroSumSubspace m →ₗ[ℝ] (Fin k → ℝ) :=
  (receiverMap T).domRestrict (zeroSumSubspace m)

/-- Image of `Z_m` under receiver channel `T` (dimension `r_T - 1`). -/
def obsRange {m k : ℕ} (T : Fin m → Fin k → ℝ) : Submodule ℝ (Fin k → ℝ) :=
  LinearMap.range (obsMap T)

/-- Row space (observable dual space) `E_T ⊆ Z_m^*` of receiver channel `T`. -/
def obsSpace {m k : ℕ} (T : Fin m → Fin k → ℝ) : Submodule ℝ (zeroSumSubspace m →ₗ[ℝ] ℝ) :=
  LinearMap.range (obsMap T).dualMap

/-- Common-observable subspace `⋂_{j ∈ S} E_j ⊆ Z_m^*`. -/
def commonObsSubspace {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (S : Finset (Fin k)) :
    Submodule ℝ (zeroSumSubspace m →ₗ[ℝ] ℝ) :=
  ⨅ j ∈ S, obsSpace (T j)

/-- Common-observable dimension `d_S = dim (⋂_{j ∈ S} E_j)`. -/
noncomputable def commonObsDim {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (S : Finset (Fin k)) : ℕ :=
  Module.finrank ℝ (commonObsSubspace T S)

lemma sum_receiverMap {m k : ℕ} {T : Fin m → Fin k → ℝ} (hT : IsStoch T) (δ : Fin m → ℝ) :
    ∑ y : Fin k, receiverMap T δ y = ∑ x : Fin m, δ x := by
  simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT.2 x, mul_one]

lemma finrank_obsRange {m k : ℕ} (hm : 0 < m) {T : Fin m → Fin k → ℝ} (hT : IsStoch T) :
    Module.finrank ℝ (obsRange T) + 1 = receiverRank T := by
  let sumFun : LinearMap.range (receiverMap T) →ₗ[ℝ] ℝ :=
    { toFun := fun η => ∑ y : Fin k, η.1 y
      map_add' := fun a b => by simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  have hsurj : Function.Surjective sumFun := by
    intro r
    let δ : Fin m → ℝ := fun x => if x = ⟨0, hm⟩ then r else 0
    refine ⟨⟨receiverMap T δ, ⟨δ, rfl⟩⟩, ?_⟩
    dsimp [sumFun]
    rw [sum_receiverMap hT δ]
    simp [δ]
  have hrange : Module.finrank ℝ (LinearMap.range sumFun) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker_eq : LinearMap.ker sumFun = Submodule.comap (LinearMap.range (receiverMap T)).subtype (obsRange T) := by
    ext ⟨η, hη⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, obsRange,
      LinearMap.mem_range, obsMap, LinearMap.domRestrict_apply]
    constructor
    · intro hsum
      rcases hη with ⟨δ, rfl⟩
      have hδ : ∑ x : Fin m, δ x = 0 := by rw [← sum_receiverMap hT δ]; exact hsum
      exact ⟨⟨δ, hδ⟩, rfl⟩
    · rintro ⟨⟨δ, hδ⟩, hEq⟩
      dsimp [sumFun]
      rw [← hEq, sum_receiverMap hT δ, hδ]
  have hfin_ker : Module.finrank ℝ (LinearMap.ker sumFun) = Module.finrank ℝ (obsRange T) := by
    rw [hker_eq]
    have hle : obsRange T ≤ LinearMap.range (receiverMap T) := by
      rintro _ ⟨⟨δ, _⟩, rfl⟩; exact ⟨δ, rfl⟩
    have hmap : Submodule.map (LinearMap.range (receiverMap T)).subtype
        (Submodule.comap (LinearMap.range (receiverMap T)).subtype (obsRange T)) = obsRange T := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    have h1 := Submodule.finrank_map_subtype_eq (LinearMap.range (receiverMap T))
      (Submodule.comap (LinearMap.range (receiverMap T)).subtype (obsRange T))
    rw [hmap] at h1
    exact h1.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker sumFun
  dsimp [receiverRank]
  omega

/-- Weighted-average coupling operator `Φ_S : (∀ i : S, Z_m) →ₗ[ℝ] (∀ j : S, obsRange (T j))`. -/
def weightedCouplingMap {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (S : Finset (Fin k)) (w : Fin k → ℝ) :
    (∀ _i : S, zeroSumSubspace m) →ₗ[ℝ] (∀ j : S, obsRange (T j.1)) where
  toFun δ j := (obsMap (T j.1)).rangeRestrict (δ j - ∑ i : S, w i.1 • δ i)
  map_add' δ₁ δ₂ := by
    ext j y
    change (obsMap (T j.1)) ((δ₁ + δ₂) j - ∑ i : S, w i.1 • (δ₁ + δ₂) i) y =
      (obsMap (T j.1)) (δ₁ j - ∑ i : S, w i.1 • δ₁ i) y +
      (obsMap (T j.1)) (δ₂ j - ∑ i : S, w i.1 • δ₂ i) y
    rw [← Pi.add_apply, ← map_add]
    have harg : (δ₁ + δ₂) j - ∑ i : S, w i.1 • (δ₁ + δ₂) i =
        (δ₁ j - ∑ i : S, w i.1 • δ₁ i) + (δ₂ j - ∑ i : S, w i.1 • δ₂ i) := by
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel
    rw [harg]
  map_smul' c δ := by
    ext j y
    change (obsMap (T j.1)) ((c • δ) j - ∑ i : S, w i.1 • (c • δ) i) y =
      c * (obsMap (T j.1)) (δ j - ∑ i : S, w i.1 • δ i) y
    have hsm : c * (obsMap (T j.1)) (δ j - ∑ i : S, w i.1 • δ i) y =
        (c • (obsMap (T j.1)) (δ j - ∑ i : S, w i.1 • δ i)) y := rfl
    rw [hsm, ← map_smul]
    have harg : (c • δ) j - ∑ i : S, w i.1 • (c • δ) i =
        c • (δ j - ∑ i : S, w i.1 • δ i) := by
      simp only [Pi.smul_apply, smul_sub, Finset.smul_sum, smul_comm c]
    rw [harg]

/-- Every linear functional on a submodule of a real vector space extends to the ambient space. -/
lemma exists_linear_extension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Submodule ℝ V) (f : p →ₗ[ℝ] ℝ) :
    ∃ g : V →ₗ[ℝ] ℝ, g.comp p.subtype = f := by
  rcases Submodule.exists_isCompl p with ⟨q, hq⟩
  refine ⟨f.comp (Submodule.projectionOnto p q hq), ?_⟩
  ext x
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.projectionOnto_apply_left]

/-- Exact rank identity for the weighted-average coupling map:
`finrank (range Φ_S) + commonObsDim T S = ∑ j ∈ S, (receiverRank (T j) - 1)`. -/
theorem finrank_weighted_coupling_eq {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (S : Finset (Fin k)) (w : Fin k → ℝ)
    (hw_pos : ∀ i ∈ S, 0 < w i) (hw_sum : ∑ i ∈ S, w i = 1) :
    Module.finrank ℝ (LinearMap.range (weightedCouplingMap T S w)) + commonObsDim T S =
      ∑ j ∈ S, (receiverRank (T j) - 1) := by
  let Φ := weightedCouplingMap T S w
  let Y := ∀ j : S, obsRange (T j.1)
  -- Step 1: `finrank (range Φ) + finrank (ker Φ.dualMap) = finrank Y`
  have hdual_rn : Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ (LinearMap.ker Φ.dualMap) =
      Module.finrank ℝ Y := by
    have hdual_comp : Φ.dualMap = Φ.rangeRestrict.dualMap.comp (LinearMap.range Φ).subtype.dualMap := by
      ext f δ; rfl
    have hsurj : Function.Surjective Φ.rangeRestrict := fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
    have hinj_dual : Function.Injective Φ.rangeRestrict.dualMap := by
      intro f₁ f₂ hf; ext y
      rcases hsurj y with ⟨x, rfl⟩
      exact LinearMap.congr_fun hf x
    have hker_eq : LinearMap.ker Φ.dualMap = LinearMap.ker (LinearMap.range Φ).subtype.dualMap := by
      rw [hdual_comp, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hinj_dual)]
    have hsub_surj : Function.Surjective (LinearMap.range Φ).subtype.dualMap := fun f =>
      exists_linear_extension (LinearMap.range Φ) f
    have hrange_eq : Module.finrank ℝ (LinearMap.range (LinearMap.range Φ).subtype.dualMap) =
        Module.finrank ℝ (LinearMap.range Φ) := by
      rw [LinearMap.range_eq_top.mpr hsub_surj, finrank_top]
      exact Subspace.dual_finrank_eq (K := ℝ) (V := ↥(LinearMap.range Φ))
    have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.range Φ).subtype.dualMap
    have hY_dual : Module.finrank ℝ (Module.Dual ℝ Y) = Module.finrank ℝ Y :=
      Subspace.dual_finrank_eq (K := ℝ) (V := Y)
    rw [hrange_eq, ← hker_eq, hY_dual] at hrn
    exact hrn
  -- Step 2: Construct an injective linear map `ι : commonObsSubspace T S →ₗ[ℝ] ker Φ.dualMap`
  have hp_inj : ∀ j : S, Function.Injective (obsMap (T j.1)).rangeRestrict.dualMap := fun j f₁ f₂ hf => by
    apply LinearMap.ext; rintro ⟨y, x, hx⟩
    have hsub : (obsMap (T j.1)).rangeRestrict x = ⟨y, x, hx⟩ := Subtype.ext hx
    rw [← hsub]
    exact LinearMap.congr_fun hf x
  have hp_range : ∀ j : S, LinearMap.range (obsMap (T j.1)).rangeRestrict.dualMap = obsSpace (T j.1) := by
    intro j
    ext g
    simp only [LinearMap.mem_range, obsSpace]
    constructor
    · rintro ⟨f, rfl⟩
      rcases exists_linear_extension (obsRange (T j.1)) f with ⟨f', hf'⟩
      refine ⟨f', ?_⟩
      ext u
      exact LinearMap.congr_fun hf' ((obsMap (T j.1)).rangeRestrict u)
    · rintro ⟨f', rfl⟩
      exact ⟨f'.comp (obsRange (T j.1)).subtype, by ext u; rfl⟩
  let ej : ∀ j : S, (obsRange (T j.1) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] obsSpace (T j.1) := fun j =>
    (LinearEquiv.ofInjective (obsMap (T j.1)).rangeRestrict.dualMap (hp_inj j)).trans
      (LinearEquiv.ofEq _ _ (hp_range j))
  have hej_apply : ∀ (j : S) (g : obsSpace (T j.1)) (u : zeroSumSubspace m),
      ((ej j).symm g) ((obsMap (T j.1)).rangeRestrict u) = g.1 u := by
    intro j g u
    have h := (ej j).apply_symm_apply g
    exact LinearMap.congr_fun (congrArg Subtype.val h) u
  have hmem_obs : ∀ (g : commonObsSubspace T S) (j : S), g.1 ∈ obsSpace (T j.1) := fun g j => by
    have hg : g.1 ∈ ⨅ j' ∈ S, obsSpace (T j') := g.2
    simp only [Submodule.mem_iInf] at hg
    exact hg j.1 j.2
  let toDual : commonObsSubspace T S →ₗ[ℝ] (Y →ₗ[ℝ] ℝ) :=
    { toFun := fun g =>
        { toFun := fun v => ∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v j)
          map_add' := fun v1 v2 => by
            change ∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v1 j + v2 j) =
              (∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v1 j)) +
              (∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v2 j))
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [map_add, mul_add]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : ((ej j).symm ⟨g.1, hmem_obs g j⟩) ((c • v) j) =
                c * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v j) := by
              change ((ej j).symm ⟨g.1, hmem_obs g j⟩) (c • v j) = _
              rw [map_smul, smul_eq_mul]
            rw [h1]; ring }
      map_add' := fun g1 g2 => by
        apply LinearMap.ext; intro v
        change ∑ j : S, w j.1 * ((ej j).symm ⟨(g1 + g2).1, hmem_obs (g1 + g2) j⟩) (v j) =
          (∑ j : S, w j.1 * ((ej j).symm ⟨g1.1, hmem_obs g1 j⟩) (v j)) +
          (∑ j : S, w j.1 * ((ej j).symm ⟨g2.1, hmem_obs g2 j⟩) (v j))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : (ej j).symm ⟨(g1 + g2).1, hmem_obs (g1 + g2) j⟩ =
            (ej j).symm ⟨g1.1, hmem_obs g1 j⟩ + (ej j).symm ⟨g2.1, hmem_obs g2 j⟩ := by
          rw [← map_add]; rfl
        rw [hadd, LinearMap.add_apply, mul_add]
      map_smul' := fun c g => by
        apply LinearMap.ext; intro v
        change ∑ j : S, w j.1 * ((ej j).symm ⟨(c • g).1, hmem_obs (c • g) j⟩) (v j) =
          c * ∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩) (v j)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul : (ej j).symm ⟨(c • g).1, hmem_obs (c • g) j⟩ =
            c • (ej j).symm ⟨g.1, hmem_obs g j⟩ := by
          rw [← map_smul]; rfl
        rw [hsmul, LinearMap.smul_apply, smul_eq_mul]; ring }
  have hmem_ker : ∀ g : commonObsSubspace T S, toDual g ∈ LinearMap.ker Φ.dualMap := by
    intro g
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro δ
    change ∑ j : S, w j.1 * ((ej j).symm ⟨g.1, hmem_obs g j⟩)
      ((obsMap (T j.1)).rangeRestrict (δ j - ∑ i : S, w i.1 • δ i)) = 0
    have hterm : ∀ j : S,
        ((ej j).symm ⟨g.1, hmem_obs g j⟩)
          ((obsMap (T j.1)).rangeRestrict (δ j - ∑ i : S, w i.1 • δ i)) =
        g.1 (δ j) - ∑ i : S, w i.1 * g.1 (δ i) := fun j => by
      rw [hej_apply, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hw_sub : ∑ j : S, w j.1 = 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach S w, hw_sum]
    rw [hw_sub, one_mul, sub_self]
  let ι : commonObsSubspace T S →ₗ[ℝ] LinearMap.ker Φ.dualMap :=
    toDual.codRestrict (LinearMap.ker Φ.dualMap) hmem_ker
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hw_sum
    norm_num at hw_sum
  have hι_inj : Function.Injective ι := by
    intro g₁ g₂ hEq
    have h0' : ι (g₁ - g₂) = 0 := by
      apply Subtype.ext
      change toDual (g₁ - g₂) = 0
      have hsub : toDual (g₁ - g₂) = toDual g₁ - toDual g₂ := LinearMap.map_sub toDual g₁ g₂
      rw [hsub, sub_eq_zero]
      exact congrArg Subtype.val hEq
    rcases hS_ne with ⟨j0, hj0⟩
    refine sub_eq_zero.mp (Subtype.ext ?_)
    apply LinearMap.ext; intro u
    let v : Y := fun j => if h : j = ⟨j0, hj0⟩ then h ▸ (obsMap (T j0)).rangeRestrict u else 0
    have h0 : toDual (g₁ - g₂) v = 0 := LinearMap.congr_fun (congrArg Subtype.val h0') v
    have hval : toDual (g₁ - g₂) v = w j0 * (g₁ - g₂).1 u := by
      change ∑ j : S, w j.1 * ((ej j).symm ⟨(g₁ - g₂).1, hmem_obs (g₁ - g₂) j⟩) (v j) = w j0 * (g₁ - g₂).1 u
      rw [Finset.sum_eq_single ⟨j0, hj0⟩]
      · simp only [v, ↓reduceDIte]
        rw [hej_apply]
      · intro j _ hne
        simp [v, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at h0
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (hw_pos j0 hj0))
  have hι_surj : Function.Surjective ι := by
    intro ⟨η, hη_ker⟩
    rw [LinearMap.mem_ker] at hη_ker
    let ηj : ∀ j : S, obsRange (T j.1) →ₗ[ℝ] ℝ := fun j =>
      { toFun := fun v => η (fun l => if h : l = j then h ▸ v else 0)
        map_add' := fun a b => by
          have hvec : (fun l : S => if h : l = j then h ▸ (a + b) else 0) =
              (fun l : S => if h : l = j then h ▸ a else 0) +
              (fun l : S => if h : l = j then h ▸ b else 0) := by
            ext l; by_cases h : l = j
            · subst h; simp
            · simp [h]
          rw [hvec, map_add]
        map_smul' := fun r a => by
          have hvec : (fun l : S => if h : l = j then h ▸ (r • a) else 0) =
              r • (fun l : S => if h : l = j then h ▸ a else 0) := by
            ext l; by_cases h : l = j
            · subst h; simp
            · simp [h]
          rw [hvec, map_smul]; rfl }
    have hη_sum : ∀ v : Y, η v = ∑ j : S, ηj j (v j) := fun v => by
      have hv : v = ∑ j : S, (fun l : S => if h : l = j then h ▸ v j else 0) := by
        ext l
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single l (fun j _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ l) h)]
        simp
      conv_lhs => rw [hv]
      rw [map_sum]; rfl
    let gj : ∀ j : S, obsSpace (T j.1) := fun j => ej j (ηj j)
    have hgj_apply : ∀ (j : S) (u : zeroSumSubspace m),
        (gj j).1 u = ηj j ((obsMap (T j.1)).rangeRestrict u) := fun j u => by
      have h := hej_apply j (gj j) u
      simpa only [gj, LinearEquiv.symm_apply_apply] using h.symm
    let g : zeroSumSubspace m →ₗ[ℝ] ℝ := ∑ j : S, (gj j).1
    have hrel : ∀ (i : S), (gj i).1 = w i.1 • g := by
      intro i
      apply LinearMap.ext; intro u
      let δ : S → zeroSumSubspace m := fun l => if l = i then u else 0
      have h0 : η (Φ δ) = 0 := LinearMap.congr_fun hη_ker δ
      rw [hη_sum] at h0
      have hΦ : ∀ j : S, ηj j (Φ δ j) =
          (if j = i then (gj i).1 u else 0) - w i.1 * (gj j).1 u := fun j => by
        have hvec : δ j - ∑ l : S, w l.1 • δ l = (if j = i then u else 0) - w i.1 • u := by
          congr 1
          rw [Finset.sum_eq_single i (fun l _ hne => by simp [δ, hne])
            (fun h => absurd (Finset.mem_univ i) h)]
          simp [δ]
        let v1 : obsRange (T j.1) := (obsMap (T j.1)).rangeRestrict (if j = i then u else 0)
        let v2 : obsRange (T j.1) := (obsMap (T j.1)).rangeRestrict u
        have hsub : Φ δ j = v1 - w i.1 • v2 := by
          apply Subtype.ext
          change (obsMap (T j.1)) (δ j - ∑ l : S, w l.1 • δ l) =
            (obsMap (T j.1)) (if j = i then u else 0) - w i.1 • (obsMap (T j.1)) u
          rw [hvec, map_sub, map_smul]
        rw [hsub, map_sub, map_smul, smul_eq_mul]
        have hv2 : ηj j v2 = (gj j).1 u := (hgj_apply j u).symm
        rw [hv2]
        by_cases hji : j = i
        · subst hji
          have hv1 : ηj j v1 = (gj j).1 u := by simp [v1, hgj_apply j u]
          simp [hv1]
        · have hv1 : ηj j v1 = 0 := by
            have hv10 : v1 = 0 := Subtype.ext (by simp [v1, hji])
            rw [hv10]; exact map_zero (ηj j)
          simp [hv1, hji]
      simp_rw [hΦ] at h0
      rw [Finset.sum_sub_distrib] at h0
      have hfirst : ∑ j : S, (if j = i then (gj i).1 u else 0) = (gj i).1 u := by
        rw [Finset.sum_eq_single i (fun j _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ i) h)]; simp
      rw [hfirst, ← Finset.mul_sum] at h0
      have hsum_g : ∑ j : S, (gj j).1 u = g u := by simp [g]
      rw [hsum_g] at h0
      change (gj i).1 u = w i.1 * g u
      linarith
    have hg_mem : g ∈ commonObsSubspace T S := by
      dsimp [commonObsSubspace]
      rw [Submodule.mem_iInf]; intro i
      rw [Submodule.mem_iInf]; intro hi
      have h1 : g = (w i)⁻¹ • (gj ⟨i, hi⟩).1 := by
        rw [hrel ⟨i, hi⟩, smul_smul, inv_mul_cancel₀ (ne_of_gt (hw_pos i hi)), one_smul]
      rw [h1]
      exact Submodule.smul_mem _ _ (gj ⟨i, hi⟩).2
    refine ⟨⟨g, hg_mem⟩, Subtype.ext ?_⟩
    apply LinearMap.ext; intro v
    change ∑ j : S, w j.1 * ((ej j).symm ⟨g, hmem_obs ⟨g, hg_mem⟩ j⟩) (v j) = η v
    rw [hη_sum v]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq_gj : w j.1 • (⟨g, hmem_obs ⟨g, hg_mem⟩ j⟩ : obsSpace (T j.1)) = gj j :=
      Subtype.ext (hrel j).symm
    have hsmul : w j.1 * ((ej j).symm ⟨g, hmem_obs ⟨g, hg_mem⟩ j⟩) (v j) =
        ((ej j).symm (w j.1 • ⟨g, hmem_obs ⟨g, hg_mem⟩ j⟩)) (v j) := by
      rw [map_smul]; rfl
    rw [hsmul, heq_gj]
    simp only [gj, LinearEquiv.symm_apply_apply]
  have hdim_eq : Module.finrank ℝ (commonObsSubspace T S) = Module.finrank ℝ (LinearMap.ker Φ.dualMap) :=
    (LinearEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩).finrank_eq
  have hY_fin : Module.finrank ℝ Y = ∑ j ∈ S, (receiverRank (T j) - 1) := by
    dsimp [Y]
    rw [Module.finrank_pi_fintype, Finset.univ_eq_attach]
    rw [Finset.sum_attach S (fun j => Module.finrank ℝ (obsRange (T j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := finrank_obsRange hm (hT j)
    omega
  dsimp [commonObsDim]
  change Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ (commonObsSubspace T S) = _
  omega

lemma finrank_weighted_coupling_le {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (S : Finset (Fin k)) (w : Fin k → ℝ)
    (hw_pos : ∀ i ∈ S, 0 < w i) (hw_sum : ∑ i ∈ S, w i = 1) :
    Module.finrank ℝ (LinearMap.range (weightedCouplingMap T S w)) + commonObsDim T S ≤
      ∑ j ∈ S, (receiverRank (T j) - 1) :=
  le_of_eq (finrank_weighted_coupling_eq hm T hT S w hw_pos hw_sum)

/-! ### 13. General `k`-Receiver Functional `G_k` and Subset-Coupled Common-Observable Bound -/

/-- Marginals of a `k`-receiver joint distribution `q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ`. -/
def margXk {k m : ℕ} {kU : Fin k → ℕ}
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (x : Fin m) : ℝ :=
  ∑ u : (∀ i : Fin k, Fin (kU i)), q (u, x)

def margUall {k m : ℕ} {kU : Fin k → ℕ}
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (u : ∀ i : Fin k, Fin (kU i)) : ℝ :=
  ∑ x : Fin m, q (u, x)

def margUk {k m : ℕ} {kU : Fin k → ℕ}
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (i : Fin k) (ui : Fin (kU i)) : ℝ :=
  ∑ u : (∀ j : Fin k, Fin (kU j)), if u i = ui then margUall q u else 0

def margYk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) (y : Fin (kY j)) : ℝ :=
  ∑ x : Fin m, margXk q x * T j x y

def margUYk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) (uy : Fin (kU j) × Fin (kY j)) : ℝ :=
  ∑ u : (∀ i : Fin k, Fin (kU i)), if u j = uy.1 then ∑ x : Fin m, q (u, x) * T j x uy.2 else 0

/-- Weighted `k`-receiver marginal-entropy functional `G_k` in nats:
`G_k(q) = ∑ j, c_j H(Y_j) + H(U_1, ..., U_k) - ∑ j, β_j H(U_j, Y_j) + ∑ x, q_X(x) a(x)`. -/
noncomputable def G_k {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (c β : Fin k → ℝ) (a : Fin m → ℝ) {kU : Fin k → ℕ}
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) : ℝ :=
  (∑ j : Fin k, c j * entN (margYk T q j)) + entN (margUall q) -
    (∑ j : Fin k, β j * entN (margUYk T q j)) + ∑ x : Fin m, margXk q x * a x

lemma margXk_nonneg {k m : ℕ} {kU : Fin k → ℕ}
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (x : Fin m) :
    0 ≤ margXk q x := Finset.sum_nonneg fun u _ => hq.1 (u, x)

lemma margUall_nonneg {k m : ℕ} {kU : Fin k → ℕ}
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (u : ∀ i : Fin k, Fin (kU i)) :
    0 ≤ margUall q u := Finset.sum_nonneg fun x _ => hq.1 (u, x)

lemma margUk_nonneg {k m : ℕ} {kU : Fin k → ℕ}
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (i : Fin k) (ui : Fin (kU i)) :
    0 ≤ margUk q i ui :=
  Finset.sum_nonneg fun u _ => by split_ifs <;> [exact margUall_nonneg hq u; exact le_refl 0]

lemma margYk_nonneg {k m : ℕ} {kY kU : Fin k → ℕ}
    {T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ} (hT : ∀ j, IsStoch (T j))
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (j : Fin k) (y : Fin (kY j)) :
    0 ≤ margYk T q j y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (margXk_nonneg hq x) ((hT j).1 x y)

lemma margUYk_nonneg {k m : ℕ} {kY kU : Fin k → ℕ}
    {T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ} (hT : ∀ j, IsStoch (T j))
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (j : Fin k)
    (uy : Fin (kU j) × Fin (kY j)) : 0 ≤ margUYk T q j uy :=
  Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 (u, x)) ((hT j).1 x uy.2)
    · exact le_refl 0

lemma sum_margUYk_y {k m : ℕ} {kY kU : Fin k → ℕ}
    {T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ} (hT : ∀ j, IsStoch (T j))
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) (uj : Fin (kU j)) :
    ∑ y : Fin (kY j), margUYk T q j (uj, y) = margUk q j uj := by
  simp only [margUYk, margUk, margUall]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u j = uj
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT j).2 x, mul_one]
  · simp [h]

lemma sum_margUYk_u {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) (y : Fin (kY j)) :
    ∑ uj : Fin (kU j), margUYk T q j (uj, y) = margYk T q j y := by
  simp only [margUYk, margYk, margXk, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ u : (∀ i : Fin k, Fin (kU i)),
      ∑ uj : Fin (kU j), (if u j = uj then ∑ x : Fin m, q (u, x) * T j x y else 0) =
      ∑ x : Fin m, q (u, x) * T j x y := fun u => by simp
  simp_rw [h1]
  exact Finset.sum_comm

lemma sum_margUk_eq_margUall {k m : ℕ} {kU : Fin k → ℕ}
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (i : Fin k) (g : Fin (kU i) → ℝ) :
    ∑ u : (∀ j : Fin k, Fin (kU j)), margUall q u * g (u i) =
      ∑ ui : Fin (kU i), margUk q i ui * g ui := by
  simp only [margUk, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => by simp

lemma q_mul_Tk_eq_zero_of_margYk_zero {k m : ℕ} {kY kU : Fin k → ℕ}
    {T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ} (hT : ∀ j, IsStoch (T j))
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) {j : Fin k} {y : Fin (kY j)}
    (h0 : margYk T q j y = 0) (u : ∀ i : Fin k, Fin (kU i)) (x : Fin m) :
    q (u, x) * T j x y = 0 := by
  have hx : margXk q x * T j x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => mul_nonneg (margXk_nonneg hq x') ((hT j).1 x' y)).mp
      h0 x (Finset.mem_univ x)
  rcases mul_eq_zero.mp hx with hx0 | ht0
  · have hq0 : q (u, x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => hq.1 (u', x)).mp hx0 u (Finset.mem_univ u)
    simp [hq0]
  · simp [ht0]

lemma q_mul_Tk_eq_zero_of_margUYk_zero {k m : ℕ} {kY kU : Fin k → ℕ}
    {T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ} (hT : ∀ j, IsStoch (T j))
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) {j : Fin k}
    {uj : Fin (kU j)} {y : Fin (kY j)} (h0 : margUYk T q j (uj, y) = 0)
    (u : ∀ i : Fin k, Fin (kU i)) (hu : u j = uj) (x : Fin m) :
    q (u, x) * T j x y = 0 := by
  have hu0 : (if u j = uj then ∑ x' : Fin m, q (u, x') * T j x' y else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => by
      split_ifs
      · exact Finset.sum_nonneg fun x' _ => mul_nonneg (hq.1 (u', x')) ((hT j).1 x' y)
      · exact le_refl 0).mp h0 u (Finset.mem_univ u)
  simp only [hu, ↓reduceIte] at hu0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
    mul_nonneg (hq.1 (u, x')) ((hT j).1 x' y)).mp hu0 x (Finset.mem_univ x)

/-- Zero-safe conditional expectations of `φ(U_i)` given `Y_j` and `(U_j, Y_j)`. -/
noncomputable def condPhiYk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (j : Fin k) (y : Fin (kY j)) : ℝ :=
  if margYk T q j y = 0 then 0
  else (∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j x y) * φ (u i)) / margYk T q j y

noncomputable def condPhiUYk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (j : Fin k) (uy : Fin (kU j) × Fin (kY j)) : ℝ :=
  if margUYk T q j uy = 0 then 0
  else (∑ u : (∀ l : Fin k, Fin (kU l)),
    (if u j = uy.1 then (∑ x : Fin m, q (u, x) * T j x uy.2) * φ (u i) else 0)) / margUYk T q j uy

noncomputable def dG_k_i {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (i : Fin k) (φ : Fin (kU i) → ℝ) : ℝ :=
  (∑ j : Fin k, c j * ∑ y : Fin (kY j),
    (margYk T q j y * condPhiYk T q i φ j y) * (-Real.log (margYk T q j y))) +
  (∑ u : (∀ l : Fin k, Fin (kU l)), (margUall q u * φ (u i)) * (-Real.log (margUall q u))) -
  (∑ j : Fin k, β j * ∑ uy : Fin (kU j) × Fin (kY j),
    (margUYk T q j uy * condPhiUYk T q i φ j uy) * (-Real.log (margUYk T q j uy))) +
  ∑ x : Fin m, (∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * φ (u i)) * a x

lemma margYk_perturb_i {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (ε : ℝ) (j : Fin k) (y : Fin (kY j)) :
    margYk T (fun z => q z * (1 + ε * φ (z.1 i))) j y =
      margYk T q j y * (1 + ε * condPhiYk T q i φ j y) := by
  by_cases h0 : margYk T q j y = 0
  · rw [h0, zero_mul]
    simp only [margYk, margXk, Finset.sum_mul]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => ?_
    have hq0 := q_mul_Tk_eq_zero_of_margYk_zero hT hq h0 u x
    calc q (u, x) * (1 + ε * φ (u i)) * T j x y = (q (u, x) * T j x y) * (1 + ε * φ (u i)) := by ring
      _ = 0 := by rw [hq0, zero_mul]
  · simp only [condPhiYk, h0, ↓reduceIte]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (margYk T q j y) ε, mul_assoc,
      mul_div_cancel₀ _ h0, Finset.mul_sum]
    simp only [margYk, margXk, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h1 : ∑ x : Fin m, ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * T j x y =
        ∑ u : (∀ l : Fin k, Fin (kU l)), ∑ x : Fin m, q (u, x) * T j x y := Finset.sum_comm
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring

lemma margUYk_perturb_i {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (ε : ℝ) (j : Fin k) (uy : Fin (kU j) × Fin (kY j)) :
    margUYk T (fun z => q z * (1 + ε * φ (z.1 i))) j uy =
      margUYk T q j uy * (1 + ε * condPhiUYk T q i φ j uy) := by
  by_cases h0 : margUYk T q j uy = 0
  · rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u j = uy.1
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hq0 := q_mul_Tk_eq_zero_of_margUYk_zero hT hq h0 u hu x
      calc q (u, x) * (1 + ε * φ (u i)) * T j x uy.2 = (q (u, x) * T j x uy.2) * (1 + ε * φ (u i)) := by ring
        _ = 0 := by rw [hq0, zero_mul]
    · simp [hu]
  · simp only [condPhiUYk, h0, ↓reduceIte]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (margUYk T q j uy) ε, mul_assoc,
      mul_div_cancel₀ _ h0, Finset.mul_sum]
    simp only [margUYk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u j = uy.1
    · simp only [hu, ↓reduceIte]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp [hu]

lemma condPhiUYk_self {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (uy : Fin (kU i) × Fin (kY i))
    (hpos : margUYk T q i uy ≠ 0) :
    condPhiUYk T q i φ i uy = φ uy.1 := by
  simp only [condPhiUYk, hpos, ↓reduceIte]
  have hnum : ∑ u : (∀ l : Fin k, Fin (kU l)),
      (if u i = uy.1 then (∑ x : Fin m, q (u, x) * T i x uy.2) * φ (u i) else 0) =
      margUYk T q i uy * φ uy.1 := by
    simp only [margUYk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u i = uy.1
    · simp [hu, Finset.sum_mul]
    · simp [hu]
  rw [hnum, mul_div_cancel_left₀ _ hpos]

/-- Master exact finite-displacement perturbation identity for `G_k` in coordinate `i`. -/
lemma G_k_perturb_i {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (hφ_zero : ∑ ui : Fin (kU i), margUk q i ui * φ ui = 0)
    (ε : ℝ) (hε : ∀ ui : Fin (kU i), 0 ≤ 1 + ε * φ ui) :
    let qε : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z => q z * (1 + ε * φ (z.1 i))
    IsPmf qε ∧
    G_k T c β a qε = G_k T c β a q + ε * dG_k_i T c β a q i φ +
      (β i - 1) * (∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui)) +
      (∑ j ∈ Finset.univ.erase i, β j * ∑ uy : Fin (kU j) × Fin (kY j),
        margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy)) -
      (∑ j : Fin k, c j * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y)) := by
  intro qε
  have hpmf : IsPmf qε := by
    refine ⟨fun z => mul_nonneg (hq.1 z) (hε (z.1 i)), ?_⟩
    have h1 : ∑ z : ((∀ l : Fin k, Fin (kU l)) × Fin m), qε z =
        (∑ z, q z) + ε * ∑ ui : Fin (kU i), margUk q i ui * φ ui := by
      simp only [qε, mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      rw [← sum_margUk_eq_margUall q i φ, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [margUall, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hq.2, hφ_zero, mul_zero, add_zero]
  have hmUall : ∀ u, margUall qε u = margUall q u * (1 + ε * φ (u i)) := fun u => by
    simp only [margUall, qε, Finset.sum_mul]
  have hmY := margYk_perturb_i T hT q hq i φ ε
  have hmUY := margUYk_perturb_i T hT q hq i φ ε
  have h1Y : ∀ j y, 0 ≤ 1 + ε * condPhiYk T q i φ j y := fun j y => by
    by_cases h0 : margYk T q j y = 0
    · simp [condPhiYk, h0]
    · have hpos := lt_of_le_of_ne (margYk_nonneg hT hq j y) (Ne.symm h0)
      have hnn := margYk_nonneg hT hpmf j y; rw [hmY j y] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  have h1UY : ∀ j uy, 0 ≤ 1 + ε * condPhiUYk T q i φ j uy := fun j uy => by
    by_cases h0 : margUYk T q j uy = 0
    · simp [condPhiUYk, h0]
    · have hpos := lt_of_le_of_ne (margUYk_nonneg hT hq j uy) (Ne.symm h0)
      have hnn := margUYk_nonneg hT hpmf j uy; rw [hmUY j uy] at hnn
      exact nonneg_of_mul_nonneg_right hnn hpos
  have hzUall : ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * (ε * φ (u i)) = 0 := by
    have h1 : ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * (ε * φ (u i)) =
        ε * ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * φ (u i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, sum_margUk_eq_margUall, hφ_zero, mul_zero]
  have hzY : ∀ j, ∑ y : Fin (kY j), margYk T q j y * (ε * condPhiYk T q i φ j y) = 0 := by
    intro j
    have hterm : ∀ y, margYk T q j y * (ε * condPhiYk T q i φ j y) =
        ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j x y) * (ε * φ (u i)) := by
      intro y; by_cases h0 : margYk T q j y = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          have : ∑ x : Fin m, q (u, x) * T j x y = 0 :=
            Finset.sum_eq_zero fun x _ => q_mul_Tk_eq_zero_of_margYk_zero hT hq h0 u x
          simp [this]).symm
      · simp only [condPhiYk, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margYk T q j y) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    have h2 : ∀ u : (∀ l : Fin k, Fin (kU l)),
        ∑ y : Fin (kY j), (∑ x : Fin m, q (u, x) * T j x y) * (ε * φ (u i)) =
        margUall q u * (ε * φ (u i)) := fun u => by
      rw [← Finset.sum_mul, Finset.sum_comm]
      congr 1; simp only [margUall]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT j).2 x, mul_one]
    simp_rw [h2]; exact hzUall
  have hzUY : ∀ j, ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * (ε * condPhiUYk T q i φ j uy) = 0 := by
    intro j
    have hterm : ∀ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * (ε * condPhiUYk T q i φ j uy) =
        ∑ u : (∀ l : Fin k, Fin (kU l)),
          if u j = uy.1 then (∑ x : Fin m, q (u, x) * T j x uy.2) * (ε * φ (u i)) else 0 := by
      intro uy; by_cases h0 : margUYk T q j uy = 0
      · rw [h0, zero_mul]
        exact (Finset.sum_eq_zero fun u _ => by
          by_cases hu : u j = uy.1
          · simp only [hu, ↓reduceIte]
            have : ∑ x : Fin m, q (u, x) * T j x uy.2 = 0 :=
              Finset.sum_eq_zero fun x _ => q_mul_Tk_eq_zero_of_margUYk_zero hT hq h0 u hu x
            simp [this]
          · simp [hu]).symm
      · simp only [condPhiUYk, h0, ↓reduceIte]
        rw [← mul_assoc, mul_comm (margUYk T q j uy) ε, mul_assoc, mul_div_cancel₀ _ h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [hterm, Fintype.sum_prod_type]
    have h1 : ∀ y : Fin (kY j),
        ∑ uj : Fin (kU j), ∑ u : (∀ l : Fin k, Fin (kU l)),
          (if u j = uj then (∑ x : Fin m, q (u, x) * T j x y) * (ε * φ (u i)) else 0) =
        ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j x y) * (ε * φ (u i)) := fun y => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by simp
    rw [Finset.sum_comm]; simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ u : (∀ l : Fin k, Fin (kU l)),
        ∑ y : Fin (kY j), (∑ x : Fin m, q (u, x) * T j x y) * (ε * φ (u i)) =
        margUall q u * (ε * φ (u i)) := fun u => by
      rw [← Finset.sum_mul, Finset.sum_comm]
      congr 1; simp only [margUall]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT j).2 x, mul_one]
    simp_rw [h2]; exact hzUall
  have hEUall := entN_perturb (margUall q) (fun u => ε * φ (u i)) (margUall_nonneg hq) (fun u => hε (u i)) hzUall
  have hEY : ∀ j, entN (margYk T qε j) =
      entN (margYk T q j) + ε * (∑ y : Fin (kY j), (margYk T q j y * condPhiYk T q i φ j y) * -Real.log (margYk T q j y)) -
      ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y) := by
    intro j
    have h := entN_perturb (margYk T q j) (fun y => ε * condPhiYk T q i φ j y)
      (margYk_nonneg hT hq j) (h1Y j) (hzY j)
    have hpull : ∑ y : Fin (kY j), margYk T q j y * (ε * condPhiYk T q i φ j y) * -Real.log (margYk T q j y) =
        ε * ∑ y : Fin (kY j), (margYk T q j y * condPhiYk T q i φ j y) * -Real.log (margYk T q j y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [show margYk T qε j = fun y => margYk T q j y * (1 + ε * condPhiYk T q i φ j y) from funext (hmY j), h, hpull]
  have hEUY : ∀ j, entN (margUYk T qε j) =
      entN (margUYk T q j) + ε * (∑ uy : Fin (kU j) × Fin (kY j), (margUYk T q j uy * condPhiUYk T q i φ j uy) * -Real.log (margUYk T q j uy)) -
      ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy) := by
    intro j
    have h := entN_perturb (margUYk T q j) (fun uy => ε * condPhiUYk T q i φ j uy)
      (margUYk_nonneg hT hq j) (h1UY j) (hzUY j)
    have hpull : ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * (ε * condPhiUYk T q i φ j uy) * -Real.log (margUYk T q j uy) =
        ε * ∑ uy : Fin (kU j) × Fin (kY j), (margUYk T q j uy * condPhiUYk T q i φ j uy) * -Real.log (margUYk T q j uy) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun uy _ => by ring
    rw [show margUYk T qε j = fun uy => margUYk T q j uy * (1 + ε * condPhiUYk T q i φ j uy) from funext (hmUY j), h, hpull]
  have hrUall : ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * rFun (ε * φ (u i)) =
      ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) :=
    sum_margUk_eq_margUall q i (fun ui => rFun (ε * φ ui))
  have hrUY_self : ∑ uy : Fin (kU i) × Fin (kY i), margUYk T q i uy * rFun (ε * condPhiUYk T q i φ i uy) =
      ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) := by
    have hterm : ∀ uy : Fin (kU i) × Fin (kY i),
        margUYk T q i uy * rFun (ε * condPhiUYk T q i φ i uy) =
        margUYk T q i uy * rFun (ε * φ uy.1) := fun uy => by
      by_cases h0 : margUYk T q i uy = 0
      · simp [h0]
      · rw [condPhiUYk_self T q i φ uy h0]
    simp_rw [hterm, Fintype.sum_prod_type, ← Finset.sum_mul, sum_margUYk_y hT q i]
  have hpullUall : ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * (ε * φ (u i)) * -Real.log (margUall q u) =
      ε * ∑ u : (∀ l : Fin k, Fin (kU l)), (margUall q u * φ (u i)) * -Real.log (margUall q u) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have hlin : ∑ x : Fin m, margXk qε x * a x =
      (∑ x : Fin m, margXk q x * a x) + ε * ∑ x : Fin m, (∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * φ (u i)) * a x := by
    simp only [margXk, qε, mul_add, mul_one, Finset.sum_add_distrib, add_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  refine ⟨hpmf, ?_⟩
  have hEUall' : entN (margUall qε) =
      entN (margUall q) + ε * (∑ u : (∀ l : Fin k, Fin (kU l)), (margUall q u * φ (u i)) * -Real.log (margUall q u)) -
      ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) := by
    rw [show margUall qε = fun u => margUall q u * (1 + ε * φ (u i)) from funext hmUall, hEUall, hpullUall, hrUall]
  have hsplit_UY : ∑ j : Fin k, β j * ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy) =
      β i * (∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui)) +
      ∑ j ∈ Finset.univ.erase i, β j * ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrUY_self]
  unfold G_k dG_k_i
  simp_rw [hEY, hEUY, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hEUall', hlin, hsplit_UY]
  have hp1 : ∑ j : Fin k, c j * (ε * ∑ y : Fin (kY j), (margYk T q j y * condPhiYk T q i φ j y) * -Real.log (margYk T q j y)) =
      ε * ∑ j : Fin k, c j * ∑ y : Fin (kY j), (margYk T q j y * condPhiYk T q i φ j y) * -Real.log (margYk T q j y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hp2 : ∑ j : Fin k, β j * (ε * ∑ uy : Fin (kU j) × Fin (kY j), (margUYk T q j uy * condPhiUYk T q i φ j uy) * -Real.log (margUYk T q j uy)) =
      ε * ∑ j : Fin k, β j * ∑ uy : Fin (kU j) × Fin (kY j), (margUYk T q j uy * condPhiUYk T q i φ j uy) * -Real.log (margUYk T q j uy) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hp1, hp2]; ring

/-- KL data-processing inequality `U_i → Y_i` for `G_k`. -/
lemma jensen_rFun_U_to_Yk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (ε : ℝ) (hε : ∀ ui : Fin (kU i), 0 ≤ 1 + ε * φ ui) :
    ∑ y : Fin (kY i), margYk T q i y * rFun (ε * condPhiYk T q i φ i y) ≤
      ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) := by
  have hrhs : ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) =
      ∑ y : Fin (kY i), ∑ ui : Fin (kU i), margUYk T q i (ui, y) * rFun (ε * φ ui) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ui _ => by rw [← Finset.sum_mul, sum_margUYk_y hT q i ui]
  rw [hrhs]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_lt_of_le (margYk_nonneg hT hq i y) with h0 | hY_pos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun ui _ => mul_nonneg (margUYk_nonneg hT hq i (ui, y)) (rFun_nonneg (by linarith [hε ui]))
  · let w : Fin (kU i) → ℝ := fun ui => margUYk T q i (ui, y) / margYk T q i y
    have hw_nn : ∀ ui ∈ (Finset.univ : Finset (Fin (kU i))), 0 ≤ w ui := fun ui _ =>
      div_nonneg (margUYk_nonneg hT hq i (ui, y)) (le_of_lt hY_pos)
    have hw_sum : ∑ ui : Fin (kU i), w ui = 1 := by
      simp only [w, ← Finset.sum_div, sum_margUYk_u T q i y, div_self (ne_of_gt hY_pos)]
    have hmem : ∀ ui ∈ (Finset.univ : Finset (Fin (kU i))), ε * φ ui ∈ Set.Ici (-1 : ℝ) :=
      fun ui _ => Set.mem_Ici.mpr (by linarith [hε ui])
    have hj := rFun_convexOn.map_sum_le hw_nn hw_sum hmem
    have havg : ∑ ui : Fin (kU i), w ui * (ε * φ ui) = ε * condPhiYk T q i φ i y := by
      simp only [w, condPhiYk, ne_of_gt hY_pos, ↓reduceIte]
      have hnum : ∑ ui : Fin (kU i), margUYk T q i (ui, y) * φ ui =
          ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T i x y) * φ (u i) := by
        simp only [margUYk, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      rw [← hnum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun ui _ => by ring
    simp only [smul_eq_mul] at hj; rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hY_pos)
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun ui _ => ?_)
    dsimp [w]; field_simp [ne_of_gt hY_pos]

/-- KL data-processing inequality `(U_j, Y_j) → Y_j` for `G_k`. -/
lemma jensen_rFun_UY_to_Yk {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i j : Fin k) (φ : Fin (kU i) → ℝ) (ε : ℝ)
    (h1UY : ∀ uy : Fin (kU j) × Fin (kY j), 0 ≤ 1 + ε * condPhiUYk T q i φ j uy) :
    ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y) ≤
      ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases eq_or_lt_of_le (margYk_nonneg hT hq j y) with h0 | hY_pos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun uj _ => mul_nonneg (margUYk_nonneg hT hq j (uj, y)) (rFun_nonneg (by linarith [h1UY (uj, y)]))
  · let w : Fin (kU j) → ℝ := fun uj => margUYk T q j (uj, y) / margYk T q j y
    have hw_nn : ∀ uj ∈ (Finset.univ : Finset (Fin (kU j))), 0 ≤ w uj := fun uj _ =>
      div_nonneg (margUYk_nonneg hT hq j (uj, y)) (le_of_lt hY_pos)
    have hw_sum : ∑ uj : Fin (kU j), w uj = 1 := by
      simp only [w, ← Finset.sum_div, sum_margUYk_u T q j y, div_self (ne_of_gt hY_pos)]
    have hmem : ∀ uj ∈ (Finset.univ : Finset (Fin (kU j))), ε * condPhiUYk T q i φ j (uj, y) ∈ Set.Ici (-1 : ℝ) :=
      fun uj _ => Set.mem_Ici.mpr (by linarith [h1UY (uj, y)])
    have hj := rFun_convexOn.map_sum_le hw_nn hw_sum hmem
    have havg : ∑ uj : Fin (kU j), w uj * (ε * condPhiUYk T q i φ j (uj, y)) = ε * condPhiYk T q i φ j y := by
      have hnum : ∑ uj : Fin (kU j), margUYk T q j (uj, y) * condPhiUYk T q i φ j (uj, y) =
          ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j x y) * φ (u i) := by
        have hterm : ∀ uj : Fin (kU j), margUYk T q j (uj, y) * condPhiUYk T q i φ j (uj, y) =
            ∑ u : (∀ l : Fin k, Fin (kU l)),
              if u j = uj then (∑ x : Fin m, q (u, x) * T j x y) * φ (u i) else 0 := by
          intro uj; by_cases h0 : margUYk T q j (uj, y) = 0
          · rw [h0, zero_mul]
            exact (Finset.sum_eq_zero fun u _ => by
              by_cases hu : u j = uj
              · simp only [hu, ↓reduceIte]
                have : ∑ x : Fin m, q (u, x) * T j x y = 0 :=
                  Finset.sum_eq_zero fun x _ => q_mul_Tk_eq_zero_of_margUYk_zero hT hq h0 u hu x
                simp [this]
              · simp [hu]).symm
          · simp only [condPhiUYk, h0, ↓reduceIte, mul_div_cancel₀ _ h0]
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by simp
      simp only [w, condPhiYk, ne_of_gt hY_pos, ↓reduceIte]
      have : ∑ uj : Fin (kU j), margUYk T q j (uj, y) / margYk T q j y * (ε * condPhiUYk T q i φ j (uj, y)) =
          ε * ((∑ uj : Fin (kU j), margUYk T q j (uj, y) * condPhiUYk T q i φ j (uj, y)) / margYk T q j y) := by
        rw [Finset.sum_div, Finset.mul_sum]; refine Finset.sum_congr rfl fun uj _ => by ring
      rw [this, hnum]
    simp only [smul_eq_mul] at hj; rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hY_pos)
    rw [Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun uj _ => ?_)
    dsimp [w]; field_simp [ne_of_gt hY_pos]

/-- Drop a zero-marginal symbol `u0 : Fin (kU i)` in coordinate `i` when `kU i = n + 1`. -/
def dropUk {k m : ℕ} {kU : Fin k → ℕ} (i : Fin k) {n : ℕ} (hki : kU i = n + 1)
    (u0 : Fin (n + 1)) (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) :
    ((∀ l : Fin k, Fin (Function.update kU i n l)) × Fin m) → ℝ :=
  fun z => q (fun l =>
    if h : l = i then
      cast (by rw [h, hki]) (u0.succAbove (cast (by rw [h, Function.update_self]) (z.1 l)))
    else
      cast (by rw [Function.update_of_ne h]) (z.1 l), z.2)

/-- Helper: splitting a sum over `∀ l : Fin k, Fin (kU l)` by coordinate `i`. -/
lemma sum_pi_split {k : ℕ} (kU : Fin k → ℕ) (i : Fin k) (F : (∀ l : Fin k, Fin (kU l)) → ℝ) :
    ∑ u : (∀ l : Fin k, Fin (kU l)), F u =
      ∑ ui : Fin (kU i), ∑ u : (∀ l : Fin k, Fin (kU l)), if u i = ui then F u else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => by simp

lemma dropUk_preserves {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) {n : ℕ} (hki : kU i = n + 1) (u0 : Fin (n + 1))
    (h0 : margUk q i (cast (by rw [hki]) u0) = 0) :
    IsPmf (dropUk i hki u0 q) ∧ G_k T c β a (dropUk i hki u0 q) = G_k T c β a q := by
  let u0' : Fin (kU i) := cast (by rw [hki]) u0
  let embed : (∀ l : Fin k, Fin (Function.update kU i n l)) → (∀ l : Fin k, Fin (kU l)) :=
    fun u l =>
      if h : l = i then
        cast (by rw [h, hki]) (u0.succAbove (cast (by rw [h, Function.update_self]) (u l)))
      else
        cast (by rw [Function.update_of_ne h]) (u l)
  have hembed_i : ∀ u, embed u i = cast (by rw [hki]) (u0.succAbove (cast (by rw [Function.update_self]) (u i))) :=
    fun u => by simp [embed]
  have hembed_ne : ∀ u l (h : l ≠ i), embed u l = cast (by rw [Function.update_of_ne h]) (u l) :=
    fun u l h => by simp [embed, h]
  have hembed_inj : Function.Injective embed := by
    intro u₁ u₂ hEq
    funext l
    have hl := congr_fun hEq l
    by_cases h : l = i
    · subst h
      simp only [embed, ↓reduceDIte] at hl
      have h1 : u0.succAbove (cast (by rw [Function.update_self]) (u₁ l)) =
          u0.succAbove (cast (by rw [Function.update_self]) (u₂ l)) := by
        have := congrArg (cast (by rw [hki] : Fin (kU l) = Fin (n + 1))) hl
        simpa using this
      have h2 := Fin.succAbove_right_injective h1
      have := congrArg (cast (by rw [Function.update_self] : Fin n = Fin (Function.update kU l n l))) h2
      simpa using this
    · simp only [embed, h, ↓reduceDIte] at hl
      have := congrArg (cast (by rw [Function.update_of_ne h] : Fin (kU l) = Fin (Function.update kU i n l))) hl
      simpa using this
  have hmem_range : ∀ u : (∀ l : Fin k, Fin (kU l)), u i ≠ u0' → ∃ u', embed u' = u := by
    intro u hne
    let ui_n1 : Fin (n + 1) := cast (by rw [hki]) (u i)
    have hne' : ui_n1 ≠ u0 := by
      intro heq; apply hne
      have := congrArg (cast (by rw [hki] : Fin (n + 1) = Fin (kU i))) heq
      simpa [ui_n1, u0'] using this
    rcases Fin.exists_succAbove_eq hne' with ⟨ui_n, hui_n⟩
    let u' : ∀ l : Fin k, Fin (Function.update kU i n l) := fun l =>
      if h : l = i then cast (by rw [h, Function.update_self]) ui_n
      else cast (by rw [Function.update_of_ne h]) (u l)
    refine ⟨u', ?_⟩
    funext l
    by_cases h : l = i
    · subst h
      simp only [embed, u', ↓reduceDIte]
      have : cast (by rw [Function.update_self] : Fin (Function.update kU l n l) = Fin n)
          (cast (by rw [Function.update_self] : Fin n = Fin (Function.update kU l n l)) ui_n) = ui_n := by
        simp
      rw [this, hui_n]
      simp [ui_n1]
    · simp [embed, u', h]
  have hnot_u0 : ∀ u', embed u' i ≠ u0' := by
    intro u' heq
    have := congrArg (cast (by rw [hki] : Fin (kU i) = Fin (n + 1))) (hembed_i u' ▸ heq)
    simp only [u0', cast_cast, cast_eq] at this
    exact Fin.succAbove_ne u0 _ this
  have hsum_drop : ∀ F : (∀ l : Fin k, Fin (kU l)) → ℝ,
      (∀ u, u i = u0' → F u = 0) →
      ∑ u' : (∀ l : Fin k, Fin (Function.update kU i n l)), F (embed u') =
        ∑ u : (∀ l : Fin k, Fin (kU l)), F u := by
    intro F hF0
    let S : Finset (∀ l : Fin k, Fin (kU l)) := Finset.univ.filter (fun u => u i ≠ u0')
    have hsub : ∑ u : (∀ l : Fin k, Fin (kU l)), F u = ∑ u ∈ S, F u := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
      have heq : u i = u0' := by
        by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
      exact hF0 u heq
    rw [hsub]
    refine Finset.sum_bij (fun u' _ => embed u')
      (fun u' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_u0 u'⟩)
      (fun a _ b _ h => hembed_inj h)
      (fun u hu => by rcases hmem_range u (Finset.mem_filter.mp hu).2 with ⟨u', rfl⟩; exact ⟨u', Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hq0 : ∀ u x, u i = u0' → q (u, x) = 0 := by
    intro u x hu
    have hu_all : (if u i = u0' then margUall q u else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => by
        split_ifs <;> [exact margUall_nonneg hq u'; exact le_refl 0]).mp h0 u (Finset.mem_univ u)
    simp only [hu, ↓reduceIte] at hu_all
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq.1 (u, x')).mp hu_all x (Finset.mem_univ x)
  have hpmf : IsPmf (dropUk i hki u0 q) := by
    refine ⟨fun z => hq.1 _, ?_⟩
    simp only [dropUk, Fintype.sum_prod_type]
    rw [hsum_drop (fun u => ∑ x : Fin m, q (u, x)) (fun u hu => Finset.sum_eq_zero fun x _ => hq0 u x hu)]
    simpa [Fintype.sum_prod_type] using hq.2
  have hmX : margXk (dropUk i hki u0 q) = margXk q := by
    ext x; exact hsum_drop (fun u => q (u, x)) (fun u hu => hq0 u x hu)
  have hmY : ∀ j, margYk T (dropUk i hki u0 q) j = margYk T q j := fun j => by
    ext y; simp [margYk, hmX]
  have hmUall : entN (margUall (dropUk i hki u0 q)) = entN (margUall q) := by
    simp only [entN, margUall, dropUk]
    exact hsum_drop (fun u => Real.negMulLog (∑ x : Fin m, q (u, x)))
      (fun u hu => by simp [Finset.sum_eq_zero fun x _ => hq0 u x hu])
  have hmUY : ∀ j, entN (margUYk T (dropUk i hki u0 q) j) = entN (margUYk T q j) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [entN, Fintype.sum_prod_type]
      let e_fin : Fin (Function.update kU j n j) ≃ Fin n := Equiv.cast (by rw [Function.update_self])
      have hreidx : ∑ uj : Fin (Function.update kU j n j), ∑ y : Fin (kY j),
            Real.negMulLog (margUYk T (dropUk j hki u0 q) j (uj, y)) =
          ∑ uj : Fin n, ∑ y : Fin (kY j),
            Real.negMulLog (margUYk T q j (cast (by rw [hki]) (u0.succAbove uj), y)) := by
        refine Fintype.sum_equiv e_fin _ _ fun uj => Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        dsimp [margUYk, dropUk]
        have hsum_eq : ∑ u' : (∀ l : Fin k, Fin (Function.update kU j n l)),
              (if u' j = uj then ∑ x : Fin m, q (embed u', x) * T j x y else 0) =
            ∑ u' : (∀ l : Fin k, Fin (Function.update kU j n l)),
              (if embed u' j = cast (by rw [hki]) (u0.succAbove (e_fin uj)) then ∑ x : Fin m, q (embed u', x) * T j x y else 0) := by
          refine Finset.sum_congr rfl fun u' _ => ?_
          have hiff : u' j = uj ↔ embed u' j = cast (by rw [hki]) (u0.succAbove (e_fin uj)) := by
            rw [hembed_i]
            constructor
            · rintro rfl; rfl
            · intro hEq
              have h1 := congrArg (cast (by rw [hki] : Fin (kU j) = Fin (n + 1))) hEq
              simp only [cast_cast, cast_eq] at h1
              have h2 := Fin.succAbove_right_injective h1
              exact e_fin.injective h2
          simp [hiff]
        rw [hsum_eq]
        exact hsum_drop (fun u => if u j = cast (by rw [hki]) (u0.succAbove (e_fin uj)) then
            ∑ x : Fin m, q (u, x) * T j x y else 0)
          (fun u hu => by
            split_ifs with h1
            · exact Finset.sum_eq_zero fun x _ => by simp [hq0 u x hu]
            · rfl)
      rw [hreidx]
      have hreidx2 : ∑ uj : Fin (kU j), ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (uj, y)) =
          ∑ uj : Fin (n + 1), ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (cast (by rw [hki]) uj, y)) :=
        (Fintype.sum_equiv (Equiv.cast (by rw [hki]) : Fin (n + 1) ≃ Fin (kU j)) _ _ fun _ => rfl).symm
      rw [hreidx2]
      have h0_u0 : ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (cast (by rw [hki]) u0, y)) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have hmy : margUYk T q j (cast (by rw [hki]) u0, y) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            split_ifs with h1
            · exact Finset.sum_eq_zero fun x _ => by simp [hq0 u x h1]
            · rfl
        rw [hmy, Real.negMulLog_zero]
      have hsucc := Fin.sum_univ_succAbove
        (fun uj : Fin (n + 1) => ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (cast (by rw [hki]) uj, y))) u0
      linarith
    · simp only [entN, Fintype.sum_prod_type]
      let e_fin : Fin (Function.update kU i n j) ≃ Fin (kU j) := Equiv.cast (by rw [Function.update_of_ne hj])
      refine Fintype.sum_equiv e_fin _ _ fun uj => Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      dsimp [margUYk, dropUk]
      have hsum_eq : ∑ u' : (∀ l : Fin k, Fin (Function.update kU i n l)),
            (if u' j = uj then ∑ x : Fin m, q (embed u', x) * T j x y else 0) =
          ∑ u' : (∀ l : Fin k, Fin (Function.update kU i n l)),
            (if embed u' j = e_fin uj then ∑ x : Fin m, q (embed u', x) * T j x y else 0) := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        have hiff : u' j = uj ↔ embed u' j = e_fin uj := by
          rw [hembed_ne u' j hj]
          exact ⟨fun h => by rw [h]; rfl, fun h => e_fin.injective h⟩
        simp [hiff]
      rw [hsum_eq]
      exact hsum_drop (fun u => if u j = e_fin uj then ∑ x : Fin m, q (u, x) * T j x y else 0)
        (fun u hu => by
          split_ifs
          · exact Finset.sum_eq_zero fun x _ => by simp [hq0 u x hu]
          · rfl)
  exact ⟨hpmf, by simp only [G_k, hmX, hmY, hmUall, hmUY]⟩

/-- One-sided receiver-rank reduction in coordinate `i` for `G_k`. -/
lemma G_k_reduce_i_of_dep {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) {n : ℕ} (hki : kU i = n + 1)
    (φ : Fin (kU i) → ℝ) (hφ_ne : ∃ ui, margUk q i ui > 0 ∧ φ ui ≠ 0)
    (hφ_Y : ∀ y : Fin (kY i),
      ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T i x y) * φ (u i) = 0) :
    ∃ q' : ((∀ l : Fin k, Fin (Function.update kU i n l)) × Fin m) → ℝ,
      IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' := by
  by_cases hzero : ∃ u0 : Fin (n + 1), margUk q i (cast (by rw [hki]) u0) = 0
  · rcases hzero with ⟨u0, hu0⟩
    rcases dropUk_preserves T c β a q hq i hki u0 hu0 with ⟨hpmf', heq⟩
    exact ⟨dropUk i hki u0 q, hpmf', le_of_eq heq.symm⟩
  push Not at hzero
  have hU_pos : ∀ ui : Fin (kU i), 0 < margUk q i ui := fun ui => by
    have hne : margUk q i ui ≠ 0 := by
      have := hzero (cast (by rw [hki]) ui)
      simpa using this
    exact lt_of_le_of_ne (margUk_nonneg hq i ui) (Ne.symm hne)
  have hφ_zero : ∑ ui : Fin (kU i), margUk q i ui * φ ui = 0 := by
    rw [← sum_margUk_eq_margUall q i φ]
    have h1 : ∑ u : (∀ l : Fin k, Fin (kU l)), margUall q u * φ (u i) =
        ∑ y : Fin (kY i), ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T i x y) * φ (u i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul, Finset.sum_comm]
      congr 1; simp only [margUall]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT i).2 x, mul_one]
    rw [h1]; exact Finset.sum_eq_zero fun y _ => hφ_Y y
  have hneg : ∃ ui : Fin (kU i), φ ui < 0 := by
    by_contra h; push Not at h
    rcases hφ_ne with ⟨u1, hu1_pos, hφ1_ne⟩
    have hsum_pos : 0 < ∑ ui : Fin (kU i), margUk q i ui * φ ui :=
      lt_of_lt_of_le (mul_pos hu1_pos (lt_of_le_of_ne (h u1) (Ne.symm hφ1_ne)))
        (Finset.single_le_sum (fun ui _ => mul_nonneg (le_of_lt (hU_pos ui)) (h ui)) (Finset.mem_univ u1))
    linarith
  have hpos : ∃ ui : Fin (kU i), 0 < φ ui := by
    by_contra h; push Not at h
    rcases hφ_ne with ⟨u1, hu1_pos, hφ1_ne⟩
    have hsum_neg : ∑ ui : Fin (kU i), margUk q i ui * φ ui < 0 := by
      have := Finset.single_le_sum (f := fun ui => -(margUk q i ui * φ ui))
        (fun ui _ => by nlinarith [hU_pos ui, h ui]) (Finset.mem_univ u1)
      simp only [Finset.sum_neg_distrib] at this
      nlinarith [mul_neg_of_pos_of_neg hu1_pos (lt_of_le_of_ne (h u1) hφ1_ne)]
    linarith
  have hstep : ∀ (ψ : Fin (kU i) → ℝ),
      (∑ ui, margUk q i ui * ψ ui = 0) →
      (∀ y : Fin (kY i), ∑ u, (∑ x : Fin m, q (u, x) * T i x y) * ψ (u i) = 0) →
      (∃ ui, ψ ui < 0) →
      0 ≤ dG_k_i T c β a q i ψ →
      ∃ q' : ((∀ l : Fin k, Fin (Function.update kU i n l)) × Fin m) → ℝ,
        IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' := by
    intro ψ hψ_zero hψ_Y hψ_neg hdG
    let Sneg : Finset (Fin (kU i)) := Finset.univ.filter (fun ui => ψ ui < 0)
    have hSne : Sneg.Nonempty := by
      rcases hψ_neg with ⟨ui, hui⟩; exact ⟨ui, Finset.mem_filter.mpr ⟨Finset.mem_univ ui, hui⟩⟩
    rcases Finset.exists_min_image Sneg (fun ui => -(ψ ui)⁻¹) hSne with ⟨u0', hu0_mem, hu0_min⟩
    have hψ0_neg : ψ u0' < 0 := (Finset.mem_filter.mp hu0_mem).2
    let ε : ℝ := -(ψ u0')⁻¹
    have hε_pos : 0 < ε := neg_pos.mpr (inv_lt_zero.mpr hψ0_neg)
    have h1ε : ∀ ui : Fin (kU i), 0 ≤ 1 + ε * ψ ui := fun ui => by
      by_cases hui : ψ ui < 0
      · have hle := hu0_min ui (Finset.mem_filter.mpr ⟨Finset.mem_univ ui, hui⟩)
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hui)
        have hrhs : -(ψ ui)⁻¹ * ψ ui = -1 := by field_simp [ne_of_lt hui]
        linarith
      · push Not at hui; linarith [mul_nonneg (le_of_lt hε_pos) hui]
    have hhit0 : 1 + ε * ψ u0' = 0 := by dsimp [ε]; field_simp [ne_of_lt hψ0_neg]; ring
    rcases G_k_perturb_i T hT c β a q hq i ψ hψ_zero ε h1ε with ⟨hpmfε, hGε⟩
    have hcYi : ∀ y, condPhiYk T q i ψ i y = 0 := fun y => by
      dsimp [condPhiYk]; split_ifs <;> [rfl; rw [hψ_Y y, zero_div]]
    have h1Y : ∀ j y, 0 ≤ 1 + ε * condPhiYk T q i ψ j y := fun j y => by
      by_cases h0 : margYk T q j y = 0
      · simp [condPhiYk, h0]
      · have hpos' := lt_of_le_of_ne (margYk_nonneg hT hq j y) (Ne.symm h0)
        have hnn := margYk_nonneg hT hpmfε j y
        rw [margYk_perturb_i T hT q hq i ψ ε j y] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have h1UY : ∀ j uy, 0 ≤ 1 + ε * condPhiUYk T q i ψ j uy := fun j uy => by
      by_cases h0 : margUYk T q j uy = 0
      · simp [condPhiUYk, h0]
      · have hpos' := lt_of_le_of_ne (margUYk_nonneg hT hq j uy) (Ne.symm h0)
        have hnn := margUYk_nonneg hT hpmfε j uy
        rw [margUYk_perturb_i T hT q hq i ψ ε j uy] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos'
    have hrU_nn : 0 ≤ ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * ψ ui) :=
      Finset.sum_nonneg fun ui _ => mul_nonneg (margUk_nonneg hq i ui) (rFun_nonneg (by linarith [h1ε ui]))
    have hrem_nn : 0 ≤ (∑ j ∈ Finset.univ.erase i, β j * ∑ uy : Fin (kU j) × Fin (kY j),
          margUYk T q j uy * rFun (ε * condPhiUYk T q i ψ j uy)) -
        (∑ j : Fin k, c j * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i ψ j y)) := by
      have hsplit_c : ∑ j : Fin k, c j * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i ψ j y) =
          ∑ j ∈ Finset.univ.erase i, c j * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i ψ j y) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [hcYi, rFun_zero]
      rw [hsplit_c, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      have hj := jensen_rFun_UY_to_Yk T hT q hq i j ψ ε (h1UY j)
      have hYnn : 0 ≤ ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i ψ j y) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (margYk_nonneg hT hq j y) (rFun_nonneg (by linarith [h1Y j y]))
      have hβnn : 0 ≤ β j := by linarith [hβ j]
      nlinarith [mul_le_mul_of_nonneg_left hj hβnn, mul_nonneg (sub_nonneg.mpr (hbc j)) hYnn]
    have hGe_ge : G_k T c β a q ≤ G_k T c β a (fun z => q z * (1 + ε * ψ (z.1 i))) := by
      rw [hGε]
      nlinarith [mul_nonneg (le_of_lt hε_pos) hdG, mul_nonneg (sub_nonneg.mpr (hβ i)) hrU_nn, hrem_nn]
    let u0 : Fin (n + 1) := cast (by rw [hki]) u0'
    have hmU0 : margUk (fun z => q z * (1 + ε * ψ (z.1 i))) i (cast (by rw [hki]) u0) = 0 := by
      have hcast : cast (by rw [hki] : Fin (n + 1) = Fin (kU i)) u0 = u0' := by simp [u0]
      rw [hcast]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with hu
      · exact Finset.sum_eq_zero fun x _ => by simp [hu, hhit0]
      · rfl
    rcases dropUk_preserves T c β a (fun z => q z * (1 + ε * ψ (z.1 i))) hpmfε i hki u0 hmU0 with ⟨hpmf', heq'⟩
    exact ⟨dropUk i hki u0 (fun z => q z * (1 + ε * ψ (z.1 i))), hpmf', hGe_ge.trans (le_of_eq heq'.symm)⟩
  by_cases hd : 0 ≤ dG_k_i T c β a q i φ
  · exact hstep φ hφ_zero hφ_Y hneg hd
  · push Not at hd
    have hneg_zero : ∑ ui : Fin (kU i), margUk q i ui * (-φ ui) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, hφ_zero, neg_zero]
    have hneg_Y : ∀ y : Fin (kY i), ∑ u, (∑ x : Fin m, q (u, x) * T i x y) * (-φ (u i)) = 0 := fun y => by
      simp only [mul_neg, Finset.sum_neg_distrib, hφ_Y y, neg_zero]
    have hneg_neg : ∃ ui, -φ ui < 0 := by rcases hpos with ⟨ui, hui⟩; exact ⟨ui, neg_lt_zero.mpr hui⟩
    have hd_neg : 0 ≤ dG_k_i T c β a q i (fun ui => -φ ui) := by
      have hlin : dG_k_i T c β a q i (fun ui => -φ ui) = -dG_k_i T c β a q i φ := by
        have hcY : ∀ j y, condPhiYk T q i (fun ui => -φ ui) j y = -condPhiYk T q i φ j y := fun j y => by
          dsimp [condPhiYk]; split_ifs <;> simp [mul_neg, Finset.sum_neg_distrib, neg_div]
        have hcUY : ∀ j uy, condPhiUYk T q i (fun ui => -φ ui) j uy = -condPhiUYk T q i φ j uy := fun j uy => by
          dsimp [condPhiUYk]; split_ifs
          · simp
          · rw [← neg_div]; congr 1
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        simp only [dG_k_i, hcY, hcUY, mul_neg, neg_mul, Finset.sum_neg_distrib]; ring
      linarith
    exact hstep (fun ui => -φ ui) hneg_zero hneg_Y hneg_neg hd_neg

/-- Reduce `kU i` to `≤ receiverRank (T i)` without decreasing `G_k` or changing other `kU j`. -/
lemma G_k_cast {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    {kU₁ kU₂ : Fin k → ℕ} (heq : kU₁ = kU₂)
    (q : ((∀ l : Fin k, Fin (kU₁ l)) × Fin m) → ℝ) (hq : IsPmf q) :
    IsPmf (cast (congrArg (fun f : Fin k → ℕ => ((∀ l : Fin k, Fin (f l)) × Fin m) → ℝ) heq) q) ∧
    G_k T c β a (cast (congrArg (fun f : Fin k → ℕ => ((∀ l : Fin k, Fin (f l)) × Fin m) → ℝ) heq) q) =
      G_k T c β a q := by
  subst heq; exact ⟨hq, rfl⟩

lemma G_k_reduce_i_le_receiverRank {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (i : Fin k) :
    ∀ (n : ℕ) (kU : Fin k → ℕ) (_hki : kU i = n)
      (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ), IsPmf q →
      ∃ (n' : ℕ) (q' : ((∀ l : Fin k, Fin (Function.update kU i n' l)) × Fin m) → ℝ),
        n' ≤ receiverRank (T i) ∧ IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' := by
  intro n
  induction n with
  | zero =>
    intro kU hki q hq
    have heq : kU = Function.update kU i 0 := by rw [← hki, Function.update_eq_self]
    rcases G_k_cast T c β a heq q hq with ⟨hq', hG'⟩
    exact ⟨0, _, by omega, hq', hG'.symm.le⟩
  | succ n ih =>
    intro kU hki q hq
    by_cases hle : n + 1 ≤ receiverRank (T i)
    · have heq : kU = Function.update kU i (n + 1) := by rw [← hki, Function.update_eq_self]
      rcases G_k_cast T c β a heq q hq with ⟨hq', hG'⟩
      exact ⟨n + 1, _, hle, hq', hG'.symm.le⟩
    · have hlt : receiverRank (T i) < kU i := by omega
      by_cases hz : ∃ u0 : Fin (n + 1), margUk q i (cast (by rw [hki]) u0) = 0
      · rcases hz with ⟨u0, hu0⟩
        rcases dropUk_preserves T c β a q hq i hki u0 hu0 with ⟨hq1, heq1⟩
        rcases ih (Function.update kU i n) (Function.update_self i n kU) (dropUk i hki u0 q) hq1 with
          ⟨n', q', hn', hq', hG'⟩
        have hupd : Function.update (Function.update kU i n) i n' = Function.update kU i n' := by
          ext l; by_cases hl : l = i <;> simp [Function.update, hl]
        rcases G_k_cast T c β a hupd q' hq' with ⟨hq'', hG''⟩
        exact ⟨n', _, hn', hq'', heq1.symm.le.trans (hG'.trans hG''.symm.le)⟩
      · push Not at hz
        let dX : (Fin (kU i) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
          { toFun := fun φ x => ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * φ (u i)
            map_add' := fun φ₁ φ₂ => by ext x; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r φ => by
              ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring }
        let F : (Fin (kU i) → ℝ) →ₗ[ℝ] LinearMap.range (receiverMap (T i)) :=
          (receiverMap (T i)).rangeRestrict.comp dX
        have hlt' : Module.finrank ℝ (LinearMap.range (receiverMap (T i))) <
            Module.finrank ℝ (Fin (kU i) → ℝ) := by
          simpa only [receiverRank, Module.finrank_fin_fun] using hlt
        rcases exists_ker_ne_zero_of_finrank_lt hlt' F with ⟨φ, hφ_ne, hφ_ker⟩
        have hF0 : receiverMap (T i) (dX φ) = 0 := congrArg Subtype.val hφ_ker
        have hφ_Y : ∀ y : Fin (kY i),
            ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T i x y) * φ (u i) = 0 := by
          intro y
          have h := congr_fun hF0 y
          simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, dX, Pi.zero_apply] at h
          rw [← h]; simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring
        have hex_u : ∃ ui, margUk q i ui > 0 ∧ φ ui ≠ 0 := by
          rcases Function.ne_iff.mp hφ_ne with ⟨ui, hui⟩
          have hne : margUk q i ui ≠ 0 := by have := hz (cast (by rw [hki]) ui); simpa using this
          exact ⟨ui, lt_of_le_of_ne (margUk_nonneg hq i ui) (Ne.symm hne), hui⟩
        rcases G_k_reduce_i_of_dep T hT c β hβ hbc a q hq i hki φ hex_u hφ_Y with ⟨q1, hq1, hG1⟩
        rcases ih (Function.update kU i n) (Function.update_self i n kU) q1 hq1 with
          ⟨n', q', hn', hq', hG'⟩
        have hupd : Function.update (Function.update kU i n) i n' = Function.update kU i n' := by
          ext l; by_cases hl : l = i <;> simp [Function.update, hl]
        rcases G_k_cast T c β a hupd q' hq' with ⟨hq'', hG''⟩
        exact ⟨n', _, hn', hq'', hG1.trans (hG'.trans hG''.symm.le)⟩

/-- Reduce all `kU i ≤ m` simultaneously for `G_k`. -/
lemma G_k_reduce_all_le_m {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    {kU : Fin k → ℕ} (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q) :
    ∃ (kU' : Fin k → ℕ) (q' : ((∀ l : Fin k, Fin (kU' l)) × Fin m) → ℝ),
      (∀ i : Fin k, kU' i ≤ m) ∧ IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' := by
  suffices h : ∀ s : Finset (Fin k),
      ∃ (kU' : Fin k → ℕ) (q' : ((∀ l : Fin k, Fin (kU' l)) × Fin m) → ℝ),
        (∀ i ∈ s, kU' i ≤ m) ∧ IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' by
    rcases h Finset.univ with ⟨kU', q', hle, hq', hG'⟩
    exact ⟨kU', q', fun i => hle i (Finset.mem_univ i), hq', hG'⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨kU, q, fun _ h => absurd h (Finset.notMem_empty _), hq, le_refl _⟩
  | @insert i s hi ih =>
    rcases ih with ⟨kU1, q1, hle1, hq1, hG1⟩
    rcases G_k_reduce_i_le_receiverRank T hT c β hβ hbc a i (kU1 i) kU1 rfl q1 hq1 with
      ⟨n', q2, hn', hq2, hG2⟩
    refine ⟨Function.update kU1 i n', q2, ?_, hq2, hG1.trans hG2⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simp only [Function.update_self]; exact hn'.trans (receiverRank_le_m (T j))
    · have hne : j ≠ i := fun h => hi (h ▸ hjs)
      simp only [Function.update_of_ne hne]; exact hle1 j hjs

/-- Zero-padding `q` (with `∀ i, kU i ≤ m`) into `((Fin k → Fin m) × Fin m) → ℝ`. -/
def padToMk {k m : ℕ} {kU : Fin k → ℕ} (_hkU : ∀ i, kU i ≤ m)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) : ((Fin k → Fin m) × Fin m) → ℝ :=
  fun z => if h : ∀ l : Fin k, (z.1 l : ℕ) < kU l then q (fun l => ⟨(z.1 l : ℕ), h l⟩, z.2) else 0

lemma sum_pad_pi {k m : ℕ} {kU : Fin k → ℕ} (hkU : ∀ i, kU i ≤ m)
    (F : (∀ l : Fin k, Fin (kU l)) → ℝ) :
    ∑ u : (Fin k → Fin m), (if h : ∀ l : Fin k, (u l : ℕ) < kU l then F (fun l => ⟨(u l : ℕ), h l⟩) else 0) =
      ∑ u : (∀ l : Fin k, Fin (kU l)), F u := by
  let S : Finset (Fin k → Fin m) := Finset.univ.filter (fun u => ∀ l : Fin k, (u l : ℕ) < kU l)
  have hsub : ∑ u : (Fin k → Fin m),
        (if h : ∀ l : Fin k, (u l : ℕ) < kU l then F (fun l => ⟨(u l : ℕ), h l⟩) else 0) =
      ∑ u ∈ S, (if h : ∀ l : Fin k, (u l : ℕ) < kU l then F (fun l => ⟨(u l : ℕ), h l⟩) else 0) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    have hnot : ¬ ∀ l : Fin k, (u l : ℕ) < kU l := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    simp [hnot]
  rw [hsub]
  refine Finset.sum_bij (fun (u : Fin k → Fin m) hu l => ⟨(u l : ℕ), (Finset.mem_filter.mp hu).2 l⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ hab => by
      funext l; exact Fin.ext (congrArg (fun (f : ∀ l, Fin (kU l)) => (f l : ℕ)) hab))
    (fun u _ => ⟨fun l => ⟨(u l : ℕ), lt_of_lt_of_le (u l).isLt (hkU l)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l => (u l).isLt⟩, by funext l; exact Fin.ext rfl⟩)
    (fun u hu => by simp [(Finset.mem_filter.mp hu).2])

lemma padToMk_preserves {k m : ℕ} {kY kU : Fin k → ℕ} (hkU : ∀ i, kU i ≤ m)
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q) :
    IsPmf (padToMk hkU q) ∧ G_k T c β a (padToMk hkU q) = G_k T c β a q := by
  have hpmf : IsPmf (padToMk hkU q) := by
    refine ⟨fun z => by dsimp [padToMk]; split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
    simp only [padToMk, Fintype.sum_prod_type]
    have h1 : ∀ u : (Fin k → Fin m),
        ∑ x : Fin m, (if h : ∀ l, (u l : ℕ) < kU l then q (fun l => ⟨(u l : ℕ), h l⟩, x) else 0) =
        if h : ∀ l, (u l : ℕ) < kU l then ∑ x : Fin m, q (fun l => ⟨(u l : ℕ), h l⟩, x) else 0 := fun u => by
      split_ifs <;> simp
    simp_rw [h1]
    rw [sum_pad_pi hkU (fun u => ∑ x : Fin m, q (u, x))]
    simpa [Fintype.sum_prod_type] using hq.2
  have hmX : margXk (padToMk hkU q) = margXk q := by
    ext x; exact sum_pad_pi hkU (fun u => q (u, x))
  have hmY : ∀ j, margYk T (padToMk hkU q) j = margYk T q j := fun j => by ext y; simp [margYk, hmX]
  have hmUall : entN (margUall (padToMk hkU q)) = entN (margUall q) := by
    simp only [entN, margUall, padToMk]
    have h1 : ∀ u : (Fin k → Fin m),
        Real.negMulLog (∑ x : Fin m, if h : ∀ l, (u l : ℕ) < kU l then q (fun l => ⟨(u l : ℕ), h l⟩, x) else 0) =
        if h : ∀ l, (u l : ℕ) < kU l then Real.negMulLog (∑ x : Fin m, q (fun l => ⟨(u l : ℕ), h l⟩, x)) else 0 := fun u => by
      split_ifs <;> simp
    simp_rw [h1]; exact sum_pad_pi hkU (fun u => Real.negMulLog (∑ x : Fin m, q (u, x)))
  have hmUY : ∀ j, entN (margUYk T (padToMk hkU q) j) = entN (margUYk T q j) := by
    intro j
    simp only [entN, Fintype.sum_prod_type]
    have h1 : ∀ uj : Fin m,
        ∑ y : Fin (kY j), Real.negMulLog (margUYk T (padToMk hkU q) j (uj, y)) =
        if huj : (uj : ℕ) < kU j then
          ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (⟨(uj : ℕ), huj⟩, y))
        else 0 := by
      intro uj; by_cases huj : (uj : ℕ) < kU j
      · simp only [huj, ↓reduceDIte]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        dsimp [margUYk, padToMk]
        have hinner : ∀ u : (Fin k → Fin m),
            (if u j = uj then ∑ x : Fin m, (if h : ∀ l, (u l : ℕ) < kU l then q (fun l => ⟨(u l : ℕ), h l⟩, x) else 0) * T j x y else 0) =
            if h : ∀ l, (u l : ℕ) < kU l then
              (if (⟨(u j : ℕ), h j⟩ : Fin (kU j)) = ⟨(uj : ℕ), huj⟩ then ∑ x : Fin m, q (fun l => ⟨(u l : ℕ), h l⟩, x) * T j x y else 0)
            else 0 := fun u => by
          by_cases h : ∀ l, (u l : ℕ) < kU l
          · rw [dif_pos h]
            have hiff : u j = uj ↔ (⟨(u j : ℕ), h j⟩ : Fin (kU j)) = ⟨(uj : ℕ), huj⟩ := by
              constructor <;> intro heq <;> exact Fin.ext (by simpa using congrArg Fin.val heq)
            simp [hiff, h]
          · simp [h]
        simp_rw [hinner]
        exact sum_pad_pi hkU (fun u => if u j = ⟨(uj : ℕ), huj⟩ then ∑ x : Fin m, q (u, x) * T j x y else 0)
      · simp only [huj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hmy : margUYk T (padToMk hkU q) j (uj, y) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          split_ifs with h1
          · refine Finset.sum_eq_zero fun x _ => ?_
            have hnot : ¬ ∀ l, (u l : ℕ) < kU l := fun h => huj (by dsimp at h1; rw [← h1]; exact h j)
            simp [padToMk, hnot]
          · rfl
        rw [hmy, Real.negMulLog_zero]
    simp_rw [h1]
    exact sum_pad_fin (hkU j) (fun uj => ∑ y : Fin (kY j), Real.negMulLog (margUYk T q j (uj, y)))
  exact ⟨hpmf, by simp only [G_k, hmX, hmY, hmUall, hmUY]⟩

lemma continuous_G_k {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ) :
    Continuous (fun q : ((Fin k → Fin m) × Fin m) → ℝ => G_k T c β a q) := by
  have hc_ent : ∀ {ι : Type} [Fintype ι] (F : (((Fin k → Fin m) × Fin m) → ℝ) → ι → ℝ),
      (∀ i, Continuous (fun q => F q i)) → Continuous (fun q => entN (F q)) := fun F hF =>
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (hF i)
  have hc_margX : ∀ x : Fin m, Continuous (fun q : ((Fin k → Fin m) × Fin m) → ℝ => margXk q x) := fun x =>
    continuous_finsetSum _ fun u _ => continuous_apply (u, x)
  have hc_margY : ∀ j y, Continuous (fun q : ((Fin k → Fin m) × Fin m) → ℝ => margYk T q j y) := fun j y =>
    continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const
  have hc_margUall : ∀ u, Continuous (fun q : ((Fin k → Fin m) × Fin m) → ℝ => margUall q u) := fun u =>
    continuous_finsetSum _ fun x _ => continuous_apply (u, x)
  have hc_margUY : ∀ j uy, Continuous (fun q : ((Fin k → Fin m) × Fin m) → ℝ => margUYk T q j uy) := fun j uy =>
    continuous_finsetSum _ fun u _ => by
      by_cases h : u j = uy.1
      · simp only [h, ↓reduceIte]
        exact continuous_finsetSum _ fun x _ => (continuous_apply (u, x)).mul continuous_const
      · simp only [h, ↓reduceIte]; exact continuous_const
  unfold G_k
  refine ((((continuous_finsetSum _ fun j _ => continuous_const.mul (hc_ent (fun q => margYk T q j) (hc_margY j))).add
    (hc_ent margUall hc_margUall)).sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul (hc_ent (fun q => margUYk T q j) (hc_margUY j)))).add
    (continuous_finsetSum _ fun x _ => (hc_margX x).mul continuous_const))

/-- Zero-calculus first-order stationarity for `G_k`. -/
lemma dG_k_i_eq_zero_of_max {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q)
    (hmax : ∀ q' : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ, IsPmf q' → G_k T c β a q' ≤ G_k T c β a q)
    (i : Fin k) (φ : Fin (kU i) → ℝ) (hφ_zero : ∑ ui : Fin (kU i), margUk q i ui * φ ui = 0) :
    dG_k_i T c β a q i φ = 0 := by
  let M : ℝ := 1 + ∑ ui : Fin (kU i), |φ ui|
  have hM_pos : 0 < M := by have : 0 ≤ ∑ ui : Fin (kU i), |φ ui| := Finset.sum_nonneg fun _ _ => abs_nonneg _; linarith
  have hφ_le : ∀ ui, |φ ui| ≤ M := fun ui => by
    have := Finset.single_le_sum (f := fun u => |φ u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ui); linarith
  let C : ℝ := 1 + ∑ j : Fin k, |c j| * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ j : Fin k, |c j| * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun y _ => mul_nonneg (margYk_nonneg hT hq j y) (sq_nonneg _))
    linarith
  have hbound : ∀ ε : ℝ, |ε| ≤ (2 * M)⁻¹ → ε * dG_k_i T c β a q i φ ≤ C * ε ^ 2 := by
    intro ε hε_abs
    have h1ε : ∀ ui : Fin (kU i), 0 ≤ 1 + ε * φ ui := fun ui => by
      have h1 : |ε * φ ui| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |ε| * |φ ui| ≤ (2 * M)⁻¹ * M := mul_le_mul hε_abs (hφ_le ui) (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      linarith [(abs_le.mp h1).1]
    rcases G_k_perturb_i T hT c β a q hq i φ hφ_zero ε h1ε with ⟨hpmfε, hGε⟩
    have hle := hmax _ hpmfε
    have h1Y : ∀ j y, 0 ≤ 1 + ε * condPhiYk T q i φ j y := fun j y => by
      by_cases h0 : margYk T q j y = 0
      · simp [condPhiYk, h0]
      · have hpos := lt_of_le_of_ne (margYk_nonneg hT hq j y) (Ne.symm h0)
        have hnn := margYk_nonneg hT hpmfε j y; rw [margYk_perturb_i T hT q hq i φ ε j y] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos
    have h1UY : ∀ j uy, 0 ≤ 1 + ε * condPhiUYk T q i φ j uy := fun j uy => by
      by_cases h0 : margUYk T q j uy = 0
      · simp [condPhiUYk, h0]
      · have hpos := lt_of_le_of_ne (margUYk_nonneg hT hq j uy) (Ne.symm h0)
        have hnn := margUYk_nonneg hT hpmfε j uy; rw [margUYk_perturb_i T hT q hq i φ ε j uy] at hnn
        exact nonneg_of_mul_nonneg_right hnn hpos
    have hrU_nn : 0 ≤ ∑ ui : Fin (kU i), margUk q i ui * rFun (ε * φ ui) :=
      Finset.sum_nonneg fun ui _ => mul_nonneg (margUk_nonneg hq i ui) (rFun_nonneg (by linarith [h1ε ui]))
    have hrUY_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, β j * ∑ uy : Fin (kU j) × Fin (kY j),
        margUYk T q j uy * rFun (ε * condPhiUYk T q i φ j uy) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by linarith [hβ j])
        (Finset.sum_nonneg fun uy _ => mul_nonneg (margUYk_nonneg hT hq j uy) (rFun_nonneg (by linarith [h1UY j uy])))
    have hY_bd : ∑ j : Fin k, c j * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y) ≤
        ε ^ 2 * ∑ j : Fin k, |c j| * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hDY_nn : 0 ≤ ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y) :=
        Finset.sum_nonneg fun y _ => mul_nonneg (margYk_nonneg hT hq j y) (rFun_nonneg (by linarith [h1Y j y]))
      have hDY_le : ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i φ j y) ≤
          ε ^ 2 * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
        have hsq := mul_le_mul_of_nonneg_left
          (rFun_le_sq (t := ε * condPhiYk T q i φ j y) (by linarith [h1Y j y])) (margYk_nonneg hT hq j y)
        calc margYk T q j y * rFun (ε * condPhiYk T q i φ j y)
            ≤ margYk T q j y * (ε * condPhiYk T q i φ j y) ^ 2 := hsq
          _ = ε ^ 2 * (margYk T q j y * (condPhiYk T q i φ j y) ^ 2) := by ring
      have h1 := (mul_le_mul_of_nonneg_right (le_abs_self (c j)) hDY_nn).trans
        (mul_le_mul_of_nonneg_left hDY_le (abs_nonneg (c j)))
      linarith [show |c j| * (ε ^ 2 * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2) =
        ε ^ 2 * (|c j| * ∑ y : Fin (kY j), margYk T q j y * (condPhiYk T q i φ j y) ^ 2) by ring]
    nlinarith [hGε, hle, mul_nonneg (sub_nonneg.mpr (hβ i)) hrU_nn, hrUY_nn, sq_nonneg ε]
  by_contra hne
  let d := dG_k_i T c β a q i φ
  have hd_pos : 0 < |d| := abs_pos.mpr hne
  let δ : ℝ := min (2 * M)⁻¹ (|d| / (2 * C))
  have hδ_pos : 0 < δ := lt_min (inv_pos.mpr (by linarith)) (div_pos hd_pos (by linarith))
  have hδ_le1 : δ ≤ (2 * M)⁻¹ := min_le_left _ _
  have hδ_le2 : δ ≤ |d| / (2 * C) := min_le_right _ _
  rcases lt_or_gt_of_ne hne with hd_neg | hd_pos'
  · have hε := hbound (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le1)
    have h1 : (-δ) * d = δ * |d| := by rw [abs_of_neg hd_neg]; ring
    have h2 : C * (-δ) ^ 2 = C * δ ^ 2 := by ring
    rw [h1, h2] at hε
    have h3 : C * δ ≤ |d| / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt hC_pos)
      have hrhs : C * (|d| / (2 * C)) = |d| / 2 := by field_simp [ne_of_gt hC_pos]
      linarith
    nlinarith
  · have hε := hbound δ (by rw [abs_of_pos hδ_pos]; exact hδ_le1)
    have h1 : δ * d = δ * |d| := by rw [abs_of_pos hd_pos']
    rw [h1] at hε
    have h3 : C * δ ≤ |d| / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt hC_pos)
      have hrhs : C * (|d| / (2 * C)) = |d| / 2 := by field_simp [ne_of_gt hC_pos]
      linarith
    nlinarith

/-- Mutual information identity for `(U_j, Y_j)` in `G_k`. -/
lemma mi_UYk_eq_kl {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q) (j : Fin k) :
    entN (margUk q j) + entN (margYk T q j) - entN (margUYk T q j) =
      ∑ uj : Fin (kU j), ∑ y : Fin (kY j),
        margUYk T q j (uj, y) * Real.log (margUYk T q j (uj, y) / (margUk q j uj * margYk T q j y)) := by
  have hsplit : ∀ uj y,
      margUYk T q j (uj, y) * Real.log (margUYk T q j (uj, y) / (margUk q j uj * margYk T q j y)) =
      -Real.negMulLog (margUYk T q j (uj, y)) - margUYk T q j (uj, y) * Real.log (margUk q j uj) -
        margUYk T q j (uj, y) * Real.log (margYk T q j y) := by
    intro uj y
    rcases eq_or_lt_of_le (margUYk_nonneg hT hq j (uj, y)) with h0 | hpos
    · rw [← h0]; simp [Real.negMulLog]
    · have hUpos : 0 < margUk q j uj := by
        rw [← sum_margUYk_y hT q j uj]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => margUYk_nonneg hT hq j (uj, y')) (Finset.mem_univ y))
      have hYpos : 0 < margYk T q j y := by
        rw [← sum_margUYk_u T q j y]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun u' _ => margUYk_nonneg hT hq j (u', y)) (Finset.mem_univ uj))
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (mul_pos hUpos hYpos)),
        Real.log_mul (ne_of_gt hUpos) (ne_of_gt hYpos)]
      simp only [Real.negMulLog]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ uj : Fin (kU j), ∑ y : Fin (kY j), -Real.negMulLog (margUYk T q j (uj, y)) = -entN (margUYk T q j) := by
    simp [entN, Fintype.sum_prod_type, Finset.sum_neg_distrib]
  have h2 : ∑ uj : Fin (kU j), ∑ y : Fin (kY j), margUYk T q j (uj, y) * Real.log (margUk q j uj) = -entN (margUk q j) := by
    simp only [← Finset.sum_mul, sum_margUYk_y hT q j, entN, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
  have h3 : ∑ uj : Fin (kU j), ∑ y : Fin (kY j), margUYk T q j (uj, y) * Real.log (margYk T q j y) = -entN (margYk T q j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_margUYk_u T q j, entN, Real.negMulLog, Finset.sum_neg_distrib, neg_mul, neg_neg]
  rw [h1, h2, h3]; ring

/-- Two-point convexity of `G_k` along mixtures preserving `margUall`. -/
lemma G_k_convex_fixed_Uall {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (q1 q2 : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq1 : IsPmf q1) (hq2 : IsPmf q2)
    (hU : margUall q1 = margUall q2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G_k T c β a (fun z => t * q1 z + (1 - t) * q2 z) ≤
      t * G_k T c β a q1 + (1 - t) * G_k T c β a q2 := by
  let qt : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z => t * q1 z + (1 - t) * q2 z
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hqt : IsPmf qt := by
    refine ⟨fun z => add_nonneg (mul_nonneg ht0 (hq1.1 z)) (mul_nonneg h1t (hq2.1 z)), ?_⟩
    simp only [qt, Finset.sum_add_distrib, ← Finset.mul_sum, hq1.2, hq2.2]; ring
  have hmUall : margUall qt = margUall q1 := by
    ext u; simp only [margUall, qt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h := congr_fun hU u; simp only [margUall] at h; rw [← h]; ring
  have hmUk2 : ∀ j, margUk q2 j = margUk q1 j := fun j => by
    ext uj; simp only [margUk, hU]
  have hmUkt : ∀ j, margUk qt j = margUk q1 j := fun j => by
    ext uj; simp only [margUk, hmUall]
  have hmX : ∀ x, margXk qt x = t * margXk q1 x + (1 - t) * margXk q2 x := fun x => by
    simp only [margXk, qt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmY : ∀ j y, margYk T qt j y = t * margYk T q1 j y + (1 - t) * margYk T q2 j y := fun j y => by
    simp only [margYk, hmX, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hmUY : ∀ j uy, margUYk T qt j uy = t * margUYk T q1 j uy + (1 - t) * margUYk T q2 j uy := fun j uy => by
    simp only [margUYk, qt, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    · ring
  have hterm : ∀ j : Fin k,
      c j * entN (margYk T qt j) - β j * entN (margUYk T qt j) ≤
      t * (c j * entN (margYk T q1 j) - β j * entN (margUYk T q1 j)) +
      (1 - t) * (c j * entN (margYk T q2 j) - β j * entN (margUYk T q2 j)) := by
    intro j
    have hHY : t * entN (margYk T q1 j) + (1 - t) * entN (margYk T q2 j) ≤ entN (margYk T qt j) := by
      have h := entN_convex_comb_ge (margYk T q1 j) (margYk T q2 j) t ht0 ht1
        (margYk_nonneg hT hq1 j) (margYk_nonneg hT hq2 j)
      simpa only [show (fun y => t * margYk T q1 j y + (1 - t) * margYk T q2 j y) = margYk T qt j from
        funext (fun y => (hmY j y).symm)] using h
    have hIUY : entN (margUk qt j) + entN (margYk T qt j) - entN (margUYk T qt j) ≤
        t * (entN (margUk q1 j) + entN (margYk T q1 j) - entN (margUYk T q1 j)) +
        (1 - t) * (entN (margUk q2 j) + entN (margYk T q2 j) - entN (margUYk T q2 j)) := by
      rw [mi_UYk_eq_kl T hT qt hqt j, mi_UYk_eq_kl T hT q1 hq1 j, mi_UYk_eq_kl T hT q2 hq2 j]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun uj _ => Finset.sum_le_sum fun y _ => ?_
      have h0_imp : ∀ q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ, IsPmf q →
          margUk q j uj * margYk T q j y = 0 → margUYk T q j (uj, y) = 0 := by
        intro q hq hmul0
        rcases mul_eq_zero.mp hmul0 with hU0 | hY0
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => margUYk_nonneg hT hq j (uj, y')).mp
            ((sum_margUYk_y hT q j uj).trans hU0) y (Finset.mem_univ y)
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ => margUYk_nonneg hT hq j (u', y)).mp
            ((sum_margUYk_u T q j y).trans hY0) uj (Finset.mem_univ uj)
      have hbt : t * (margUk q1 j uj * margYk T q1 j y) + (1 - t) * (margUk q2 j uj * margYk T q2 j y) =
          margUk qt j uj * margYk T qt j y := by rw [hmUkt j, hmUk2 j, hmY j]; ring
      have hkl := kl_term_convex (margUYk T q1 j (uj, y)) (margUYk T q2 j (uj, y))
        (margUk q1 j uj * margYk T q1 j y) (margUk q2 j uj * margYk T q2 j y) t
        (margUYk_nonneg hT hq1 j _) (margUYk_nonneg hT hq2 j _)
        (mul_nonneg (margUk_nonneg hq1 j uj) (margYk_nonneg hT hq1 j y))
        (mul_nonneg (margUk_nonneg hq2 j uj) (margYk_nonneg hT hq2 j y))
        (h0_imp q1 hq1) (h0_imp q2 hq2) ht0 ht1
      rw [← hmUY j (uj, y), hbt] at hkl; exact hkl
    rw [hmUkt j, hmUk2 j] at hIUY
    have h1 := mul_le_mul_of_nonneg_left hHY (sub_nonneg.mpr (hbc j))
    have h2 := mul_le_mul_of_nonneg_left hIUY (hβ j)
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hlin : ∑ x : Fin m, margXk qt x * a x =
      t * (∑ x : Fin m, margXk q1 x * a x) + (1 - t) * (∑ x : Fin m, margXk q2 x * a x) := by
    simp only [hmX, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  change G_k T c β a qt ≤ t * G_k T c β a q1 + (1 - t) * G_k T c β a q2
  simp only [G_k, hmUall, hU, hlin]
  linarith

lemma G_k_convex_sum_fixed_Uall {ι : Type*} [DecidableEq ι] {k m : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (baseU : (∀ l : Fin k, Fin (kU l)) → ℝ)
    (s : Finset ι) (w : ι → ℝ) (qs : ι → ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hqs_pmf : ∀ i ∈ s, IsPmf (qs i)) (hqs_u : ∀ i ∈ s, margUall (qs i) = baseU) :
    G_k T c β a (fun z => ∑ i ∈ s, w i * qs i z) ≤ ∑ i ∈ s, w i * G_k T c β a (qs i) := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw_sum
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hw_sum
    have hwj_nn : 0 ≤ w j := hw_nn j (Finset.mem_insert_self j s)
    have hws_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw_nn i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le (Finset.sum_nonneg hws_nn) with h0 | hpos
    · have hwj1 : w j = 1 := by linarith
      have hwi0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hws_nn).mp h0.symm
      have hfn : (fun z => ∑ i ∈ insert j s, w i * qs i z) = qs j := by
        ext z; rw [Finset.sum_insert hj, hwj1, one_mul, Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul], add_zero]
      rw [hfn, Finset.sum_insert hj, hwj1, one_mul, Finset.sum_eq_zero fun i hi => by rw [hwi0 i hi, zero_mul], add_zero]
    · let S : ℝ := ∑ i ∈ s, w i
      let w' : ι → ℝ := fun i => w i / S
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi => div_nonneg (hws_nn i hi) (le_of_lt hpos)
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by simp only [w', ← Finset.sum_div]; exact div_self (ne_of_gt hpos)
      let q_rest : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z => ∑ i ∈ s, w' i * qs i z
      have hq_rest_pmf : IsPmf q_rest := by
        refine ⟨fun z => Finset.sum_nonneg fun i hi => mul_nonneg (hw'_nn i hi) ((hqs_pmf i (Finset.mem_insert_of_mem hi)).1 z), ?_⟩
        simp only [q_rest]; rw [Finset.sum_comm]
        have h1 : ∀ i ∈ s, ∑ z, w' i * qs i z = w' i := fun i hi => by
          rw [← Finset.mul_sum, (hqs_pmf i (Finset.mem_insert_of_mem hi)).2, mul_one]
        rw [Finset.sum_congr rfl h1, hw'_sum]
      have hq_rest_u : margUall q_rest = baseU := by
        ext u; simp only [margUall, q_rest]; rw [Finset.sum_comm]
        have h1 : ∀ i ∈ s, ∑ x : Fin m, w' i * qs i (u, x) = w' i * baseU u := fun i hi => by
          rw [← Finset.mul_sum]; have hu := congr_fun (hqs_u i (Finset.mem_insert_of_mem hi)) u
          simp only [margUall] at hu; rw [hu]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hw'_sum, one_mul]
      have h1wj : 1 - w j = S := by linarith
      have hcomb : (fun z => ∑ i ∈ insert j s, w i * qs i z) = (fun z => w j * qs j z + (1 - w j) * q_rest z) := by
        ext z; rw [Finset.sum_insert hj, h1wj]; congr 1; simp only [q_rest, Finset.mul_sum, w']
        refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [hcomb]
      have hstep := G_k_convex_fixed_Uall T hT c β hβ hbc a (qs j) q_rest
        (hqs_pmf j (Finset.mem_insert_self j s)) hq_rest_pmf
        ((hqs_u j (Finset.mem_insert_self j s)).trans hq_rest_u.symm) (w j) hwj_nn (by linarith)
      have hih := ih w' hw'_nn hw'_sum (fun i hi => hqs_pmf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hqs_u i (Finset.mem_insert_of_mem hi))
      have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt hpos)
      have hrhs : S * (∑ i ∈ s, w' i * G_k T c β a (qs i)) = ∑ i ∈ s, w i * G_k T c β a (qs i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
          dsimp [w']; rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hpos)]
      rw [hrhs] at hmul; rw [Finset.sum_insert hj]; rw [h1wj] at hstep
      change G_k T c β a (fun z => w j * qs j z + (1 - w j) * q_rest z) ≤ _
      rw [h1wj]; linarith [hstep, hmul]

lemma G_k_deterministic_reduction {k m : ℕ} (hm : 0 < m) {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (hq : IsPmf q) :
    ∃ f : (∀ l : Fin k, Fin (kU l)) → Fin m,
      let q' : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z => if z.2 = f z.1 then margUall q z.1 else 0
      IsPmf q' ∧ G_k T c β a q ≤ G_k T c β a q' := by
  let x_def : Fin m := ⟨0, hm⟩
  have hstep_one : ∀ (q1 : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ), IsPmf q1 →
      ∀ u0 : (∀ l : Fin k, Fin (kU l)),
      ∃ x0 : Fin m,
        let q2 : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z =>
          if z.1 = u0 then (if z.2 = x0 then margUall q1 u0 else 0) else q1 z
        IsPmf q2 ∧ margUall q2 = margUall q1 ∧ G_k T c β a q1 ≤ G_k T c β a q2 := by
    intro q1 hq1 u0
    let rep : Fin m → (((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) := fun x0 z =>
      if z.1 = u0 then (if z.2 = x0 then margUall q1 u0 else 0) else q1 z
    have hrep_u : ∀ x0, margUall (rep x0) = margUall q1 := fun x0 => by
      ext u; by_cases h : u = u0 <;> simp [margUall, rep, h]
    have hrep_pmf : ∀ x0, IsPmf (rep x0) := fun x0 => by
      refine ⟨fun z => by dsimp [rep]; split_ifs <;> [exact margUall_nonneg hq1 u0; exact le_refl 0; exact hq1.1 z], ?_⟩
      have hsum : ∀ p : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ, ∑ z, p z = ∑ u, margUall p u := fun p => by
        simp only [margUall, Fintype.sum_prod_type]
      rw [hsum (rep x0), hrep_u x0, ← hsum q1, hq1.2]
    rcases eq_or_lt_of_le (margUall_nonneg hq1 u0) with hm0 | hmpos
    · refine ⟨x_def, hrep_pmf x_def, hrep_u x_def, ?_⟩
      have hq_eq : rep x_def = q1 := by
        ext ⟨u, x⟩; dsimp [rep]; split_ifs with h1 h2
        · subst h1; have hx0 : q1 (u, x) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq1.1 (u, x')).mp hm0.symm x (Finset.mem_univ x)
          rw [← hm0, hx0]
        · subst h1; exact ((Finset.sum_eq_zero_iff_of_nonneg fun x' _ => hq1.1 (u, x')).mp hm0.symm x (Finset.mem_univ x)).symm
        · rfl
      change G_k T c β a q1 ≤ G_k T c β a (rep x_def); rw [hq_eq]
    · let w : Fin m → ℝ := fun x => q1 (u0, x) / margUall q1 u0
      have hw_nn : ∀ x ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w x := fun x _ => div_nonneg (hq1.1 (u0, x)) (le_of_lt hmpos)
      have hw_sum : ∑ x : Fin m, w x = 1 := by simp only [w, ← Finset.sum_div]; exact div_self (ne_of_gt hmpos)
      have hcomb : q1 = fun z => ∑ x : Fin m, w x * rep x z := by
        ext ⟨u, x⟩; by_cases h : u = u0
        · subst h; simp only [rep, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, w]
          exact (div_mul_cancel₀ (q1 (u, x)) (ne_of_gt hmpos)).symm
        · simp only [rep, h, ↓reduceIte, ← Finset.sum_mul, hw_sum, one_mul]
      have hconv := G_k_convex_sum_fixed_Uall T hT c β hβ hbc a (margUall q1) Finset.univ w rep
        hw_nn hw_sum (fun x _ => hrep_pmf x) (fun x _ => hrep_u x)
      rw [← hcomb] at hconv
      rcases Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun x => G_k T c β a (rep x))
        ⟨x_def, Finset.mem_univ x_def⟩ with ⟨x0, _, hx0⟩
      refine ⟨x0, hrep_pmf x0, hrep_u x0, ?_⟩
      have hbound : ∑ x : Fin m, w x * G_k T c β a (rep x) ≤ (∑ x : Fin m, w x) * G_k T c β a (rep x0) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx0 x (Finset.mem_univ x)) (hw_nn x (Finset.mem_univ x))
      rw [hw_sum, one_mul] at hbound; exact hconv.trans hbound
  suffices h : ∀ S : Finset (∀ l : Fin k, Fin (kU l)),
      ∃ (q' : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ) (f : (∀ l : Fin k, Fin (kU l)) → Fin m),
        IsPmf q' ∧ margUall q' = margUall q ∧ G_k T c β a q ≤ G_k T c β a q' ∧
        ∀ u ∈ S, ∀ x, q' (u, x) = if x = f u then margUall q u else 0 by
    rcases h Finset.univ with ⟨q', f, hq', _, hle, hdet⟩
    have hq'_eq : q' = fun z => if z.2 = f z.1 then margUall q z.1 else 0 := by
      ext ⟨u, x⟩; exact hdet u (Finset.mem_univ u) x
    refine ⟨f, ?_, ?_⟩
    · simpa only [← hq'_eq] using hq'
    · simpa only [← hq'_eq] using hle
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨q, fun _ => x_def, hq, rfl, le_refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert u0 S hnot ih =>
    rcases ih with ⟨q1, f1, hq1, hm1, hle1, hdet1⟩
    rcases hstep_one q1 hq1 u0 with ⟨x0, hq2, hm2, hle2⟩
    let q2 : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z =>
      if z.1 = u0 then (if z.2 = x0 then margUall q1 u0 else 0) else q1 z
    let f2 : (∀ l : Fin k, Fin (kU l)) → Fin m := fun u => if u = u0 then x0 else f1 u
    refine ⟨q2, f2, hq2, hm2.trans hm1, hle1.trans hle2, ?_⟩
    intro u hu x
    rcases Finset.mem_insert.mp hu with rfl | hS
    · simp [q2, f2, hm1]
    · have hne : u ≠ u0 := fun h => hnot (h ▸ hS)
      simp only [q2, f2, hne, ↓reduceIte]; exact hdet1 u hS x

/-- **Theorem 3 (`G_k_subset_cardinality_reduction`)**: General `k`-receiver weighted-average
coupling and common-observable dimension bound.
For arbitrary `k`, `m ≥ 1`, row-stochastic channels `T j`, weights `β j ≥ 1`, `c j ≤ β j`, and
shaping `a : Fin m → ℝ`, there exists a deterministic global maximizer `X = f(U_1, ..., U_k)` of
`G_k` whose auxiliary cardinalities `kU' : Fin k → ℕ` simultaneously satisfy:
1. `1 ≤ kU' i ≤ receiverRank (T i)` for every `i : Fin k`, and
2. `∑ i ∈ S, kU' i ≤ (∑ i ∈ S, receiverRank (T i)) - commonObsDim T S` for EVERY subset
   `S : Finset (Fin k)` satisfying `∀ i ∈ S, c i < β i` and `1 ≤ ∑ i ∈ S, (β i - c i)`. -/
theorem G_k_subset_cardinality_reduction {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ) :
    ∃ (kU' : Fin k → ℕ) (f : (∀ l : Fin k, Fin (kU' l)) → Fin m)
      (q' : ((∀ l : Fin k, Fin (kU' l)) × Fin m) → ℝ),
      (∀ i : Fin k, 1 ≤ kU' i ∧ kU' i ≤ receiverRank (T i)) ∧
      (∀ S : Finset (Fin k), 1 ≤ ∑ i ∈ S, (β i - c i) →
        ∑ i ∈ S, kU' i ≤ (∑ i ∈ S, receiverRank (T i)) - commonObsDim T S) ∧
      IsPmf q' ∧
      (∀ u x, q' (u, x) = if x = f u then margUall q' u else 0) ∧
      ∀ (kU : Fin k → ℕ) (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ), IsPmf q →
        G_k T c β a q ≤ G_k T c β a q' := by
  classical
  -- Step 1: Global maximum M on `((Fin k → Fin m) × Fin m) → ℝ`
  let x0 : Fin m := ⟨0, hm⟩
  have hne : ({q : ((Fin k → Fin m) × Fin m) → ℝ | IsPmf q}).Nonempty := by
    refine ⟨fun z => if z = (fun _ => x0, x0) then 1 else 0, ?_, ?_⟩
    · intro z; dsimp; split_ifs <;> norm_num
    · simp
  rcases isCompact_isPmf.exists_isMaxOn hne (continuous_G_k T c β a).continuousOn with ⟨q0, hq0_pmf, hq0_max⟩
  let M : ℝ := G_k T c β a q0
  have hglobal : ∀ (kU : Fin k → ℕ) (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ), IsPmf q →
      G_k T c β a q ≤ M := by
    intro kU q hq
    rcases G_k_reduce_all_le_m T hT c β hβ hbc a q hq with ⟨kU1, q1, hkU1, hq1, hle1⟩
    rcases padToMk_preserves hkU1 T c β a q1 hq1 with ⟨hq1p, heq1p⟩
    exact hle1.trans (heq1p.symm.le.trans (hq0_max hq1p))
  -- Step 2: Minimize total auxiliary cardinality `∑ i : Fin k, kU i` among global maximizers!
  let P : ℕ → Prop := fun s =>
    ∃ (kU : Fin k → ℕ) (q : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ),
      (∑ i : Fin k, kU i) = s ∧ IsPmf q ∧ G_k T c β a q = M
  have hPkm : P (∑ _i : Fin k, m) := ⟨fun _ => m, q0, rfl, hq0_pmf, rfl⟩
  let s0 : ℕ := Nat.find ⟨∑ _i : Fin k, m, hPkm⟩
  have hs0 : P s0 := Nat.find_spec ⟨∑ _i : Fin k, m, hPkm⟩
  have hs0_min : ∀ s < s0, ¬ P s := fun s hs => Nat.find_min ⟨∑ _i : Fin k, m, hPkm⟩ hs
  rcases hs0 with ⟨kU, q, hsum_s0, hq_pmf, hq_eqM⟩
  have hkU_pos : ∀ i : Fin k, 1 ≤ kU i := by
    intro i; by_contra h; have h0 : kU i = 0 := by omega
    have hEmp : IsEmpty (∀ l : Fin k, Fin (kU l)) := ⟨fun u => by have := (u i).isLt; omega⟩
    have hsum0 := hq_pmf.2; simp at hsum0
  have hUk_pos : ∀ (i : Fin k) (ui : Fin (kU i)), 0 < margUk q i ui := by
    intro i ui
    rcases eq_or_lt_of_le (margUk_nonneg hq_pmf i ui) with h0 | hpos
    · obtain ⟨n, hki⟩ : ∃ n, kU i = n + 1 := ⟨kU i - 1, by have := hkU_pos i; omega⟩
      let u0 : Fin (n + 1) := cast (by rw [hki]) ui
      have h0' : margUk q i (cast (by rw [hki]) u0) = 0 := by simpa [u0] using h0.symm
      rcases dropUk_preserves T c β a q hq_pmf i hki u0 h0' with ⟨hq', heq'⟩
      have hsum_lt : (∑ l : Fin k, Function.update kU i n l) < s0 := by
        rw [← hsum_s0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ l ∈ Finset.univ.erase i, Function.update kU i n l =
            ∑ l ∈ Finset.univ.erase i, kU l :=
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
        rw [Function.update_self, hrest]; omega
      exact absurd ⟨Function.update kU i n, dropUk i hki u0 q, rfl, hq', heq'.trans hq_eqM⟩
        (hs0_min _ hsum_lt)
    · exact hpos
  -- Step 3: Individual receiver-rank bounds `kU i ≤ receiverRank (T i)`
  have hkU_le_r : ∀ i : Fin k, kU i ≤ receiverRank (T i) := by
    intro i; by_contra hgt
    rcases G_k_reduce_i_le_receiverRank T hT c β hβ hbc a i (kU i) kU rfl q hq_pmf with
      ⟨n', q1, hn', hq1, hG1⟩
    have hGeq : G_k T c β a q1 = M := le_antisymm (hglobal _ q1 hq1) (hq_eqM.symm.le.trans hG1)
    have hsum_lt : (∑ l : Fin k, Function.update kU i n' l) < s0 := by
      rw [← hsum_s0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ l ∈ Finset.univ.erase i, Function.update kU i n' l =
          ∑ l ∈ Finset.univ.erase i, kU l :=
        Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
      rw [Function.update_self, hrest]; omega
    exact hs0_min _ hsum_lt ⟨Function.update kU i n', q1, rfl, hq1, hGeq⟩
  -- Step 4: Subset-coupled common-observable bound for EVERY admissible `S : Finset (Fin k)`!
  have hsubset_bd : ∀ S : Finset (Fin k), (∀ i ∈ S, c i < β i) → 1 ≤ ∑ i ∈ S, (β i - c i) →
      ∑ i ∈ S, kU i ≤ (∑ i ∈ S, receiverRank (T i)) - commonObsDim T S := by
    intro S hS_strict hS_add
    by_contra hgt
    let B : ℝ := ∑ i ∈ S, (β i - c i)
    have hB_ge1 : 1 ≤ B := hS_add
    have hB_pos : 0 < B := by linarith
    let w : Fin k → ℝ := fun i => (β i - c i) / B
    have hw_pos : ∀ i ∈ S, 0 < w i := fun i hi => div_pos (sub_pos.mpr (hS_strict i hi)) hB_pos
    have hw_le_b : ∀ i ∈ S, w i ≤ β i - c i := fun i hi => by
      dsimp [w]; exact div_le_self (le_of_lt (sub_pos.mpr (hS_strict i hi))) hB_ge1
    have hw_sum : ∑ i ∈ S, w i = 1 := by simp only [w, ← Finset.sum_div]; exact div_self (ne_of_gt hB_pos)
    -- Zero-mean subspace `M_S = ∀ i : S, {φ_i | ∑ margUk * φ_i = 0}`
    let meanSub : ∀ i : S, Submodule ℝ (Fin (kU i.1) → ℝ) := fun i =>
      LinearMap.ker
        ({ toFun := fun φ => ∑ ui : Fin (kU i.1), margUk q i.1 ui * φ ui
           map_add' := fun a b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
           map_smul' := fun r a => by
             change ∑ ui, margUk q i.1 ui * (r * a ui) = r * ∑ ui, margUk q i.1 ui * a ui
             rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring } :
          (Fin (kU i.1) → ℝ) →ₗ[ℝ] ℝ)
    have hfin_mean : ∀ i : S, Module.finrank ℝ (meanSub i) = kU i.1 - 1 := by
      intro i
      let f : (Fin (kU i.1) → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun φ => ∑ ui : Fin (kU i.1), margUk q i.1 ui * φ ui
          map_add' := fun a b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            change ∑ ui, margUk q i.1 ui * (r * a ui) = r * ∑ ui, margUk q i.1 ui * a ui
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring }
      have hsurj : Function.Surjective f := by
        intro r
        let u0 : Fin (kU i.1) := ⟨0, hkU_pos i.1⟩
        refine ⟨fun ui => if ui = u0 then r / margUk q i.1 u0 else 0, ?_⟩
        dsimp [f]
        rw [Finset.sum_eq_single u0 (fun ui _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ u0) h)]
        simp [mul_div_cancel₀ _ (ne_of_gt (hUk_pos i.1 u0))]
      have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [Module.finrank_fin_fun] at hrn
      change Module.finrank ℝ (LinearMap.ker f) = kU i.1 - 1
      omega
    -- Map `M_S → (∀ i : S, Z_m)` composed with `weightedCouplingMap T S w`
    let toDelta : (∀ i : S, meanSub i) →ₗ[ℝ] (∀ _i : S, zeroSumSubspace m) :=
      { toFun := fun φ i => ⟨fun x => ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * (φ i).1 (u i.1), by
          change ∑ x : Fin m, ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) * (φ i).1 (u i.1) = 0
          rw [Finset.sum_comm]
          have h1 : ∀ u : (∀ l : Fin k, Fin (kU l)),
              ∑ x : Fin m, q (u, x) * (φ i).1 (u i.1) = margUall q u * (φ i).1 (u i.1) := fun u => by
            rw [← Finset.sum_mul]; rfl
          simp_rw [h1, sum_margUk_eq_margUall]
          exact (φ i).2⟩
        map_add' := fun a b => by
          ext i x; simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          ext i x
          change ∑ u, q (u, x) * (r * (a i).1 (u i.1)) = r * ∑ u, q (u, x) * (a i).1 (u i.1)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring }
    let L : (∀ i : S, meanSub i) →ₗ[ℝ] (∀ j : S, obsRange (T j.1)) :=
      (weightedCouplingMap T S w).comp toDelta
    have hfin_dom : Module.finrank ℝ (∀ i : S, meanSub i) = ∑ i ∈ S, (kU i - 1) := by
      rw [Module.finrank_pi_fintype, Finset.univ_eq_attach]
      trans ∑ i ∈ S.attach, (kU i.1 - 1)
      · exact Finset.sum_congr rfl fun i _ => hfin_mean i
      · exact Finset.sum_attach S (fun i => kU i - 1)
    have hfin_cod := finrank_weighted_coupling_le hm T hT S w hw_pos hw_sum
    have hsum_kU : (∑ i ∈ S, (kU i - 1)) + S.card = ∑ i ∈ S, kU i := by
      have h1 : ∀ i ∈ S, (kU i - 1) + 1 = kU i := fun i _ => by have := hkU_pos i; omega
      calc (∑ i ∈ S, (kU i - 1)) + S.card = ∑ i ∈ S, ((kU i - 1) + 1) := by simp [Finset.sum_add_distrib]
        _ = ∑ i ∈ S, kU i := Finset.sum_congr rfl h1
    have hsum_r : (∑ j ∈ S, (receiverRank (T j) - 1)) + S.card = ∑ j ∈ S, receiverRank (T j) := by
      have h1 : ∀ j ∈ S, (receiverRank (T j) - 1) + 1 = receiverRank (T j) := fun j _ => by
        have := finrank_obsRange hm (hT j); omega
      calc (∑ j ∈ S, (receiverRank (T j) - 1)) + S.card = ∑ j ∈ S, ((receiverRank (T j) - 1) + 1) := by
            simp [Finset.sum_add_distrib]
        _ = ∑ j ∈ S, receiverRank (T j) := Finset.sum_congr rfl h1
    have hlt : Module.finrank ℝ (LinearMap.range (weightedCouplingMap T S w)) <
        Module.finrank ℝ (∀ i : S, meanSub i) := by
      rw [hfin_dom]; omega
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hle : Module.finrank ℝ (LinearMap.range L) ≤
          Module.finrank ℝ (LinearMap.range (weightedCouplingMap T S w)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range toDelta (weightedCouplingMap T S w))
      omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨φ_vec, hφ_vec_ker, hφ_vec_ne⟩
    rw [LinearMap.mem_ker] at hφ_vec_ker
    -- Extract active coordinates `i ∈ S` with `φ_vec i ≠ 0` and step to `ε = min_{i ∈ S_+} ε_i > 0`
    let φ : ∀ i : S, Fin (kU i.1) → ℝ := fun i => (φ_vec i).1
    have hφ_zero : ∀ i : S, ∑ ui : Fin (kU i.1), margUk q i.1 ui * φ i ui = 0 := fun i => (φ_vec i).2
    have hneg_of_ne : ∀ i : S, φ i ≠ 0 → ∃ ui : Fin (kU i.1), φ i ui < 0 := by
      intro i hne; by_contra h; push Not at h
      rcases Function.ne_iff.mp hne with ⟨u1, hu1⟩
      have hsum : 0 < ∑ ui : Fin (kU i.1), margUk q i.1 ui * φ i ui :=
        lt_of_lt_of_le (mul_pos (hUk_pos i.1 u1) (lt_of_le_of_ne (h u1) (Ne.symm hu1)))
          (Finset.single_le_sum (fun ui _ => mul_nonneg (le_of_lt (hUk_pos i.1 ui)) (h ui)) (Finset.mem_univ u1))
      linarith [hφ_zero i]
    -- Collect all `(i, ui)` with `φ i ui < 0`
    let NegPairs : Finset (Σ i : S, Fin (kU i.1)) :=
      Finset.univ.filter (fun p => φ p.1 p.2 < 0)
    have hNeg_ne : NegPairs.Nonempty := by
      have hex : ∃ i : S, φ i ≠ 0 := by
        by_contra hall; push Not at hall; apply hφ_vec_ne; funext i; exact Subtype.ext (hall i)
      rcases hex with ⟨i, hi⟩
      rcases hneg_of_ne i hi with ⟨ui, hui⟩
      exact ⟨⟨i, ui⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩⟩
    rcases Finset.exists_min_image NegPairs (fun p => -(φ p.1 p.2)⁻¹) hNeg_ne with ⟨p0, hp0_mem, hp0_min⟩
    have hφ0_neg : φ p0.1 p0.2 < 0 := (Finset.mem_filter.mp hp0_mem).2
    let ε : ℝ := -(φ p0.1 p0.2)⁻¹
    have hε_pos : 0 < ε := neg_pos.mpr (inv_lt_zero.mpr hφ0_neg)
    have h1φ : ∀ (i : S) (ui : Fin (kU i.1)), 0 ≤ 1 + ε * φ i ui := fun i ui => by
      by_cases hneg : φ i ui < 0
      · have hle : ε ≤ -(φ i ui)⁻¹ := hp0_min ⟨i, ui⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
        have hmul := mul_le_mul_of_nonpos_right hle (le_of_lt hneg)
        have hrhs : -(φ i ui)⁻¹ * φ i ui = -1 := by field_simp [ne_of_lt hneg]
        linarith
      · push Not at hneg; linarith [mul_nonneg (le_of_lt hε_pos) hneg]
    -- Perturb in every coordinate `i : S` simultaneously at step `ε`
    have hpert : ∀ i : S,
        IsPmf (fun z => q z * (1 + ε * φ i (z.1 i.1))) ∧
        (∑ j : Fin k, (β j - c j) * ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) -
        (∑ y : Fin (kY i.1), margYk T q i.1 y * rFun (ε * condPhiYk T q i.1 (φ i) i.1 y)) ≤
        G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M := by
      intro i
      rcases G_k_perturb_i T hT c β a q hq_pmf i.1 (φ i) (hφ_zero i) ε (h1φ i) with ⟨hpmf_i, hG_i⟩
      have hd_i : dG_k_i T c β a q i.1 (φ i) = 0 :=
        dG_k_i_eq_zero_of_max T hT c β hβ a q hq_pmf
          (fun q' hq' => (hglobal kU q' hq').trans_eq hq_eqM.symm) i.1 (φ i) (hφ_zero i)
      have h1UY : ∀ j uy, 0 ≤ 1 + ε * condPhiUYk T q i.1 (φ i) j uy := fun j uy => by
        by_cases h0 : margUYk T q j uy = 0
        · simp [condPhiUYk, h0]
        · have hpos' := lt_of_le_of_ne (margUYk_nonneg hT hq_pmf j uy) (Ne.symm h0)
          have hnn := margUYk_nonneg hT hpmf_i j uy
          rw [margUYk_perturb_i T hT q hq_pmf i.1 (φ i) ε j uy] at hnn
          exact nonneg_of_mul_nonneg_right hnn hpos'
      have hjU := jensen_rFun_U_to_Yk T hT q hq_pmf i.1 (φ i) ε (h1φ i)
      have hjUY : ∀ j, ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) ≤
          ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i.1 (φ i) j uy) :=
        fun j => jensen_rFun_UY_to_Yk T hT q hq_pmf i.1 j (φ i) ε (h1UY j)
      have hsum_er : ∑ j ∈ Finset.univ.erase i.1, β j *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) ≤
          ∑ j ∈ Finset.univ.erase i.1, β j *
            ∑ uy : Fin (kU j) × Fin (kY j), margUYk T q j uy * rFun (ε * condPhiUYk T q i.1 (φ i) j uy) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjUY j) (by linarith [hβ j])
      have hU_mul := mul_le_mul_of_nonneg_left hjU (sub_nonneg.mpr (hβ i.1))
      have hsplit_β : ∑ j : Fin k, (β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) =
          (β i.1 - c i.1) * (∑ y : Fin (kY i.1), margYk T q i.1 y * rFun (ε * condPhiYk T q i.1 (φ i) i.1 y)) +
          ∑ j ∈ Finset.univ.erase i.1, (β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1)]
      have hsplit_c : ∑ j : Fin k, c j *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) =
          c i.1 * (∑ y : Fin (kY i.1), margYk T q i.1 y * rFun (ε * condPhiYk T q i.1 (φ i) i.1 y)) +
          ∑ j ∈ Finset.univ.erase i.1, c j *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1)]
      have hsub_er : ∑ j ∈ Finset.univ.erase i.1, (β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) =
          (∑ j ∈ Finset.univ.erase i.1, β j *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) -
          (∑ j ∈ Finset.univ.erase i.1, c j *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      refine ⟨hpmf_i, ?_⟩
      rw [hG_i, hd_i, mul_zero, add_zero, hq_eqM, hsplit_β, hsplit_c, hsub_er]
      linarith
    -- Weighted-average coupling equation gives `condPhiYk(j, j, y) = ∑ i : S, w i * condPhiYk(i, j, y)`!
    have hcouple_cond : ∀ (j : S) (y : Fin (kY j.1)),
        condPhiYk T q j.1 (φ j) j.1 y = ∑ i : S, w i.1 * condPhiYk T q i.1 (φ i) j.1 y := by
      intro j y
      by_cases h0 : margYk T q j.1 y = 0
      · simp [condPhiYk, h0]
      · simp only [condPhiYk, h0, ↓reduceIte]
        have hmul_div : ∀ i : S, w i.1 *
            ((∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j.1 x y) * φ i (u i.1)) /
              margYk T q j.1 y) =
            (w i.1 * ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j.1 x y) * φ i (u i.1)) /
              margYk T q j.1 y := fun i => (mul_div_assoc _ _ _).symm
        simp_rw [hmul_div, ← Finset.sum_div]
        congr 1
        have hker_j : (weightedCouplingMap T S w (toDelta φ_vec) j).1 y = 0 := by
          have := congrArg (fun p => (p j).1 y) hφ_vec_ker
          exact this
        have hre : ∀ i : S, receiverMap (T j.1) (toDelta φ_vec i).1 y =
            ∑ u : (∀ l : Fin k, Fin (kU l)), (∑ x : Fin m, q (u, x) * T j.1 x y) * φ i (u i.1) := fun i => by
          simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, toDelta, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by ring
        have hdiff : receiverMap (T j.1) (toDelta φ_vec j).1 y -
            ∑ i : S, w i.1 * receiverMap (T j.1) (toDelta φ_vec i).1 y = 0 := by
          have h1 : (weightedCouplingMap T S w (toDelta φ_vec) j).1 y =
              receiverMap (T j.1) (toDelta φ_vec j).1 y -
              ∑ i : S, w i.1 * receiverMap (T j.1) (toDelta φ_vec i).1 y := by
            change (obsMap (T j.1)) (toDelta φ_vec j - ∑ i : S, w i.1 • toDelta φ_vec i) y = _
            rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
          linarith
        simp_rw [hre] at hdiff
        linarith
    -- Convexity of `rFun` gives `D_{Y_j}^{(j)} ≤ ∑ i : S, w i * D_{Y_j}^{(i)}` for all `j : S`!
    have hD_nn : ∀ (i : S) (j : Fin k),
        0 ≤ ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) := by
      intro i j
      refine Finset.sum_nonneg fun y _ => mul_nonneg (margYk_nonneg hT hq_pmf j y) (rFun_nonneg ?_)
      by_cases h0 : margYk T q j y = 0
      · simp [condPhiYk, h0]
      · have hpos' := lt_of_le_of_ne (margYk_nonneg hT hq_pmf j y) (Ne.symm h0)
        have hnn := margYk_nonneg hT (hpert i).1 j y
        rw [margYk_perturb_i T hT q hq_pmf i.1 (φ i) ε j y] at hnn
        linarith [nonneg_of_mul_nonneg_right hnn hpos']
    have hconv_D : ∀ j : S,
        ∑ y : Fin (kY j.1), margYk T q j.1 y * rFun (ε * condPhiYk T q j.1 (φ j) j.1 y) ≤
        ∑ i : S, w i.1 * ∑ y : Fin (kY j.1), margYk T q j.1 y * rFun (ε * condPhiYk T q i.1 (φ i) j.1 y) := by
      intro j
      have hrhs : ∑ i : S, w i.1 * ∑ y : Fin (kY j.1), margYk T q j.1 y * rFun (ε * condPhiYk T q i.1 (φ i) j.1 y) =
          ∑ y : Fin (kY j.1), margYk T q j.1 y * ∑ i : S, w i.1 * rFun (ε * condPhiYk T q i.1 (φ i) j.1 y) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (margYk_nonneg hT hq_pmf j.1 y)
      have hw_nn' : ∀ i ∈ (Finset.univ : Finset S), 0 ≤ w i.1 := fun i _ => le_of_lt (hw_pos i.1 i.2)
      have hw_sum' : ∑ i : S, w i.1 = 1 := by rw [Finset.univ_eq_attach, Finset.sum_attach S w, hw_sum]
      have hmem : ∀ i ∈ (Finset.univ : Finset S), ε * condPhiYk T q i.1 (φ i) j.1 y ∈ Set.Ici (-1 : ℝ) := by
        intro i _; apply Set.mem_Ici.mpr
        by_cases h0 : margYk T q j.1 y = 0
        · simp [condPhiYk, h0]
        · have hpos' := lt_of_le_of_ne (margYk_nonneg hT hq_pmf j.1 y) (Ne.symm h0)
          have hnn := margYk_nonneg hT (hpert i).1 j.1 y
          rw [margYk_perturb_i T hT q hq_pmf i.1 (φ i) ε j.1 y] at hnn
          linarith [nonneg_of_mul_nonneg_right hnn hpos']
      have hj := rFun_convexOn.map_sum_le hw_nn' hw_sum' hmem
      have havg : ∑ i : S, w i.1 * (ε * condPhiYk T q i.1 (φ i) j.1 y) = ε * condPhiYk T q j.1 (φ j) j.1 y := by
        rw [hcouple_cond j y, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [smul_eq_mul, havg] using hj
    -- Combine `∑ i : S, w i * (G_k q_ε^(i) - M) ≥ 0`!
    have hsum_ge0 : 0 ≤ ∑ i : S, w i.1 * (G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M) := by
      have h1 : ∑ i : S, w i.1 * ((∑ j : Fin k, (β j - c j) *
              ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) -
            (∑ y : Fin (kY i.1), margYk T q i.1 y * rFun (ε * condPhiYk T q i.1 (φ i) i.1 y))) ≤
          ∑ i : S, w i.1 * (G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpert i).2 (le_of_lt (hw_pos i.1 i.2))
      refine le_trans ?_ h1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hswap : ∑ i : S, w i.1 * (∑ j : Fin k, (β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) =
          ∑ j : Fin k, ∑ i : S, w i.1 * ((β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) := by
        trans ∑ i : S, ∑ j : Fin k, w i.1 * ((β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y))
        · exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        · exact Finset.sum_comm
      rw [hswap]
      have hsplit : ∑ j : Fin k, ∑ i : S, w i.1 * ((β j - c j) *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) =
          (∑ j ∈ S, (β j - c j) * ∑ i : S, w i.1 *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) +
          (∑ j ∈ Finset.univ \ S, (β j - c j) * ∑ i : S, w i.1 *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) := by
        have hpull : ∀ j : Fin k, ∑ i : S, w i.1 * ((β j - c j) *
              ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y)) =
            (β j - c j) * ∑ i : S, w i.1 *
              ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) := fun j => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hpull]
        exact (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
      rw [hsplit]
      have hout_nn : 0 ≤ ∑ j ∈ Finset.univ \ S, (β j - c j) * ∑ i : S, w i.1 *
          ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hbc j))
          (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw_pos i.1 i.2)) (hD_nn i j))
      have hin_ge : ∑ j : S, w j.1 *
            ∑ y : Fin (kY j.1), margYk T q j.1 y * rFun (ε * condPhiYk T q j.1 (φ j) j.1 y) ≤
          ∑ j ∈ S, (β j - c j) * ∑ i : S, w i.1 *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y) := by
        rw [← Finset.sum_attach S (fun j => (β j - c j) * ∑ i : S, w i.1 *
            ∑ y : Fin (kY j), margYk T q j y * rFun (ε * condPhiYk T q i.1 (φ i) j y))]
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hconv_D j) (le_of_lt (sub_pos.mpr (hS_strict j.1 j.2)))
        have h2 := mul_le_mul_of_nonneg_right (hw_le_b j.1 j.2) (hD_nn j j.1)
        exact h2.trans h1
      linarith
    -- Every summand is `≤ 0` while their sum is `≥ 0`, so the hitting coordinate `p0.1` attains `M`!
    have hterm_le0 : ∀ i : S, w i.1 * (G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M) ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hw_pos i.1 i.2))
        (sub_nonpos.mpr (hglobal kU _ (hpert i).1))
    have hp0_zero : w p0.1.1 * (G_k T c β a (fun z => q z * (1 + ε * φ p0.1 (z.1 p0.1.1))) - M) = 0 := by
      have hsum0 : ∑ i : S, w i.1 * (G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M) = 0 :=
        le_antisymm (Finset.sum_nonpos fun i _ => hterm_le0 i) hsum_ge0
      have hneg0 : ∑ i : S, -(w i.1 * (G_k T c β a (fun z => q z * (1 + ε * φ i (z.1 i.1))) - M)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.mpr (hterm_le0 i)).mp hneg0 p0.1 (Finset.mem_univ _)
      linarith
    have hGp0_eqM : G_k T c β a (fun z => q z * (1 + ε * φ p0.1 (z.1 p0.1.1))) = M :=
      sub_eq_zero.mp ((mul_eq_zero.mp hp0_zero).resolve_left (ne_of_gt (hw_pos p0.1.1 p0.1.2)))
    -- Drop `p0.2` in coordinate `p0.1.1`, contradicting minimality of `s0`!
    obtain ⟨n, hki⟩ : ∃ n, kU p0.1.1 = n + 1 := ⟨kU p0.1.1 - 1, by have := hkU_pos p0.1.1; omega⟩
    let u0 : Fin (n + 1) := cast (by rw [hki]) p0.2
    have hhit : 1 + ε * φ p0.1 p0.2 = 0 := by dsimp [ε]; field_simp [ne_of_lt hφ0_neg]; ring
    have hmU0 : margUk (fun z => q z * (1 + ε * φ p0.1 (z.1 p0.1.1))) p0.1.1 (cast (by rw [hki]) u0) = 0 := by
      have hcast : cast (by rw [hki] : Fin (n + 1) = Fin (kU p0.1.1)) u0 = p0.2 := by simp [u0]
      rw [hcast]
      refine Finset.sum_eq_zero fun u _ => ?_
      split_ifs with hu
      · exact Finset.sum_eq_zero fun x _ => by simp [hu, hhit]
      · rfl
    rcases dropUk_preserves T c β a (fun z => q z * (1 + ε * φ p0.1 (z.1 p0.1.1))) (hpert p0.1).1
        p0.1.1 hki u0 hmU0 with ⟨hq', heq'⟩
    have hsum_lt : (∑ l : Fin k, Function.update kU p0.1.1 n l) < s0 := by
      rw [← hsum_s0, ← Finset.add_sum_erase _ _ (Finset.mem_univ p0.1.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p0.1.1)]
      have hrest : ∑ l ∈ Finset.univ.erase p0.1.1, Function.update kU p0.1.1 n l =
          ∑ l ∈ Finset.univ.erase p0.1.1, kU l :=
        Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _
      rw [Function.update_self, hrest]; omega
    exact hs0_min _ hsum_lt ⟨Function.update kU p0.1.1 n, dropUk p0.1.1 hki u0 _, rfl, hq', heq'.trans hGp0_eqM⟩
  -- Step 4b: Relax `∀ i ∈ S, c i < β i` to arbitrary `S` with `1 ≤ ∑ i ∈ S, (β i - c i)`!
  have hsubset_all : ∀ S : Finset (Fin k), 1 ≤ ∑ i ∈ S, (β i - c i) →
      ∑ i ∈ S, kU i ≤ (∑ i ∈ S, receiverRank (T i)) - commonObsDim T S := by
    intro S hS_add
    let Spos : Finset (Fin k) := S.filter (fun i => c i < β i)
    have hSpos_sub : Spos ⊆ S := Finset.filter_subset _ _
    have hSpos_strict : ∀ i ∈ Spos, c i < β i := fun i hi => (Finset.mem_filter.mp hi).2
    have hSpos_sum : ∑ i ∈ Spos, (β i - c i) = ∑ i ∈ S, (β i - c i) := by
      refine Finset.sum_subset hSpos_sub fun i hi hnot => ?_
      have hnotlt : ¬ c i < β i := fun hlt => hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
      have heq : c i = β i := le_antisymm (hbc i) (not_lt.mp hnotlt)
      linarith
    have hbd_pos := hsubset_bd Spos hSpos_strict (by linarith)
    have hcd_mono : commonObsDim T S ≤ commonObsDim T Spos := by
      apply Submodule.finrank_mono
      intro g hg
      dsimp [commonObsSubspace] at hg ⊢
      rw [Submodule.mem_iInf] at hg ⊢; intro i
      rw [Submodule.mem_iInf]; intro hi
      have hgi := hg i; rw [Submodule.mem_iInf] at hgi; exact hgi (hSpos_sub hi)
    have hsplit_kU : ∑ i ∈ S, kU i = ∑ i ∈ Spos, kU i + ∑ i ∈ S \ Spos, kU i := by
      rw [add_comm]; exact (Finset.sum_sdiff hSpos_sub).symm
    have hsplit_r : ∑ i ∈ S, receiverRank (T i) = ∑ i ∈ Spos, receiverRank (T i) + ∑ i ∈ S \ Spos, receiverRank (T i) := by
      rw [add_comm]; exact (Finset.sum_sdiff hSpos_sub).symm
    have hrest_le : ∑ i ∈ S \ Spos, kU i ≤ ∑ i ∈ S \ Spos, receiverRank (T i) :=
      Finset.sum_le_sum fun i _ => hkU_le_r i
    have hcd_le_r : commonObsDim T Spos ≤ ∑ i ∈ Spos, receiverRank (T i) := by
      have hSpos_ne : Spos.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hSpos_sum; linarith
      have h1 := finrank_weighted_coupling_eq hm T hT Spos (fun _ => (Spos.card : ℝ)⁻¹)
        (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hSpos_ne)))
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hSpos_ne)))])
      have h2 : ∑ j ∈ Spos, (receiverRank (T j) - 1) ≤ ∑ j ∈ Spos, receiverRank (T j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      omega
    omega
  -- Step 5: Determinism `X = f(U_1, ..., U_k)`
  rcases G_k_deterministic_reduction hm T hT c β (fun j => by linarith [hβ j]) hbc a q hq_pmf with
    ⟨f, hq'_pmf, hq'_ge⟩
  let q' : ((∀ l : Fin k, Fin (kU l)) × Fin m) → ℝ := fun z => if z.2 = f z.1 then margUall q z.1 else 0
  have hmU' : margUall q' = margUall q := by ext u; simp [margUall, q']
  refine ⟨kU, f, q', fun i => ⟨hkU_pos i, hkU_le_r i⟩, hsubset_all, hq'_pmf, ?_, ?_⟩
  · intro u x; simp [q', hmU']
  · intro kU1 q1 hq1; exact (hglobal kU1 q1 hq1).trans (hq_eqM.symm.le.trans hq'_ge)

/-! ### 14. Exact & Approximate Common-Component Decomposition (Theorem 4 + Fano Bound) -/

/-- Multiplicative scaling identity for `Real.negMulLog`. -/
lemma negMulLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · simp only [Real.negMulLog, Real.log_mul (ne_of_gt ha') (ne_of_gt hb')]
      ring

/-- Chain rule for Shannon entropy of a joint PMF: `H(A, B) = H(A) + ∑ a, p_A(a) * H(B | A = a)`. -/
lemma entN_joint_eq_add_cond {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp : IsPmf p) :
    entN p =
      entN (fun a => ∑ b, p (a, b)) +
      ∑ a : α, (∑ b, p (a, b)) * entN (fun b => if (∑ b', p (a, b')) = 0 then 0 else p (a, b) / ∑ b', p (a, b')) := by
  simp only [entN, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set pa : ℝ := ∑ b : β, p (a, b)
  have hpa_nn : 0 ≤ pa := Finset.sum_nonneg fun b _ => hp.1 (a, b)
  by_cases hpa0 : pa = 0
  · have hpb0 : ∀ b : β, p (a, b) = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hp.1 (a, b')).mp hpa0 b (Finset.mem_univ b)
    simp [hpa0, hpb0]
  · have hpa_pos : 0 < pa := lt_of_le_of_ne hpa_nn (Ne.symm hpa0)
    have hcond_sum : ∑ b : β, (p (a, b) / pa) = 1 := by
      rw [← Finset.sum_div, div_self hpa0]
    have hterm : ∀ b : β, Real.negMulLog (p (a, b)) =
        pa * Real.negMulLog (p (a, b) / pa) + (p (a, b) / pa) * Real.negMulLog pa := fun b => by
      have hmul : p (a, b) = pa * (p (a, b) / pa) := by field_simp [hpa0]
      conv_lhs => rw [hmul]
      exact negMulLog_mul hpa_nn (div_nonneg (hp.1 (a, b)) hpa_nn)
    simp_rw [hterm]
    simp only [hpa0, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcond_sum, one_mul, add_comm]

/-- Nonnegativity of `entN` for any PMF. -/
lemma entN_nonneg {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsPmf p) : 0 ≤ entN p := by
  refine Finset.sum_nonneg fun a _ => ?_
  have hle1 : p a ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)
  exact Real.negMulLog_nonneg (hp.1 a) hle1

/-- Conditional mutual information is nonnegative: `H(C) + H(A, B, C) ≤ H(A, C) + H(B, C)`. -/
lemma entN_cond_mi_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β × γ → ℝ) (hp : IsPmf p) :
    entN (fun c : γ => ∑ a : α, ∑ b : β, p (a, b, c)) + entN p ≤
      entN (fun ac : α × γ => ∑ b : β, p (ac.1, b, ac.2)) +
      entN (fun bc : β × γ => ∑ a : α, p (a, bc.1, bc.2)) := by
  let p_ab_c : γ × (α × β) → ℝ := fun z => p (z.2.1, z.2.2, z.1)
  have hp_ab_c : IsPmf p_ab_c := by
    refine ⟨fun z => hp.1 _, ?_⟩
    let e : γ × (α × β) ≃ α × β × γ :=
      { toFun := fun z => (z.2.1, z.2.2, z.1)
        invFun := fun z => (z.2.2, z.1, z.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← hp.2]; exact Equiv.sum_comp e p
  have hE_abc : entN p = entN p_ab_c := by
    let e : γ × (α × β) ≃ α × β × γ :=
      { toFun := fun z => (z.2.1, z.2.2, z.1)
        invFun := fun z => (z.2.2, z.1, z.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact (Equiv.sum_comp e (fun z => Real.negMulLog (p z))).symm
  let p_a_c : γ × α → ℝ := fun z => ∑ b : β, p (z.2, b, z.1)
  have hp_a_c : IsPmf p_a_c := by
    refine ⟨fun z => Finset.sum_nonneg fun b _ => hp.1 _, ?_⟩
    simp only [p_a_c, Fintype.sum_prod_type]
    rw [← hp.2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hE_ac : entN (fun ac : α × γ => ∑ b : β, p (ac.1, b, ac.2)) = entN p_a_c := by
    exact (Equiv.sum_comp (Equiv.prodComm γ α) (fun ac => Real.negMulLog (∑ b : β, p (ac.1, b, ac.2)))).symm
  let p_b_c : γ × β → ℝ := fun z => ∑ a : α, p (a, z.2, z.1)
  have hp_b_c : IsPmf p_b_c := by
    refine ⟨fun z => Finset.sum_nonneg fun a _ => hp.1 _, ?_⟩
    simp only [p_b_c, Fintype.sum_prod_type]
    rw [← hp.2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have : ∀ b : β, ∑ c : γ, ∑ a : α, p (a, b, c) = ∑ a : α, ∑ c : γ, p (a, b, c) := fun _ => Finset.sum_comm
    simp_rw [this]; rw [Finset.sum_comm]
  have hE_bc : entN (fun bc : β × γ => ∑ a : α, p (a, bc.1, bc.2)) = entN p_b_c := by
    exact (Equiv.sum_comp (Equiv.prodComm γ β) (fun bc => Real.negMulLog (∑ a : α, p (a, bc.1, bc.2)))).symm
  rw [hE_abc, hE_ac, hE_bc, entN_joint_eq_add_cond p_ab_c hp_ab_c,
    entN_joint_eq_add_cond p_a_c hp_a_c, entN_joint_eq_add_cond p_b_c hp_b_c]
  set pc : γ → ℝ := fun c => ∑ a : α, ∑ b : β, p (a, b, c)
  have hm1 : ∀ c : γ, ∑ ab : α × β, p_ab_c (c, ab) = pc c := fun c => by
    simp [p_ab_c, pc, Fintype.sum_prod_type]
  have hm2 : ∀ c : γ, ∑ a : α, p_a_c (c, a) = pc c := fun _ => rfl
  have hm3 : ∀ c : γ, ∑ b : β, p_b_c (c, b) = pc c := fun c => by
    simp only [p_b_c, pc]; exact Finset.sum_comm
  have hm1f : (fun c : γ => ∑ ab : α × β, p_ab_c (c, ab)) = pc := funext hm1
  have hm3f : (fun c : γ => ∑ b : β, p_b_c (c, b)) = pc := funext hm3
  simp_rw [hm1f, hm3f, hm1, hm3]
  suffices h : ∑ c : γ, pc c * entN (fun ab : α × β => if pc c = 0 then 0 else p_ab_c (c, ab) / pc c) ≤
      ∑ c : γ, pc c * entN (fun a : α => if pc c = 0 then 0 else p_a_c (c, a) / pc c) +
      ∑ c : γ, pc c * entN (fun b : β => if pc c = 0 then 0 else p_b_c (c, b) / pc c) by linarith
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← mul_add]
  have hpc_nn : 0 ≤ pc c := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hp.1 _
  by_cases hpc0 : pc c = 0
  · simp [hpc0]
  · refine mul_le_mul_of_nonneg_left ?_ hpc_nn
    let qc : α × β → ℝ := fun ab => p (ab.1, ab.2, c) / pc c
    have hqc : IsPmf qc := by
      refine ⟨fun ab => div_nonneg (hp.1 _) hpc_nn, ?_⟩
      simp only [qc, Fintype.sum_prod_type, ← Finset.sum_div]
      exact div_self hpc0
    have hle := entN_le_add_margs qc hqc
    have h1 : (fun ab : α × β => if pc c = 0 then 0 else p_ab_c (c, ab) / pc c) = qc := by
      ext ab; simp [hpc0, p_ab_c, qc]
    have h2 : (fun a : α => if pc c = 0 then 0 else p_a_c (c, a) / pc c) = (fun a => ∑ b, qc (a, b)) := by
      ext a; simp [hpc0, p_a_c, qc, Finset.sum_div]
    have h3 : (fun b : β => if pc c = 0 then 0 else p_b_c (c, b) / pc c) = (fun b => ∑ a, qc (a, b)) := by
      ext b; simp [hpc0, p_b_c, qc, Finset.sum_div]
    rw [h1, h2, h3]; exact hle

/-- Partition marginals and conditional distributions for `C = f(X)` (`f : Fin m → Fin L`). -/
def margC {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (c0 : Fin L) : ℝ :=
  ∑ x : Fin m, if f x = c0 then margXk q x else 0

noncomputable def qCond {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (c0 : Fin L)
    (z : (∀ i : Fin k, Fin (kU i)) × Fin m) : ℝ :=
  if f z.2 = c0 then (if margC f q c0 = 0 then 0 else q z / margC f q c0) else 0

def margCU {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (cu : Fin L × (∀ i : Fin k, Fin (kU i))) : ℝ :=
  ∑ x : Fin m, if f x = cu.1 then q (cu.2, x) else 0

def margCY {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) (cy : Fin L × Fin (kY j)) : ℝ :=
  ∑ x : Fin m, if f x = cy.1 then margXk q x * T j x cy.2 else 0

def margCUY {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k)
    (cuy : Fin L × Fin (kU j) × Fin (kY j)) : ℝ :=
  ∑ x : Fin m, if f x = cuy.1 then
    (∑ u : (∀ l : Fin k, Fin (kU l)), if u j = cuy.2.1 then q (u, x) * T j x cuy.2.2 else 0)
  else 0

/-- Conditional entropy `H(C | Y_j) = H(C, Y_j) - H(Y_j)` for a partition `C = f(X)`. -/
noncomputable def condEntCY {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) : ℝ :=
  entN (margCY T f q j) - entN (margYk T q j)

lemma margC_nonneg {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) (c0 : Fin L) :
    0 ≤ margC f q c0 :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact margXk_nonneg hq x; exact le_refl 0]

lemma isPmf_margC {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q) :
    IsPmf (margC f q) := by
  refine ⟨margC_nonneg f hq, ?_⟩
  simp only [margC]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin m, ∑ c0 : Fin L, (if f x = c0 then margXk q x else 0) = margXk q x := fun x => by
    rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]; simp
  simp_rw [h1]
  simp only [margXk]
  rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2

lemma isPmf_qCond {k m L : ℕ} {kU : Fin k → ℕ} (f : Fin m → Fin L)
    {q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ} (hq : IsPmf q)
    {c0 : Fin L} (hc0 : 0 < margC f q c0) :
    IsPmf (qCond f q c0) := by
  refine ⟨fun z => by
    simp only [qCond, ne_of_gt hc0, ↓reduceIte]
    split_ifs <;> [exact div_nonneg (hq.1 z) (le_of_lt hc0); exact le_refl 0], ?_⟩
  simp only [qCond, ne_of_gt hc0, ↓reduceIte, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have h1 : ∀ x : Fin m, ∑ u : (∀ i : Fin k, Fin (kU i)), (if f x = c0 then q (u, x) / margC f q c0 else 0) =
      (if f x = c0 then margXk q x else 0) / margC f q c0 := fun x => by
    split_ifs
    · rw [← Finset.sum_div]; rfl
    · simp
  simp_rw [h1, ← Finset.sum_div]
  exact div_self (ne_of_gt hc0)

/-- Core exact chain-rule identity for `G_k` under any input partition `C = f(X)`:
`G_k(q) - ∑ c, p_C(c) G_k(q | C = c) = I(C; U) - ∑ j, (β_j - c_j) I(C; Y_j) - ∑ j, β_j I(C; U_j | Y_j)`. -/
theorem G_k_chain_rule {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (a : Fin m → ℝ) (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hq : IsPmf q) :
    G_k T c β a q - ∑ c0 : Fin L, margC f q c0 * G_k T c β a (qCond f q c0) =
      (entN (margC f q) + entN (margUall q) - entN (margCU f q)) -
      (∑ j : Fin k, (β j - c j) * (entN (margC f q) + entN (margYk T q j) - entN (margCY T f q j))) -
      (∑ j : Fin k, β j * (entN (margCY T f q j) + entN (margUYk T q j) - entN (margYk T q j) -
        entN (margCUY T f q j))) := by
  have hpmf_CU : IsPmf (margCU f q) := by
    refine ⟨fun cu => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
    simp only [margCU, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have h1 : ∀ u : (∀ i : Fin k, Fin (kU i)),
        ∑ c0 : Fin L, ∑ x : Fin m, (if f x = c0 then q (u, x) else 0) = ∑ x : Fin m, q (u, x) := fun u => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
  have hpmf_CY : ∀ j, IsPmf (margCY T f q j) := fun j => by
    refine ⟨fun cy => Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact mul_nonneg (margXk_nonneg hq x) ((hT j).1 x cy.2); exact le_refl 0], ?_⟩
    simp only [margCY, Fintype.sum_prod_type]
    have h1 : ∀ c0 : Fin L, ∑ y : Fin (kY j), ∑ x : Fin m, (if f x = c0 then margXk q x * T j x y else 0) =
        margC f q c0 := fun c0 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
      · simp
    simp_rw [h1]; exact (isPmf_margC f hq).2
  have hpmf_CUY : ∀ j, IsPmf (margCUY T f q j) := fun j => by
    refine ⟨fun cuy => Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact Finset.sum_nonneg fun u _ => by
          split_ifs <;> [exact mul_nonneg (hq.1 (u, x)) ((hT j).1 x cuy.2.2); exact le_refl 0]
      · exact le_refl 0, ?_⟩
    simp only [margCUY, Fintype.sum_prod_type]
    have h1 : ∀ c0 : Fin L, ∑ uj : Fin (kU j), ∑ y : Fin (kY j), ∑ x : Fin m,
        (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
        margC f q c0 := fun c0 => by
      have hswap : ∀ uj : Fin (kU j), ∑ y : Fin (kY j), ∑ x : Fin m,
          (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
          ∑ x : Fin m, if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) else 0 else 0 := fun uj => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs
          · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
          · simp
        · simp
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      · simp
    simp_rw [h1]; exact (isPmf_margC f hq).2
  -- Chain rule for `U`, `Y_j`, `(U_j, Y_j)`
  have hU_chain : entN (margCU f q) = entN (margC f q) + ∑ c0 : Fin L, margC f q c0 * entN (margUall (qCond f q c0)) := by
    have h := entN_joint_eq_add_cond (margCU f q) hpmf_CU
    have hm : (fun c0 : Fin L => ∑ u : (∀ i : Fin k, Fin (kU i)), margCU f q (c0, u)) = margC f q := by
      ext c0; simp only [margCU, margC, margXk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hm' : ∀ c0 : Fin L, ∑ u : (∀ i : Fin k, Fin (kU i)), margCU f q (c0, u) = margC f q c0 := congr_fun hm
    simp_rw [hm, hm'] at h
    convert h using 2
    refine Finset.sum_congr rfl fun c0 _ => ?_
    congr 1; apply congrArg entN; ext u
    simp only [margUall, qCond, margCU]
    by_cases h0 : margC f q c0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hY_chain : ∀ j : Fin k, entN (margCY T f q j) =
      entN (margC f q) + ∑ c0 : Fin L, margC f q c0 * entN (margYk T (qCond f q c0) j) := fun j => by
    have h := entN_joint_eq_add_cond (margCY T f q j) (hpmf_CY j)
    have hm : (fun c0 : Fin L => ∑ y : Fin (kY j), margCY T f q j (c0, y)) = margC f q := by
      ext c0; simp only [margCY, margC]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        split_ifs
        · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
        · simp
    have hm' : ∀ c0 : Fin L, ∑ y : Fin (kY j), margCY T f q j (c0, y) = margC f q c0 := congr_fun hm
    simp_rw [hm, hm'] at h
    convert h using 2
    refine Finset.sum_congr rfl fun c0 _ => ?_
    congr 1; apply congrArg entN; ext y
    simp only [margYk, margXk, qCond, margCY]
    by_cases h0 : margC f q c0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [← Finset.sum_div, div_mul_eq_mul_div]
      · simp
  have hUY_chain : ∀ j : Fin k, entN (margCUY T f q j) =
      entN (margC f q) + ∑ c0 : Fin L, margC f q c0 * entN (margUYk T (qCond f q c0) j) := fun j => by
    have h := entN_joint_eq_add_cond (margCUY T f q j) (hpmf_CUY j)
    have hm : (fun c0 : Fin L => ∑ uy : Fin (kU j) × Fin (kY j), margCUY T f q j (c0, uy)) = margC f q := by
      ext c0; simp only [margCUY, margC, Fintype.sum_prod_type]
      have hswap : ∀ uj : Fin (kU j), ∑ y : Fin (kY j), ∑ x : Fin m,
          (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
          ∑ x : Fin m, if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) else 0 else 0 := fun uj => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs
          · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
          · simp
        · simp
      simp_rw [hswap]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      · simp
    have hm' : ∀ c0 : Fin L, ∑ uy : Fin (kU j) × Fin (kY j), margCUY T f q j (c0, uy) = margC f q c0 := congr_fun hm
    simp_rw [hm, hm'] at h
    convert h using 2
    refine Finset.sum_congr rfl fun c0 _ => ?_
    congr 1; apply congrArg entN; ext ⟨uj, y⟩
    simp only [margUYk, qCond, margCUY]
    by_cases h0 : margC f q c0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.sum_div]
      have hpull : ∀ u : (∀ l : Fin k, Fin (kU l)),
          (if u j = uj then ∑ x : Fin m, (if f x = c0 then q (u, x) / margC f q c0 else 0) * T j x y else 0) =
          ∑ x : Fin m, if u j = uj then (if f x = c0 then q (u, x) / margC f q c0 else 0) * T j x y else 0 := fun u => by
        split_ifs <;> simp
      simp_rw [hpull]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · exact div_mul_eq_mul_div _ _ _
        · simp
      · simp
  -- Linear shaping term cancels identically
  have hlin : ∑ c0 : Fin L, margC f q c0 * ∑ x : Fin m, margXk (qCond f q c0) x * a x =
      ∑ x : Fin m, margXk q x * a x := by
    have h1 : ∀ c0 : Fin L, margC f q c0 * ∑ x : Fin m, margXk (qCond f q c0) x * a x =
        ∑ x : Fin m, if f x = c0 then margXk q x * a x else 0 := fun c0 => by
      by_cases h0 : margC f q c0 = 0
      · simp only [h0, zero_mul]
        symm; refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hfx
        · have hx0 : margXk q x = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => by
              split_ifs <;> [exact margXk_nonneg hq x'; exact le_refl 0]).mp h0 x (Finset.mem_univ x)
            simpa [hfx] using this
          simp [hx0]
        · rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [margXk, qCond, h0, ↓reduceIte]
        split_ifs
        · rw [← Finset.sum_div]; field_simp [h0]
        · simp
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]; simp
  -- Combine all terms of `G_k`
  have hexpand : ∑ c0 : Fin L, margC f q c0 * G_k T c β a (qCond f q c0) =
      (∑ j : Fin k, c j * ∑ c0 : Fin L, margC f q c0 * entN (margYk T (qCond f q c0) j)) +
      (∑ c0 : Fin L, margC f q c0 * entN (margUall (qCond f q c0))) -
      (∑ j : Fin k, β j * ∑ c0 : Fin L, margC f q c0 * entN (margUYk T (qCond f q c0) j)) +
      ∑ x : Fin m, margXk q x * a x := by
    simp only [G_k, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hlin]
    congr 1; congr 1; congr 1
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c0 _ => by ring
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c0 _ => by ring
  rw [hexpand]
  simp only [G_k]
  have hsum_combine :
      (∑ j : Fin k, c j * entN (margYk T q j)) -
      (∑ j : Fin k, β j * entN (margUYk T q j)) -
      ((∑ j : Fin k, c j * ∑ c0 : Fin L, margC f q c0 * entN (margYk T (qCond f q c0) j)) -
       (∑ j : Fin k, β j * ∑ c0 : Fin L, margC f q c0 * entN (margUYk T (qCond f q c0) j))) =
      -(∑ j : Fin k, (β j - c j) * (entN (margC f q) + entN (margYk T q j) - entN (margCY T f q j))) -
      (∑ j : Fin k, β j * (entN (margCY T f q j) + entN (margUYk T q j) - entN (margYk T q j) -
        entN (margCUY T f q j))) := by
    have hpt : ∀ j : Fin k,
        c j * entN (margYk T q j) - β j * entN (margUYk T q j) -
        (c j * (∑ c0 : Fin L, margC f q c0 * entN (margYk T (qCond f q c0) j)) -
         β j * (∑ c0 : Fin L, margC f q c0 * entN (margUYk T (qCond f q c0) j))) =
        -((β j - c j) * (entN (margC f q) + entN (margYk T q j) - entN (margCY T f q j))) -
        β j * (entN (margCY T f q j) + entN (margUYk T q j) - entN (margYk T q j) -
          entN (margCUY T f q j)) := fun j => by
      have h1 := hY_chain j; have h2 := hUY_chain j; rw [h1, h2]; ring
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by linarith [hpt j]
  linarith

/-- **Approximate / Noisy Common-Component Decomposition:**
For any input partition `C = f(X)` and any subset `S` with `∑ i ∈ S, (β_i - c_i) ≥ 1`,
`G_k(q) ≤ ∑ c, p_C(c) G_k(q | C = c) + ∑ i ∈ S, (β_i - c_i) H(C | Y_i)`. -/
theorem G_k_common_component_approx {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (f : Fin m → Fin L) (S : Finset (Fin k)) (hS : 1 ≤ ∑ i ∈ S, (β i - c i))
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hq : IsPmf q) :
    G_k T c β a q ≤
      (∑ c0 : Fin L, margC f q c0 * G_k T c β a (qCond f q c0)) +
      ∑ i ∈ S, (β i - c i) * condEntCY T f q i := by
  have hcr := G_k_chain_rule T hT c β a f q hq
  -- 1. `I(C; U) ≤ H(C)` (since `H(U) ≤ H(C, U)`)
  have hIU : entN (margC f q) + entN (margUall q) - entN (margCU f q) ≤ entN (margC f q) := by
    let pUC : (∀ i : Fin k, Fin (kU i)) × Fin L → ℝ := fun uc => margCU f q (uc.2, uc.1)
    have hpUC : IsPmf pUC := by
      refine ⟨fun uc => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
      simp only [pUC, margCU, Fintype.sum_prod_type]
      have h1 : ∀ u : (∀ i : Fin k, Fin (kU i)),
          ∑ c0 : Fin L, ∑ x : Fin m, (if f x = c0 then q (u, x) else 0) = ∑ x : Fin m, q (u, x) := fun u => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
    have hle := entN_marg_fst_le pUC hpUC.1
    have hmU : (fun u => ∑ c0 : Fin L, pUC (u, c0)) = margUall q := by
      ext u; simp only [pUC, margCU, margUall]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hE : entN pUC = entN (margCU f q) :=
      Equiv.sum_comp (Equiv.prodComm (∀ i : Fin k, Fin (kU i)) (Fin L)) (fun cu => Real.negMulLog (margCU f q cu))
    rw [hmU, hE] at hle; linarith
  -- 2. `I(C; Y_j) ≥ 0` for all `j`
  have hIY_nn : ∀ j : Fin k, 0 ≤ entN (margC f q) + entN (margYk T q j) - entN (margCY T f q j) := fun j => by
    have hpCY : IsPmf (margCY T f q j) := by
      refine ⟨fun cy => Finset.sum_nonneg fun x _ => by
        split_ifs <;> [exact mul_nonneg (margXk_nonneg hq x) ((hT j).1 x cy.2); exact le_refl 0], ?_⟩
      simp only [margCY, Fintype.sum_prod_type]
      have h1 : ∀ c0 : Fin L, ∑ y : Fin (kY j), ∑ x : Fin m, (if f x = c0 then margXk q x * T j x y else 0) =
          margC f q c0 := fun c0 => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by
          split_ifs
          · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
          · simp
      simp_rw [h1]; exact (isPmf_margC f hq).2
    have hle := entN_le_add_margs (margCY T f q j) hpCY
    have hm1 : (fun c0 => ∑ y, margCY T f q j (c0, y)) = margC f q := by
      ext c0; simp only [margCY, margC]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        split_ifs
        · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
        · simp
    have hm2 : (fun y => ∑ c0, margCY T f q j (c0, y)) = margYk T q j := by
      ext y; simp only [margCY, margYk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [hm1, hm2] at hle; linarith
  -- 3. `I(C; U_j | Y_j) ≥ 0` for all `j`
  have hIcond_nn : ∀ j : Fin k, 0 ≤ entN (margCY T f q j) + entN (margUYk T q j) -
      entN (margYk T q j) - entN (margCUY T f q j) := fun j => by
    have hpCUY : IsPmf (margCUY T f q j) := by
      refine ⟨fun cuy => Finset.sum_nonneg fun x _ => by
        split_ifs
        · exact Finset.sum_nonneg fun u _ => by
            split_ifs <;> [exact mul_nonneg (hq.1 (u, x)) ((hT j).1 x cuy.2.2); exact le_refl 0]
        · exact le_refl 0, ?_⟩
      simp only [margCUY, Fintype.sum_prod_type]
      have h1 : ∀ c0 : Fin L, ∑ uj : Fin (kU j), ∑ y : Fin (kY j), ∑ x : Fin m,
          (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
          margC f q c0 := fun c0 => by
        have hswap : ∀ uj : Fin (kU j), ∑ y : Fin (kY j), ∑ x : Fin m,
            (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
            ∑ x : Fin m, if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) else 0 else 0 := fun uj => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => by
              split_ifs
              · rw [← Finset.mul_sum, (hT j).2 x, mul_one]
              · simp
          · simp
        simp_rw [hswap]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]; simp
        · simp
      simp_rw [h1]; exact (isPmf_margC f hq).2
    have hle := entN_cond_mi_nonneg (margCUY T f q j) hpCUY
    have hmY : (fun y : Fin (kY j) => ∑ c0 : Fin L, ∑ uj : Fin (kU j), margCUY T f q j (c0, uj, y)) =
        margYk T q j := by
      ext y; simp only [margCUY, margYk, margXk]
      have h1 : ∀ c0 : Fin L, ∑ uj : Fin (kU j), ∑ x : Fin m,
          (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
          ∑ x : Fin m, if f x = c0 then (∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x)) * T j x y else 0 := fun c0 => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]; simp
        · simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hmCY : (fun cy : Fin L × Fin (kY j) => ∑ uj : Fin (kU j), margCUY T f q j (cy.1, uj, cy.2)) =
        margCY T f q j := by
      ext ⟨c0, y⟩; simp only [margCUY, margCY, margXk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      · simp
    have hmUY : (fun uy : Fin (kU j) × Fin (kY j) => ∑ c0 : Fin L, margCUY T f q j (c0, uy.1, uy.2)) =
        margUYk T q j := by
      ext ⟨uj, y⟩; simp only [margCUY, margUYk]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin m, ∑ c0 : Fin L,
          (if f x = c0 then ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 else 0) =
          ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then q (u, x) * T j x y else 0 := fun x => by
        rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hmY, hmCY, hmUY] at hle; linarith
  have hsum_cond_nn : 0 ≤ ∑ j : Fin k, β j * (entN (margCY T f q j) + entN (margUYk T q j) -
      entN (margYk T q j) - entN (margCUY T f q j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hβ j) (hIcond_nn j)
  have hsum_IY_ge : ∑ i ∈ S, (β i - c i) * (entN (margC f q) + entN (margYk T q i) - entN (margCY T f q i)) ≤
      ∑ j : Fin k, (β j - c j) * (entN (margC f q) + entN (margYk T q j) - entN (margCY T f q j)) :=
    Finset.sum_le_univ_sum_of_nonneg fun j => mul_nonneg (sub_nonneg.mpr (hbc j)) (hIY_nn j)
  have hS_rewrite : ∑ i ∈ S, (β i - c i) * (entN (margC f q) + entN (margYk T q i) - entN (margCY T f q i)) =
      (∑ i ∈ S, (β i - c i)) * entN (margC f q) - ∑ i ∈ S, (β i - c i) * condEntCY T f q i := by
    simp only [condEntCY, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hHC_nn : 0 ≤ entN (margC f q) := entN_nonneg (margC f q) (isPmf_margC f hq)
  have hHC_le : entN (margC f q) ≤ (∑ i ∈ S, (β i - c i)) * entN (margC f q) := by nlinarith
  linarith

/-- Binary entropy function `h(e) = -e log e - (1 - e) log(1 - e)`. -/
noncomputable def binEnt (e : ℝ) : ℝ := Real.negMulLog e + Real.negMulLog (1 - e)

/-- **Fano's Inequality for `H(C | Y_i)`:** For `L ≥ 2` and any decoder `g : Fin (kY i) → Fin L`,
`H(C | Y_i) ≤ h(e) + e * log(L - 1)` where `e = P(g(Y_i) ≠ C)`. -/
theorem condEntCY_le_fano {k m L : ℕ} (hL : 2 ≤ L) {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (f : Fin m → Fin L) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hq : IsPmf q)
    (i : Fin k) (g : Fin (kY i) → Fin L) :
    let e : ℝ := ∑ y : Fin (kY i), ∑ c0 : Fin L, if g y = c0 then 0 else margCY T f q i (c0, y)
    condEntCY T f q i ≤ binEnt e + e * Real.log ((L - 1 : ℕ) : ℝ) := by
  intro e
  have hpCY : IsPmf (margCY T f q i) := by
    refine ⟨fun cy => Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact mul_nonneg (margXk_nonneg hq x) ((hT i).1 x cy.2); exact le_refl 0], ?_⟩
    simp only [margCY, Fintype.sum_prod_type]
    have h1 : ∀ c0 : Fin L, ∑ y : Fin (kY i), ∑ x : Fin m, (if f x = c0 then margXk q x * T i x y else 0) =
        margC f q c0 := fun c0 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        split_ifs
        · rw [← Finset.mul_sum, (hT i).2 x, mul_one]
        · simp
    simp_rw [h1]; exact (isPmf_margC f hq).2
  -- Rewrite `H(C | Y_i) = ∑ y, p_Y(y) H(C | Y_i = y)`
  let pYC : Fin (kY i) × Fin L → ℝ := fun yc => margCY T f q i (yc.2, yc.1)
  have hpYC : IsPmf pYC := by
    refine ⟨fun yc => hpCY.1 _, ?_⟩
    rw [← hpCY.2]; exact Equiv.sum_comp (Equiv.prodComm (Fin (kY i)) (Fin L)) (margCY T f q i)
  have hE_swap : entN (margCY T f q i) = entN pYC :=
    (Equiv.sum_comp (Equiv.prodComm (Fin (kY i)) (Fin L)) (fun cy => Real.negMulLog (margCY T f q i cy))).symm
  have hmY : (fun y : Fin (kY i) => ∑ c0 : Fin L, pYC (y, c0)) = margYk T q i := by
    ext y; simp only [pYC, margCY, margYk]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]; simp
  have hcond_eq : condEntCY T f q i =
      ∑ y : Fin (kY i), margYk T q i y *
        entN (fun c0 : Fin L => if margYk T q i y = 0 then 0 else margCY T f q i (c0, y) / margYk T q i y) := by
    have hmY' : ∀ y : Fin (kY i), ∑ c0 : Fin L, margCY T f q i (c0, y) = margYk T q i y := congr_fun hmY
    simp only [condEntCY, hE_swap, entN_joint_eq_add_cond pYC hpYC, pYC, hmY']
    ring
  -- Pointwise Fano for each `y`: `H(C | Y = y) ≤ binEnt(e_y) + e_y * log(L - 1)`
  let ey : Fin (kY i) → ℝ := fun y =>
    if margYk T q i y = 0 then 0 else
      (∑ c0 : Fin L, if g y = c0 then 0 else margCY T f q i (c0, y)) / margYk T q i y
  have hpt : ∀ y : Fin (kY i), margYk T q i y *
        entN (fun c0 : Fin L => if margYk T q i y = 0 then 0 else margCY T f q i (c0, y) / margYk T q i y) ≤
      margYk T q i y * (binEnt (ey y) + ey y * Real.log ((L - 1 : ℕ) : ℝ)) := by
    intro y
    by_cases hy0 : margYk T q i y = 0
    · simp [hy0]
    · have hy_pos : 0 < margYk T q i y := lt_of_le_of_ne (margYk_nonneg hT hq i y) (Ne.symm hy0)
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hy_pos)
      let pc : Fin L → ℝ := fun c0 => margCY T f q i (c0, y) / margYk T q i y
      have hpc_nn : ∀ c0, 0 ≤ pc c0 := fun c0 => div_nonneg (hpCY.1 (c0, y)) (le_of_lt hy_pos)
      have hpc_sum : ∑ c0 : Fin L, pc c0 = 1 := by
        simp only [pc, ← Finset.sum_div]
        have : ∑ c0 : Fin L, margCY T f q i (c0, y) = margYk T q i y := congr_fun hmY y
        rw [this, div_self hy0]
      have hey_eq : ey y = ∑ c0 ∈ Finset.univ.erase (g y), pc c0 := by
        simp only [ey, hy0, ↓reduceIte, pc, ← Finset.sum_div]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g y))]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun c0 hc0 => by simp [Ne.symm (Finset.mem_erase.mp hc0).1]
      have h1_sub : 1 - ey y = pc (g y) := by
        rw [hey_eq, ← hpc_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (g y))]; ring
      have hent_split : entN (fun c0 : Fin L => if margYk T q i y = 0 then 0 else margCY T f q i (c0, y) / margYk T q i y) =
          Real.negMulLog (1 - ey y) + ∑ c0 ∈ Finset.univ.erase (g y), Real.negMulLog (pc c0) := by
        simp only [entN, hy0, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (g y)), h1_sub]
      rw [hent_split, binEnt]
      suffices herr : ∑ c0 ∈ Finset.univ.erase (g y), Real.negMulLog (pc c0) ≤
          Real.negMulLog (ey y) + ey y * Real.log ((L - 1 : ℕ) : ℝ) by linarith
      have hey_nn : 0 ≤ ey y := by rw [hey_eq]; exact Finset.sum_nonneg fun c0 _ => hpc_nn c0
      by_cases hey0 : ey y = 0
      · have hpc0 : ∀ c0 ∈ Finset.univ.erase (g y), pc c0 = 0 := fun c0 hc0 =>
          (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hpc_nn c').mp (hey_eq.symm.trans hey0) c0 hc0
        have hsum0 : ∑ c0 ∈ Finset.univ.erase (g y), Real.negMulLog (pc c0) = 0 :=
          Finset.sum_eq_zero fun c0 hc0 => by simp [hpc0 c0 hc0]
        simp [hsum0, hey0]
      · have hey_pos : 0 < ey y := lt_of_le_of_ne hey_nn (Ne.symm hey0)
        have hcard : (Finset.univ.erase (g y)).card = L - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hcard_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        -- Use `log(u) ≤ u - 1` on `u = (ey y / (L - 1)) / pc c0` for each `c0 ≠ g y`
        have hterm : ∀ c0 ∈ Finset.univ.erase (g y),
            Real.negMulLog (pc c0) ≤
              pc c0 * (-Real.log (ey y) + Real.log ((L - 1 : ℕ) : ℝ)) +
              (ey y / ((L - 1 : ℕ) : ℝ) - pc c0) := fun c0 _ => by
          rcases eq_or_lt_of_le (hpc_nn c0) with h0 | hp_pos
          · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, sub_zero, zero_add]
            exact div_nonneg hey_nn (le_of_lt hcard_pos)
          · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hey_pos hcard_pos) hp_pos)
            rw [Real.log_div (ne_of_gt (div_pos hey_pos hcard_pos)) (ne_of_gt hp_pos),
              Real.log_div (ne_of_gt hey_pos) (ne_of_gt hcard_pos)] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
            have hsimp : pc c0 * (ey y / ↑(L - 1) / pc c0 - 1) = ey y / ↑(L - 1) - pc c0 := by
              field_simp [ne_of_gt hp_pos]
            rw [hsimp] at hmul
            simp only [Real.negMulLog]; linarith
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_const, hcard, nsmul_eq_mul, ← hey_eq,
          mul_div_cancel₀ _ (ne_of_gt hcard_pos), sub_self, add_zero] at hsum_le
        simp only [Real.negMulLog] at hsum_le ⊢; linarith
  -- Now average over `y` using concavity of `binEnt` (i.e., `Real.concaveOn_negMulLog`)!
  have hsum_ey : ∑ y : Fin (kY i), margYk T q i y * ey y = e := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy0 : margYk T q i y = 0
    · simp only [hy0, zero_mul]
      symm; refine Finset.sum_eq_zero fun c0 _ => ?_
      split_ifs
      · rfl
      · have hsum0 : ∑ c' : Fin L, margCY T f q i (c', y) = 0 := (congr_fun hmY y).trans hy0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => hpCY.1 (c', y)).mp hsum0 c0 (Finset.mem_univ c0)
    · simp only [ey, hy0, ↓reduceIte]; field_simp [hy0]
  have hsum_pY : ∑ y : Fin (kY i), margYk T q i y = 1 := by
    rw [← hmY]; simpa [Fintype.sum_prod_type] using hpYC.2
  have hey_mem : ∀ y ∈ (Finset.univ : Finset (Fin (kY i))), ey y ∈ Set.Ici (0 : ℝ) := fun y _ => by
    apply Set.mem_Ici.mpr; dsimp [ey]
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (Finset.sum_nonneg fun c0 _ => by split_ifs <;> [exact le_refl 0; exact hpCY.1 _])
        (margYk_nonneg hT hq i y)
  have h1ey_mem : ∀ y ∈ (Finset.univ : Finset (Fin (kY i))), (1 - ey y) ∈ Set.Ici (0 : ℝ) := fun y _ => by
    apply Set.mem_Ici.mpr; dsimp [ey]
    split_ifs with hy0
    · linarith
    · have hy_pos : 0 < margYk T q i y := lt_of_le_of_ne (margYk_nonneg hT hq i y) (Ne.symm hy0)
      have hle : ∑ c0 : Fin L, (if g y = c0 then 0 else margCY T f q i (c0, y)) ≤ margYk T q i y := by
        rw [← congr_fun hmY y]
        refine Finset.sum_le_sum fun c0 _ => by split_ifs <;> [exact hpCY.1 _; exact le_refl _]
      have : (∑ c0 : Fin L, if g y = c0 then 0 else margCY T f q i (c0, y)) / margYk T q i y ≤ 1 :=
        (div_le_one hy_pos).mpr hle
      linarith
  have hj1 := Real.concaveOn_negMulLog.le_map_sum (fun y _ => margYk_nonneg hT hq i y) hsum_pY hey_mem
  have hj2 := Real.concaveOn_negMulLog.le_map_sum (fun y _ => margYk_nonneg hT hq i y) hsum_pY h1ey_mem
  have hsum_1ey : ∑ y : Fin (kY i), margYk T q i y * (1 - ey y) = 1 - e := by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hsum_pY, hsum_ey]
  simp only [smul_eq_mul] at hj1 hj2
  rw [hsum_ey] at hj1; rw [hsum_1ey] at hj2
  have hstep := Finset.sum_le_sum (s := Finset.univ) fun y _ => hpt y
  rw [← hcond_eq] at hstep
  have hlin_sum : ∑ y : Fin (kY i), margYk T q i y * (binEnt (ey y) + ey y * Real.log ((L - 1 : ℕ) : ℝ)) =
      (∑ y : Fin (kY i), margYk T q i y * Real.negMulLog (ey y)) +
      (∑ y : Fin (kY i), margYk T q i y * Real.negMulLog (1 - ey y)) +
      e * Real.log ((L - 1 : ℕ) : ℝ) := by
    simp only [binEnt, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [← hsum_ey, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlin_sum] at hstep
  have hj12 : (∑ y : Fin (kY i), margYk T q i y * Real.negMulLog (ey y)) +
      (∑ y : Fin (kY i), margYk T q i y * Real.negMulLog (1 - ey y)) ≤ binEnt e := by
    simp only [binEnt]; linarith [hj1, hj2]
  linarith

/-- **Exact Common-Component Decomposition (`M(T) = max_c M(T^{(c)})`):**
If `C = f(X)` is deterministically recoverable from every receiver `i ∈ S` (with `∑ i ∈ S, (β_i - c_i) ≥ 1`),
then `H(C | Y_i) = 0` for all `i ∈ S`, so `G_k` attains its global supremum on a **single** component
`{x : Fin m | f x = c*}`, with deterministic `X = f_det(U_1, ..., U_k)` and simultaneous subset bounds
computed on the restricted channel `T^{(c*)}`! -/
theorem G_k_common_component_exact {k m L : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (f : Fin m → Fin L) (S : Finset (Fin k)) (hS : 1 ≤ ∑ i ∈ S, (β i - c i))
    (hrec : ∀ i ∈ S, ∀ x₁ x₂ : Fin m, ∀ y : Fin (kY i), 0 < T i x₁ y → 0 < T i x₂ y → f x₁ = f x₂) :
    ∃ (cStar : Fin L) (kU' : Fin k → ℕ) (fDet : (∀ i : Fin k, Fin (kU' i)) → Fin m)
      (q' : ((∀ i : Fin k, Fin (kU' i)) × Fin m) → ℝ),
      IsPmf q' ∧
      (∀ u x, f x ≠ cStar → q' (u, x) = 0) ∧
      (∀ u x, q' (u, x) = if x = fDet u then margUall q' u else 0) ∧
      (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
        G_k T c β a q ≤ G_k T c β a q') := by
  -- First show `condEntCY T f q i = 0` for every `i ∈ S` and every PMF `q`
  have hH0 : ∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
      ∀ i ∈ S, condEntCY T f q i = 0 := by
    intro kU q hq i hi
    simp only [condEntCY, entN, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    suffices hpt : ∀ y : Fin (kY i), ∑ c0 : Fin L, Real.negMulLog (margCY T f q i (c0, y)) =
        Real.negMulLog (margYk T q i y) by
      simp_rw [hpt]; exact sub_self _
    intro y
    by_cases hex : ∃ x0 : Fin m, 0 < T i x0 y
    · rcases hex with ⟨x0, hx0⟩
      have hzero : ∀ c0 : Fin L, c0 ≠ f x0 → margCY T f q i (c0, y) = 0 := fun c0 hc0 => by
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hfx
        · rcases eq_or_lt_of_le ((hT i).1 x y) with h0 | hpos
          · simp [← h0]
          · exact absurd (hrec i hi x x0 y hpos hx0) (by rw [hfx]; exact hc0)
        · rfl
      rw [Finset.sum_eq_single (f x0) (fun c0 _ hne => by rw [hzero c0 hne, Real.negMulLog_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hfx
      · rfl
      · rcases eq_or_lt_of_le ((hT i).1 x y) with h0 | hpos
        · simp [← h0]
        · exact absurd (hrec i hi x x0 y hpos hx0) hfx
    · push Not at hex
      have hT0 : ∀ x : Fin m, T i x y = 0 := fun x => le_antisymm (hex x) ((hT i).1 x y)
      have h1 : margYk T q i y = 0 := Finset.sum_eq_zero fun x _ => by simp [hT0 x]
      have h2 : ∀ c0 : Fin L, margCY T f q i (c0, y) = 0 := fun c0 =>
        Finset.sum_eq_zero fun x _ => by split_ifs <;> simp [hT0 x]
      simp [h1, h2]
  -- Get a global maximizer `q0` of `G_k` from `G_k_subset_cardinality_reduction`
  rcases G_k_subset_cardinality_reduction hm T hT c β hβ hbc a with
    ⟨kU0, _f0, q0, _hb0, _hs0, hq0_pmf, _hdet0, hq0_max⟩
  -- By `G_k_common_component_approx` with `condEntCY = 0`, `G_k q0 ≤ ∑ c0, p_C(c0) G_k (qCond c0)`
  have hle_avg : G_k T c β a q0 ≤ ∑ c0 : Fin L, margC f q0 c0 * G_k T c β a (qCond f q0 c0) := by
    have h := G_k_common_component_approx T hT c β (fun j => by linarith [hβ j]) hbc a f S hS q0 hq0_pmf
    have hzero : ∑ i ∈ S, (β i - c i) * condEntCY T f q0 i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hH0 kU0 q0 hq0_pmf i hi, mul_zero]
    linarith
  -- Pick a component `cStar` with `margC f q0 cStar > 0` and `G_k (qCond cStar) = G_k q0`
  have hex_c : ∃ cStar : Fin L, 0 < margC f q0 cStar ∧ G_k T c β a q0 ≤ G_k T c β a (qCond f q0 cStar) := by
    by_contra h; push Not at h
    have hlt_sum : ∑ c0 : Fin L, margC f q0 c0 * G_k T c β a (qCond f q0 c0) <
        ∑ c0 : Fin L, margC f q0 c0 * G_k T c β a q0 := by
      have hex_pos : ∃ c0 : Fin L, 0 < margC f q0 c0 := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ c0 : Fin L, margC f q0 c0 = 0 :=
          Finset.sum_eq_zero fun c0 _ => le_antisymm (h0 c0) (margC_nonneg f hq0_pmf c0)
        linarith [(isPmf_margC f hq0_pmf).2]
      rcases hex_pos with ⟨c1, hc1⟩
      exact Finset.sum_lt_sum
        (fun c0 _ => by
          rcases eq_or_lt_of_le (margC_nonneg f hq0_pmf c0) with h0 | hp
          · simp [← h0]
          · exact mul_le_mul_of_nonneg_left (le_of_lt (h c0 hp)) (le_of_lt hp))
        ⟨c1, Finset.mem_univ c1, mul_lt_mul_of_pos_left (h c1 hc1) hc1⟩
    rw [← Finset.sum_mul, (isPmf_margC f hq0_pmf).2, one_mul] at hlt_sum
    linarith
  rcases hex_c with ⟨cStar, hcStar_pos, hGcStar⟩
  let qc := qCond f q0 cStar
  have hqc_pmf : IsPmf qc := isPmf_qCond f hq0_pmf hcStar_pos
  have hqc_supp : ∀ u x, f x ≠ cStar → qc (u, x) = 0 := fun u x hne => by
    simp [qc, qCond, hne]
  -- Deterministic reduction preserves support `{x | f x = cStar}` when we restrict to the component!
  let Comp := {x : Fin m // f x = cStar}
  have hComp_ne : Nonempty Comp := by
    by_contra h; push Not at h
    have h0 : margC f q0 cStar = 0 := Finset.sum_eq_zero fun x _ => by
      split_ifs with hfx
      · exact False.elim (h.false ⟨x, hfx⟩)
      · rfl
    linarith
  let mC : ℕ := Fintype.card Comp
  have hmC : 0 < mC := Fintype.card_pos_iff.mpr hComp_ne
  let eC : Comp ≃ Fin mC := Fintype.equivFin Comp
  let TC : ∀ j : Fin k, Fin mC → Fin (kY j) → ℝ := fun j x' y => T j (eC.symm x').1 y
  have hTC : ∀ j, IsStoch (TC j) := fun j => ⟨fun x' y => (hT j).1 _ y, fun x' => (hT j).2 _⟩
  let aC : Fin mC → ℝ := fun x' => a (eC.symm x').1
  let qc' : ((∀ i : Fin k, Fin (kU0 i)) × Fin mC) → ℝ := fun z => qc (z.1, (eC.symm z.2).1)
  have hsum_comp : ∀ (F : Fin m → ℝ), (∀ x, f x ≠ cStar → F x = 0) →
      ∑ x' : Fin mC, F (eC.symm x').1 = ∑ x : Fin m, F x := fun F hF0 => by
    rw [Equiv.sum_comp eC.symm (fun x : Comp => F x.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun x : Fin m => f x = cStar))
      (fun x => by simp) (fun x => F x)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx =>
      hF0 x (by intro hfx; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩))
  have hqc'_pmf : IsPmf qc' := by
    refine ⟨fun z => hqc_pmf.1 _, ?_⟩
    simp only [qc', Fintype.sum_prod_type]
    have h1 : ∀ u, ∑ x' : Fin mC, qc (u, (eC.symm x').1) = ∑ x : Fin m, qc (u, x) := fun u =>
      hsum_comp (fun x => qc (u, x)) (fun x hx => hqc_supp u x hx)
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hqc_pmf.2
  -- Lift any PMF `r` on `Fin mC` back to `Fin m` supported on `{x | f x = cStar}` with identical `G_k`
  have hlift : ∀ (kU1 : Fin k → ℕ) (r : ((∀ i : Fin k, Fin (kU1 i)) × Fin mC) → ℝ), IsPmf r →
      let rLift : ((∀ i : Fin k, Fin (kU1 i)) × Fin m) → ℝ :=
        fun z => if h : f z.2 = cStar then r (z.1, eC ⟨z.2, h⟩) else 0
      IsPmf rLift ∧ (∀ u x, f x ≠ cStar → rLift (u, x) = 0) ∧
        G_k T c β a rLift = G_k TC c β aC r := by
    intro kU1 r hr rLift
    have hsupp : ∀ u x, f x ≠ cStar → rLift (u, x) = 0 := fun u x hne => by simp [rLift, hne]
    have hpull : ∀ u (x' : Fin mC), rLift (u, (eC.symm x').1) = r (u, x') := fun u x' => by
      simp only [rLift, (eC.symm x').2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    have hpmfL : IsPmf rLift := by
      refine ⟨fun z => by dsimp [rLift]; split_ifs <;> [exact hr.1 _; exact le_refl 0], ?_⟩
      simp only [Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x : Fin m, rLift (u, x) = ∑ x' : Fin mC, r (u, x') := fun u => by
        rw [← hsum_comp (fun x => rLift (u, x)) (fun x hx => hsupp u x hx)]
        refine Finset.sum_congr rfl fun x' _ => hpull u x'
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hr.2
    have hmX : ∀ x', margXk rLift (eC.symm x').1 = margXk r x' := fun x' =>
      Finset.sum_congr rfl fun u _ => hpull u x'
    have hmX0 : ∀ x, f x ≠ cStar → margXk rLift x = 0 := fun x hx =>
      Finset.sum_eq_zero fun u _ => hsupp u x hx
    have hmU : margUall rLift = margUall r := by
      ext u; simp only [margUall]
      rw [← hsum_comp (fun x => rLift (u, x)) (fun x hx => hsupp u x hx)]
      exact Finset.sum_congr rfl fun x' _ => hpull u x'
    have hmY : ∀ j, margYk T rLift j = margYk TC r j := fun j => by
      ext y; simp only [margYk, TC]
      rw [← hsum_comp (fun x => margXk rLift x * T j x y) (fun x hx => by simp [hmX0 x hx])]
      exact Finset.sum_congr rfl fun x' _ => by rw [hmX x']
    have hmUY : ∀ j, margUYk T rLift j = margUYk TC r j := fun j => by
      ext ⟨uj, y⟩; simp only [margUYk, TC]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [← hsum_comp (fun x => rLift (u, x) * T j x y) (fun x hx => by simp [hsupp u x hx])]
        exact Finset.sum_congr rfl fun x' _ => by rw [hpull u x']
      · rfl
    have hlin' : ∑ x : Fin m, margXk rLift x * a x = ∑ x' : Fin mC, margXk r x' * aC x' := by
      rw [← hsum_comp (fun x => margXk rLift x * a x) (fun x hx => by simp [hmX0 x hx])]
      exact Finset.sum_congr rfl fun x' _ => by rw [hmX x']
    exact ⟨hpmfL, hsupp, by simp only [G_k, hmU, hmY, hmUY, hlin']⟩
  have hG_qc' : G_k TC c β aC qc' = G_k T c β a qc := by
    have h := (hlift kU0 qc' hqc'_pmf).2.2
    have heq : (fun z : ((∀ i : Fin k, Fin (kU0 i)) × Fin m) =>
        if h : f z.2 = cStar then qc' (z.1, eC ⟨z.2, h⟩) else 0) = qc := by
      ext ⟨u, x⟩
      by_cases hx : f x = cStar
      · simp [qc', hx]
      · simp [hx, hqc_supp u x hx]
    rw [heq] at h; exact h.symm
  -- Apply `G_k_subset_cardinality_reduction` to the restricted channel `TC`!
  rcases G_k_subset_cardinality_reduction hmC TC hTC c β hβ hbc aC with
    ⟨kU', fDetC, qC, _hbC, _hsC, hqC_pmf, hqC_det, hqC_max⟩
  let qLift : ((∀ i : Fin k, Fin (kU' i)) × Fin m) → ℝ :=
    fun z => if h : f z.2 = cStar then qC (z.1, eC ⟨z.2, h⟩) else 0
  rcases hlift kU' qC hqC_pmf with ⟨hqLift_pmf, hqLift_supp, hGLift⟩
  let fDet : (∀ i : Fin k, Fin (kU' i)) → Fin m := fun u => (eC.symm (fDetC u)).1
  have hmU_lift : margUall qLift = margUall qC := by
    ext u; simp only [margUall]
    rw [← hsum_comp (fun x => qLift (u, x)) (fun x hx => hqLift_supp u x hx)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [qLift, (eC.symm x').2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨cStar, kU', fDet, qLift, hqLift_pmf, hqLift_supp, ?_, ?_⟩
  · intro u x
    rw [hmU_lift]
    by_cases hx : f x = cStar
    · simp only [qLift, hx, ↓reduceDIte, hqC_det u (eC ⟨x, hx⟩), fDet]
      have hiff : eC ⟨x, hx⟩ = fDetC u ↔ x = (eC.symm (fDetC u)).1 := by
        constructor
        · intro heq; have := congrArg (fun t => (eC.symm t).1) heq; simpa using this
        · intro heq; apply eC.symm.injective; apply Subtype.ext; simpa using heq
      simp [hiff]
    · simp only [qLift, hx, ↓reduceDIte]
      have hne : x ≠ fDet u := fun heq => hx (heq ▸ (eC.symm (fDetC u)).2)
      simp [hne]
  · intro kU1 q1 hq1
    have h1 := hq0_max kU1 q1 hq1
    have h2 := hGcStar
    have h3 : G_k TC c β aC qc' ≤ G_k TC c β aC qC := hqC_max kU0 qc' hqc'_pmf
    linarith

/-! ### 15. General `k`-Receiver Sharpness on Independent Product Channels -/

/-- General `k`-receiver deterministic product broadcast channel `X = (A_1, ..., A_k)`, `Y_i = A_i`. -/
noncomputable def prodTk {k : ℕ} (n : Fin k → ℕ) (i : Fin k)
    (x : Fin (Fintype.card (∀ j : Fin k, Fin (n j)))) (y : Fin (n i)) : ℝ :=
  if ((Fintype.equivFin (∀ j : Fin k, Fin (n j))).symm x) i = y then 1 else 0

lemma isStoch_prodTk {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : IsStoch (prodTk n i) := by
  refine ⟨fun x y => by dsimp [prodTk]; split_ifs <;> norm_num, fun x => ?_⟩
  simp [prodTk]

/-- Subadditivity of joint Shannon entropy over `k` variables: `H(U_1, ..., U_k) ≤ ∑ i, H(U_i)`. -/
lemma entN_pi_le_sum {k : ℕ} {kU : Fin k → ℕ}
    (p : (∀ i : Fin k, Fin (kU i)) → ℝ) (hp : IsPmf p) :
    entN p ≤ ∑ i : Fin k, entN (fun ui : Fin (kU i) => ∑ u : (∀ j : Fin k, Fin (kU j)), if u i = ui then p u else 0) := by
  let marg : ∀ i : Fin k, Fin (kU i) → ℝ := fun i ui => ∑ u, if u i = ui then p u else 0
  have hmarg_nn : ∀ i ui, 0 ≤ marg i ui := fun i ui =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hp.1 u; exact le_refl 0]
  have hmarg_ge : ∀ i u, p u ≤ marg i (u i) := fun i u => by
    have h := Finset.single_le_sum (f := fun u' => if u' i = u i then p u' else 0)
      (fun u' _ => by split_ifs <;> [exact hp.1 u'; exact le_refl 0]) (Finset.mem_univ u)
    simpa using h
  let prodM : (∀ i : Fin k, Fin (kU i)) → ℝ := fun u => ∏ i : Fin k, marg i (u i)
  have hprod_sum : ∑ u : (∀ i : Fin k, Fin (kU i)), prodM u = 1 := by
    simp only [prodM, ← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [marg]; rw [Finset.sum_comm]
    have h1 : ∀ u, ∑ ui : Fin (kU i), (if u i = ui then p u else 0) = p u := fun u => by
      rw [Finset.sum_eq_single (u i) (fun ui _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    simp_rw [h1]; exact hp.2
  -- Gibbs inequality: `∑ u, p u * log(prodM u / p u) ≤ ∑ u, (prodM u - p u) = 0`
  have hpt : ∀ u : (∀ i : Fin k, Fin (kU i)),
      Real.negMulLog (p u) ≤
        -(p u * ∑ i : Fin k, Real.log (marg i (u i))) + (prodM u - p u) := fun u => by
    rcases eq_or_lt_of_le (hp.1 u) with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, neg_zero, sub_zero, zero_add]
      exact Finset.prod_nonneg fun i _ => hmarg_nn i (u i)
    · have hm_pos : ∀ i : Fin k, 0 < marg i (u i) := fun i => lt_of_lt_of_le hpos (hmarg_ge i u)
      have hprod_pos : 0 < prodM u := Finset.prod_pos fun i _ => hm_pos i
      have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hpos)
      rw [Real.log_div (ne_of_gt hprod_pos) (ne_of_gt hpos),
        Real.log_prod (fun i _ => ne_of_gt (hm_pos i))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : p u * (prodM u / p u - 1) = prodM u - p u := by field_simp [ne_of_gt hpos]
      rw [hsimp] at hmul
      simp only [Real.negMulLog]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum, hp.2, sub_self, add_zero] at hsum
  have hrhs : ∑ u : (∀ i : Fin k, Fin (kU i)), -(p u * ∑ i : Fin k, Real.log (marg i (u i))) =
      ∑ i : Fin k, entN (marg i) := by
    have h1 : ∀ u, -(p u * ∑ i : Fin k, Real.log (marg i (u i))) =
        ∑ i : Fin k, -(p u * Real.log (marg i (u i))) := fun u => by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [entN, Real.negMulLog]
    have h2 : ∀ ui : Fin (kU i), -marg i ui * Real.log (marg i ui) =
        ∑ u : (∀ j : Fin k, Fin (kU j)), if u i = ui then -(p u * Real.log (marg i (u i))) else 0 := fun ui => by
      rw [neg_mul]
      simp only [marg, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs with hu <;> simp [hu]
    simp_rw [h2]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (u i) (fun ui _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]; simp only [ite_true]
  rw [hrhs] at hsum; exact hsum

/-- **Universal Sharpness of the Multi-Receiver Bound on Independent Product Channels:**
For `k ≥ 2`, `X = (A_1, ..., A_k)` (`|A_i| = n_i ≥ 1`), `Y_i = A_i`, `β_i = 1`, `c_i = 1 - α_i`
(`α_i > 0`, `∑ α_i = 1`), `a = 0`:
1. `receiverRank (prodTk n i) = n i` for every `i`, and `commonObsDim (prodTk n) S = 0` for every `S` with `|S| ≥ 2`;
2. `sup_q G_k(q) = ∑ i, (1 - α_i) log n_i`, attained at `U_i = A_i` (`kU = n`);
3. **Every** global maximizer satisfies `n i ≤ kU i` for all `i`, hence `∑ i, n i ≤ ∑ i, kU i`! -/
theorem k_receiver_product_bound_sharp {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (α : Fin k → ℝ) (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = 1) :
    (∀ i : Fin k, receiverRank (prodTk n i) = n i) ∧
    (∀ S : Finset (Fin k), 2 ≤ S.card → commonObsDim (prodTk n) S = 0) ∧
    (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (∀ j : Fin k, Fin (n j)))) → ℝ),
      IsPmf q → G_k (prodTk n) (fun i => 1 - α i) (fun _ => 1) 0 q ≤ ∑ i : Fin k, (1 - α i) * Real.log (n i)) ∧
    (∃ q_opt : ((∀ i : Fin k, Fin (n i)) × Fin (Fintype.card (∀ j : Fin k, Fin (n j)))) → ℝ,
      IsPmf q_opt ∧
      G_k (prodTk n) (fun i => 1 - α i) (fun _ => 1) 0 q_opt = ∑ i : Fin k, (1 - α i) * Real.log (n i)) ∧
    (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (∀ j : Fin k, Fin (n j)))) → ℝ),
      IsPmf q →
      G_k (prodTk n) (fun i => 1 - α i) (fun _ => 1) 0 q = ∑ i : Fin k, (1 - α i) * Real.log (n i) →
      (∀ i : Fin k, n i ≤ kU i) ∧ ∑ i : Fin k, n i ≤ ∑ i : Fin k, kU i) := by
  let eProd := Fintype.equivFin (∀ j : Fin k, Fin (n j))
  let m := Fintype.card (∀ j : Fin k, Fin (n j))
  have hFin_ne : ∀ i : Fin k, Nonempty (Fin (n i)) := fun i => ⟨⟨0, hn i⟩⟩
  let a0 : ∀ j : Fin k, Fin (n j) := fun j => ⟨0, hn j⟩
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨a0⟩
  have hTk : ∀ i, IsStoch (prodTk n i) := isStoch_prodTk n
  have hα_lt1 : ∀ i : Fin k, α i < 1 := by
    intro i
    have hex : ∃ j : Fin k, j ≠ i := by
      by_cases hi : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
    rcases hex with ⟨j, hji⟩
    have hle : α i + α j ≤ ∑ l : Fin k, α l := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => le_of_lt (hα_pos l))
      rwa [Finset.sum_pair (Ne.symm hji)] at hsum_le
    linarith [hα_pos j]
  -- 1. `receiverRank (prodTk n i) = n i`
  have hr_eq : ∀ i : Fin k, receiverRank (prodTk n i) = n i := by
    intro i
    have hsurj : Function.Surjective (receiverMap (prodTk n i)) := by
      intro w
      refine ⟨fun x => if ∀ j : Fin k, j ≠ i → (eProd.symm x) j = a0 j then w ((eProd.symm x) i) else 0, ?_⟩
      ext y
      simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, prodTk]
      rw [← Equiv.sum_comp eProd]
      simp only [eProd, Equiv.symm_apply_apply]
      let target : ∀ j : Fin k, Fin (n j) := Function.update a0 i y
      rw [Finset.sum_eq_single target]
      · have hcond : ∀ j : Fin k, j ≠ i → target j = a0 j := fun j hj => Function.update_of_ne hj y a0
        rw [if_pos hcond, if_pos (Function.update_self i y a0)]
        simp [target]
      · intro b _ hne
        by_cases hbi : b i = y
        · have hex : ∃ j, j ≠ i ∧ b j ≠ a0 j := by
            by_contra h; push Not at h
            apply hne; ext j; by_cases hj : j = i
            · subst hj; simp [target, hbi]
            · simp [target, hj, h j hj]
          rcases hex with ⟨j, hji, hbj⟩
          have hnot : ¬ ∀ j, j ≠ i → b j = a0 j := fun h => hbj (h j hji)
          simp [hnot]
        · simp [hbi]
      · intro h; exact absurd (Finset.mem_univ target) h
    rw [receiverRank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  -- 2. `commonObsDim (prodTk n) S = 0` whenever `2 ≤ S.card`
  have hd_zero : ∀ S : Finset (Fin k), 2 ≤ S.card → commonObsDim (prodTk n) S = 0 := by
    intro S hS2
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨i, hi, j, hj, hij⟩
    have hbot : commonObsSubspace (prodTk n) S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      have hgi : g ∈ obsSpace (prodTk n i) := by
        dsimp [commonObsSubspace] at hg
        rw [Submodule.mem_iInf] at hg; have hg' := hg i; rw [Submodule.mem_iInf] at hg'; exact hg' hi
      have hgj : g ∈ obsSpace (prodTk n j) := by
        dsimp [commonObsSubspace] at hg
        rw [Submodule.mem_iInf] at hg; have hg' := hg j; rw [Submodule.mem_iInf] at hg'; exact hg' hj
      rcases LinearMap.mem_range.mp hgi with ⟨ℓi, hℓi⟩
      rcases LinearMap.mem_range.mp hgj with ⟨ℓj, hℓj⟩
      -- Any `g ∈ obsSpace i ∩ obsSpace j` kills `e_x - e_{x0}` for every `x`
      have hkill : ∀ b : (∀ l : Fin k, Fin (n l)),
          let δ : zeroSumSubspace m := ⟨fun x => (if x = eProd b then 1 else 0) - (if x = eProd a0 then 1 else 0), by
            change ∑ x : Fin m, ((if x = eProd b then (1 : ℝ) else 0) - (if x = eProd a0 then 1 else 0)) = 0
            simp⟩
          g δ = 0 := by
        intro b δ
        let b' : ∀ l : Fin k, Fin (n l) := Function.update a0 i (b i)
        let δ₁ : zeroSumSubspace m := ⟨fun x => (if x = eProd b then 1 else 0) - (if x = eProd b' then 1 else 0), by
          change ∑ x : Fin m, ((if x = eProd b then (1 : ℝ) else 0) - (if x = eProd b' then 1 else 0)) = 0
          simp⟩
        let δ₂ : zeroSumSubspace m := ⟨fun x => (if x = eProd b' then 1 else 0) - (if x = eProd a0 then 1 else 0), by
          change ∑ x : Fin m, ((if x = eProd b' then (1 : ℝ) else 0) - (if x = eProd a0 then 1 else 0)) = 0
          simp⟩
        have hδ_eq : δ = δ₁ + δ₂ :=
          Subtype.ext (funext fun x => by simp only [Submodule.coe_add, Pi.add_apply, δ, δ₁, δ₂]; ring)
        have h1 : g δ₁ = 0 := by
          rw [← hℓi]
          have hobs : obsMap (prodTk n i) δ₁ = 0 := by
            ext y
            simp only [obsMap, LinearMap.domRestrict_apply, receiverMap, LinearMap.coe_mk, AddHom.coe_mk,
              prodTk, δ₁, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eProd, Equiv.symm_apply_apply]
            simp [b']
          change ℓi (obsMap (prodTk n i) δ₁) = 0; rw [hobs, map_zero]
        have h2 : g δ₂ = 0 := by
          rw [← hℓj]
          have hobs : obsMap (prodTk n j) δ₂ = 0 := by
            ext y
            simp only [obsMap, LinearMap.domRestrict_apply, receiverMap, LinearMap.coe_mk, AddHom.coe_mk,
              prodTk, δ₂, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, eProd, Equiv.symm_apply_apply]
            have hbj : b' j = a0 j := Function.update_of_ne (Ne.symm hij) _ _
            rw [hbj, sub_self]
          change ℓj (obsMap (prodTk n j) δ₂) = 0; rw [hobs, map_zero]
        rw [hδ_eq, map_add, h1, h2, add_zero]
      apply LinearMap.ext; intro u
      have hu_decomp : u = ∑ b : (∀ l : Fin k, Fin (n l)),
          u.1 (eProd b) • (⟨fun x => (if x = eProd b then 1 else 0) - (if x = eProd a0 then 1 else 0), by
            change ∑ x : Fin m, ((if x = eProd b then (1 : ℝ) else 0) - (if x = eProd a0 then 1 else 0)) = 0
            simp⟩ : zeroSumSubspace m) := by
        ext x
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hfirst : ∑ b, u.1 (eProd b) * (if x = eProd b then (1 : ℝ) else 0) = u.1 x := by
          rw [Finset.sum_eq_single (eProd.symm x) (fun b _ hne => by
            have : x ≠ eProd b := fun h => hne (by rw [h, Equiv.symm_apply_apply])
            simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        have hsecond : ∑ b, u.1 (eProd b) * (if x = eProd a0 then (1 : ℝ) else 0) = 0 := by
          rw [← Finset.sum_mul]
          have hsum0 : ∑ b, u.1 (eProd b) = 0 := by
            rw [Equiv.sum_comp eProd u.1]; exact u.2
          rw [hsum0, zero_mul]
        rw [hfirst, hsecond, sub_zero]
      rw [hu_decomp, map_sum]
      refine Finset.sum_eq_zero fun b _ => by rw [map_smul, hkill b, smul_zero]
    simp [commonObsDim, hbot]
  -- 3. Auxiliary inequalities for any PMF `q`
  have haux : ∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
      (∀ i : Fin k, entN (margYk (prodTk n) q i) ≤ Real.log (n i)) ∧
      entN (margUall q) ≤ ∑ i : Fin k, entN (margUk q i) ∧
      (∀ i : Fin k, entN (margUk q i) ≤ entN (margUYk (prodTk n) q i)) ∧
      (∀ i : Fin k, entN (margYk (prodTk n) q i) ≤ entN (margUYk (prodTk n) q i)) := by
    intro kU q hq
    have hmY_pmf : ∀ i, IsPmf (margYk (prodTk n) q i) := fun i => by
      refine ⟨margYk_nonneg hTk hq i, ?_⟩
      simp only [margYk]; rw [Finset.sum_comm]
      have h1 : ∀ x, ∑ y : Fin (n i), margXk q x * prodTk n i x y = margXk q x := fun x => by
        rw [← Finset.mul_sum, (hTk i).2 x, mul_one]
      simp_rw [h1]; simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
    have hmUall_pmf : IsPmf (margUall q) := ⟨margUall_nonneg hq, by simpa [margUall, Fintype.sum_prod_type] using hq.2⟩
    have hmUY_pmf : ∀ i, IsPmf (margUYk (prodTk n) q i) := fun i => by
      refine ⟨margUYk_nonneg hTk hq i, ?_⟩
      simp only [margUYk, Fintype.sum_prod_type]
      have h1 : ∀ ui : Fin (kU i), ∑ y : Fin (n i), ∑ u : (∀ l : Fin k, Fin (kU l)),
          (if u i = ui then ∑ x : Fin m, q (u, x) * prodTk n i x y else 0) = margUk q i ui := fun ui => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hTk i).2 x, mul_one]
        · simp
      have h1_sum : ∑ ui : Fin (kU i), ∑ y : Fin (n i), ∑ u : (∀ l : Fin k, Fin (kU l)),
          (if u i = ui then ∑ x : Fin m, q (u, x) * prodTk n i x y else 0) = ∑ ui : Fin (kU i), margUk q i ui :=
        Finset.sum_congr rfl fun ui _ => h1 ui
      rw [h1_sum]; simp only [margUk]; rw [Finset.sum_comm]
      have h2 : ∀ u, ∑ ui : Fin (kU i), (if u i = ui then margUall q u else 0) = margUall q u := fun u => by
        rw [Finset.sum_eq_single (u i) (fun ui _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h2]; exact hmUall_pmf.2
    refine ⟨fun i => ?_, entN_pi_le_sum (margUall q) hmUall_pmf, fun i => ?_, fun i => ?_⟩
    · have := hFin_ne i
      simpa [Fintype.card_fin] using entN_le_log_card (margYk (prodTk n) q i) (hmY_pmf i)
    · have hle := entN_marg_fst_le (margUYk (prodTk n) q i) (hmUY_pmf i).1
      have hm1 : (fun ui => ∑ y, margUYk (prodTk n) q i (ui, y)) = margUk q i := by
        ext ui; simp only [margUYk, margUk, margUall]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hTk i).2 x, mul_one]
        · simp
      rw [hm1] at hle; exact hle
    · let pYU : Fin (n i) × Fin (kU i) → ℝ := fun yu => margUYk (prodTk n) q i (yu.2, yu.1)
      have hpYU : IsPmf pYU := ⟨fun yu => (hmUY_pmf i).1 _, by
        rw [← (hmUY_pmf i).2]
        change ∑ yu, margUYk (prodTk n) q i ((Equiv.prodComm (Fin (n i)) (Fin (kU i))) yu) = _
        exact Equiv.sum_comp (Equiv.prodComm (Fin (n i)) (Fin (kU i))) _⟩
      have hle := entN_marg_fst_le pYU hpYU.1
      have hm1 : (fun y => ∑ ui, pYU (y, ui)) = margYk (prodTk n) q i := by
        ext y; simp only [pYU, margUYk, margYk, margXk]
        rw [Finset.sum_comm]
        have h1 : ∀ u, ∑ ui : Fin (kU i), (if u i = ui then ∑ x : Fin m, q (u, x) * prodTk n i x y else 0) =
            ∑ x : Fin m, q (u, x) * prodTk n i x y := fun u => by
          rw [Finset.sum_eq_single (u i) (fun ui _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        have h1_sum : ∑ u : (∀ l : Fin k, Fin (kU l)), ∑ ui : Fin (kU i),
            (if u i = ui then ∑ x : Fin m, q (u, x) * prodTk n i x y else 0) =
            ∑ u : (∀ l : Fin k, Fin (kU l)), ∑ x : Fin m, q (u, x) * prodTk n i x y :=
          Finset.sum_congr rfl fun u _ => h1 u
        rw [h1_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      have hE : entN pYU = entN (margUYk (prodTk n) q i) :=
        Equiv.sum_comp (Equiv.prodComm (Fin (n i)) (Fin (kU i))) (fun uy => Real.negMulLog (margUYk (prodTk n) q i uy))
      rw [hm1, hE] at hle; exact hle
  refine ⟨hr_eq, hd_zero, ?_, ?_, ?_⟩
  -- Upper bound
  · intro kU q hq
    rcases haux kU q hq with ⟨hY, hUall, hU, _⟩
    simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    have h1 : ∑ i : Fin k, (1 - α i) * entN (margYk (prodTk n) q i) ≤ ∑ i : Fin k, (1 - α i) * Real.log (n i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY i) (by linarith [hα_lt1 i])
    have h2 : ∑ i : Fin k, entN (margUk q i) ≤ ∑ i : Fin k, entN (margUYk (prodTk n) q i) :=
      Finset.sum_le_sum fun i _ => hU i
    linarith
  -- Attainment at uniform independent `U_i = A_i`
  · let q_opt : ((∀ i : Fin k, Fin (n i)) × Fin m) → ℝ := fun z => if eProd z.1 = z.2 then (m : ℝ)⁻¹ else 0
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
    have hq_pmf : IsPmf q_opt := by
      refine ⟨fun z => by dsimp [q_opt]; split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg m); exact le_refl 0], ?_⟩
      simp only [q_opt, Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x : Fin m, (if eProd u = x then (m : ℝ)⁻¹ else 0) = (m : ℝ)⁻¹ := fun u => by
        rw [Finset.sum_eq_single (eProd u) (fun x _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h)]; simp
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hm_ne
    have hmX : ∀ x : Fin m, margXk q_opt x = (m : ℝ)⁻¹ := fun x => by
      simp only [margXk, q_opt]
      rw [Finset.sum_eq_single (eProd.symm x) (fun u _ hne => by
        have : eProd u ≠ x := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hmUall : ∀ u, margUall q_opt u = (m : ℝ)⁻¹ := fun u => by
      simp only [margUall, q_opt]
      rw [Finset.sum_eq_single (eProd u) (fun x _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hm_prod : (m : ℝ) = ∏ i : Fin k, (n i : ℝ) := by
      dsimp [m]; rw [Fintype.card_pi]; simp only [Fintype.card_fin, Nat.cast_prod]
    have hcard_fiber : ∀ (i : Fin k) (y : Fin (n i)),
        (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y)).card * n i = m := by
      intro i y
      have hpart : ∀ y₁ y₂ : Fin (n i),
          (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y₁)).card =
          (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y₂)).card := fun y₁ y₂ => by
        refine Finset.card_bij (fun u _ => Function.update u i y₂)
          (fun u _ => by simp)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            funext j; by_cases hj : j = i
            · subst hj; rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2]
            · have := congr_fun heq j; simpa [Function.update, hj] using this)
          (fun u hu => ⟨Function.update u i y₁, by simp, by
            ext j; by_cases hj : j = i
            · subst hj; simp [(Finset.mem_filter.mp hu).2]
            · simp [Function.update, hj]⟩)
      have hsum_card : ∑ y' : Fin (n i), (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y')).card = m := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
        have h1 : ∀ u : (∀ j : Fin k, Fin (n j)), ∑ y' : Fin (n i), (if u i = y' then 1 else 0) = 1 := fun u => by
          rw [Finset.sum_eq_single (u i) (fun y' _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]; simp
        simp_rw [h1]; simp [m]
      rw [← hsum_card]
      have hconst : ∑ y' : Fin (n i), (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y')).card =
          (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y)).card * n i := by
        have : ∀ y' : Fin (n i), (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y')).card =
            (Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y)).card := fun y' => hpart y' y
        simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      exact hconst.symm
    have hmY : ∀ (i : Fin k) (y : Fin (n i)), margYk (prodTk n) q_opt i y = (n i : ℝ)⁻¹ := fun i y => by
      simp only [margYk, hmX, prodTk]
      rw [← Equiv.sum_comp eProd]
      simp only [eProd, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      have hcf : ((Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = y)).card : ℝ) * (n i : ℝ) = (m : ℝ) := by
        exact_mod_cast hcard_fiber i y
      have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hn i))
      field_simp [hm_ne, hni_ne]; linarith
    have hmUY : ∀ (i : Fin k) (uy : Fin (n i) × Fin (n i)),
        margUYk (prodTk n) q_opt i uy = if uy.1 = uy.2 then (n i : ℝ)⁻¹ else 0 := fun i ⟨ui, y⟩ => by
      simp only [margUYk, q_opt, prodTk]
      have h1 : ∀ u : (∀ j : Fin k, Fin (n j)),
          ∑ x : Fin m, (if eProd u = x then (m : ℝ)⁻¹ else 0) * (if ((Fintype.equivFin (∀ j : Fin k, Fin (n j))).symm x) i = y then 1 else 0) =
          if u i = y then (m : ℝ)⁻¹ else 0 := fun u => by
        rw [Finset.sum_eq_single (eProd u) (fun x _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp only [eProd, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero]
      have h1_sum : (∑ u : (∀ j : Fin k, Fin (n j)), if u i = ui then
          ∑ x : Fin m, (if eProd u = x then (m : ℝ)⁻¹ else 0) * (if ((Fintype.equivFin (∀ j : Fin k, Fin (n j))).symm x) i = y then 1 else 0) else 0) =
          ∑ u : (∀ j : Fin k, Fin (n j)), if u i = ui then (if u i = y then (m : ℝ)⁻¹ else 0) else 0 :=
        Finset.sum_congr rfl fun u _ => by
          by_cases hu : u i = ui
          · rw [if_pos hu, if_pos hu, h1 u]
          · rw [if_neg hu, if_neg hu]
      rw [h1_sum]
      by_cases huy : ui = y
      · subst huy
        simp only [↓reduceIte]
        have h2 : ∀ u : (∀ j : Fin k, Fin (n j)),
            (if u i = ui then (if u i = ui then (m : ℝ)⁻¹ else 0) else 0) =
            if u i = ui then (m : ℝ)⁻¹ else 0 := fun u => by split_ifs <;> rfl
        simp_rw [h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcf : ((Finset.univ.filter (fun u : (∀ j : Fin k, Fin (n j)) => u i = ui)).card : ℝ) * (n i : ℝ) = (m : ℝ) := by
          exact_mod_cast hcard_fiber i ui
        have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hn i))
        field_simp [hm_ne, hni_ne]; linarith
      · simp only [huy, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => by split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) huy; rfl; rfl]
    have hEUall : entN (margUall q_opt) = ∑ i : Fin k, Real.log (n i) := by
      simp only [entN, hmUall, Real.negMulLog, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (m : ℝ) * (-(m : ℝ)⁻¹ * -Real.log (m : ℝ)) = _
      have h1 : (m : ℝ) * (-(m : ℝ)⁻¹ * -Real.log (m : ℝ)) = Real.log (m : ℝ) := by field_simp [hm_ne]
      rw [h1, hm_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (ne_of_gt (hn i)))]
    have hEY : ∀ i : Fin k, entN (margYk (prodTk n) q_opt i) = Real.log (n i) := fun i => by
      have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hn i))
      simp only [entN, hmY, Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hni_ne]
    have hEUY : ∀ i : Fin k, entN (margUYk (prodTk n) q_opt i) = Real.log (n i) := fun i => by
      have hni_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hn i))
      simp only [entN, Fintype.sum_prod_type, hmUY]
      have h1 : ∀ ui : Fin (n i), ∑ y : Fin (n i), Real.negMulLog (if ui = y then (n i : ℝ)⁻¹ else 0) =
          Real.negMulLog ((n i : ℝ)⁻¹) := fun ui => by
        rw [Finset.sum_eq_single ui (fun y _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ ui) h)]; simp
      simp_rw [h1]
      simp only [Real.negMulLog, Real.log_inv, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hni_ne]
    refine ⟨q_opt, hq_pmf, ?_⟩
    simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul, hEY, hEUall, hEUY]
    ring
  -- Every global maximizer satisfies `n i ≤ kU i` for all `i`!
  · intro kU q hq hopt
    rcases haux kU q hq with ⟨hY, hUall, hU, hYUY⟩
    simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul] at hopt
    have hsum_Y_eq : ∑ i : Fin k, (1 - α i) * entN (margYk (prodTk n) q i) =
        ∑ i : Fin k, (1 - α i) * Real.log (n i) := by
      have h1 : ∑ i : Fin k, (1 - α i) * entN (margYk (prodTk n) q i) ≤
          ∑ i : Fin k, (1 - α i) * Real.log (n i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY i) (by linarith [hα_lt1 i])
      have h2 : ∑ i : Fin k, entN (margUk q i) ≤ ∑ i : Fin k, entN (margUYk (prodTk n) q i) :=
        Finset.sum_le_sum fun i _ => hU i
      linarith
    have hsum_U_eq : ∑ i : Fin k, entN (margUk q i) = ∑ i : Fin k, entN (margUYk (prodTk n) q i) := by
      have h2 : ∑ i : Fin k, entN (margUk q i) ≤ ∑ i : Fin k, entN (margUYk (prodTk n) q i) :=
        Finset.sum_le_sum fun i _ => hU i
      linarith
    have hY_eq : ∀ i : Fin k, entN (margYk (prodTk n) q i) = Real.log (n i) := by
      intro i
      have hdiff0 : ∑ j : Fin k, (1 - α j) * (Real.log (n j) - entN (margYk (prodTk n) q j)) = 0 := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hsum_Y_eq, sub_self]
      have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (by linarith [hα_lt1 j]) (sub_nonneg.mpr (hY j))).mp hdiff0 i (Finset.mem_univ i)
      have hsub0 := (mul_eq_zero.mp hpt0).resolve_left (by linarith [hα_lt1 i])
      linarith
    have hU_eq : ∀ i : Fin k, entN (margUk q i) = entN (margUYk (prodTk n) q i) := by
      intro i
      have hdiff0 : ∑ j : Fin k, (entN (margUYk (prodTk n) q j) - entN (margUk q j)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_U_eq, sub_self]
      have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (hU j)).mp hdiff0 i (Finset.mem_univ i)
      linarith
    have hni_le : ∀ i : Fin k, n i ≤ kU i := by
      intro i
      have hkUi_pos : 0 < kU i := by
        by_contra h; have h0 : kU i = 0 := by omega
        have hEmp : IsEmpty (∀ l : Fin k, Fin (kU l)) := ⟨fun u => by have := (u i).isLt; omega⟩
        have h1 := hq.2; simp at h1
      have : Nonempty (Fin (kU i)) := ⟨⟨0, hkUi_pos⟩⟩
      have hmU_pmf : IsPmf (margUk q i) := by
        refine ⟨margUk_nonneg hq i, ?_⟩
        simp only [margUk]; rw [Finset.sum_comm]
        have h1 : ∀ u, ∑ ui : Fin (kU i), (if u i = ui then margUall q u else 0) = margUall q u := fun u => by
          rw [Finset.sum_eq_single (u i) (fun ui _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]; simp
        simp_rw [h1]; simpa [margUall, Fintype.sum_prod_type] using hq.2
      have hU_log : entN (margUk q i) ≤ Real.log (kU i) := by
        simpa [Fintype.card_fin] using entN_le_log_card (margUk q i) hmU_pmf
      have hlog : Real.log (n i) ≤ Real.log (kU i) := by linarith [hY_eq i, hYUY i, hU_eq i, hU_log]
      have hreal : (n i : ℝ) ≤ (kU i : ℝ) := by
        by_contra h; push Not at h
        linarith [Real.log_lt_log (Nat.cast_pos.mpr hkUi_pos) h]
      exact_mod_cast hreal
    exact ⟨hni_le, Finset.sum_le_sum fun i _ => hni_le i⟩

/-! ### 16. Optimized-Value Functional `M_k`, Approximate Value Bound, and Restricted-Channel Cardinality -/

/-- Global supremum `M_k(T)` of `G_k` over all finite auxiliary alphabets and PMFs. -/
noncomputable def M_k {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
    IsPmf q ∧ G_k T c β a q = v}

lemma M_k_eq_of_max {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    {kU0 : Fin k → ℕ} {q0 : ((∀ i : Fin k, Fin (kU0 i)) × Fin m) → ℝ} (hq0 : IsPmf q0)
    (hmax : ∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
      IsPmf q → G_k T c β a q ≤ G_k T c β a q0) :
    M_k T c β a = G_k T c β a q0 := by
  apply le_antisymm
  · have hne : {v : ℝ | ∃ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
        IsPmf q ∧ G_k T c β a q = v}.Nonempty := ⟨G_k T c β a q0, kU0, q0, hq0, rfl⟩
    apply csSup_le hne
    rintro v ⟨kU, q, hq, rfl⟩
    exact hmax kU q hq
  · apply le_csSup ⟨G_k T c β a q0, by rintro v ⟨kU, q, hq, rfl⟩; exact hmax kU q hq⟩
    exact ⟨kU0, q0, hq0, rfl⟩

lemma G_k_le_M_k {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    {kU : Fin k → ℕ} (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hq : IsPmf q) :
    G_k T c β a q ≤ M_k T c β a := by
  rcases G_k_subset_cardinality_reduction hm T hT c β hβ hbc a with
    ⟨kU', _, q', _, _, hq'_pmf, _, hq'_max⟩
  rw [M_k_eq_of_max T c β a hq'_pmf hq'_max]
  exact hq'_max kU q hq

/-- Component-restricted supremum `M_k_comp T c β a f c0` over PMFs supported on `{x | f x = c0}`. -/
noncomputable def M_k_comp {k m L : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) (a : Fin m → ℝ)
    (f : Fin m → Fin L) (c0 : Fin L) : ℝ :=
  sSup {v : ℝ | ∃ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
    IsPmf q ∧ (∀ u x, f x ≠ c0 → q (u, x) = 0) ∧ G_k T c β a q = v}

/-- Input-distribution-only conditional entropy `H(C | Y_j)` for a partition `C = f(X)` and `pX : Fin m → ℝ`. -/
noncomputable def condEntCY_pX {k m L : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (f : Fin m → Fin L)
    (pX : Fin m → ℝ) (j : Fin k) : ℝ :=
  entN (fun cy : Fin L × Fin (kY j) => ∑ x : Fin m, if f x = cy.1 then pX x * T j x cy.2 else 0) -
  entN (fun y : Fin (kY j) => ∑ x : Fin m, pX x * T j x y)

lemma condEntCY_eq_pX {k m L : ℕ} {kY kU : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (f : Fin m → Fin L)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (j : Fin k) :
    condEntCY T f q j = condEntCY_pX T f (margXk q) j := rfl

/-- **Optimized-Value Approximate Common-Component Decomposition:**
For any partition `f : Fin m → Fin L` and subset `S` with `∑ i ∈ S, (β_i - c_i) ≥ 1`:
1. Every nonempty component satisfies `M_k_comp T c β a f c0 ≤ M_k T c β a`, and
2. `M_k T c β a ≤ B_comp + sSup { ∑ i ∈ S, (β_i - c_i) H(C | Y_i) | IsPmf pX }`
where `B_comp` upper-bounds all nonempty components `M_k_comp T c β a f c0`. -/
theorem M_common_component_approx {k m L : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (f : Fin m → Fin L) (S : Finset (Fin k)) (hS : 1 ≤ ∑ i ∈ S, (β i - c i))
    (B_comp : ℝ) (hB_comp : ∀ c0 : Fin L, (∃ x : Fin m, f x = c0) → M_k_comp T c β a f c0 ≤ B_comp) :
    (∀ c0 : Fin L, (∃ x : Fin m, f x = c0) → M_k_comp T c β a f c0 ≤ M_k T c β a) ∧
    M_k T c β a - B_comp ≤
      sSup {v : ℝ | ∃ pX : Fin m → ℝ, IsPmf pX ∧ v = ∑ i ∈ S, (β i - c i) * condEntCY_pX T f pX i} := by
  rcases G_k_subset_cardinality_reduction hm T hT c β hβ hbc a with
    ⟨kU0, _, q0, _, _, hq0_pmf, _, hq0_max⟩
  have hM_eq : M_k T c β a = G_k T c β a q0 := M_k_eq_of_max T c β a hq0_pmf hq0_max
  constructor
  · intro c0 ⟨x0, hx0⟩
    have hne : {v : ℝ | ∃ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
        IsPmf q ∧ (∀ u x, f x ≠ c0 → q (u, x) = 0) ∧ G_k T c β a q = v}.Nonempty := by
      let q1 : ((∀ _i : Fin k, Fin 1) × Fin m) → ℝ := fun z => if z.2 = x0 then 1 else 0
      refine ⟨G_k T c β a q1, fun _ => 1, q1, ⟨fun z => by dsimp [q1]; split_ifs <;> norm_num, ?_⟩, ?_, rfl⟩
      · rw [Fintype.sum_prod_type]; simp [q1]
      · intro u x hne'; simp only [q1]; split_ifs with hx
        · exact absurd (hx ▸ hx0) hne'
        · rfl
    apply csSup_le hne
    rintro v ⟨kU, q, hq, _, rfl⟩
    rw [hM_eq]; exact hq0_max kU q hq
  · have happrox := G_k_common_component_approx T hT c β (fun j => by linarith [hβ j]) hbc a f S hS q0 hq0_pmf
    have hcomp_le : ∀ c0 : Fin L, margC f q0 c0 * G_k T c β a (qCond f q0 c0) ≤ margC f q0 c0 * B_comp := by
      intro c0
      rcases eq_or_lt_of_le (margC_nonneg f hq0_pmf c0) with h0 | hpos
      · simp [← h0]
      · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
        have hex : ∃ x : Fin m, f x = c0 := by
          by_contra h; push Not at h
          have h0 : margC f q0 c0 = 0 := Finset.sum_eq_zero fun x _ => by simp [h x]
          linarith
        have hbdd : BddAbove {v : ℝ | ∃ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ),
            IsPmf q ∧ (∀ u x, f x ≠ c0 → q (u, x) = 0) ∧ G_k T c β a q = v} :=
          ⟨G_k T c β a q0, by rintro v ⟨kU, q, hq, _, rfl⟩; exact hq0_max kU q hq⟩
        have hmem : G_k T c β a (qCond f q0 c0) ≤ M_k_comp T c β a f c0 :=
          le_csSup hbdd ⟨kU0, qCond f q0 c0, isPmf_qCond f hq0_pmf hpos, fun u x hne => by simp [qCond, hne], rfl⟩
        exact hmem.trans (hB_comp c0 hex)
    have hsum_comp : ∑ c0 : Fin L, margC f q0 c0 * G_k T c β a (qCond f q0 c0) ≤ B_comp := by
      calc ∑ c0 : Fin L, margC f q0 c0 * G_k T c β a (qCond f q0 c0)
          ≤ ∑ c0 : Fin L, margC f q0 c0 * B_comp := Finset.sum_le_sum fun c0 _ => hcomp_le c0
        _ = (∑ c0 : Fin L, margC f q0 c0) * B_comp := (Finset.sum_mul _ _ _).symm
        _ = B_comp := by rw [(isPmf_margC f hq0_pmf).2, one_mul]
    have hpX_pmf : IsPmf (margXk q0) := by
      refine ⟨margXk_nonneg hq0_pmf, ?_⟩
      simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq0_pmf.2
    have hbdd_H : BddAbove {v : ℝ | ∃ pX : Fin m → ℝ, IsPmf pX ∧ v = ∑ i ∈ S, (β i - c i) * condEntCY_pX T f pX i} := by
      have hL_pos : 0 < L := by have := (f ⟨0, hm⟩).isLt; omega
      have : Nonempty (Fin L) := ⟨⟨0, hL_pos⟩⟩
      refine ⟨∑ i ∈ S, (β i - c i) * Real.log L, ?_⟩
      rintro v ⟨pX, hpX, rfl⟩
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hbc i))
      have hpCY : IsPmf (fun cy : Fin L × Fin (kY i) => ∑ x : Fin m, if f x = cy.1 then pX x * T i x cy.2 else 0) := by
        refine ⟨fun cy => Finset.sum_nonneg fun x _ => by
          split_ifs <;> [exact mul_nonneg (hpX.1 x) ((hT i).1 x cy.2); exact le_refl 0], ?_⟩
        simp only [Fintype.sum_prod_type]
        have h1 : ∀ c0 : Fin L, ∑ y : Fin (kY i), ∑ x : Fin m, (if f x = c0 then pX x * T i x y else 0) =
            ∑ x : Fin m, if f x = c0 then pX x else 0 := fun c0 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
            split_ifs
            · rw [← Finset.mul_sum, (hT i).2 x, mul_one]
            · simp
        simp_rw [h1]; rw [Finset.sum_comm]
        have h2 : ∀ x : Fin m, ∑ c0 : Fin L, (if f x = c0 then pX x else 0) = pX x := fun x => by
          rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h2]; exact hpX.2
      have hsub := entN_le_add_margs _ hpCY
      have hm1 : (fun c0 => ∑ y, ∑ x : Fin m, if f x = c0 then pX x * T i x y else 0) =
          (fun c0 => ∑ x : Fin m, if f x = c0 then pX x else 0) := by
        ext c0; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
          split_ifs
          · rw [← Finset.mul_sum, (hT i).2 x, mul_one]
          · simp
      have hm2 : (fun y => ∑ c0, ∑ x : Fin m, if f x = c0 then pX x * T i x y else 0) =
          (fun y => ∑ x : Fin m, pX x * T i x y) := by
        ext y; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      have hm1_pmf : IsPmf (fun c0 : Fin L => ∑ x : Fin m, if f x = c0 then pX x else 0) := by
        refine ⟨fun c0 => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hpX.1 x; exact le_refl 0], ?_⟩
        rw [Finset.sum_comm]
        have h2 : ∀ x : Fin m, ∑ c0 : Fin L, (if f x = c0 then pX x else 0) = pX x := fun x => by
          rw [Finset.sum_eq_single (f x) (fun c0 _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h2]; exact hpX.2
      have hlog : entN (fun c0 : Fin L => ∑ x : Fin m, if f x = c0 then pX x else 0) ≤ Real.log L := by
        simpa [Fintype.card_fin] using entN_le_log_card _ hm1_pmf
      rw [hm1, hm2] at hsub; dsimp [condEntCY_pX]; linarith
    have hH_le : ∑ i ∈ S, (β i - c i) * condEntCY T f q0 i ≤
        sSup {v : ℝ | ∃ pX : Fin m → ℝ, IsPmf pX ∧ v = ∑ i ∈ S, (β i - c i) * condEntCY_pX T f pX i} :=
      le_csSup hbdd_H ⟨margXk q0, hpX_pmf, rfl⟩
    rw [hM_eq]; linarith

/-- **Exact Common-Component Decomposition with Explicit Restricted-Channel Cardinality Bounds:**
Combines `G_k_common_component_exact` and `G_k_subset_cardinality_reduction` on the winning component
`T^{(c*)}`, exposing both `1 ≤ kU' i ≤ receiverRank (TC i)` and
`∑ i ∈ S', kU' i ≤ (∑ i ∈ S', receiverRank (TC i)) - commonObsDim TC S'` explicitly in the conclusion! -/
theorem G_k_common_component_exact_card {k m L : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (f : Fin m → Fin L) (S : Finset (Fin k)) (hS : 1 ≤ ∑ i ∈ S, (β i - c i))
    (hrec : ∀ i ∈ S, ∀ x₁ x₂ : Fin m, ∀ y : Fin (kY i), 0 < T i x₁ y → 0 < T i x₂ y → f x₁ = f x₂) :
    ∃ (cStar : Fin L) (kU' : Fin k → ℕ) (fDet : (∀ i : Fin k, Fin (kU' i)) → Fin m)
      (q' : ((∀ i : Fin k, Fin (kU' i)) × Fin m) → ℝ),
      let eC := Fintype.equivFin {x : Fin m // f x = cStar}
      let TC : ∀ j : Fin k, Fin (Fintype.card {x : Fin m // f x = cStar}) → Fin (kY j) → ℝ :=
        fun j x' y => T j (eC.symm x').1 y
      (∀ i : Fin k, 1 ≤ kU' i ∧ kU' i ≤ receiverRank (TC i)) ∧
      (∀ S' : Finset (Fin k), 1 ≤ ∑ i ∈ S', (β i - c i) →
        ∑ i ∈ S', kU' i ≤ (∑ i ∈ S', receiverRank (TC i)) - commonObsDim TC S') ∧
      IsPmf q' ∧
      (∀ u x, f x ≠ cStar → q' (u, x) = 0) ∧
      (∀ u x, q' (u, x) = if x = fDet u then margUall q' u else 0) ∧
      (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
        G_k T c β a q ≤ G_k T c β a q') := by
  rcases G_k_common_component_exact hm T hT c β hβ hbc a f S hS hrec with
    ⟨cStar, kU0, _, q0, hq0_pmf, hq0_supp, _, hq0_max⟩
  let Comp := {x : Fin m // f x = cStar}
  have hComp_ne : Nonempty Comp := by
    by_contra h; push Not at h
    have hsum0 : ∑ z : ((∀ i : Fin k, Fin (kU0 i)) × Fin m), q0 z = 0 :=
      Finset.sum_eq_zero fun ⟨u, x⟩ _ => hq0_supp u x (fun hfx => h.false ⟨x, hfx⟩)
    linarith [hq0_pmf.2]
  let mC : ℕ := Fintype.card Comp
  have hmC : 0 < mC := Fintype.card_pos_iff.mpr hComp_ne
  let eC : Comp ≃ Fin mC := Fintype.equivFin Comp
  let TC : ∀ j : Fin k, Fin mC → Fin (kY j) → ℝ := fun j x' y => T j (eC.symm x').1 y
  have hTC : ∀ j, IsStoch (TC j) := fun j => ⟨fun x' y => (hT j).1 _ y, fun x' => (hT j).2 _⟩
  let aC : Fin mC → ℝ := fun x' => a (eC.symm x').1
  have hsum_comp : ∀ (F : Fin m → ℝ), (∀ x, f x ≠ cStar → F x = 0) →
      ∑ x' : Fin mC, F (eC.symm x').1 = ∑ x : Fin m, F x := fun F hF0 => by
    rw [Equiv.sum_comp eC.symm (fun x : Comp => F x.1)]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun x : Fin m => f x = cStar))
      (fun x => by simp) (fun x => F x)]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx =>
      hF0 x (by intro hfx; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩))
  let q0C : ((∀ i : Fin k, Fin (kU0 i)) × Fin mC) → ℝ := fun z => q0 (z.1, (eC.symm z.2).1)
  have hq0C_pmf : IsPmf q0C := by
    refine ⟨fun z => hq0_pmf.1 _, ?_⟩
    simp only [q0C, Fintype.sum_prod_type]
    have h1 : ∀ u, ∑ x' : Fin mC, q0 (u, (eC.symm x').1) = ∑ x : Fin m, q0 (u, x) := fun u =>
      hsum_comp (fun x => q0 (u, x)) (fun x hx => hq0_supp u x hx)
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq0_pmf.2
  have hlift : ∀ (kU1 : Fin k → ℕ) (r : ((∀ i : Fin k, Fin (kU1 i)) × Fin mC) → ℝ), IsPmf r →
      let rLift : ((∀ i : Fin k, Fin (kU1 i)) × Fin m) → ℝ :=
        fun z => if h : f z.2 = cStar then r (z.1, eC ⟨z.2, h⟩) else 0
      IsPmf rLift ∧ (∀ u x, f x ≠ cStar → rLift (u, x) = 0) ∧
        G_k T c β a rLift = G_k TC c β aC r := by
    intro kU1 r hr rLift
    have hsupp : ∀ u x, f x ≠ cStar → rLift (u, x) = 0 := fun u x hne => by simp [rLift, hne]
    have hpull : ∀ u (x' : Fin mC), rLift (u, (eC.symm x').1) = r (u, x') := fun u x' => by
      simp only [rLift, (eC.symm x').2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    have hpmfL : IsPmf rLift := by
      refine ⟨fun z => by dsimp [rLift]; split_ifs <;> [exact hr.1 _; exact le_refl 0], ?_⟩
      simp only [Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x : Fin m, rLift (u, x) = ∑ x' : Fin mC, r (u, x') := fun u => by
        rw [← hsum_comp (fun x => rLift (u, x)) (fun x hx => hsupp u x hx)]
        refine Finset.sum_congr rfl fun x' _ => hpull u x'
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hr.2
    have hmX : ∀ x', margXk rLift (eC.symm x').1 = margXk r x' := fun x' =>
      Finset.sum_congr rfl fun u _ => hpull u x'
    have hmX0 : ∀ x, f x ≠ cStar → margXk rLift x = 0 := fun x hx =>
      Finset.sum_eq_zero fun u _ => hsupp u x hx
    have hmU : margUall rLift = margUall r := by
      ext u; simp only [margUall]
      rw [← hsum_comp (fun x => rLift (u, x)) (fun x hx => hsupp u x hx)]
      exact Finset.sum_congr rfl fun x' _ => hpull u x'
    have hmY : ∀ j, margYk T rLift j = margYk TC r j := fun j => by
      ext y; simp only [margYk, TC]
      rw [← hsum_comp (fun x => margXk rLift x * T j x y) (fun x hx => by simp [hmX0 x hx])]
      exact Finset.sum_congr rfl fun x' _ => by rw [hmX x']
    have hmUY : ∀ j, margUYk T rLift j = margUYk TC r j := fun j => by
      ext ⟨uj, y⟩; simp only [margUYk, TC]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [← hsum_comp (fun x => rLift (u, x) * T j x y) (fun x hx => by simp [hsupp u x hx])]
        exact Finset.sum_congr rfl fun x' _ => by rw [hpull u x']
      · rfl
    have hlin' : ∑ x : Fin m, margXk rLift x * a x = ∑ x' : Fin mC, margXk r x' * aC x' := by
      rw [← hsum_comp (fun x => margXk rLift x * a x) (fun x hx => by simp [hmX0 x hx])]
      exact Finset.sum_congr rfl fun x' _ => by rw [hmX x']
    exact ⟨hpmfL, hsupp, by simp only [G_k, hmU, hmY, hmUY, hlin']⟩
  have hG_q0C : G_k TC c β aC q0C = G_k T c β a q0 := by
    have h := (hlift kU0 q0C hq0C_pmf).2.2
    have heq : (fun z : ((∀ i : Fin k, Fin (kU0 i)) × Fin m) =>
        if h : f z.2 = cStar then q0C (z.1, eC ⟨z.2, h⟩) else 0) = q0 := by
      ext ⟨u, x⟩; by_cases hx : f x = cStar <;> simp [q0C, hx, hq0_supp]
    rw [heq] at h; exact h.symm
  rcases G_k_subset_cardinality_reduction hmC TC hTC c β hβ hbc aC with
    ⟨kU', fDetC, qC, hbC, hsC, hqC_pmf, hqC_det, hqC_max⟩
  let qLift : ((∀ i : Fin k, Fin (kU' i)) × Fin m) → ℝ :=
    fun z => if h : f z.2 = cStar then qC (z.1, eC ⟨z.2, h⟩) else 0
  rcases hlift kU' qC hqC_pmf with ⟨hqLift_pmf, hqLift_supp, hGLift⟩
  let fDet : (∀ i : Fin k, Fin (kU' i)) → Fin m := fun u => (eC.symm (fDetC u)).1
  have hmU_lift : margUall qLift = margUall qC := by
    ext u; simp only [margUall]
    rw [← hsum_comp (fun x => qLift (u, x)) (fun x hx => hqLift_supp u x hx)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [qLift, (eC.symm x').2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  refine ⟨cStar, kU', fDet, qLift, hbC, hsC, hqLift_pmf, hqLift_supp, ?_, ?_⟩
  · intro u x; rw [hmU_lift]
    by_cases hx : f x = cStar
    · simp only [qLift, hx, ↓reduceDIte, hqC_det u (eC ⟨x, hx⟩), fDet]
      have hiff : eC ⟨x, hx⟩ = fDetC u ↔ x = (eC.symm (fDetC u)).1 := by
        constructor
        · intro heq; have := congrArg (fun t => (eC.symm t).1) heq; simpa using this
        · intro heq; apply eC.symm.injective; apply Subtype.ext; simpa using heq
      simp [hiff]
    · simp only [qLift, hx, ↓reduceDIte]
      have hne : x ≠ fDet u := fun heq => hx (heq ▸ (eC.symm (fDetC u)).2)
      simp [hne]
  · intro kU1 q1 hq1
    have h1 := hq0_max kU1 q1 hq1
    have h2 := hqC_max kU0 q0C hq0C_pmf
    linarith

/-! ### 17. Theorem 6 — Robust Approximate-Rank Cardinality Reduction (TV Continuity) -/

/-- Total variation distance `TV(P, Q) = (1/2) ∑_a |P(a) - Q(a)|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |P a - Q a|

/-- Entropy TV-continuity modulus `F_d(ε)`: `0` for `d ≤ 1`, `h(ε) + ε log(d - 1)` for `ε ≤ 1 - 1/d`,
and `log d` for `ε > 1 - 1/d`. -/
noncomputable def F_mod (d : ℕ) (ε : ℝ) : ℝ :=
  if d ≤ 1 then 0
  else if ε ≤ 1 - (d : ℝ)⁻¹ then binEnt ε + ε * Real.log ((d - 1 : ℕ) : ℝ)
  else Real.log (d : ℝ)

lemma F_mod_nonneg (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) : 0 ≤ F_mod d ε := by
  dsimp [F_mod]
  split_ifs with hd hle
  · exact le_refl 0
  · have hd2 : 2 ≤ d := by omega
    have hd1_ge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    have hε1 : ε ≤ 1 := by
      have : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
      linarith
    have hb : 0 ≤ binEnt ε := add_nonneg (Real.negMulLog_nonneg hε0 hε1)
      (Real.negMulLog_nonneg (by linarith) (by linarith))
    exact add_nonneg hb (mul_nonneg hε0 (Real.log_nonneg hd1_ge1))
  · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))

/-- Auxiliary upper bound: for `d ≥ 2` and `ε ∈ [0, 1]`, `binEnt ε + ε * log(d - 1) ≤ log d`,
with equality at `ε = 1 - 1/d`. -/
lemma binEnt_add_mul_log_le (d : ℕ) (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    binEnt ε + ε * Real.log ((d - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    have : d - 1 + 1 = d := by omega
    exact_mod_cast this
  -- Apply `log(u) ≤ u - 1` to `u = ((d-1)/d) / ε` (when `ε > 0`) and `u = (1/d) / (1-ε)` (when `1-ε > 0`)
  have h1 : Real.negMulLog ε + ε * Real.log ((d - 1 : ℕ) : ℝ) ≤ ε * Real.log (d : ℝ) + ((d - 1 : ℕ) : ℝ) / (d : ℝ) - ε := by
    rcases eq_or_lt_of_le hε0 with rfl | hεp
    · simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero, zero_add]
      exact div_nonneg (le_of_lt hd1_pos) (le_of_lt hd_pos)
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hd1_pos hd_pos) hεp)
      rw [Real.log_div (ne_of_gt (div_pos hd1_pos hd_pos)) (ne_of_gt hεp),
        Real.log_div (ne_of_gt hd1_pos) (ne_of_gt hd_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hεp)
      have hsimp : ε * (↑(d - 1) / ↑d / ε - 1) = ↑(d - 1) / ↑d - ε := by field_simp [ne_of_gt hεp]
      rw [hsimp] at hmul; simp only [Real.negMulLog]; linarith
  have h2 : Real.negMulLog (1 - ε) ≤ (1 - ε) * Real.log (d : ℝ) + 1 / (d : ℝ) - (1 - ε) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hε1) with h0 | h1p
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, zero_add, sub_zero]
      exact div_nonneg zero_le_one (le_of_lt hd_pos)
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos zero_lt_one hd_pos) h1p)
      rw [Real.log_div (ne_of_gt (div_pos zero_lt_one hd_pos)) (ne_of_gt h1p),
        Real.log_div one_ne_zero (ne_of_gt hd_pos), Real.log_one, zero_sub] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h1p)
      have hsimp : (1 - ε) * (1 / ↑d / (1 - ε) - 1) = 1 / ↑d - (1 - ε) := by field_simp [ne_of_gt h1p]
      rw [hsimp] at hmul; simp only [Real.negMulLog]; linarith
  have hfrac : ((d - 1 : ℕ) : ℝ) / (d : ℝ) + 1 / (d : ℝ) = 1 := by
    rw [← add_div, hd_eq, div_self (ne_of_gt hd_pos)]
  dsimp [binEnt]; linarith

lemma binEnt_add_mul_log_at_peak (d : ℕ) (hd : 2 ≤ d) :
    binEnt (1 - (d : ℝ)⁻¹) + (1 - (d : ℝ)⁻¹) * Real.log ((d - 1 : ℕ) : ℝ) = Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    have : d - 1 + 1 = d := by omega
    exact_mod_cast this
  have h1 : 1 - (d : ℝ)⁻¹ = ((d - 1 : ℕ) : ℝ) / (d : ℝ) := by
    field_simp [hd_ne]; rw [← hd_eq]; ring
  have h2 : 1 - (1 - (d : ℝ)⁻¹) = (d : ℝ)⁻¹ := by ring
  dsimp [binEnt]
  rw [h2, h1, Real.negMulLog, Real.negMulLog, Real.log_div (ne_of_gt hd1_pos) hd_ne, Real.log_inv]
  field_simp [hd_ne]; rw [← hd_eq]; ring

/-- Zero-calculus monotonicity of `F_mod d` on `[0, ∞)` via concavity of `binEnt`. -/
lemma F_mod_mono (d : ℕ) {ε₁ ε₂ : ℝ} (h0 : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) : F_mod d ε₁ ≤ F_mod d ε₂ := by
  dsimp [F_mod]
  split_ifs with hd h1 h2
  · exact le_refl 0
  · -- Both `≤ 1 - 1/d`: write `ε₂ = (1 - λ) ε₁ + λ (1 - 1/d)` and use concavity of `binEnt`!
    have hd2 : 2 ≤ d := by omega
    set peak : ℝ := 1 - (d : ℝ)⁻¹
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpeak_le1 : peak ≤ 1 := by have := inv_pos.mpr hd_pos; linarith
    by_cases hEq : ε₁ = peak
    · have : ε₂ = peak := le_antisymm h2 (hEq ▸ hle)
      rw [hEq, this]
    · have hdenom : 0 < peak - ε₁ := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hEq)))
      let t : ℝ := (ε₂ - ε₁) / (peak - ε₁)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdenom)
      have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (by linarith)
      have hconv : (1 - t) * ε₁ + t * peak = ε₂ := by dsimp [t]; field_simp [ne_of_gt hdenom]; ring
      have hconv1 : (1 - t) * (1 - ε₁) + t * (1 - peak) = 1 - ε₂ := by linarith
      have hj1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr h0)
        (Set.mem_Ici.mpr (show 0 ≤ peak by linarith)) (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
      have hj2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (show 0 ≤ 1 - ε₁ by linarith))
        (Set.mem_Ici.mpr (show 0 ≤ 1 - peak by linarith)) (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul, hconv, hconv1] at hj1 hj2
      have hpeak_ge : binEnt ε₁ + ε₁ * Real.log ((d - 1 : ℕ) : ℝ) ≤
          binEnt peak + peak * Real.log ((d - 1 : ℕ) : ℝ) := by
        rw [binEnt_add_mul_log_at_peak d hd2]
        exact binEnt_add_mul_log_le d hd2 h0 (by linarith)
      have hcomb : (1 - t) * (binEnt ε₁ + ε₁ * Real.log ((d - 1 : ℕ) : ℝ)) +
          t * (binEnt peak + peak * Real.log ((d - 1 : ℕ) : ℝ)) ≤
          binEnt ε₂ + ε₂ * Real.log ((d - 1 : ℕ) : ℝ) := by
        have hlin : (1 - t) * (ε₁ * Real.log ((d - 1 : ℕ) : ℝ)) + t * (peak * Real.log ((d - 1 : ℕ) : ℝ)) =
            ε₂ * Real.log ((d - 1 : ℕ) : ℝ) := by rw [← hconv]; ring
        dsimp [binEnt] at *; linarith
      nlinarith
  · exact binEnt_add_mul_log_le d (by omega) h0 (by
      have : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega)); linarith)
  · linarith
  · exact le_refl _

/-- **Entropy TV-Continuity via Maximal Coupling + Fano (`|H(P) - H(Q)| ≤ F_d(ε)`):**
For any two PMFs `P, Q : Fin d → ℝ` with `tvDist P Q ≤ ε`, `|entN P - entN Q| ≤ F_mod d ε`. -/
theorem entN_tv_continuity {d : ℕ} (P Q : Fin d → ℝ) (hP : IsPmf P) (hQ : IsPmf Q)
    {ε : ℝ} (hε : tvDist P Q ≤ ε) :
    |entN P - entN Q| ≤ F_mod d ε := by
  have htv_nn : 0 ≤ tvDist P Q := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hε0 : 0 ≤ ε := htv_nn.trans hε
  -- One-sided bound `entN P - entN Q ≤ F_mod d (tvDist P Q)` via maximal coupling!
  have honeside : ∀ (A B : Fin d → ℝ), IsPmf A → IsPmf B → entN A - entN B ≤ F_mod d (tvDist A B) := by
    intro A B hA hB
    by_cases hd1 : d ≤ 1
    · have hE0 : ∀ (R : Fin d → ℝ), IsPmf R → entN R = 0 := fun R hR => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
        · simp [entN]
        · have h1 : R 0 = 1 := by simpa using hR.2
          simp [entN, h1]
      rw [hE0 A hA, hE0 B hB, sub_self]; exact F_mod_nonneg d (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    · have hd2 : 2 ≤ d := by omega
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      set s : ℝ := ∑ x : Fin d, min (A x) (B x)
      have hs_eq : 1 - s = tvDist A B := by
        have hmin : ∀ x : Fin d, min (A x) (B x) = (A x + B x - |A x - B x|) / 2 := fun x => by
          rcases le_total (A x) (B x) with h | h
          · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
        simp only [s, hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          hA.2, hB.2, tvDist]
        ring
      have htv_nn' : 0 ≤ tvDist A B := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      by_cases hs1 : tvDist A B = 0
      · have hAB : A = B := by
          ext x
          have hsum0 : ∑ a : Fin d, |A a - B a| = 0 := by dsimp [tvDist] at hs1; linarith
          have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg _).mp hsum0 x (Finset.mem_univ x)
          exact sub_eq_zero.mp (abs_eq_zero.mp hx0)
        rw [hs1, hAB, sub_self]; exact F_mod_nonneg d (le_refl 0)
      · have htv_pos : 0 < tvDist A B := lt_of_le_of_ne htv_nn' (Ne.symm hs1)
        -- Maximal coupling `J (x, y)` with marginals `A, B` and `P(X ≠ Y) = tvDist A B`
        let J : Fin d × Fin d → ℝ := fun xy =>
          (if xy.1 = xy.2 then min (A xy.1) (B xy.1) else 0) +
          (A xy.1 - min (A xy.1) (B xy.1)) * (B xy.2 - min (A xy.2) (B xy.2)) / tvDist A B
        have hJ_nn : ∀ xy, 0 ≤ J xy := fun ⟨x, y⟩ => add_nonneg
          (by split_ifs <;> [exact le_min (hA.1 x) (hB.1 x); exact le_refl 0])
          (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))) (le_of_lt htv_pos))
        have hJ_m1 : ∀ x : Fin d, ∑ y : Fin d, J (x, y) = A x := fun x => by
          simp only [J, Finset.sum_add_distrib]
          have hdiag : ∑ y : Fin d, (if x = y then min (A x) (B x) else 0) = min (A x) (B x) := by
            rw [Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]
          have hoff : ∑ y : Fin d, (A x - min (A x) (B x)) * (B y - min (A y) (B y)) / tvDist A B =
              A x - min (A x) (B x) := by
            rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, hB.2]
            have : (1 : ℝ) - ∑ y : Fin d, min (A y) (B y) = tvDist A B := hs_eq
            rw [this, mul_div_cancel_right₀ _ (ne_of_gt htv_pos)]
          rw [hdiag, hoff]; ring
        have hJ_m2 : ∀ y : Fin d, ∑ x : Fin d, J (x, y) = B y := fun y => by
          simp only [J, Finset.sum_add_distrib]
          have hdiag : ∑ x : Fin d, (if x = y then min (A x) (B x) else 0) = min (A y) (B y) := by
            rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_univ y) h), if_pos rfl]
          have hoff : ∑ x : Fin d, (A x - min (A x) (B x)) * (B y - min (A y) (B y)) / tvDist A B =
              B y - min (A y) (B y) := by
            rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, hA.2]
            have : (1 : ℝ) - ∑ x : Fin d, min (A x) (B x) = tvDist A B := hs_eq
            rw [this, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt htv_pos)]
          rw [hdiag, hoff]; ring
        have hJ_pmf : IsPmf J := ⟨hJ_nn, by simp only [Fintype.sum_prod_type, hJ_m1, hA.2]⟩
        -- `entN A - entN B ≤ entN J - entN B` (since `entN A ≤ entN J`)
        have hA_le_J : entN A ≤ entN J := by
          have hle := entN_marg_fst_le J hJ_nn
          have : (fun x => ∑ y, J (x, y)) = A := funext hJ_m1
          rwa [this] at hle
        -- Upper bound 1: `entN A - entN B ≤ log d`
        have hle_log : entN A - entN B ≤ Real.log (d : ℝ) := by
          have h1 : entN A ≤ Real.log (d : ℝ) := by simpa [Fintype.card_fin] using entN_le_log_card A hA
          have h2 : 0 ≤ entN B := entN_nonneg B hB
          linarith
        -- Upper bound 2: `entN J - entN B ≤ binEnt (tvDist A B) + tvDist A B * log(d - 1)` via `condEntCY_le_fano`!
        let T_id : ∀ _j : Fin 1, Fin (d * d) → Fin d → ℝ := fun _ xy y =>
          if (finProdFinEquiv.symm xy).2 = y then 1 else 0
        have hT_id : ∀ j : Fin 1, IsStoch (T_id j) := fun _ =>
          ⟨fun xy y => by dsimp [T_id]; split_ifs <;> norm_num, fun xy => by simp [T_id]⟩
        let f_fst : Fin (d * d) → Fin d := fun xy => (finProdFinEquiv.symm xy).1
        let q_J : ((∀ _j : Fin 1, Fin 1) × Fin (d * d)) → ℝ := fun z => J (finProdFinEquiv.symm z.2)
        have hqJ_pmf : IsPmf q_J := by
          refine ⟨fun z => hJ_nn _, ?_⟩
          simp only [q_J, Fintype.sum_prod_type]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
          rw [Equiv.sum_comp finProdFinEquiv.symm J]; exact hJ_pmf.2
        have hfano := condEntCY_le_fano hd2 T_id hT_id f_fst q_J hqJ_pmf 0 id
        have hmCY : margCY T_id f_fst q_J 0 = J := by
          ext ⟨x, y⟩
          simp only [margCY, margXk, q_J, T_id, f_fst]
          have h1 : ∀ z : Fin (d * d), (∑ _u : (∀ _j : Fin 1, Fin 1), J (finProdFinEquiv.symm z)) =
              J (finProdFinEquiv.symm z) := fun z => by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
          simp_rw [h1]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single x (fun x' _ hne => Finset.sum_eq_zero fun y' _ => by simp [hne])
            (fun h => absurd (Finset.mem_univ x) h)]
          rw [Finset.sum_eq_single y (fun y' _ hne => by simp [hne])
            (fun h => absurd (Finset.mem_univ y) h)]
          simp
        have hmY : margYk T_id q_J 0 = B := by
          ext y
          simp only [margYk, margXk, q_J, T_id]
          have h1 : ∀ z : Fin (d * d), (∑ _u : (∀ _j : Fin 1, Fin 1), J (finProdFinEquiv.symm z)) =
              J (finProdFinEquiv.symm z) := fun z => by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
            simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
          simp_rw [h1]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          have h2 : ∀ x : Fin d, ∑ y' : Fin d, J (x, y') * (if y' = y then 1 else 0) = J (x, y) := fun x => by
            rw [Finset.sum_eq_single y (fun y' _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_univ y) h), if_pos rfl, mul_one]
          simp_rw [h2]; exact hJ_m2 y
        have herr : (∑ y : Fin d, ∑ x : Fin d, if id y = x then 0 else margCY T_id f_fst q_J 0 (x, y)) = tvDist A B := by
          rw [hmCY]
          have hdiag : ∀ x : Fin d, J (x, x) = min (A x) (B x) := fun x => by
            simp only [J, ↓reduceIte]
            have hprod0 : (A x - min (A x) (B x)) * (B x - min (A x) (B x)) = 0 := by
              rcases le_total (A x) (B x) with h | h
              · rw [min_eq_left h, sub_self, zero_mul]
              · rw [min_eq_right h, sub_self, mul_zero]
            rw [hprod0, zero_div, add_zero]
          have h1 : ∀ y : Fin d, (∑ x : Fin d, if y = x then 0 else J (x, y)) = B y - min (A y) (B y) := fun y => by
            have hsum_all := hJ_m2 y
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hsum_all
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), if_pos rfl, zero_add]
            have hrest : ∑ x ∈ Finset.univ.erase y, (if y = x then 0 else J (x, y)) =
                ∑ x ∈ Finset.univ.erase y, J (x, y) :=
              Finset.sum_congr rfl fun x hx => if_neg (Ne.symm (Finset.mem_erase.mp hx).1)
            rw [hrest, hdiag y] at *; linarith
          simp_rw [id, h1, Finset.sum_sub_distrib, hB.2]; exact hs_eq
        dsimp only at hfano
        rw [herr] at hfano
        simp only [condEntCY, hmCY, hmY] at hfano
        dsimp [F_mod]
        rw [if_neg hd1]
        split_ifs
        · linarith
        · exact hle_log
  have h1 : entN P - entN Q ≤ F_mod d ε := (honeside P Q hP hQ).trans (F_mod_mono d htv_nn hε)
  have htv_symm : tvDist Q P = tvDist P Q := by
    simp only [tvDist]; congr 1; refine Finset.sum_congr rfl fun a _ => abs_sub_comm _ _
  have h2 : entN Q - entN P ≤ F_mod d ε :=
    (honeside Q P hQ hP).trans (by rw [htv_symm]; exact F_mod_mono d htv_nn hε)
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Convexity of TV distance under mixtures: if `∀ x, tvDist (T x) (T' x) ≤ ε`, then
`tvDist (∑ x, p x * T x) (∑ x, p x * T' x) ≤ ε` for any PMF `p`. -/
lemma tvDist_mixture_le {m d : ℕ} (T T' : Fin m → Fin d → ℝ) (p : Fin m → ℝ) (hp : IsPmf p)
    {ε : ℝ} (hε : ∀ x : Fin m, tvDist (T x) (T' x) ≤ ε) :
    tvDist (fun y => ∑ x : Fin m, p x * T x y) (fun y => ∑ x : Fin m, p x * T' x y) ≤ ε := by
  dsimp [tvDist]
  have h1 : ∑ y : Fin d, |∑ x : Fin m, p x * T x y - ∑ x : Fin m, p x * T' x y| ≤
      ∑ x : Fin m, p x * ∑ y : Fin d, |T x y - T' x y| := by
    have hpt : ∀ y : Fin d, |∑ x : Fin m, p x * T x y - ∑ x : Fin m, p x * T' x y| ≤
        ∑ x : Fin m, p x * |T x y - T' x y| := fun y => by
      rw [← Finset.sum_sub_distrib]
      have hfactor : ∀ x : Fin m, p x * T x y - p x * T' x y = p x * (T x y - T' x y) := fun x => by ring
      simp_rw [hfactor]
      calc |∑ x : Fin m, p x * (T x y - T' x y)|
          ≤ ∑ x : Fin m, |p x * (T x y - T' x y)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : Fin m, p x * |T x y - T' x y| :=
            Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hp.1 x)]
    calc ∑ y : Fin d, |∑ x : Fin m, p x * T x y - ∑ x : Fin m, p x * T' x y|
        ≤ ∑ y : Fin d, ∑ x : Fin m, p x * |T x y - T' x y| := Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ x : Fin m, ∑ y : Fin d, p x * |T x y - T' x y| := Finset.sum_comm
      _ = ∑ x : Fin m, p x * ∑ y : Fin d, |T x y - T' x y| :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have h2 : (1 / 2 : ℝ) * ∑ x : Fin m, p x * ∑ y : Fin d, |T x y - T' x y| =
      ∑ x : Fin m, p x * tvDist (T x) (T' x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by dsimp [tvDist]; ring
  have h3 : ∑ x : Fin m, p x * tvDist (T x) (T' x) ≤ ∑ x : Fin m, p x * ε :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hε x) (hp.1 x)
  rw [← Finset.sum_mul, hp.2, one_mul] at h3
  linarith

/-- Sharp continuity weight `max {β, c, β - c}` for receiver terms `c * H(Y) - β * H(U, Y)`.
Equals `β` whenever `0 ≤ c ≤ β` (in particular, equals `1` for Marton-type weights `β = 1, c = 1 - b, b ∈ [0, 1]`). -/
def sharpWeight (c β : ℝ) : ℝ := max β (max c (β - c))

lemma sharpWeight_eq_beta {c β : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ β) : sharpWeight c β = β := by
  dsimp [sharpWeight]
  rw [max_eq_left (max_le hcb (by linarith))]

lemma sharpWeight_nonneg {c β : ℝ} (hβ : 0 ≤ β) : 0 ≤ sharpWeight c β :=
  le_trans hβ (le_max_left _ _)

/-- Fano/TV upper bound for conditional entropy of any joint PMF `P : Fin d × Fin d → ℝ`:
if `P(X ≠ Y) ≤ ε`, then `H(X | Y) = H(X, Y) - H(Y) ≤ F_mod d ε`. -/
lemma entN_pair_cond_le_F_mod {d : ℕ} (P : Fin d × Fin d → ℝ) (hP : IsPmf P)
    {ε : ℝ} (hε : (∑ y : Fin d, ∑ x : Fin d, if y = x then 0 else P (x, y)) ≤ ε) :
    entN P - entN (fun y : Fin d => ∑ x : Fin d, P (x, y)) ≤ F_mod d ε := by
  set pErr : ℝ := ∑ y : Fin d, ∑ x : Fin d, if y = x then 0 else P (x, y)
  have hpErr_nn : 0 ≤ pErr := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => by
    split_ifs <;> [exact le_refl 0; exact hP.1 (x, y)]
  have hε0 : 0 ≤ ε := hpErr_nn.trans hε
  have honeside : entN P - entN (fun y : Fin d => ∑ x : Fin d, P (x, y)) ≤ F_mod d pErr := by
    by_cases hd1 : d ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
      · simp [entN, F_mod]
      · have h1 : P (0, 0) = 1 := by simpa [Fintype.sum_prod_type] using hP.2
        simp [entN, F_mod, Fintype.sum_prod_type, h1]
    · have hd2 : 2 ≤ d := by omega
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      let T_id : ∀ _j : Fin 1, Fin (d * d) → Fin d → ℝ := fun _ xy y =>
        if (finProdFinEquiv.symm xy).2 = y then 1 else 0
      have hT_id : ∀ j : Fin 1, IsStoch (T_id j) := fun _ =>
        ⟨fun xy y => by dsimp [T_id]; split_ifs <;> norm_num, fun xy => by simp [T_id]⟩
      let f_fst : Fin (d * d) → Fin d := fun xy => (finProdFinEquiv.symm xy).1
      let q_P : ((∀ _j : Fin 1, Fin 1) × Fin (d * d)) → ℝ := fun z => P (finProdFinEquiv.symm z.2)
      have hqP_pmf : IsPmf q_P := by
        refine ⟨fun z => hP.1 _, ?_⟩
        simp only [q_P, Fintype.sum_prod_type]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
        simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
        rw [Equiv.sum_comp finProdFinEquiv.symm P]; exact hP.2
      have hfano := condEntCY_le_fano hd2 T_id hT_id f_fst q_P hqP_pmf 0 id
      have hmCY : margCY T_id f_fst q_P 0 = P := by
        ext ⟨x, y⟩
        simp only [margCY, margXk, q_P, T_id, f_fst]
        have h1 : ∀ z : Fin (d * d), (∑ _u : (∀ _j : Fin 1, Fin 1), P (finProdFinEquiv.symm z)) =
            P (finProdFinEquiv.symm z) := fun z => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
        simp_rw [h1]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single x (fun x' _ hne => Finset.sum_eq_zero fun y' _ => by simp [hne])
          (fun h => absurd (Finset.mem_univ x) h)]
        rw [Finset.sum_eq_single y (fun y' _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ y) h)]
        simp
      have hmY : margYk T_id q_P 0 = fun y : Fin d => ∑ x : Fin d, P (x, y) := by
        ext y
        simp only [margYk, margXk, q_P, T_id]
        have h1 : ∀ z : Fin (d * d), (∑ _u : (∀ _j : Fin 1, Fin 1), P (finProdFinEquiv.symm z)) =
            P (finProdFinEquiv.symm z) := fun z => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
          simp only [Fintype.card_fin, Finset.prod_const_one, one_smul]
        simp_rw [h1]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        have h2 : ∀ x : Fin d, ∑ y' : Fin d, P (x, y') * (if y' = y then 1 else 0) = P (x, y) := fun x => by
          rw [Finset.sum_eq_single y (fun y' _ hne => by simp [hne])
            (fun h => absurd (Finset.mem_univ y) h), if_pos rfl, mul_one]
        simp_rw [h2]
      have hle_log : entN P - entN (fun y : Fin d => ∑ x : Fin d, P (x, y)) ≤ Real.log (d : ℝ) := by
        -- `H(X, Y) - H(Y) ≤ H(X) ≤ log d` by subadditivity `entN P ≤ entN pX + entN pY`!
        let P' : Fin d × Unit × Fin d → ℝ := fun z => P (z.1, z.2.2)
        have hP'_pmf : IsPmf P' := by
          refine ⟨fun z => hP.1 _, ?_⟩
          simp only [P', Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
          simpa [Fintype.sum_prod_type] using hP.2
        have hmi := entN_cond_mi_nonneg P' hP'_pmf
        -- Actually use `entN_cond_mi_nonneg` with `C = Unit`, `A = Fin d`, `B = Fin d`!
        let Q3 : Fin d × Fin d × Unit → ℝ := fun z => P (z.1, z.2.1)
        have hQ3_pmf : IsPmf Q3 := by
          refine ⟨fun z => hP.1 _, ?_⟩
          simp only [Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
          simpa [Fintype.sum_prod_type] using hP.2
        have hsub := entN_cond_mi_nonneg Q3 hQ3_pmf
        have hC0 : entN (fun _ : Unit => ∑ a : Fin d, ∑ b : Fin d, Q3 (a, b, ())) = 0 := by
          have hsum1 : (∑ a : Fin d, ∑ b : Fin d, Q3 (a, b, ())) = 1 := by
            simpa [Q3, Fintype.sum_prod_type] using hP.2
          simp [entN, hsum1]
        have hEQ3 : entN Q3 = entN P := by
          simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        have hEA : entN (fun ac : Fin d × Unit => ∑ b : Fin d, Q3 (ac.1, b, ac.2)) =
            entN (fun x : Fin d => ∑ y : Fin d, P (x, y)) := by
          simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        have hEB : entN (fun bc : Fin d × Unit => ∑ a : Fin d, Q3 (a, bc.1, bc.2)) =
            entN (fun y : Fin d => ∑ x : Fin d, P (x, y)) := by
          simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        rw [hC0, hEQ3, hEA, hEB, zero_add] at hsub
        have hpX_pmf : IsPmf (fun x : Fin d => ∑ y : Fin d, P (x, y)) :=
          ⟨fun x => Finset.sum_nonneg fun y _ => hP.1 (x, y), by simpa [Fintype.sum_prod_type] using hP.2⟩
        have hlog : entN (fun x : Fin d => ∑ y : Fin d, P (x, y)) ≤ Real.log (d : ℝ) := by
          simpa [Fintype.card_fin] using entN_le_log_card _ hpX_pmf
        linarith
      dsimp only [condEntCY] at hfano
      rw [hmCY, hmY] at hfano
      dsimp [F_mod]; rw [if_neg hd1]
      split_ifs
      · exact hfano
      · exact hle_log
  exact honeside.trans (F_mod_mono d hpErr_nn hε)

/-- Maximal coupling of two finite PMFs `A, B : Fin d → ℝ` achieving `P(Y₁ ≠ Y₂) = tvDist A B`. -/
noncomputable def maxCouplingRow {d : ℕ} (A B : Fin d → ℝ) (xy : Fin d × Fin d) : ℝ :=
  if tvDist A B = 0 then (if xy.1 = xy.2 then A xy.1 else 0)
  else (if xy.1 = xy.2 then min (A xy.1) (B xy.1) else 0) +
       (A xy.1 - min (A xy.1) (B xy.1)) * (B xy.2 - min (A xy.2) (B xy.2)) / tvDist A B

lemma maxCouplingRow_spec {d : ℕ} {A B : Fin d → ℝ} (hA : IsPmf A) (hB : IsPmf B) :
    (∀ xy : Fin d × Fin d, 0 ≤ maxCouplingRow A B xy) ∧
    (∀ x : Fin d, ∑ y : Fin d, maxCouplingRow A B (x, y) = A x) ∧
    (∀ y : Fin d, ∑ x : Fin d, maxCouplingRow A B (x, y) = B y) ∧
    (∑ y : Fin d, ∑ x : Fin d, if y = x then 0 else maxCouplingRow A B (x, y)) = tvDist A B := by
  have htv_nn : 0 ≤ tvDist A B := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  by_cases h0 : tvDist A B = 0
  · have hAB : A = B := by
      ext x
      have hsum0 : ∑ a : Fin d, |A a - B a| = 0 := by dsimp [tvDist] at h0; linarith
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg _).mp hsum0 x (Finset.mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp hx0)
    refine ⟨fun ⟨x, y⟩ => by simp only [maxCouplingRow, h0, ↓reduceIte]; split_ifs <;> [exact hA.1 x; exact le_refl 0],
      fun x => by
        simp only [maxCouplingRow, h0, ↓reduceIte]
        rw [Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ x) h), if_pos rfl],
      fun y => by
        simp only [maxCouplingRow, h0, ↓reduceIte]
        rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h), if_pos rfl, hAB],
      ?_⟩
    rw [h0]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    simp only [maxCouplingRow, h0, ↓reduceIte]
    by_cases hxy : y = x <;> simp [hxy, eq_comm]
  · have htv_pos : 0 < tvDist A B := lt_of_le_of_ne htv_nn (Ne.symm h0)
    have hs_eq : 1 - ∑ x : Fin d, min (A x) (B x) = tvDist A B := by
      have hmin : ∀ x : Fin d, min (A x) (B x) = (A x + B x - |A x - B x|) / 2 := fun x => by
        rcases le_total (A x) (B x) with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      simp only [hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA.2, hB.2, tvDist]
      ring
    have hm1 : ∀ x : Fin d, ∑ y : Fin d, maxCouplingRow A B (x, y) = A x := fun x => by
      simp only [maxCouplingRow, h0, ↓reduceIte, Finset.sum_add_distrib]
      have hdiag : ∑ y : Fin d, (if x = y then min (A x) (B x) else 0) = min (A x) (B x) := by
        rw [Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]
      have hoff : ∑ y : Fin d, (A x - min (A x) (B x)) * (B y - min (A y) (B y)) / tvDist A B =
          A x - min (A x) (B x) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, hB.2, hs_eq,
          mul_div_cancel_right₀ _ (ne_of_gt htv_pos)]
      rw [hdiag, hoff]; ring
    have hm2 : ∀ y : Fin d, ∑ x : Fin d, maxCouplingRow A B (x, y) = B y := fun y => by
      simp only [maxCouplingRow, h0, ↓reduceIte, Finset.sum_add_distrib]
      have hdiag : ∑ x : Fin d, (if x = y then min (A x) (B x) else 0) = min (A y) (B y) := by
        rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne])
          (fun h => absurd (Finset.mem_univ y) h), if_pos rfl]
      have hoff : ∑ x : Fin d, (A x - min (A x) (B x)) * (B y - min (A y) (B y)) / tvDist A B =
          B y - min (A y) (B y) := by
        rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, hA.2, hs_eq,
          mul_comm, mul_div_cancel_right₀ _ (ne_of_gt htv_pos)]
      rw [hdiag, hoff]; ring
    refine ⟨fun ⟨x, y⟩ => by
      simp only [maxCouplingRow, h0, ↓reduceIte]
      exact add_nonneg (by split_ifs <;> [exact le_min (hA.1 x) (hB.1 x); exact le_refl 0])
        (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))) (le_of_lt htv_pos)),
      hm1, hm2, ?_⟩
    have hdiag : ∀ x : Fin d, maxCouplingRow A B (x, x) = min (A x) (B x) := fun x => by
      simp only [maxCouplingRow, h0, ↓reduceIte]
      have hprod0 : (A x - min (A x) (B x)) * (B x - min (A x) (B x)) = 0 := by
        rcases le_total (A x) (B x) with h | h
        · rw [min_eq_left h, sub_self, zero_mul]
        · rw [min_eq_right h, sub_self, mul_zero]
      rw [hprod0, zero_div, add_zero]
    have h1 : ∀ y : Fin d, (∑ x : Fin d, if y = x then 0 else maxCouplingRow A B (x, y)) = B y - min (A y) (B y) := fun y => by
      have hsum_all := hm2 y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)] at hsum_all
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), if_pos rfl, zero_add]
      have hrest : ∑ x ∈ Finset.univ.erase y, (if y = x then 0 else maxCouplingRow A B (x, y)) =
          ∑ x ∈ Finset.univ.erase y, maxCouplingRow A B (x, y) :=
        Finset.sum_congr rfl fun x hx => if_neg (Ne.symm (Finset.mem_erase.mp hx).1)
      rw [hrest, hdiag y] at *; linarith
    simp_rw [h1, Finset.sum_sub_distrib, hB.2]; exact hs_eq

/-- **Sharp 3-Variable Receiver Continuity Lemma (`sharp_receiver_diff_of_coupling`):**
For any joint PMF `J` on `(U, Y₁, Y₂)` with `H(Y₁ | Y₂) ≤ F` and `H(Y₂ | Y₁) ≤ F` (`0 ≤ β, 0 ≤ F`),
`|c * (H(Y₁) - H(Y₂)) - β * (H(U, Y₁) - H(U, Y₂))| ≤ sharpWeight c β * F`. -/
lemma sharp_receiver_diff_of_coupling {α γ : Type*} [Fintype α] [Fintype γ]
    (J : α × γ × γ → ℝ) (hJ : IsPmf J) (c β F : ℝ) (hβ : 0 ≤ β) (hF : 0 ≤ F)
    (hA : entN (fun yy : γ × γ => ∑ u : α, J (u, yy.1, yy.2)) -
          entN (fun y2 : γ => ∑ u : α, ∑ y1 : γ, J (u, y1, y2)) ≤ F)
    (hB : entN (fun yy : γ × γ => ∑ u : α, J (u, yy.1, yy.2)) -
          entN (fun y1 : γ => ∑ u : α, ∑ y2 : γ, J (u, y1, y2)) ≤ F) :
    |c * (entN (fun y1 : γ => ∑ u : α, ∑ y2 : γ, J (u, y1, y2)) -
          entN (fun y2 : γ => ∑ u : α, ∑ y1 : γ, J (u, y1, y2))) -
     β * (entN (fun uy1 : α × γ => ∑ y2 : γ, J (uy1.1, uy1.2, y2)) -
          entN (fun uy2 : α × γ => ∑ y1 : γ, J (uy2.1, y1, uy2.2)))| ≤ sharpWeight c β * F := by
  set A := entN (fun yy : γ × γ => ∑ u : α, J (u, yy.1, yy.2)) -
           entN (fun y2 : γ => ∑ u : α, ∑ y1 : γ, J (u, y1, y2))
  set B := entN (fun yy : γ × γ => ∑ u : α, J (u, yy.1, yy.2)) -
           entN (fun y1 : γ => ∑ u : α, ∑ y2 : γ, J (u, y1, y2))
  set Au := entN J - entN (fun uy2 : α × γ => ∑ y1 : γ, J (uy2.1, y1, uy2.2))
  set Bu := entN J - entN (fun uy1 : α × γ => ∑ y2 : γ, J (uy1.1, uy1.2, y2))
  -- `0 ≤ Au` via `entN_marg_fst_le`
  have hAu_nn : 0 ≤ Au := by
    let e : (α × γ) × γ ≃ α × γ × γ :=
      { toFun := fun z => (z.1.1, z.2, z.1.2)
        invFun := fun z => ((z.1, z.2.2), z.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hle := entN_marg_fst_le (fun z : (α × γ) × γ => J (e z)) (fun z => hJ.1 (e z))
    have hEq : entN (fun z : (α × γ) × γ => J (e z)) = entN J := by
      simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    rw [hEq] at hle
    exact sub_nonneg.mpr hle
  -- `0 ≤ Bu` via `entN_marg_fst_le`
  have hBu_nn : 0 ≤ Bu := by
    let e : (α × γ) × γ ≃ α × γ × γ :=
      { toFun := fun z => (z.1.1, z.1.2, z.2)
        invFun := fun z => ((z.1, z.2.1), z.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hle := entN_marg_fst_le (fun z : (α × γ) × γ => J (e z)) (fun z => hJ.1 (e z))
    have hEq : entN (fun z : (α × γ) × γ => J (e z)) = entN J := by
      simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    rw [hEq] at hle
    exact sub_nonneg.mpr hle
  -- `Au ≤ A` via `entN_cond_mi_nonneg` on `J`
  have hAu_le : Au ≤ A := by
    have hmi := entN_cond_mi_nonneg J hJ
    linarith
  -- `Bu ≤ B` via `entN_cond_mi_nonneg` on `J` with `Y₁, Y₂` swapped
  have hBu_le : Bu ≤ B := by
    let eSwap : α × γ × γ ≃ α × γ × γ :=
      { toFun := fun z => (z.1, z.2.2, z.2.1)
        invFun := fun z => (z.1, z.2.2, z.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hJswap_pmf : IsPmf (fun z => J (eSwap z)) := ⟨fun z => hJ.1 _, by
      rw [Equiv.sum_comp eSwap J]; exact hJ.2⟩
    have hmi := entN_cond_mi_nonneg (fun z => J (eSwap z)) hJswap_pmf
    have hEJ : entN (fun z => J (eSwap z)) = entN J := by
      simp only [entN]; exact Equiv.sum_comp eSwap (fun z => Real.negMulLog (J z))
    have hE12 : entN (fun bc : γ × γ => ∑ u : α, J (eSwap (u, bc.1, bc.2))) =
        entN (fun yy : γ × γ => ∑ u : α, J (u, yy.1, yy.2)) := by
      let eP : γ × γ ≃ γ × γ := Equiv.prodComm γ γ
      simp only [entN, eSwap]
      exact Equiv.sum_comp eP (fun yy => Real.negMulLog (∑ u : α, J (u, yy.1, yy.2)))
    rw [hEJ, hE12] at hmi
    simp only [eSwap, Equiv.coe_fn_mk] at hmi
    linarith
  have hA_nn : 0 ≤ A := hAu_nn.trans hAu_le
  have hB_nn : 0 ≤ B := hBu_nn.trans hBu_le
  have hΔ_eq : c * (entN (fun y1 : γ => ∑ u : α, ∑ y2 : γ, J (u, y1, y2)) -
                    entN (fun y2 : γ => ∑ u : α, ∑ y1 : γ, J (u, y1, y2))) -
               β * (entN (fun uy1 : α × γ => ∑ y2 : γ, J (uy1.1, uy1.2, y2)) -
                    entN (fun uy2 : α × γ => ∑ y1 : γ, J (uy2.1, y1, uy2.2))) =
               c * (A - B) - β * (Au - Bu) := by ring
  rw [hΔ_eq, abs_le]
  have hW_β : β ≤ sharpWeight c β := le_max_left _ _
  have hW_c : c ≤ sharpWeight c β := le_trans (le_max_left _ _) (le_max_right _ _)
  have hW_bc : β - c ≤ sharpWeight c β := le_trans (le_max_right _ _) (le_max_right _ _)
  have hβAu : 0 ≤ β * Au := mul_nonneg hβ hAu_nn
  have hβBu : 0 ≤ β * Bu := mul_nonneg hβ hBu_nn
  have hβAu_le : β * Au ≤ β * A := mul_le_mul_of_nonneg_left hAu_le hβ
  have hβBu_le : β * Bu ≤ β * B := mul_le_mul_of_nonneg_left hBu_le hβ
  have hUpper : c * (A - B) - β * (Au - Bu) ≤ c * A + (β - c) * B := by linarith
  have hLower : -(c * (A - B) - β * (Au - Bu)) ≤ (β - c) * A + c * B := by linarith
  have hbound_lin : ∀ (X Y : ℝ), 0 ≤ X → X ≤ F → 0 ≤ Y → Y ≤ F →
      c * X + (β - c) * Y ≤ sharpWeight c β * F := fun X Y hX0 hXF hY0 hYF => by
    rcases le_or_gt c 0 with hc0 | hc0
    · have h1 : c * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hX0
      have h2 : (β - c) * Y ≤ (β - c) * F := mul_le_mul_of_nonneg_left hYF (by linarith)
      have h3 : (β - c) * F ≤ sharpWeight c β * F := mul_le_mul_of_nonneg_right hW_bc hF
      linarith
    · rcases le_or_gt c β with hcb | hcb
      · have h1 : c * X ≤ c * F := mul_le_mul_of_nonneg_left hXF (le_of_lt hc0)
        have h2 : (β - c) * Y ≤ (β - c) * F := mul_le_mul_of_nonneg_left hYF (by linarith)
        have h3 : β * F ≤ sharpWeight c β * F := mul_le_mul_of_nonneg_right hW_β hF
        linarith
      · have h1 : c * X ≤ c * F := mul_le_mul_of_nonneg_left hXF (le_of_lt hc0)
        have h2 : (β - c) * Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hY0
        have h3 : c * F ≤ sharpWeight c β * F := mul_le_mul_of_nonneg_right hW_c hF
        linarith
  have h1 := hbound_lin A B hA_nn hA hB_nn hB
  have h2 := hbound_lin B A hB_nn hB hA_nn hA
  constructor <;> linarith

/-- **Theorem 6 (Part 1 — Sharp Uniform Functional Continuity `G_k_tv_continuity`):**
For any two row-stochastic channels `T, T'` with `∀ j x, tvDist (T j x) (T' j x) ≤ ε j`,
and EVERY finite `kU` and PMF `q` (independent of auxiliary alphabet sizes!),
`|G_k T c β a q - G_k T' c β a q| ≤ ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)`. -/
theorem G_k_tv_continuity {k m : ℕ} {kY kU : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (a : Fin m → ℝ)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hq : IsPmf q) :
    |G_k T c β a q - G_k T' c β a q| ≤ ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  have hε_nn : ∀ j : Fin k, 0 ≤ ε j := fun j => by
    have hm : 0 < m := by
      by_contra h; have h0 : m = 0 := by omega
      subst h0; have := hq.2; simp at this
    exact (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε j ⟨0, hm⟩)
  have hterm : ∀ j : Fin k,
      |c j * (entN (margYk T q j) - entN (margYk T' q j)) -
       β j * (entN (margUYk T q j) - entN (margUYk T' q j))| ≤
        sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
    intro j
    -- Build the conditional maximal coupling `J (uj, y1, y2) = ∑ x, p_{U_j, X}(uj, x) * maxCouplingRow (T j x) (T' j x) (y1, y2)`
    let pUX : Fin (kU j) × Fin m → ℝ := fun ux =>
      ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = ux.1 then q (u, ux.2) else 0
    have hpUX : IsPmf pUX := by
      refine ⟨fun ux => Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
      simp only [pUX, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have h1 : ∀ x, ∑ uj : Fin (kU j), ∑ u : (∀ l : Fin k, Fin (kU l)), (if u j = uj then q (u, x) else 0) =
          ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, x) := fun x => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
    have hsumU_pUX : ∀ x : Fin m, ∑ uj : Fin (kU j), pUX (uj, x) = margXk q x := fun x => by
      simp only [pUX, margXk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hspec : ∀ x : Fin m,
        (∀ xy, 0 ≤ maxCouplingRow (T j x) (T' j x) xy) ∧
        (∀ y1, ∑ y2, maxCouplingRow (T j x) (T' j x) (y1, y2) = T j x y1) ∧
        (∀ y2, ∑ y1, maxCouplingRow (T j x) (T' j x) (y1, y2) = T' j x y2) ∧
        (∑ y2, ∑ y1, if y2 = y1 then 0 else maxCouplingRow (T j x) (T' j x) (y1, y2)) = tvDist (T j x) (T' j x) :=
      fun x => maxCouplingRow_spec ⟨(hT j).1 x, (hT j).2 x⟩ ⟨(hT' j).1 x, (hT' j).2 x⟩
    let J : Fin (kU j) × Fin (kY j) × Fin (kY j) → ℝ := fun z =>
      ∑ x : Fin m, pUX (z.1, x) * maxCouplingRow (T j x) (T' j x) (z.2.1, z.2.2)
    have hJ_pmf : IsPmf J := by
      refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hpUX.1 _) ((hspec x).1 _), ?_⟩
      simp only [J, Fintype.sum_prod_type]
      have h1 : ∀ uj : Fin (kU j), ∑ y1 : Fin (kY j), ∑ y2 : Fin (kY j),
          ∑ x : Fin m, pUX (uj, x) * maxCouplingRow (T j x) (T' j x) (y1, y2) = ∑ x : Fin m, pUX (uj, x) := fun uj => by
        have hinner : ∀ y1, ∑ y2 : Fin (kY j), ∑ x : Fin m, pUX (uj, x) * maxCouplingRow (T j x) (T' j x) (y1, y2) =
            ∑ x : Fin m, pUX (uj, x) * T j x y1 := fun y1 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
            rw [← Finset.mul_sum, (hspec x).2.1 y1]
        simp_rw [hinner]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT j).2 x, mul_one]
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpUX.2
    have hmUY1 : (fun uy1 : Fin (kU j) × Fin (kY j) => ∑ y2 : Fin (kY j), J (uy1.1, uy1.2, y2)) = margUYk T q j := by
      ext ⟨uj, y1⟩; simp only [J, margUYk]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin m, ∑ y2 : Fin (kY j), pUX (uj, x) * maxCouplingRow (T j x) (T' j x) (y1, y2) =
          pUX (uj, x) * T j x y1 := fun x => by rw [← Finset.mul_sum, (hspec x).2.1 y1]
      simp_rw [h1, pUX, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hmUY2 : (fun uy2 : Fin (kU j) × Fin (kY j) => ∑ y1 : Fin (kY j), J (uy2.1, y1, uy2.2)) = margUYk T' q j := by
      ext ⟨uj, y2⟩; simp only [J, margUYk]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin m, ∑ y1 : Fin (kY j), pUX (uj, x) * maxCouplingRow (T j x) (T' j x) (y1, y2) =
          pUX (uj, x) * T' j x y2 := fun x => by rw [← Finset.mul_sum, (hspec x).2.2.1 y2]
      simp_rw [h1, pUX, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hmY12 : (fun yy : Fin (kY j) × Fin (kY j) => ∑ uj : Fin (kU j), J (uj, yy.1, yy.2)) =
        fun yy => ∑ x : Fin m, margXk q x * maxCouplingRow (T j x) (T' j x) yy := by
      ext ⟨y1, y2⟩; simp only [J]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hsumU_pUX x]
    have hmY1 : (fun y1 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin (kY j), J (uj, y1, y2)) = margYk T q j := by
      ext y1
      have h1 : (∑ uj : Fin (kU j), ∑ y2 : Fin (kY j), J (uj, y1, y2)) =
          ∑ y2 : Fin (kY j), ∑ uj : Fin (kU j), J (uj, y1, y2) := Finset.sum_comm
      rw [h1]; simp_rw [congr_fun hmY12 (_, _)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hspec x).2.1 y1]
    have hmY2 : (fun y2 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin (kY j), J (uj, y1, y2)) = margYk T' q j := by
      ext y2
      have h1 : (∑ uj : Fin (kU j), ∑ y1 : Fin (kY j), J (uj, y1, y2)) =
          ∑ y1 : Fin (kY j), ∑ uj : Fin (kU j), J (uj, y1, y2) := Finset.sum_comm
      rw [h1]; simp_rw [congr_fun hmY12 (_, _)]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hspec x).2.2.1 y2]
    let P12 : Fin (kY j) × Fin (kY j) → ℝ := fun yy => ∑ uj : Fin (kU j), J (uj, yy.1, yy.2)
    have hP12_pmf : IsPmf P12 := ⟨fun yy => Finset.sum_nonneg fun uj _ => hJ_pmf.1 _, by
      simp only [P12, Fintype.sum_prod_type]
      have h1 : ∀ y1, ∑ y2 : Fin (kY j), ∑ uj : Fin (kU j), J (uj, y1, y2) =
          ∑ uj : Fin (kU j), ∑ y2 : Fin (kY j), J (uj, y1, y2) := fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hJ_pmf.2⟩
    have herr_le : (∑ y2 : Fin (kY j), ∑ y1 : Fin (kY j), if y2 = y1 then 0 else P12 (y1, y2)) ≤ ε j := by
      have hP12_eq : ∀ y1 y2, P12 (y1, y2) = ∑ x : Fin m, margXk q x * maxCouplingRow (T j x) (T' j x) (y1, y2) :=
        fun y1 y2 => congr_fun hmY12 (y1, y2)
      have hpX_sum : ∑ x : Fin m, margXk q x = 1 := by
        simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
      have hrew : (∑ y2 : Fin (kY j), ∑ y1 : Fin (kY j), if y2 = y1 then 0 else P12 (y1, y2)) =
          ∑ x : Fin m, margXk q x * tvDist (T j x) (T' j x) := by
        simp_rw [hP12_eq]
        have hpull : ∀ y2 y1, (if y2 = y1 then (0 : ℝ) else ∑ x : Fin m, margXk q x * maxCouplingRow (T j x) (T' j x) (y1, y2)) =
            ∑ x : Fin m, if y2 = y1 then 0 else margXk q x * maxCouplingRow (T j x) (T' j x) (y1, y2) := fun y2 y1 => by
          split_ifs <;> simp
        simp_rw [hpull]
        have hswap1 : ∀ y2, ∑ y1 : Fin (kY j), ∑ x : Fin m, (if y2 = y1 then (0 : ℝ) else margXk q x * maxCouplingRow (T j x) (T' j x) (y1, y2)) =
            ∑ x : Fin m, ∑ y1 : Fin (kY j), if y2 = y1 then 0 else margXk q x * maxCouplingRow (T j x) (T' j x) (y1, y2) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← (hspec x).2.2.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y2 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y1 _ => by split_ifs <;> simp
      rw [hrew]
      calc ∑ x : Fin m, margXk q x * tvDist (T j x) (T' j x)
          ≤ ∑ x : Fin m, margXk q x * ε j := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hε j x) (margXk_nonneg hq x)
        _ = ε j := by rw [← Finset.sum_mul, hpX_sum, one_mul]
    have hA : entN P12 - entN (fun y2 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin (kY j), J (uj, y1, y2)) ≤ F_mod (kY j) (ε j) := by
      have hEq : (fun y2 : Fin (kY j) => ∑ y1 : Fin (kY j), P12 (y1, y2)) =
          fun y2 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin (kY j), J (uj, y1, y2) := by
        ext y2; simp only [P12]; exact Finset.sum_comm
      rw [← hEq]; exact entN_pair_cond_le_F_mod P12 hP12_pmf herr_le
    have hB : entN P12 - entN (fun y1 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin (kY j), J (uj, y1, y2)) ≤ F_mod (kY j) (ε j) := by
      let P21 : Fin (kY j) × Fin (kY j) → ℝ := fun yy => P12 (yy.2, yy.1)
      have hP21_pmf : IsPmf P21 := ⟨fun yy => hP12_pmf.1 _,
        (Equiv.sum_comp (Equiv.prodComm _ _) P12).trans hP12_pmf.2⟩
      have hEP : entN P21 = entN P12 := by
        simp only [entN, P21]; exact Equiv.sum_comp (Equiv.prodComm _ _) (fun yy => Real.negMulLog (P12 yy))
      have hEq : (fun y1 : Fin (kY j) => ∑ y2 : Fin (kY j), P21 (y2, y1)) =
          fun y1 : Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin (kY j), J (uj, y1, y2) := by
        ext y1; simp only [P21, P12]; exact Finset.sum_comm
      have herr21 : (∑ y1 : Fin (kY j), ∑ y2 : Fin (kY j), if y1 = y2 then 0 else P21 (y2, y1)) ≤ ε j := by
        have hswap : (∑ y1 : Fin (kY j), ∑ y2 : Fin (kY j), if y1 = y2 then 0 else P21 (y2, y1)) =
            ∑ y2 : Fin (kY j), ∑ y1 : Fin (kY j), if y2 = y1 then 0 else P12 (y1, y2) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y1 _ => by
            simp only [P21, eq_comm]
        rw [hswap]; exact herr_le
      have hf := entN_pair_cond_le_F_mod P21 hP21_pmf herr21
      rw [hEP, hEq] at hf; exact hf
    have hsharp := sharp_receiver_diff_of_coupling J hJ_pmf (c j) (β j) (F_mod (kY j) (ε j))
      (hβ j) (F_mod_nonneg (kY j) (hε_nn j)) hA hB
    rwa [hmY1, hmY2, hmUY1, hmUY2] at hsharp
  have hG_diff : G_k T c β a q - G_k T' c β a q =
      ∑ j : Fin k, (c j * (entN (margYk T q j) - entN (margYk T' q j)) -
        β j * (entN (margUYk T q j) - entN (margUYk T' q j))) := by
    simp only [G_k, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hG_diff]
  calc |∑ j : Fin k, (c j * (entN (margYk T q j) - entN (margYk T' q j)) -
          β j * (entN (margUYk T q j) - entN (margUYk T' q j)))|
      ≤ ∑ j : Fin k, |c j * (entN (margYk T q j) - entN (margYk T' q j)) -
          β j * (entN (margUYk T q j) - entN (margUYk T' q j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := Finset.sum_le_sum fun j _ => hterm j

/-- **Theorem 6 (Part 2 — Sharp Value-Function Continuity `M_tv_continuity`):**
`|M_k T c β a - M_k T' c β a| ≤ ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)`. -/
theorem M_tv_continuity {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j) :
    |M_k T c β a - M_k T' c β a| ≤ ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  rcases G_k_subset_cardinality_reduction hm T hT c β hβ hbc a with ⟨kU1, _, q1, _, _, hq1, _, hmax1⟩
  rcases G_k_subset_cardinality_reduction hm T' hT' c β hβ hbc a with ⟨kU2, _, q2, _, _, hq2, _, hmax2⟩
  rw [M_k_eq_of_max T c β a hq1 hmax1, M_k_eq_of_max T' c β a hq2 hmax2]
  have hd1 := G_k_tv_continuity T T' hT hT' c β (fun j => by linarith [hβ j]) a ε hε q1 hq1
  have hd2 := G_k_tv_continuity T T' hT hT' c β (fun j => by linarith [hβ j]) a ε hε q2 hq2
  have h1 := hmax2 kU1 q1 hq1
  have h2 := hmax1 kU2 q2 hq2
  rw [abs_le] at hd1 hd2 ⊢
  constructor <;> linarith

/-- **Theorem 6 (Part 3 — Sharp Surrogate Optimizer Guarantee `surrogate_optimizer_guarantee`):**
If `qHat` is a global maximizer of `G_k` on the surrogate channel `T'` (inheriting all rank and
common-component cardinality bounds of `T'`), then evaluating `qHat` on the true channel `T`
loses at most `2 * ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)`! -/
theorem surrogate_optimizer_guarantee {k m : ℕ} (hm : 0 < m) {kY kU : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) (a : Fin m → ℝ)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j)
    (qHat : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ) (hqHat : IsPmf qHat)
    (hmaxHat : ∀ (kU1 : Fin k → ℕ) (q1 : ((∀ i : Fin k, Fin (kU1 i)) × Fin m) → ℝ),
      IsPmf q1 → G_k T' c β a q1 ≤ G_k T' c β a qHat) :
    M_k T c β a - G_k T c β a qHat ≤ 2 * ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  have hM := M_tv_continuity hm T T' hT hT' c β hβ hbc a ε hε
  have hq := G_k_tv_continuity T T' hT hT' c β (fun j => by linarith [hβ j]) a ε hε qHat hqHat
  have hEq : M_k T' c β a = G_k T' c β a qHat := M_k_eq_of_max T' c β a hqHat hmaxHat
  rw [abs_le] at hM hq
  linarith

/-! ### 18. Theorem 7 — Tensor-Power Subspace Intersection & Cardinality Reduction -/

/-- `n`-fold tensor power of a single row-stochastic channel `T : Fin m → Fin d → ℝ`. -/
noncomputable def tensorChan {m d : ℕ} (T : Fin m → Fin d → ℝ) (n : ℕ)
    (x : Fin (Fintype.card (Fin n → Fin m))) (y : Fin (Fintype.card (Fin n → Fin d))) : ℝ :=
  ∏ t : Fin n, T ((Fintype.equivFin (Fin n → Fin m)).symm x t)
                 ((Fintype.equivFin (Fin n → Fin d)).symm y t)

/-- `n`-fold tensor power of a `k`-receiver broadcast channel `T`. -/
noncomputable def tensorChanK {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (n : ℕ) (j : Fin k) :
    Fin (Fintype.card (Fin n → Fin m)) → Fin (Fintype.card (Fin n → Fin (kY j))) → ℝ :=
  tensorChan (T j) n

lemma isStoch_tensorChan {m d : ℕ} {T : Fin m → Fin d → ℝ} (hT : IsStoch T) (n : ℕ) :
    IsStoch (tensorChan T n) := by
  refine ⟨fun x y => Finset.prod_nonneg fun t _ => hT.1 _ _, fun x => ?_⟩
  simp only [tensorChan]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin n → Fin d)).symm
    (fun y : (Fin n → Fin d) => ∏ t : Fin n, T ((Fintype.equivFin (Fin n → Fin m)).symm x t) (y t))]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun t _ => hT.2 _

/-- Row-observable subspace `V_T = span { x ↦ T x y | y : Fin d } ⊆ (Fin m → ℝ)`. -/
def rowObsSpace {m d : ℕ} (T : Fin m → Fin d → ℝ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range fun y : Fin d => fun x : Fin m => T x y)

lemma one_mem_rowObsSpace {m d : ℕ} {T : Fin m → Fin d → ℝ} (hT : IsStoch T) :
    (fun _ : Fin m => (1 : ℝ)) ∈ rowObsSpace T := by
  have hsum : (fun _ : Fin m => (1 : ℝ)) = ∑ y : Fin d, (fun x : Fin m => T x y) := by
    ext x; simp only [Finset.sum_apply]; exact (hT.2 x).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun y _ => Submodule.subset_span ⟨y, rfl⟩

/-- Standard Euclidean inner-product isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] Dual ℝ (Fin n → ℝ)`. -/
noncomputable def dotDualEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ) :=
  LinearEquiv.ofBijective
    ({ toFun := fun v =>
        { toFun := fun u => ∑ i : Fin n, v i * u i
          map_add' := fun a b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            change ∑ i, v i * (r * a i) = r * ∑ i, v i * a i
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
       map_add' := fun v₁ v₂ => by
         apply LinearMap.ext; intro u; change ∑ i, (v₁ i + v₂ i) * u i = _
         simp only [add_mul, Finset.sum_add_distrib]; rfl
       map_smul' := fun r v => by
         apply LinearMap.ext; intro u; change ∑ i, (r * v i) * u i = r * ∑ i, v i * u i
         rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring } :
      (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ))
    ⟨fun v₁ v₂ heq => by
       ext i
       have h := LinearMap.congr_fun heq (fun j => if j = i then (1 : ℝ) else 0)
       change ∑ j, v₁ j * (if j = i then (1 : ℝ) else 0) = ∑ j, v₂ j * (if j = i then (1 : ℝ) else 0) at h
       simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
       exact h,
     fun ℓ => by
       refine ⟨fun i => ℓ (fun j => if j = i then (1 : ℝ) else 0), ?_⟩
       apply LinearMap.ext; intro u
       have hu : u = ∑ i : Fin n, u i • (fun j => if j = i then (1 : ℝ) else 0) := by
         ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
         rw [Finset.sum_eq_single j (fun i _ hne => by simp [Ne.symm hne])
           (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
       change ∑ i : Fin n, ℓ (fun j => if j = i then (1 : ℝ) else 0) * u i = ℓ u
       conv_rhs => rw [hu, map_sum]
       refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]⟩

lemma finrank_rowObsSpace {m d : ℕ} (T : Fin m → Fin d → ℝ) :
    Module.finrank ℝ (rowObsSpace T) = receiverRank T := by
  let colMap : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w x => ∑ y : Fin d, w y * T x y
      map_add' := fun a b => by ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        ext x; change ∑ y, (r * a y) * T x y = r * ∑ y, a y * T x y
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring }
  have hrange : LinearMap.range colMap = rowObsSpace T := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hw : colMap w = ∑ y : Fin d, w y • (fun x : Fin m => T x y) := by
        ext x; simp [colMap]
      rw [hw]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    · rw [rowObsSpace, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      refine ⟨fun y' => if y' = y then 1 else 0, ?_⟩
      ext x; simp [colMap]
  have hcomm : (dotDualEquiv m).toLinearMap.comp colMap =
      (receiverMap T).dualMap.comp (dotDualEquiv d).toLinearMap := by
    apply LinearMap.ext; intro w; apply LinearMap.ext; intro u
    change ∑ x : Fin m, (∑ y : Fin d, w y * T x y) * u x =
      ∑ y : Fin d, w y * (∑ x : Fin m, u x * T x y)
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have h1 : Module.finrank ℝ (LinearMap.range colMap) =
      Module.finrank ℝ (LinearMap.range ((dotDualEquiv m).toLinearMap.comp colMap)) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_map_eq (dotDualEquiv m) (LinearMap.range colMap)).symm
  have h2 : LinearMap.range ((receiverMap T).dualMap.comp (dotDualEquiv d).toLinearMap) =
      LinearMap.range (receiverMap T).dualMap := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have h3 : Module.finrank ℝ (LinearMap.range (receiverMap T).dualMap) = receiverRank T := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker (receiverMap T).dualMap
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (receiverMap T)
    have hdual_d : Module.finrank ℝ (Module.Dual ℝ (Fin d → ℝ)) = Module.finrank ℝ (Fin d → ℝ) :=
      Subspace.dual_finrank_eq (K := ℝ) (V := Fin d → ℝ)
    -- `finrank (range f.dualMap) = finrank (range f)` via `rangeRestrict` surjectivity!
    have hcomp : (receiverMap T).dualMap =
        (receiverMap T).rangeRestrict.dualMap.comp (LinearMap.range (receiverMap T)).subtype.dualMap := by
      apply LinearMap.ext; intro ℓ; apply LinearMap.ext; intro u; rfl
    have hsurj_sub : Function.Surjective (LinearMap.range (receiverMap T)).subtype.dualMap := by
      intro φ
      rcases exists_linear_extension (LinearMap.range (receiverMap T)) φ with ⟨g, hg⟩
      exact ⟨g, hg⟩
    have hinj_rr : Function.Injective (receiverMap T).rangeRestrict.dualMap := by
      intro φ₁ φ₂ heq
      apply LinearMap.ext; rintro ⟨y, x, rfl⟩
      exact LinearMap.congr_fun heq x
    rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_sub, Submodule.map_top,
      LinearMap.finrank_range_of_inj hinj_rr]
    exact Subspace.dual_finrank_eq (K := ℝ) (V := LinearMap.range (receiverMap T))
  rw [← hrange, h1, hcomm, h2, h3]

/-- Exact link between `⨅ j ∈ S, rowObsSpace (T j)` and `commonObsDim T S`:
`finrank (⨅ j ∈ S, rowObsSpace (T j)) = commonObsDim T S + 1` for nonempty `S`. -/
lemma finrank_iInf_rowObsSpace {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (S : Finset (Fin k)) (hS : S.Nonempty) :
    Module.finrank ℝ (⨅ j ∈ S, rowObsSpace (T j) : Submodule ℝ (Fin m → ℝ)) = commonObsDim T S + 1 := by
  let res : (Fin m → ℝ) →ₗ[ℝ] Module.Dual ℝ (zeroSumSubspace m) :=
    (zeroSumSubspace m).subtype.dualMap.comp (dotDualEquiv m).toLinearMap
  have hker : LinearMap.ker res = Submodule.span ℝ {(fun _ : Fin m => (1 : ℝ))} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hconst : ∀ x : Fin m, v x = v ⟨0, hm⟩ := fun x => by
        let u : zeroSumSubspace m := ⟨fun i => (if i = x then 1 else 0) - (if i = ⟨0, hm⟩ then 1 else 0), by
          change ∑ i : Fin m, ((if i = x then (1 : ℝ) else 0) - (if i = ⟨0, hm⟩ then 1 else 0)) = 0; simp⟩
        have h0 : ∑ i : Fin m, v i * u.1 i = 0 := LinearMap.congr_fun hv u
        simp only [u, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
        linarith
      rw [Submodule.mem_span_singleton]
      exact ⟨v ⟨0, hm⟩, funext fun x => by simp [hconst x]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change (fun _ : Fin m => (1 : ℝ)) ∈ LinearMap.ker res
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro u
      change ∑ i : Fin m, (1 : ℝ) * u.1 i = 0
      simp only [one_mul]; exact u.2
  have hker_dim : Module.finrank ℝ (LinearMap.ker res) = 1 := by
    rw [hker, finrank_span_singleton]
    intro h0; have := congr_fun h0 ⟨0, hm⟩; norm_num at this
  have hmap_j : ∀ j : Fin k, Submodule.map res (rowObsSpace (T j)) = obsSpace (T j) := by
    intro j
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      have hsub : rowObsSpace (T j) ≤ LinearMap.range
          ({ toFun := fun w x => ∑ y : Fin (kY j), w y * T j x y
             map_add' := fun a b => by ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
             map_smul' := fun r a => by
               ext x; change ∑ y, (r * a y) * T j x y = r * ∑ y, a y * T j x y
               rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring } :
            (Fin (kY j) → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
        rw [rowObsSpace, Submodule.span_le]
        rintro _ ⟨y, rfl⟩
        refine ⟨fun y' => if y' = y then 1 else 0, ?_⟩; ext x; simp
      rcases hsub hv with ⟨w, rfl⟩
      refine ⟨dotDualEquiv (kY j) w, ?_⟩
      apply LinearMap.ext; intro u
      change ∑ y : Fin (kY j), w y * (∑ x : Fin m, u.1 x * T j x y) =
        ∑ x : Fin m, (∑ y : Fin (kY j), w y * T j x y) * u.1 x
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · rintro _ ⟨ℓ, rfl⟩
      let w := (dotDualEquiv (kY j)).symm ℓ
      refine ⟨fun x => ∑ y : Fin (kY j), w y * T j x y, ?_, ?_⟩
      · have hw : (fun x => ∑ y : Fin (kY j), w y * T j x y) = ∑ y : Fin (kY j), w y • (fun x => T j x y) := by
          ext x; simp
        rw [hw]; exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
      · apply LinearMap.ext; intro u
        have hℓ : ℓ = dotDualEquiv (kY j) w := (LinearEquiv.apply_symm_apply _ ℓ).symm
        rw [hℓ]
        change ∑ x : Fin m, (∑ y : Fin (kY j), w y * T j x y) * u.1 x =
          ∑ y : Fin (kY j), w y * (∑ x : Fin m, u.1 x * T j x y)
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  let W : Submodule ℝ (Fin m → ℝ) := ⨅ j ∈ S, rowObsSpace (T j)
  have hker_le_W : LinearMap.ker res ≤ W := by
    rw [hker, Submodule.span_le, Set.singleton_subset_iff]
    change (fun _ : Fin m => (1 : ℝ)) ∈ W
    dsimp [W]; rw [Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro _
    exact one_mem_rowObsSpace (hT j)
  have hmap_W : Submodule.map res W = commonObsSubspace T S := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      dsimp [commonObsSubspace]; rw [Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
      rw [← hmap_j j]
      have hvj : v ∈ rowObsSpace (T j) := by
        change v ∈ ⨅ j ∈ S, rowObsSpace (T j) at hv
        rw [Submodule.mem_iInf] at hv; have hv' := hv j; rw [Submodule.mem_iInf] at hv'; exact hv' hj
      exact ⟨v, hvj, rfl⟩
    · intro g hg
      rcases hS with ⟨j0, hj0⟩
      have hg0 : g ∈ obsSpace (T j0) := by
        dsimp [commonObsSubspace] at hg; rw [Submodule.mem_iInf] at hg; have hg' := hg j0; rw [Submodule.mem_iInf] at hg'; exact hg' hj0
      rw [← hmap_j j0] at hg0
      rcases hg0 with ⟨v, _, rfl⟩
      refine ⟨v, ?_, rfl⟩
      change v ∈ ⨅ j ∈ S, rowObsSpace (T j)
      rw [Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
      have hgj : res v ∈ obsSpace (T j) := by
        dsimp [commonObsSubspace] at hg; rw [Submodule.mem_iInf] at hg; have hg' := hg j; rw [Submodule.mem_iInf] at hg'; exact hg' hj
      rw [← hmap_j j] at hgj
      rcases hgj with ⟨vj, hvj, hEq⟩
      have hdiff : v - vj ∈ LinearMap.ker res := by rw [LinearMap.mem_ker, map_sub, hEq, sub_self]
      have hdiff_mem : v - vj ∈ rowObsSpace (T j) := by
        rw [hker, Submodule.mem_span_singleton] at hdiff
        rcases hdiff with ⟨c, hc⟩
        rw [← hc]; exact Submodule.smul_mem _ c (one_mem_rowObsSpace (hT j))
      have : v = (v - vj) + vj := by abel
      rw [this]; exact Submodule.add_mem _ hdiff_mem hvj
  have hrn := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W)
  have hrange_eq : LinearMap.range (res.domRestrict W) = commonObsSubspace T S := by
    rw [← hmap_W]; ext y; simp [Submodule.mem_map]
  have hker_eq : Module.finrank ℝ (LinearMap.ker (res.domRestrict W)) = 1 := by
    have heq : Submodule.map W.subtype (LinearMap.ker (res.domRestrict W)) = LinearMap.ker res := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, hker_le_W hv⟩, hv, rfl⟩
    rw [← hker_dim, ← heq, Submodule.finrank_map_subtype_eq]
  rw [hrange_eq, hker_eq] at hrn
  exact hrn.symm

/-- Slice characterization of the `n`-fold tensor power of a subspace `V ⊆ (Fin m → ℝ)`. -/
def sliceSubspace {m : ℕ} (V : Submodule ℝ (Fin m → ℝ)) (n : ℕ) :
    Submodule ℝ ((Fin n → Fin m) → ℝ) where
  carrier := {F | ∀ (t : Fin n) (x : Fin n → Fin m), (fun a : Fin m => F (Function.update x t a)) ∈ V}
  zero_mem' := fun _ _ => V.zero_mem
  add_mem' := fun hF hG t x => V.add_mem (hF t x) (hG t x)
  smul_mem' := fun r _ hF t x => V.smul_mem r (hF t x)

/-- Instantaneous intersection identity for `sliceSubspace`: `⨅ j ∈ S, V_j^{\otimes n} = (⨅ j ∈ S, V_j)^{\otimes n}`! -/
lemma iInf_sliceSubspace {ι m : ℕ} (V : Fin ι → Submodule ℝ (Fin m → ℝ)) (S : Finset (Fin ι)) (n : ℕ) :
    (⨅ j ∈ S, sliceSubspace (V j) n) = sliceSubspace (⨅ j ∈ S, V j) n := by
  ext F
  simp only [Submodule.mem_iInf]
  constructor
  · intro h t x
    rw [Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
    exact h j hj t x
  · intro h j hj t x
    have htx := h t x
    rw [Submodule.mem_iInf] at htx; have htx' := htx j; rw [Submodule.mem_iInf] at htx'; exact htx' hj

/-- Any subspace `V ⊆ (Fin m → ℝ)` of dimension `r` admits a basis `b : Fin r → (Fin m → ℝ)` and
dual coordinate functionals `φ : Fin r → (Fin m → ℝ) →ₗ[ℝ] ℝ` with `φ i (b j) = δ_{ij}` and
`v = ∑ i, φ i v • b i` for all `v ∈ V`. -/
lemma exists_basis_dual_coords {m : ℕ} (V : Submodule ℝ (Fin m → ℝ)) :
    let r := Module.finrank ℝ V
    ∃ (b : Fin r → (Fin m → ℝ)) (φ : Fin r → (Fin m → ℝ) →ₗ[ℝ] ℝ),
      (∀ i, b i ∈ V) ∧
      (∀ i j, φ i (b j) = if i = j then 1 else 0) ∧
      (∀ v ∈ V, v = ∑ i : Fin r, φ i v • b i) := by
  intro r
  let bV : Module.Basis (Fin r) ℝ V := Module.finBasis ℝ V
  let b : Fin r → (Fin m → ℝ) := fun i => (bV i).1
  have hφ : ∀ i : Fin r, ∃ φi : (Fin m → ℝ) →ₗ[ℝ] ℝ, φi.comp V.subtype = bV.coord i := fun i =>
    exists_linear_extension V (bV.coord i)
  choose φ hφ using hφ
  refine ⟨b, φ, fun i => (bV i).2, fun i j => ?_, fun v hv => ?_⟩
  · have h := LinearMap.congr_fun (hφ i) (bV j)
    simpa [b, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm] using h
  · have hv_eq := bV.sum_repr ⟨v, hv⟩
    have hval := congrArg Subtype.val hv_eq
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    conv_lhs => rw [← hval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := LinearMap.congr_fun (hφ i) ⟨v, hv⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, Module.Basis.coord_apply] at h
    rw [h]

/-- Exact basis & dimension theorem for `sliceSubspace V n`:
`sliceSubspace V n = span { x ↦ ∏ t, b (σ t) (x t) }` and `finrank (sliceSubspace V n) = (finrank V) ^ n`! -/
lemma sliceSubspace_eq_span_and_finrank {m : ℕ} (V : Submodule ℝ (Fin m → ℝ)) (n : ℕ) :
    let r := Module.finrank ℝ V
    (∃ b : Fin r → (Fin m → ℝ), (∀ i, b i ∈ V) ∧
      sliceSubspace V n = Submodule.span ℝ (Set.range fun σ : Fin n → Fin r => fun x : Fin n → Fin m => ∏ t : Fin n, b (σ t) (x t))) ∧
    Module.finrank ℝ (sliceSubspace V n) = (Module.finrank ℝ V) ^ n := by
  intro r
  rcases exists_basis_dual_coords V with ⟨b, φ, hb_mem, hφ_dual, hφ_rep⟩
  let gen : (Fin n → Fin r) → ((Fin n → Fin m) → ℝ) := fun σ x => ∏ t : Fin n, b (σ t) (x t)
  -- Express each `φ i` as a dot product `φ i v = ∑ a, c i a * v a`
  let c : Fin r → Fin m → ℝ := fun i a => φ i (fun x => if x = a then 1 else 0)
  have hφ_dot : ∀ (i : Fin r) (v : Fin m → ℝ), φ i v = ∑ a : Fin m, c i a * v a := fun i v => by
    have hv : v = ∑ a : Fin m, v a • (fun x => if x = a then (1 : ℝ) else 0) := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x (fun a _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  -- Dual functional `Φ σ F := ∑ x, (∏ t, c (σ t) (x t)) * F x`
  let Φ : (Fin n → Fin r) → ((Fin n → Fin m) → ℝ) →ₗ[ℝ] ℝ := fun σ =>
    { toFun := fun F => ∑ x : Fin n → Fin m, (∏ t : Fin n, c (σ t) (x t)) * F x
      map_add' := fun F₁ F₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s F => by
        change ∑ x, (∏ t, c (σ t) (x t)) * (s * F x) = s * ∑ x, (∏ t, c (σ t) (x t)) * F x
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring }
  have hΦ_dual : ∀ σ τ : Fin n → Fin r, Φ σ (gen τ) = if σ = τ then 1 else 0 := fun σ τ => by
    change ∑ x : Fin n → Fin m, (∏ t : Fin n, c (σ t) (x t)) * (∏ t : Fin n, b (τ t) (x t)) = _
    have hprod : ∀ x : Fin n → Fin m, (∏ t : Fin n, c (σ t) (x t)) * (∏ t : Fin n, b (τ t) (x t)) =
        ∏ t : Fin n, c (σ t) (x t) * b (τ t) (x t) := fun x => (Finset.prod_mul_distrib).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun t a => c (σ t) a * b (τ t) a)]
    have hcoord : ∀ t : Fin n, ∑ a : Fin m, c (σ t) a * b (τ t) a = if σ t = τ t then 1 else 0 := fun t => by
      rw [← hφ_dot (σ t) (b (τ t)), hφ_dual (σ t) (τ t)]
    simp_rw [hcoord]
    by_cases hEq : σ = τ
    · subst hEq; rw [if_pos rfl]; exact Finset.prod_eq_one fun t _ => by rw [if_pos rfl]
    · rw [if_neg hEq]
      rcases Function.ne_iff.mp hEq with ⟨t0, ht0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0)
  -- Prove `∀ F ∈ sliceSubspace V n, F = ∑ σ, Φ σ F • gen σ` by induction on `k ≤ n`!
  have hrep : ∀ F ∈ sliceSubspace V n, F = ∑ σ : Fin n → Fin r, Φ σ F • gen σ := by
    intro F hF
    -- Induct on the number of expanded coordinates `k : ℕ` (`0 ≤ k ≤ n`)
    have hind : ∀ (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin m),
        F x = ∑ σ : (Fin k → Fin r), ∑ y : (Fin k → Fin m),
          (∏ t : Fin k, c (σ t) (y t) * b (σ t) (x ⟨t.1, by omega⟩)) *
          F (fun s : Fin n => if h : s.1 < k then y ⟨s.1, h⟩ else x s) := by
      intro k
      induction k with
      | zero =>
        intro _ x
        have h1 : (fun s : Fin n => if h : s.1 < 0 then (Fin.elim0 ⟨s.1, h⟩ : Fin m) else x s) = x := by
          ext s; simp
        simp only [Finset.univ_unique, Finset.sum_singleton]
        have hprod1 : (∏ t : Fin 0, c ((default : Fin 0 → Fin r) t) ((default : Fin 0 → Fin m) t) *
            b ((default : Fin 0 → Fin r) t) (x ⟨t.1, by omega⟩)) = 1 := Finset.prod_empty
        rw [hprod1, one_mul]
        exact congrArg F h1.symm
      | succ k ih =>
        intro hk x
        have hprev := ih (by omega) x
        rw [hprev]
        -- Expand coordinate `t_k = ⟨k, hk⟩` using `hφ_rep` on `F ∈ sliceSubspace V n`!
        let tk : Fin n := ⟨k, hk⟩
        have hstep : ∀ (y : Fin k → Fin m),
            F (fun s : Fin n => if h : s.1 < k then y ⟨s.1, h⟩ else x s) =
            ∑ i : Fin r, ∑ a : Fin m, (c i a * b i (x tk)) *
              F (fun s : Fin n => if h : s.1 < k + 1 then (Fin.snoc (α := fun _ => Fin m) y a) ⟨s.1, h⟩ else x s) := by
          intro y
          let z : Fin n → Fin m := fun s => if h : s.1 < k then y ⟨s.1, h⟩ else x s
          have hslice : (fun a : Fin m => F (Function.update z tk a)) ∈ V := hF tk z
          have heval := congr_fun (hφ_rep _ hslice) (x tk)
          have hztk : z tk = x tk := by simp [z, tk]
          have hupd_self : Function.update z tk (x tk) = z := by rw [← hztk, Function.update_eq_self]
          rw [hupd_self] at heval
          rw [heval]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hφ_dot i (fun a => F (Function.update z tk a)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hupd_eq : Function.update z tk a =
              (fun s : Fin n => if h : s.1 < k + 1 then (Fin.snoc (α := fun _ => Fin m) y a) ⟨s.1, h⟩ else x s) := by
            ext s
            by_cases hs : s = tk
            · subst hs; simp [tk, Fin.snoc]
            · have hne : s.1 ≠ k := fun h => hs (Fin.ext h)
              rw [Function.update_of_ne hs]
              by_cases hlt : s.1 < k
              · have hlt1 : s.1 < k + 1 := by omega
                simp [z, hlt, hlt1, Fin.snoc]
              · have hnot : ¬ s.1 < k + 1 := by omega
                simp [z, hlt, hnot]
          rw [hupd_eq]; ring
        simp_rw [hstep]
        -- Reindex `(Fin k → Fin r) × Fin r ≃ (Fin (k + 1) → Fin r)` and `(Fin k → Fin m) × Fin m ≃ (Fin (k + 1) → Fin m)` via `Fin.snoc`!
        let eR : (Fin k → Fin r) × Fin r ≃ (Fin (k + 1) → Fin r) :=
          { toFun := fun p => Fin.snoc (α := fun _ => Fin r) p.1 p.2
            invFun := fun σ => (Fin.init σ, σ (Fin.last k))
            left_inv := fun ⟨σ, i⟩ => by ext <;> simp
            right_inv := fun σ => Fin.snoc_init_self σ }
        let eM : (Fin k → Fin m) × Fin m ≃ (Fin (k + 1) → Fin m) :=
          { toFun := fun p => Fin.snoc (α := fun _ => Fin m) p.1 p.2
            invFun := fun y => (Fin.init y, y (Fin.last k))
            left_inv := fun ⟨y, a⟩ => by ext <;> simp
            right_inv := fun y => Fin.snoc_init_self y }
        rw [← Equiv.sum_comp eR, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hswap1 : (∑ y : Fin k → Fin m, (∏ t : Fin k, c (σ t) (y t) * b (σ t) (x ⟨t.1, by omega⟩)) *
            ∑ i : Fin r, ∑ a : Fin m, (c i a * b i (x tk)) *
              F (fun s : Fin n => if h : s.1 < k + 1 then (Fin.snoc (α := fun _ => Fin m) y a) ⟨s.1, h⟩ else x s)) =
            ∑ i : Fin r, ∑ y : Fin k → Fin m, ∑ a : Fin m,
              (∏ t : Fin k, c (σ t) (y t) * b (σ t) (x ⟨t.1, by omega⟩)) * (c i a * b i (x tk)) *
              F (fun s : Fin n => if h : s.1 < k + 1 then (Fin.snoc (α := fun _ => Fin m) y a) ⟨s.1, h⟩ else x s) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hswap1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp eM, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Fin.prod_univ_castSucc]
        simp [eR, eM, tk]
    ext x
    have hn := hind n (le_refl n) x
    rw [hn]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk, gen]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : (fun s : Fin n => if h : s.1 < n then y ⟨s.1, h⟩ else x s) = y := by ext s; simp [s.isLt]
    rw [hy, Finset.prod_mul_distrib]; ring
  have hspan : sliceSubspace V n = Submodule.span ℝ (Set.range gen) := by
    apply le_antisymm
    · intro F hF
      rw [hrep F hF]
      exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨σ, rfl⟩ t x
      have hslice : (fun a : Fin m => gen σ (Function.update x t a)) =
          (∏ s ∈ Finset.univ.erase t, b (σ s) (x s)) • b (σ t) := by
        ext a; simp only [gen, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
      rw [hslice]; exact Submodule.smul_mem _ _ (hb_mem (σ t))
  have hli : LinearIndependent ℝ gen := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum σ
    have h0 : Φ σ (∑ τ : Fin n → Fin r, coeff τ • gen τ) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at h0
    simp_rw [map_smul, smul_eq_mul, hΦ_dual] at h0
    rw [Finset.sum_eq_single σ (fun τ _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ σ) h), if_pos rfl, mul_one] at h0
    exact h0
  refine ⟨⟨b, hb_mem, hspan⟩, ?_⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Pulling `rowObsSpace (tensorChan T n)` back along `eX` equals `sliceSubspace (rowObsSpace T) n`. -/
lemma rowObsSpace_tensorChan_equiv {m d : ℕ} (T : Fin m → Fin d → ℝ) (n : ℕ) :
    let eX := Fintype.equivFin (Fin n → Fin m)
    let pull : (Fin (Fintype.card (Fin n → Fin m)) → ℝ) ≃ₗ[ℝ] ((Fin n → Fin m) → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ eX
    Submodule.map pull.toLinearMap (rowObsSpace (tensorChan T n)) = sliceSubspace (rowObsSpace T) n := by
  intro eX pull
  apply le_antisymm
  · rw [rowObsSpace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ t x
    let yf := (Fintype.equivFin (Fin n → Fin d)).symm y
    have hslice : (fun a : Fin m => pull (fun z => tensorChan T n z y) (Function.update x t a)) =
        (∏ s ∈ Finset.univ.erase t, T (x s) (yf s)) • (fun a : Fin m => T a (yf t)) := by
      ext a
      change (∏ s : Fin n, T ((eX.symm (eX (Function.update x t a))) s) (yf s)) =
        (∏ s ∈ Finset.univ.erase t, T (x s) (yf s)) * T a (yf t)
      simp only [Equiv.symm_apply_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    change (fun a : Fin m => pull (fun z => tensorChan T n z y) (Function.update x t a)) ∈ rowObsSpace T
    rw [hslice]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨yf t, rfl⟩)
  · rcases (sliceSubspace_eq_span_and_finrank (rowObsSpace T) n).1 with ⟨b, hb_mem, hspan⟩
    rw [hspan, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    -- Each `b (σ t) ∈ rowObsSpace T` is a linear combination `∑ yt, coeff t yt • T · yt`
    have hrepr : ∀ i : Fin (Module.finrank ℝ (rowObsSpace T)),
        ∃ coeff : Fin d → ℝ, b i = fun a => ∑ y : Fin d, coeff y * T a y := fun i => by
      have hsub : rowObsSpace T ≤ LinearMap.range
          ({ toFun := fun w a => ∑ y : Fin d, w y * T a y
             map_add' := fun u v => by ext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
             map_smul' := fun r u => by
               ext a; change ∑ y, (r * u y) * T a y = r * ∑ y, u y * T a y
               rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring } :
            (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
        rw [rowObsSpace, Submodule.span_le]
        rintro _ ⟨y, rfl⟩; refine ⟨fun y' => if y' = y then 1 else 0, ?_⟩; ext a; simp
      rcases hsub (hb_mem i) with ⟨w, hw⟩
      exact ⟨w, hw.symm⟩
    choose coeff hcoeff using hrepr
    let eY := Fintype.equivFin (Fin n → Fin d)
    have hprod_expand : (fun x : Fin n → Fin m => ∏ t : Fin n, b (σ t) (x t)) =
        ∑ yf : Fin n → Fin d, (∏ t : Fin n, coeff (σ t) (yf t)) •
          pull (fun z => tensorChan T n z (eY yf)) := by
      ext x
      simp only [hcoeff, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun yf _ => ?_
      change (∏ t : Fin n, coeff (σ t) (yf t) * T (x t) (yf t)) =
        (∏ t : Fin n, coeff (σ t) (yf t)) * ∏ t : Fin n, T ((eX.symm (eX x)) t) ((eY.symm (eY yf)) t)
      simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
    change (fun x : Fin n → Fin m => ∏ t : Fin n, b (σ t) (x t)) ∈ Submodule.map pull.toLinearMap (rowObsSpace (tensorChan T n))
    rw [hprod_expand]
    exact Submodule.sum_mem _ fun yf _ => Submodule.smul_mem _ _
      ⟨fun z => tensorChan T n z (eY yf), Submodule.subset_span ⟨eY yf, rfl⟩, rfl⟩

/-- **Theorem 7 (Part 1 — Exact Tensor-Power Receiver Rank):**
`receiverRank (tensorChan T n) = (receiverRank T) ^ n`. -/
theorem tensor_power_receiverRank {m d : ℕ} (T : Fin m → Fin d → ℝ) (n : ℕ) :
    receiverRank (tensorChan T n) = (receiverRank T) ^ n := by
  let eX := Fintype.equivFin (Fin n → Fin m)
  let pull : (Fin (Fintype.card (Fin n → Fin m)) → ℝ) ≃ₗ[ℝ] ((Fin n → Fin m) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ eX
  rw [← finrank_rowObsSpace (tensorChan T n), ← finrank_rowObsSpace T,
    ← LinearEquiv.finrank_map_eq pull (rowObsSpace (tensorChan T n)),
    rowObsSpace_tensorChan_equiv T n,
    (sliceSubspace_eq_span_and_finrank (rowObsSpace T) n).2]

/-- **Theorem 7 (Part 2 — Exact Tensor-Power Common-Observable Dimension):**
`commonObsDim (tensorChanK T n) S + 1 = (commonObsDim T S + 1) ^ n` for every nonempty `S`. -/
theorem tensor_power_commonObsDim {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (n : ℕ) (S : Finset (Fin k)) (hS : S.Nonempty) :
    commonObsDim (tensorChanK T n) S + 1 = (commonObsDim T S + 1) ^ n := by
  have hm_n : 0 < Fintype.card (Fin n → Fin m) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  let eX := Fintype.equivFin (Fin n → Fin m)
  let pull : (Fin (Fintype.card (Fin n → Fin m)) → ℝ) ≃ₗ[ℝ] ((Fin n → Fin m) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ eX
  have hT_n : ∀ j, IsStoch (tensorChanK T n j) := fun j => isStoch_tensorChan (hT j) n
  rw [← finrank_iInf_rowObsSpace hm_n (tensorChanK T n) hT_n S hS,
    ← finrank_iInf_rowObsSpace hm T hT S hS,
    ← LinearEquiv.finrank_map_eq pull (⨅ j ∈ S, rowObsSpace (tensorChanK T n j))]
  have hmap_iInf : Submodule.map pull.toLinearMap (⨅ j ∈ S, rowObsSpace (tensorChanK T n j)) =
      ⨅ j ∈ S, Submodule.map pull.toLinearMap (rowObsSpace (tensorChanK T n j)) := by
    ext F
    simp only [Submodule.mem_map, Submodule.mem_iInf]
    constructor
    · rintro ⟨v, hv, rfl⟩ j hj; exact ⟨v, hv j hj, rfl⟩
    · intro h
      refine ⟨pull.symm F, fun j hj => ?_, pull.apply_symm_apply F⟩
      rcases h j hj with ⟨vj, hvj, hEq⟩
      have : pull.symm F = vj := pull.injective (by rw [pull.apply_symm_apply]; exact hEq.symm)
      rwa [this]
  rw [hmap_iInf]
  have hcong : (⨅ j ∈ S, Submodule.map pull.toLinearMap (rowObsSpace (tensorChanK T n j))) =
      ⨅ j ∈ S, sliceSubspace (rowObsSpace (T j)) n := by
    refine iInf_congr fun j => iInf_congr fun _ => rowObsSpace_tensorChan_equiv (T j) n
  rw [hcong, iInf_sliceSubspace, (sliceSubspace_eq_span_and_finrank _ n).2]

/-- **Theorem 7 (Part 3 — Tensor-Power Cardinality Reduction `G_k_tensor_power_cardinality_reduction`):**
For `n` independent channel uses `T^{\otimes n}`, there exists a deterministic global maximizer
simultaneously satisfying `1 ≤ |U_i^{(n)}| ≤ r_i^n` and
`∑_{i ∈ S} |U_i^{(n)}| ≤ ∑_{i ∈ S} r_i^n - (d_S + 1)^n + 1` for every admissible subset `S`! -/
theorem G_k_tensor_power_cardinality_reduction {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j)
    (n : ℕ) (a : Fin (Fintype.card (Fin n → Fin m)) → ℝ) :
    ∃ (kU' : Fin k → ℕ)
      (f : (∀ i : Fin k, Fin (kU' i)) → Fin (Fintype.card (Fin n → Fin m)))
      (q' : ((∀ i : Fin k, Fin (kU' i)) × Fin (Fintype.card (Fin n → Fin m))) → ℝ),
      (∀ i : Fin k, 1 ≤ kU' i ∧ kU' i ≤ (receiverRank (T i)) ^ n) ∧
      (∀ S : Finset (Fin k), 1 ≤ ∑ i ∈ S, (β i - c i) →
        ∑ i ∈ S, kU' i + (commonObsDim T S + 1) ^ n ≤ (∑ i ∈ S, (receiverRank (T i)) ^ n) + 1) ∧
      IsPmf q' ∧
      (∀ u x, q' (u, x) = if x = f u then margUall q' u else 0) ∧
      (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (Fin n → Fin m))) → ℝ),
        IsPmf q → G_k (tensorChanK T n) c β a q ≤ G_k (tensorChanK T n) c β a q') := by
  have hm_n : 0 < Fintype.card (Fin n → Fin m) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  have hT_n : ∀ j, IsStoch (tensorChanK T n j) := fun j => isStoch_tensorChan (hT j) n
  rcases G_k_subset_cardinality_reduction hm_n (tensorChanK T n) hT_n c β hβ hbc a with
    ⟨kU', f, q', hb, hs, hpmf, hdet, hmax⟩
  refine ⟨kU', f, q', fun i => ?_, fun S hS_add => ?_, hpmf, hdet, hmax⟩
  · simpa only [tensorChanK, tensor_power_receiverRank] using hb i
  · have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hS_add; norm_num at hS_add
    have hsub := hs S hS_add
    have hcd := tensor_power_commonObsDim hm T hT n S hS_ne
    have hr : ∑ i ∈ S, receiverRank (tensorChanK T n i) = ∑ i ∈ S, (receiverRank (T i)) ^ n :=
      Finset.sum_congr rfl fun i _ => tensor_power_receiverRank (T i) n
    rw [hr] at hsub
    have hcd_le : commonObsDim (tensorChanK T n) S ≤ ∑ i ∈ S, (receiverRank (T i)) ^ n := by
      have h1 := finrank_weighted_coupling_eq hm_n (tensorChanK T n) hT_n S
        (fun _ => (S.card : ℝ)⁻¹)
        (fun _ _ => inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)))
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Finset.card_pos.mpr hS_ne)))])
      have h2 : ∑ j ∈ S, (receiverRank (tensorChanK T n j) - 1) ≤ ∑ j ∈ S, (receiverRank (T j)) ^ n := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [tensorChanK, tensor_power_receiverRank]; omega
      omega
    omega

/-! ### 19. Theorem 8 — Block-Length-Independent Multi-Letter Continuity -/

/-- Hybrid `n`-letter channel: coordinates `t < step` use `T'`, coordinates `t ≥ step` use `T`. -/
noncomputable def hybridChan {m d : ℕ} (T T' : Fin m → Fin d → ℝ) (n step : ℕ)
    (x : Fin (Fintype.card (Fin n → Fin m))) (y : Fin (Fintype.card (Fin n → Fin d))) : ℝ :=
  ∏ t : Fin n, (if t.1 < step then T' else T)
    ((Fintype.equivFin (Fin n → Fin m)).symm x t)
    ((Fintype.equivFin (Fin n → Fin d)).symm y t)

lemma isStoch_hybridChan {m d : ℕ} {T T' : Fin m → Fin d → ℝ}
    (hT : IsStoch T) (hT' : IsStoch T') (n step : ℕ) :
    IsStoch (hybridChan T T' n step) := by
  refine ⟨fun x y => Finset.prod_nonneg fun t _ => by split_ifs <;> [exact hT'.1 _ _; exact hT.1 _ _], fun x => ?_⟩
  simp only [hybridChan]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin n → Fin d)).symm
    (fun y : (Fin n → Fin d) => ∏ t : Fin n, (if t.1 < step then T' else T) ((Fintype.equivFin (Fin n → Fin m)).symm x t) (y t))]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun t _ => by split_ifs <;> [exact hT'.2 _; exact hT.2 _]

lemma hybridChan_zero {m d : ℕ} (T T' : Fin m → Fin d → ℝ) (n : ℕ) :
    hybridChan T T' n 0 = tensorChan T n := by
  ext x y; simp [hybridChan, tensorChan]

lemma hybridChan_n {m d : ℕ} (T T' : Fin m → Fin d → ℝ) (n : ℕ) :
    hybridChan T T' n n = tensorChan T' n := by
  ext x y; simp only [hybridChan, tensorChan]
  refine Finset.prod_congr rfl fun t _ => by rw [if_pos t.isLt]

/-- Single-coordinate hybrid swap bound: changing coordinate `s : Fin n` from `T` to `T'` changes
`H(A, Y^n)` by at most `F_mod d ε` (independent of `n` and `|A|`!). -/
lemma entN_hybrid_step_diff {α : Type*} [Fintype α] {m d : ℕ}
    (T T' : Fin m → Fin d → ℝ) (hT : IsStoch T) (hT' : IsStoch T')
    {ε : ℝ} (hε : ∀ x : Fin m, tvDist (T x) (T' x) ≤ ε)
    (n : ℕ) (s : Fin n)
    (p : α × Fin (Fintype.card (Fin n → Fin m)) → ℝ) (hp : IsPmf p) :
    |entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) =>
        ∑ x, p (ay.1, x) * hybridChan T T' n s.1 x ay.2) -
     entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) =>
        ∑ x, p (ay.1, x) * hybridChan T T' n (s.1 + 1) x ay.2)| ≤ F_mod d ε := by
  let eX := Fintype.equivFin (Fin n → Fin m)
  let eY := Fintype.equivFin (Fin n → Fin d)
  let Rest := {t : Fin n // t ≠ s} → Fin d
  let splitY : (Fin n → Fin d) ≃ Rest × Fin d :=
    { toFun := fun y => (fun t => y t.1, y s)
      invFun := fun p t => if h : t = s then p.2 else p.1 ⟨t, h⟩
      left_inv := fun y => by ext t; by_cases h : t = s <;> [subst h; simp [h]]; simp
      right_inv := fun ⟨r, ys⟩ => Prod.ext (funext fun t => by simp [t.2]) (by simp) }
  let eTot : (α × Rest) × Fin d ≃ α × Fin (Fintype.card (Fin n → Fin d)) :=
    { toFun := fun z => (z.1.1, eY (splitY.symm (z.1.2, z.2)))
      invFun := fun ay => ((ay.1, (splitY (eY.symm ay.2)).1), (splitY (eY.symm ay.2)).2)
      left_inv := fun ⟨⟨a, r⟩, ys⟩ => by simp
      right_inv := fun ⟨a, y⟩ => by simp }
  let J1 : (α × Rest) × Fin d → ℝ := fun z => ∑ x, p (z.1.1, x) * hybridChan T T' n s.1 x (eY (splitY.symm (z.1.2, z.2)))
  let J2 : (α × Rest) × Fin d → ℝ := fun z => ∑ x, p (z.1.1, x) * hybridChan T T' n (s.1 + 1) x (eY (splitY.symm (z.1.2, z.2)))
  have hE1 : entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n s.1 x ay.2) = entN J1 :=
    (Equiv.sum_comp eTot (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => Real.negMulLog (∑ x, p (ay.1, x) * hybridChan T T' n s.1 x ay.2))).symm
  have hE2 : entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n (s.1 + 1) x ay.2) = entN J2 :=
    (Equiv.sum_comp eTot (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => Real.negMulLog (∑ x, p (ay.1, x) * hybridChan T T' n (s.1 + 1) x ay.2))).symm
  -- Factor `hybridChan` into the common `t ≠ s` product `W'(x, r)` times `T (x s) ys` or `T' (x s) ys`!
  let W' : Fin (Fintype.card (Fin n → Fin m)) → Rest → ℝ := fun x r =>
    ∏ t : {t : Fin n // t ≠ s}, (if t.1.1 < s.1 then T' else T) (eX.symm x t.1) (r t)
  have hW'_nn : ∀ x r, 0 ≤ W' x r := fun x r =>
    Finset.prod_nonneg fun t _ => by split_ifs <;> [exact hT'.1 _ _; exact hT.1 _ _]
  have hfac1 : ∀ x r ys, hybridChan T T' n s.1 x (eY (splitY.symm (r, ys))) =
      W' x r * T (eX.symm x s) ys := fun x r ys => by
    simp only [hybridChan, eX, eY, Equiv.symm_apply_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), mul_comm]
    have hs_val : (if s.1 < s.1 then T' else T) (eX.symm x s) (splitY.symm (r, ys) s) = T (eX.symm x s) ys := by
      simp [splitY]
    rw [hs_val]
    congr 1
    symm
    refine Finset.prod_bij (fun (t : {t : Fin n // t ≠ s}) _ => t.1)
      (fun t _ => Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun t ht => ⟨⟨t, (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩)
      (fun t _ => by simp [splitY, t.2]; rfl)
  have hfac2 : ∀ x r ys, hybridChan T T' n (s.1 + 1) x (eY (splitY.symm (r, ys))) =
      W' x r * T' (eX.symm x s) ys := fun x r ys => by
    simp only [hybridChan, eX, eY, Equiv.symm_apply_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), mul_comm]
    have hs_val : (if s.1 < s.1 + 1 then T' else T) (eX.symm x s) (splitY.symm (r, ys) s) = T' (eX.symm x s) ys := by
      simp [splitY]
    rw [hs_val]
    congr 1
    symm
    refine Finset.prod_bij (fun (t : {t : Fin n // t ≠ s}) _ => t.1)
      (fun t _ => Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun t ht => ⟨⟨t, (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩)
      (fun t _ => by
        have hiff : t.1.1 < s.1 + 1 ↔ t.1.1 < s.1 := by
          have hne : t.1.1 ≠ s.1 := fun h => t.2 (Fin.ext h)
          omega
        simp [splitY, t.2, hiff]; rfl)
  have hJ1_pmf : IsPmf J1 := by
    refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 _) ((isStoch_hybridChan hT hT' n s.1).1 _ _), ?_⟩
    change ∑ z, (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n s.1 x ay.2) (eTot z) = 1
    rw [Equiv.sum_comp eTot (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n s.1 x ay.2)]
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ a : α, ∑ y, ∑ x, p (a, x) * hybridChan T T' n s.1 x y = ∑ x, p (a, x) := fun a => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, (isStoch_hybridChan hT hT' n s.1).2 x, mul_one]
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hp.2
  have hJ2_pmf : IsPmf J2 := by
    refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 _) ((isStoch_hybridChan hT hT' n (s.1 + 1)).1 _ _), ?_⟩
    change ∑ z, (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n (s.1 + 1) x ay.2) (eTot z) = 1
    rw [Equiv.sum_comp eTot (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * hybridChan T T' n (s.1 + 1) x ay.2)]
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ a : α, ∑ y, ∑ x, p (a, x) * hybridChan T T' n (s.1 + 1) x y = ∑ x, p (a, x) := fun a => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.mul_sum, (isStoch_hybridChan hT hT' n (s.1 + 1)).2 x, mul_one]
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hp.2
  -- Common marginal `margAR (a, r) := ∑ x, p (a, x) * W' x r`
  let margAR : α × Rest → ℝ := fun ar => ∑ x, p (ar.1, x) * W' x ar.2
  have hm1 : ∀ ar : α × Rest, ∑ ys : Fin d, J1 (ar, ys) = margAR ar := fun ⟨a, r⟩ => by
    simp only [J1, hfac1, margAR]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by
      have : ∀ ys : Fin d, p (a, x) * (W' x r * T (eX.symm x s) ys) = (p (a, x) * W' x r) * T (eX.symm x s) ys :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hT.2 _, mul_one]
  have hm2 : ∀ ar : α × Rest, ∑ ys : Fin d, J2 (ar, ys) = margAR ar := fun ⟨a, r⟩ => by
    simp only [J2, hfac2, margAR]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by
      have : ∀ ys : Fin d, p (a, x) * (W' x r * T' (eX.symm x s) ys) = (p (a, x) * W' x r) * T' (eX.symm x s) ys :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hT'.2 _, mul_one]
  have hmAR_nn : ∀ ar, 0 ≤ margAR ar := fun ar => Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 _) (hW'_nn x ar.2)
  have hmAR_sum : ∑ ar : α × Rest, margAR ar = 1 := by
    have h1 := hJ1_pmf.2; rw [Fintype.sum_prod_type] at h1; simp_rw [hm1] at h1; exact h1
  rw [hE1, hE2, entN_joint_eq_add_cond J1 hJ1_pmf, entN_joint_eq_add_cond J2 hJ2_pmf]
  have hm1f : (fun ar => ∑ ys, J1 (ar, ys)) = margAR := funext hm1
  have hm2f : (fun ar => ∑ ys, J2 (ar, ys)) = margAR := funext hm2
  simp_rw [hm1f, hm2f, hm1, hm2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  calc |∑ ar : α × Rest, margAR ar * _|
      ≤ ∑ ar : α × Rest, |margAR ar * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ar : α × Rest, margAR ar * F_mod d ε := by
        refine Finset.sum_le_sum fun ar _ => ?_
        rw [abs_mul, abs_of_nonneg (hmAR_nn ar)]
        by_cases h0 : margAR ar = 0
        · simp [h0]
        · have hpos : 0 < margAR ar := lt_of_le_of_ne (hmAR_nn ar) (Ne.symm h0)
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
          let pXs : Fin m → ℝ := fun xm =>
            (∑ x, if eX.symm x s = xm then p (ar.1, x) * W' x ar.2 else 0) / margAR ar
          have hpXs : IsPmf pXs := by
            refine ⟨fun xm => div_nonneg (Finset.sum_nonneg fun x _ => by
              split_ifs <;> [exact mul_nonneg (hp.1 _) (hW'_nn x ar.2); exact le_refl 0]) (le_of_lt hpos), ?_⟩
            simp only [pXs, ← Finset.sum_div]; rw [Finset.sum_comm]
            have h1 : ∀ x, ∑ xm : Fin m, (if eX.symm x s = xm then p (ar.1, x) * W' x ar.2 else 0) =
                p (ar.1, x) * W' x ar.2 := fun x => by
              rw [Finset.sum_eq_single (eX.symm x s) (fun xm _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
            simp_rw [h1]; exact div_self h0
          have hc1 : (fun ys => if margAR ar = 0 then 0 else J1 (ar, ys) / margAR ar) =
              (fun ys => ∑ xm : Fin m, pXs xm * T xm ys) := by
            ext ys; simp only [h0, ↓reduceIte, J1, hfac1, pXs, div_mul_eq_mul_div, ← Finset.sum_div]
            congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (eX.symm x s) (fun xm _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; ring
          have hc2 : (fun ys => if margAR ar = 0 then 0 else J2 (ar, ys) / margAR ar) =
              (fun ys => ∑ xm : Fin m, pXs xm * T' xm ys) := by
            ext ys; simp only [h0, ↓reduceIte, J2, hfac2, pXs, div_mul_eq_mul_div, ← Finset.sum_div]
            congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (eX.symm x s) (fun xm _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; ring
          have hmix : ∀ (S : Fin m → Fin d → ℝ), IsStoch S → IsPmf (fun ys => ∑ xm : Fin m, pXs xm * S xm ys) :=
            fun S hS => ⟨fun ys => Finset.sum_nonneg fun xm _ => mul_nonneg (hpXs.1 xm) (hS.1 xm ys), by
              rw [Finset.sum_comm]
              have h1 : ∀ xm, ∑ ys : Fin d, pXs xm * S xm ys = pXs xm := fun xm => by
                rw [← Finset.mul_sum, hS.2 xm, mul_one]
              simp_rw [h1]; exact hpXs.2⟩
          rw [hc1, hc2]
          exact entN_tv_continuity _ _ (hmix T hT) (hmix T' hT') (tvDist_mixture_le T T' pXs hpXs hε)
    _ = F_mod d ε := by rw [← Finset.sum_mul, hmAR_sum, one_mul]

/-- Telescoping bound across all `n` coordinates: `|H(A, Y^n) - H(A, Y'^n)| ≤ n * F_mod d ε`. -/
lemma entN_tensor_power_diff {α : Type*} [Fintype α] {m d : ℕ}
    (T T' : Fin m → Fin d → ℝ) (hT : IsStoch T) (hT' : IsStoch T')
    {ε : ℝ} (hε : ∀ x : Fin m, tvDist (T x) (T' x) ≤ ε)
    (n : ℕ) (p : α × Fin (Fintype.card (Fin n → Fin m)) → ℝ) (hp : IsPmf p) :
    |entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) =>
        ∑ x, p (ay.1, x) * tensorChan T n x ay.2) -
     entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) =>
        ∑ x, p (ay.1, x) * tensorChan T' n x ay.2)| ≤ (n : ℝ) * F_mod d ε := by
  let f : ℕ → ℝ := fun step => entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) =>
    ∑ x, p (ay.1, x) * hybridChan T T' n step x ay.2)
  have htel : f 0 - f n = ∑ s : Fin n, (f s.1 - f (s.1 + 1)) := by
    have h : ∀ t : ℕ, f 0 - f t = ∑ s ∈ Finset.range t, (f s - f (s + 1)) := fun t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ← ih]; ring
    rw [h n, Fin.sum_univ_eq_sum_range (fun s => f s - f (s + 1)) n]
  have hf0 : f 0 = entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * tensorChan T n x ay.2) := by
    simp only [f, hybridChan_zero]
  have hfn : f n = entN (fun ay : α × Fin (Fintype.card (Fin n → Fin d)) => ∑ x, p (ay.1, x) * tensorChan T' n x ay.2) := by
    simp only [f, hybridChan_n]
  rw [← hf0, ← hfn, htel]
  calc |∑ s : Fin n, (f s.1 - f (s.1 + 1))|
      ≤ ∑ s : Fin n, |f s.1 - f (s.1 + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Fin n, F_mod d ε := Finset.sum_le_sum fun s _ => entN_hybrid_step_diff T T' hT hT' hε n s p hp
    _ = (n : ℝ) * F_mod d ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Chain-rule subadditivity of conditional entropy for `n`-tuples:
`H(Y₁^n | Y₂^n) ≤ ∑ t : Fin n, H(Y_{1,t} | Y_{2,t})`. -/
lemma entN_cond_pi_le_sum {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (n : ℕ) (P : (Fin n → α) × (Fin n → α) → ℝ), IsPmf P →
      entN P - entN (fun y2 : Fin n → α => ∑ y1 : Fin n → α, P (y1, y2)) ≤
        ∑ t : Fin n,
          (entN (fun ab : α × α => ∑ y1 : Fin n → α, ∑ y2 : Fin n → α, if y1 t = ab.1 ∧ y2 t = ab.2 then P (y1, y2) else 0) -
           entN (fun b : α => ∑ y1 : Fin n → α, ∑ y2 : Fin n → α, if y2 t = b then P (y1, y2) else 0)) := by
  intro n
  induction n with
  | zero =>
    intro P hP
    have hP1 : P (Fin.elim0, Fin.elim0) = 1 := by
      have hsum := hP.2
      have huniq : ∀ z : (Fin 0 → α) × (Fin 0 → α), z = (Fin.elim0, Fin.elim0) := fun ⟨a, b⟩ =>
        Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
      rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0) (fun z _ hne => absurd (huniq z) hne)
        (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    have hE1 : entN P = 0 := by
      simp only [entN]
      rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)
        (fun z _ hne => absurd (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) hne)
        (fun h => absurd (Finset.mem_univ _) h), hP1, Real.negMulLog_one]
    have hE2 : entN (fun y2 : Fin 0 → α => ∑ y1 : Fin 0 → α, P (y1, y2)) = 0 := by
      simp only [entN]
      rw [Finset.sum_eq_single Fin.elim0
        (fun z _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single Fin.elim0
        (fun z _ hne => absurd (funext fun i => Fin.elim0 i) hne)
        (fun h => absurd (Finset.mem_univ _) h), hP1, Real.negMulLog_one]
    rw [hE1, hE2]; simp
  | succ n ih =>
    intro P hP
    let eCons : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun f => (f 0, fun t => f t.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun t => by simp) }
    -- Reindex `P` as `Q : ((Fin n → α) × (Fin n → α)) × α × α → ℝ` where `((X', Y'), (X₀, Y₀))`
    let eQ : ((Fin n → α) × (Fin n → α)) × α × α ≃ (Fin (n + 1) → α) × (Fin (n + 1) → α) :=
      { toFun := fun z => (eCons.symm (z.2.1, z.1.1), eCons.symm (z.2.2, z.1.2))
        invFun := fun p => (((eCons p.1).2, (eCons p.2).2), ((eCons p.1).1, (eCons p.2).1))
        left_inv := fun ⟨⟨x', y'⟩, x0, y0⟩ => by simp [eCons]
        right_inv := fun ⟨x, y⟩ => Prod.ext (eCons.left_inv x) (eCons.left_inv y) }
    let Q : ((Fin n → α) × (Fin n → α)) × α × α → ℝ := fun z => P (eQ z)
    have hQ_pmf : IsPmf Q := ⟨fun z => hP.1 _, by rw [Equiv.sum_comp eQ P]; exact hP.2⟩
    -- Step 1: `entN_cond_mi_nonneg Q` gives `H(Y₀) + H(X₀, X', Y₀, Y') ≤ H(X', Y', Y₀) + H(X₀, Y₀)`
    have hmi1 := entN_cond_mi_nonneg Q hQ_pmf
    -- Step 2: `R : α × (Fin n → α) × (Fin n → α) → ℝ` with `(Y₀, X', Y')`
    let R : α × (Fin n → α) × (Fin n → α) → ℝ := fun z => ∑ x0 : α, Q ((z.2.1, z.2.2), x0, z.1)
    have hR_pmf : IsPmf R := ⟨fun z => Finset.sum_nonneg fun x0 _ => hQ_pmf.1 _, by
      simp only [R, Fintype.sum_prod_type]
      have h1 : ∀ y0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, Q ((x', y'), x0, y0) =
          ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, Q ((x', y'), x0, y0) := fun _ => rfl
      have hsum := hQ_pmf.2
      simp only [Fintype.sum_prod_type] at hsum
      calc ∑ y0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, Q ((x', y'), x0, y0)
          = ∑ x' : Fin n → α, ∑ y0 : α, ∑ y' : Fin n → α, ∑ x0 : α, Q ((x', y'), x0, y0) := Finset.sum_comm
        _ = ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, ∑ x0 : α, Q ((x', y'), x0, y0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, ∑ y0 : α, Q ((x', y'), x0, y0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = 1 := hsum⟩
    have hmi2 := entN_cond_mi_nonneg R hR_pmf
    -- Match the entropies in `hmi1` and `hmi2`:
    have hEQ : entN Q = entN P := by
      simp only [entN, Q]; exact Equiv.sum_comp eQ (fun p => Real.negMulLog (P p))
    have hER : entN R = entN (fun ac : ((Fin n → α) × (Fin n → α)) × α => ∑ x0 : α, Q (ac.1, x0, ac.2)) := by
      let eR : α × (Fin n → α) × (Fin n → α) ≃ ((Fin n → α) × (Fin n → α)) × α :=
        { toFun := fun z => ((z.2.1, z.2.2), z.1)
          invFun := fun z => (z.2, z.1.1, z.1.2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      simp only [entN, R]
      exact Equiv.sum_comp eR (fun ac => Real.negMulLog (∑ x0 : α, Q (ac.1, x0, ac.2)))
    have hEY : entN (fun ac : α × (Fin n → α) => ∑ x' : Fin n → α, R (ac.1, x', ac.2)) =
        entN (fun y2 : Fin (n + 1) → α => ∑ y1 : Fin (n + 1) → α, P (y1, y2)) := by
      simp only [entN, R]
      rw [← Equiv.sum_comp eCons.symm]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      rw [← Equiv.sum_comp eCons.symm, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have hEX0Y0 : entN (fun bc : α × α => ∑ a : (Fin n → α) × (Fin n → α), Q (a, bc.1, bc.2)) =
        entN (fun ab : α × α => ∑ y1 : Fin (n + 1) → α, ∑ y2 : Fin (n + 1) → α, if y1 0 = ab.1 ∧ y2 0 = ab.2 then P (y1, y2) else 0) := by
      congr 1; ext ⟨a, b⟩
      rw [← Equiv.sum_comp eCons.symm]
      simp_rw [← Equiv.sum_comp eCons.symm]
      simp only [Q, eQ, eCons, Fintype.sum_prod_type, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.cons_zero]
      rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ a) h)]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp
    have hEY0 : entN (fun c : α => ∑ a : (Fin n → α) × (Fin n → α), ∑ x0 : α, Q (a, x0, c)) =
        entN (fun b : α => ∑ y1 : Fin (n + 1) → α, ∑ y2 : Fin (n + 1) → α, if y2 0 = b then P (y1, y2) else 0) := by
      congr 1; ext b
      rw [← Equiv.sum_comp eCons.symm]
      simp_rw [← Equiv.sum_comp eCons.symm]
      simp only [Q, eQ, eCons, Fintype.sum_prod_type, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.cons_zero]
      have h1 : ∀ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, P (Fin.cons x0 x', Fin.cons b y') =
          ∑ x0 : α, ∑ y' : Fin n → α, P (Fin.cons x0 x', Fin.cons b y') := fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp
    -- Tail marginal `Ptail : (Fin n → α) × (Fin n → α) → ℝ`
    let Ptail : (Fin n → α) × (Fin n → α) → ℝ := fun bc => ∑ y0 : α, R (y0, bc.1, bc.2)
    have hPtail_pmf : IsPmf Ptail := ⟨fun bc => Finset.sum_nonneg fun y0 _ => hR_pmf.1 _, by
      simp only [Ptail, Fintype.sum_prod_type]
      have h1 : ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, R (y0, x', y') =
          ∑ y0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, R (y0, x', y') := by
        calc ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, R (y0, x', y')
            = ∑ x' : Fin n → α, ∑ y0 : α, ∑ y' : Fin n → α, R (y0, x', y') :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, R (y0, x', y') := Finset.sum_comm
      rw [h1]; simpa [Fintype.sum_prod_type] using hR_pmf.2⟩
    have hPtail_y2 : (fun c : Fin n → α => ∑ y0 : α, ∑ x' : Fin n → α, R (y0, x', c)) =
        fun y2 : Fin n → α => ∑ y1 : Fin n → α, Ptail (y1, y2) := by
      ext y2; simp only [Ptail]; exact Finset.sum_comm
    have hih := ih Ptail hPtail_pmf
    have htail_m1 : ∀ t : Fin n,
        (fun ab : α × α => ∑ y1 : Fin n → α, ∑ y2 : Fin n → α, if y1 t = ab.1 ∧ y2 t = ab.2 then Ptail (y1, y2) else 0) =
        fun ab : α × α => ∑ y1 : Fin (n + 1) → α, ∑ y2 : Fin (n + 1) → α, if y1 t.succ = ab.1 ∧ y2 t.succ = ab.2 then P (y1, y2) else 0 := by
      intro t; ext ⟨a, b⟩
      rw [← Equiv.sum_comp eCons.symm]
      simp_rw [← Equiv.sum_comp eCons.symm]
      simp only [Ptail, R, Q, eQ, eCons, Fintype.sum_prod_type, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.cons_succ]
      have hpull : ∀ x' y', (if x' t = a ∧ y' t = b then ∑ y0 : α, ∑ x0 : α, P (Fin.cons x0 x', Fin.cons y0 y') else 0) =
          ∑ y0 : α, ∑ x0 : α, if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0 := fun x' y' => by
        split_ifs <;> simp
      simp_rw [hpull]
      calc ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, ∑ x0 : α, (if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0)
          = ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, ∑ y0 : α, (if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x' : Fin n → α, ∑ x0 : α, ∑ y' : Fin n → α, ∑ y0 : α, (if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, (if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_comm
        _ = ∑ x0 : α, ∑ x' : Fin n → α, ∑ y0 : α, ∑ y' : Fin n → α, (if x' t = a ∧ y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have htail_m2 : ∀ t : Fin n,
        (fun b : α => ∑ y1 : Fin n → α, ∑ y2 : Fin n → α, if y2 t = b then Ptail (y1, y2) else 0) =
        fun b : α => ∑ y1 : Fin (n + 1) → α, ∑ y2 : Fin (n + 1) → α, if y2 t.succ = b then P (y1, y2) else 0 := by
      intro t; ext b
      rw [← Equiv.sum_comp eCons.symm]
      simp_rw [← Equiv.sum_comp eCons.symm]
      simp only [Ptail, R, Q, eQ, eCons, Fintype.sum_prod_type, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fin.cons_succ]
      have hpull : ∀ x' y', (if y' t = b then ∑ y0 : α, ∑ x0 : α, P (Fin.cons x0 x', Fin.cons y0 y') else 0) =
          ∑ y0 : α, ∑ x0 : α, if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0 := fun x' y' => by
        split_ifs <;> simp
      simp_rw [hpull]
      calc ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, ∑ x0 : α, (if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0)
          = ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ x0 : α, ∑ y0 : α, (if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x' : Fin n → α, ∑ x0 : α, ∑ y' : Fin n → α, ∑ y0 : α, (if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x0 : α, ∑ x' : Fin n → α, ∑ y' : Fin n → α, ∑ y0 : α, (if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_comm
        _ = ∑ x0 : α, ∑ x' : Fin n → α, ∑ y0 : α, ∑ y' : Fin n → α, (if y' t = b then P (Fin.cons x0 x', Fin.cons y0 y') else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Fin.sum_univ_succ]
    simp_rw [htail_m1, htail_m2] at hih
    rw [hEQ, hEX0Y0, hEY0] at hmi1
    rw [hER, hEY, hPtail_y2] at hmi2
    dsimp only [Ptail] at hih
    linarith

/-- **Theorem 8 (Part 1 — Sharp Block-Length-Linear Multi-Letter Continuity `G_k_tensor_power_tv_continuity`):**
`|G_k (T^{\otimes n}) q - G_k (T'^{\otimes n}) q| ≤ n * ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)`
for every `n`, every `kU`, and every PMF `q` (the per-letter modulus depends ONLY on single-letter `kY j`!). -/
theorem G_k_tensor_power_tv_continuity {k m : ℕ} {kY kU : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 0 ≤ β j) (n : ℕ)
    (a : Fin (Fintype.card (Fin n → Fin m)) → ℝ)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j)
    (q : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (Fin n → Fin m))) → ℝ) (hq : IsPmf q) :
    |G_k (tensorChanK T n) c β a q - G_k (tensorChanK T' n) c β a q| ≤
      (n : ℝ) * ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  by_cases hn0 : n = 0
  · subst hn0
    -- For `n = 0`, `tensorChanK T 0 = tensorChanK T' 0` (empty product = 1)!
    have hEq : tensorChanK T 0 = tensorChanK T' 0 := by
      funext j x y; simp [tensorChanK, tensorChan]
    rw [hEq, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    have hcard0 : Fintype.card (Fin n → Fin m) = 0 := by simp [h0, hn0]
    have : IsEmpty (Fin (Fintype.card (Fin n → Fin m))) := by rw [hcard0]; infer_instance
    have := hq.2; simp at this
  have hε_nn' : ∀ j : Fin k, 0 ≤ ε j := fun j =>
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε j ⟨0, hm_pos⟩)
  have hterm : ∀ j : Fin k,
      |c j * (entN (margYk (tensorChanK T n) q j) - entN (margYk (tensorChanK T' n) q j)) -
       β j * (entN (margUYk (tensorChanK T n) q j) - entN (margUYk (tensorChanK T' n) q j))| ≤
        (n : ℝ) * (sharpWeight (c j) (β j) * F_mod (kY j) (ε j)) := by
    intro j
    let eX := Fintype.equivFin (Fin n → Fin m)
    let eY := Fintype.equivFin (Fin n → Fin (kY j))
    let pUX : Fin (kU j) × (Fin n → Fin m) → ℝ := fun ux =>
      ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = ux.1 then q (u, eX ux.2) else 0
    have hpUX : IsPmf pUX := by
      refine ⟨fun ux => Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
      simp only [pUX, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have h1 : ∀ x : Fin n → Fin m, ∑ uj : Fin (kU j), ∑ u : (∀ l : Fin k, Fin (kU l)),
          (if u j = uj then q (u, eX x) else 0) = ∑ u : (∀ l : Fin k, Fin (kU l)), q (u, eX x) := fun x => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ u : (∀ l : Fin k, Fin (kU l)), ∑ x : Fin n → Fin m, q (u, eX x) = ∑ x, q (u, x) :=
        fun u => Equiv.sum_comp eX (fun x => q (u, x))
      simp_rw [h2]; simpa [Fintype.sum_prod_type] using hq.2
    have hsumU_pUX : ∀ x : Fin n → Fin m, ∑ uj : Fin (kU j), pUX (uj, x) = margXk q (eX x) := fun x => by
      simp only [pUX, margXk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hspec : ∀ x : Fin m,
        (∀ xy, 0 ≤ maxCouplingRow (T j x) (T' j x) xy) ∧
        (∀ y1, ∑ y2, maxCouplingRow (T j x) (T' j x) (y1, y2) = T j x y1) ∧
        (∀ y2, ∑ y1, maxCouplingRow (T j x) (T' j x) (y1, y2) = T' j x y2) ∧
        (∑ y2, ∑ y1, if y2 = y1 then 0 else maxCouplingRow (T j x) (T' j x) (y1, y2)) = tvDist (T j x) (T' j x) :=
      fun x => maxCouplingRow_spec ⟨(hT j).1 x, (hT j).2 x⟩ ⟨(hT' j).1 x, (hT' j).2 x⟩
    -- Coordinatewise maximal coupling `J (uj, y1, y2) = ∑ x, pUX (uj, x) * ∏ t, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t)`
    let J : Fin (kU j) × (Fin n → Fin (kY j)) × (Fin n → Fin (kY j)) → ℝ := fun z =>
      ∑ x : Fin n → Fin m, pUX (z.1, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (z.2.1 t, z.2.2 t)
    have hprod_m1 : ∀ (x : Fin n → Fin m) (y1 : Fin n → Fin (kY j)),
        ∑ y2 : Fin n → Fin (kY j), (∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t)) =
          ∏ t : Fin n, T j (x t) (y1 t) := fun x y1 => by
      rw [← Fintype.prod_sum (fun t y => maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y))]
      exact Finset.prod_congr rfl fun t _ => (hspec (x t)).2.1 (y1 t)
    have hprod_m2 : ∀ (x : Fin n → Fin m) (y2 : Fin n → Fin (kY j)),
        ∑ y1 : Fin n → Fin (kY j), (∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t)) =
          ∏ t : Fin n, T' j (x t) (y2 t) := fun x y2 => by
      rw [← Fintype.prod_sum (fun t y => maxCouplingRow (T j (x t)) (T' j (x t)) (y, y2 t))]
      exact Finset.prod_congr rfl fun t _ => (hspec (x t)).2.2.1 (y2 t)
    have hJ_pmf : IsPmf J := by
      refine ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hpUX.1 _) (Finset.prod_nonneg fun t _ => (hspec _).1 _), ?_⟩
      simp only [J, Fintype.sum_prod_type]
      have h1 : ∀ uj : Fin (kU j), ∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j),
          ∑ x : Fin n → Fin m, pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
          ∑ x : Fin n → Fin m, pUX (uj, x) := fun uj => by
        have hinner : ∀ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), ∑ x : Fin n → Fin m,
            pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
            ∑ x : Fin n → Fin m, pUX (uj, x) * ∏ t : Fin n, T j (x t) (y1 t) := fun y1 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
            rw [← Finset.mul_sum, hprod_m1 x y1]
        simp_rw [hinner]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t y => T j (x t) y),
            Finset.prod_eq_one fun t _ => (hT j).2 (x t), mul_one]
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpUX.2
    -- Marginals of `J` match `margYk` and `margUYk` up to `eY`!
    have hEY1 : entN (fun y1 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin n → Fin (kY j), J (uj, y1, y2)) =
        entN (margYk (tensorChanK T n) q j) := by
      simp only [entN]; rw [← Equiv.sum_comp eY]
      refine Finset.sum_congr rfl fun y1 _ => congrArg Real.negMulLog ?_
      simp only [J, margYk, tensorChanK, tensorChan]
      rw [← Equiv.sum_comp eX]
      have h1 : ∀ uj, ∑ y2 : Fin n → Fin (kY j), ∑ x : Fin n → Fin m,
          pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
          ∑ x : Fin n → Fin m, pUX (uj, x) * ∏ t : Fin n, T j (x t) (y1 t) := fun uj => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hprod_m1 x y1]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_mul, hsumU_pUX x]; simp [eX, eY]
    have hEY2 : entN (fun y2 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin n → Fin (kY j), J (uj, y1, y2)) =
        entN (margYk (tensorChanK T' n) q j) := by
      simp only [entN]; rw [← Equiv.sum_comp eY]
      refine Finset.sum_congr rfl fun y2 _ => congrArg Real.negMulLog ?_
      simp only [J, margYk, tensorChanK, tensorChan]
      rw [← Equiv.sum_comp eX]
      have h1 : ∀ uj, ∑ y1 : Fin n → Fin (kY j), ∑ x : Fin n → Fin m,
          pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
          ∑ x : Fin n → Fin m, pUX (uj, x) * ∏ t : Fin n, T' j (x t) (y2 t) := fun uj => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hprod_m2 x y2]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_mul, hsumU_pUX x]; simp [eX, eY]
    have hEUY1 : entN (fun uy1 : Fin (kU j) × (Fin n → Fin (kY j)) => ∑ y2 : Fin n → Fin (kY j), J (uy1.1, uy1.2, y2)) =
        entN (margUYk (tensorChanK T n) q j) := by
      simp only [entN, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uj _ => ?_
      rw [← Equiv.sum_comp eY]
      refine Finset.sum_congr rfl fun y1 _ => congrArg Real.negMulLog ?_
      simp only [J, margUYk, tensorChanK, tensorChan]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin n → Fin m, ∑ y2 : Fin n → Fin (kY j),
          pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
          pUX (uj, x) * ∏ t : Fin n, T j (x t) (y1 t) := fun x => by rw [← Finset.mul_sum, hprod_m1 x y1]
      simp_rw [h1, pUX, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [← Equiv.sum_comp eX]; refine Finset.sum_congr rfl fun x _ => by simp [eX, eY]
      · simp
    have hEUY2 : entN (fun uy2 : Fin (kU j) × (Fin n → Fin (kY j)) => ∑ y1 : Fin n → Fin (kY j), J (uy2.1, y1, uy2.2)) =
        entN (margUYk (tensorChanK T' n) q j) := by
      simp only [entN, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uj _ => ?_
      rw [← Equiv.sum_comp eY]
      refine Finset.sum_congr rfl fun y2 _ => congrArg Real.negMulLog ?_
      simp only [J, margUYk, tensorChanK, tensorChan]
      rw [Finset.sum_comm]
      have h1 : ∀ x : Fin n → Fin m, ∑ y1 : Fin n → Fin (kY j),
          pUX (uj, x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) =
          pUX (uj, x) * ∏ t : Fin n, T' j (x t) (y2 t) := fun x => by rw [← Finset.mul_sum, hprod_m2 x y2]
      simp_rw [h1, pUX, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [← Equiv.sum_comp eX]; refine Finset.sum_congr rfl fun x _ => by simp [eX, eY]
      · simp
    -- Bound `H(Y₁^n | Y₂^n) ≤ n * F_mod (kY j) (ε j)` and `H(Y₂^n | Y₁^n) ≤ n * F_mod (kY j) (ε j)` via `entN_cond_pi_le_sum`!
    let P12 : (Fin n → Fin (kY j)) × (Fin n → Fin (kY j)) → ℝ := fun yy => ∑ uj : Fin (kU j), J (uj, yy.1, yy.2)
    have hP12_eq : ∀ y1 y2, P12 (y1, y2) =
        ∑ x : Fin n → Fin m, margXk q (eX x) * ∏ t : Fin n, maxCouplingRow (T j (x t)) (T' j (x t)) (y1 t, y2 t) :=
      fun y1 y2 => by
        simp only [P12, J]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hsumU_pUX x]
    have hP12_pmf : IsPmf P12 := ⟨fun yy => Finset.sum_nonneg fun uj _ => hJ_pmf.1 _, by
      simp only [P12, Fintype.sum_prod_type]
      have h1 : ∀ y1, ∑ y2, ∑ uj : Fin (kU j), J (uj, y1, y2) = ∑ uj : Fin (kU j), ∑ y2, J (uj, y1, y2) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hJ_pmf.2⟩
    have hcoord_err : ∀ t : Fin n,
        (∑ b : Fin (kY j), ∑ a : Fin (kY j), if b = a then 0 else
          ∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) ≤ ε j := by
      intro t
      have hcoord_P : ∀ a b : Fin (kY j),
          (∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) =
          ∑ x : Fin n → Fin m, margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b) := by
        intro a b
        simp_rw [hP12_eq]
        have hpull : ∀ (y1 y2 : Fin n → Fin (kY j)), (if y1 t = a ∧ y2 t = b then ∑ x : Fin n → Fin m, margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (y1 s, y2 s) else 0) =
            ∑ x : Fin n → Fin m, if y1 t = a ∧ y2 t = b then margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (y1 s, y2 s) else 0 :=
          fun y1 y2 => by split_ifs <;> simp
        simp_rw [hpull]
        have hswap1 : ∀ (y1 : Fin n → Fin (kY j)), ∑ y2 : Fin n → Fin (kY j), ∑ x : Fin n → Fin m, (if y1 t = a ∧ y2 t = b then margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (y1 s, y2 s) else 0) =
            ∑ x : Fin n → Fin m, ∑ y2 : Fin n → Fin (kY j), if y1 t = a ∧ y2 t = b then margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (y1 s, y2 s) else 0 :=
          fun _ => Finset.sum_comm
        simp_rw [hswap1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        -- Sum over `y1, y2` with `y1 t = a, y2 t = b` gives `margXk q (eX x) * maxCouplingRow ... (a, b) * 1`!
        let hsplit : (Fin n → Fin (kY j)) ≃ Fin (kY j) × ({s : Fin n // s ≠ t} → Fin (kY j)) :=
          { toFun := fun y => (y t, fun s => y s.1)
            invFun := fun z s => if h : s = t then z.1 else z.2 ⟨s, h⟩
            left_inv := fun y => by funext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
            right_inv := fun ⟨c, r⟩ => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
        rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
          (fun h => absurd (Finset.mem_univ a) h)]
        have hinner : ∀ r1 : ({s : Fin n // s ≠ t} → Fin (kY j)),
            (∑ y2 : Fin n → Fin (kY j), if hsplit.symm (a, r1) t = a ∧ y2 t = b then
              margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (hsplit.symm (a, r1) s, y2 s) else 0) =
            margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b) *
              ∏ s : {s : Fin n // s ≠ t}, T j (x s.1) (r1 s) := fun r1 => by
          rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
            (fun h => absurd (Finset.mem_univ b) h)]
          have hterm_eq : ∀ r2 : ({s : Fin n // s ≠ t} → Fin (kY j)),
              (if hsplit.symm (a, r1) t = a ∧ hsplit.symm (b, r2) t = b then
                margXk q (eX x) * ∏ s : Fin n, maxCouplingRow (T j (x s)) (T' j (x s)) (hsplit.symm (a, r1) s, hsplit.symm (b, r2) s) else 0) =
              margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b) *
                ∏ s : {s : Fin n // s ≠ t}, maxCouplingRow (T j (x s.1)) (T' j (x s.1)) (r1 s, r2 s) := fun r2 => by
            have ha1 : hsplit.symm (a, r1) t = a := by simp [hsplit]
            have hb1 : hsplit.symm (b, r2) t = b := by simp [hsplit]
            rw [if_pos ⟨ha1, hb1⟩, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ha1, hb1, mul_assoc]
            congr 2
            rw [← Finset.prod_attach (Finset.univ.erase t)]
            refine Finset.prod_bij (fun s _ => ⟨s.1, (Finset.mem_erase.mp s.2).1⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun s1 _ s2 _ h => Subtype.ext (Subtype.mk.inj h))
              (fun s _ => ⟨⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
              (fun s _ => by simp [hsplit, (Finset.mem_erase.mp s.2).1])
          simp_rw [hterm_eq, ← Finset.mul_sum,
            ← Fintype.prod_sum (fun s y => maxCouplingRow (T j (x s.1)) (T' j (x s.1)) (r1 s, y))]
          congr 1; exact Finset.prod_congr rfl fun s _ => (hspec (x s.1)).2.1 (r1 s)
        simp_rw [hinner, ← Finset.mul_sum, ← Fintype.prod_sum (fun (s : {s : Fin n // s ≠ t}) y => T j (x s.1) y)]
        rw [Finset.prod_eq_one fun s _ => (hT j).2 (x s.1), mul_one]
      simp_rw [hcoord_P]
      have hpull : ∀ b a, (if b = a then (0 : ℝ) else ∑ x : Fin n → Fin m, margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b)) =
          ∑ x : Fin n → Fin m, if b = a then 0 else margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b) := fun b a => by
        split_ifs <;> simp
      simp_rw [hpull]
      have hswap1 : ∀ b, ∑ a : Fin (kY j), ∑ x : Fin n → Fin m, (if b = a then (0 : ℝ) else margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b)) =
          ∑ x : Fin n → Fin m, ∑ a : Fin (kY j), if b = a then 0 else margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap1]; rw [Finset.sum_comm]
      have hrew : ∀ x : Fin n → Fin m,
          (∑ b : Fin (kY j), ∑ a : Fin (kY j), if b = a then (0 : ℝ) else margXk q (eX x) * maxCouplingRow (T j (x t)) (T' j (x t)) (a, b)) =
          margXk q (eX x) * tvDist (T j (x t)) (T' j (x t)) := fun x => by
        rw [← (hspec (x t)).2.2.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      simp_rw [hrew]
      have hpX_sum : ∑ x : Fin n → Fin m, margXk q (eX x) = 1 := by
        rw [Equiv.sum_comp eX (margXk q)]
        simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
      calc ∑ x : Fin n → Fin m, margXk q (eX x) * tvDist (T j (x t)) (T' j (x t))
          ≤ ∑ x : Fin n → Fin m, margXk q (eX x) * ε j :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hε j (x t)) (margXk_nonneg hq (eX x))
        _ = ε j := by rw [← Finset.sum_mul, hpX_sum, one_mul]
    have hA : entN P12 - entN (fun y2 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin n → Fin (kY j), J (uj, y1, y2)) ≤
        (n : ℝ) * F_mod (kY j) (ε j) := by
      have hEq : (fun y2 : Fin n → Fin (kY j) => ∑ y1 : Fin n → Fin (kY j), P12 (y1, y2)) =
          fun y2 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y1 : Fin n → Fin (kY j), J (uj, y1, y2) := by
        ext y2; simp only [P12]; exact Finset.sum_comm
      rw [← hEq]
      refine (entN_cond_pi_le_sum n P12 hP12_pmf).trans ?_
      calc ∑ t : Fin n, _
          ≤ ∑ _t : Fin n, F_mod (kY j) (ε j) := by
            refine Finset.sum_le_sum fun t _ => ?_
            let Pt : Fin (kY j) × Fin (kY j) → ℝ := fun ab =>
              ∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), if y1 t = ab.1 ∧ y2 t = ab.2 then P12 (y1, y2) else 0
            have hPt_pmf : IsPmf Pt := by
              refine ⟨fun ab => Finset.sum_nonneg fun y1 _ => Finset.sum_nonneg fun y2 _ => by
                split_ifs <;> [exact hP12_pmf.1 _; exact le_refl 0], ?_⟩
              simp only [Pt, Fintype.sum_prod_type]
              have h1 : ∀ a, ∑ b : Fin (kY j), ∑ y1, ∑ y2, (if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) =
                  ∑ y1, ∑ y2, if y1 t = a then P12 (y1, y2) else 0 := fun a => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                rw [Finset.sum_eq_single (y2 t) (fun b _ hne => by simp [Ne.symm hne])
                  (fun h => absurd (Finset.mem_univ _) h)]
                by_cases h : y1 t = a <;> simp [h]
              simp_rw [h1]; rw [Finset.sum_comm]
              have h2 : ∀ y1, ∑ a : Fin (kY j), ∑ y2, (if y1 t = a then P12 (y1, y2) else 0) = ∑ y2, P12 (y1, y2) := fun y1 => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => by
                  rw [Finset.sum_eq_single (y1 t) (fun a _ hne => by simp [Ne.symm hne])
                    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
              simp_rw [h2]; simpa [Fintype.sum_prod_type] using hP12_pmf.2
            have hPt_m2 : (fun b : Fin (kY j) => ∑ a : Fin (kY j), Pt (a, b)) =
                fun b : Fin (kY j) => ∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), if y2 t = b then P12 (y1, y2) else 0 := by
              ext b; simp only [Pt]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
              rw [Finset.sum_eq_single (y1 t) (fun a _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h)]
              by_cases h : y2 t = b <;> simp [h]
            have hf := entN_pair_cond_le_F_mod Pt hPt_pmf (hcoord_err t)
            rwa [hPt_m2] at hf
        _ = (n : ℝ) * F_mod (kY j) (ε j) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hB : entN P12 - entN (fun y1 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin n → Fin (kY j), J (uj, y1, y2)) ≤
        (n : ℝ) * F_mod (kY j) (ε j) := by
      let P21 : (Fin n → Fin (kY j)) × (Fin n → Fin (kY j)) → ℝ := fun yy => P12 (yy.2, yy.1)
      have hP21_pmf : IsPmf P21 := ⟨fun yy => hP12_pmf.1 _,
        (Equiv.sum_comp (Equiv.prodComm _ _) P12).trans hP12_pmf.2⟩
      have hEP : entN P21 = entN P12 := by
        simp only [entN, P21]; exact Equiv.sum_comp (Equiv.prodComm _ _) (fun yy => Real.negMulLog (P12 yy))
      have hEq : (fun y1 : Fin n → Fin (kY j) => ∑ y2 : Fin n → Fin (kY j), P21 (y2, y1)) =
          fun y1 : Fin n → Fin (kY j) => ∑ uj : Fin (kU j), ∑ y2 : Fin n → Fin (kY j), J (uj, y1, y2) := by
        ext y1; simp only [P21, P12]; exact Finset.sum_comm
      rw [← hEP, ← hEq]
      refine (entN_cond_pi_le_sum n P21 hP21_pmf).trans ?_
      calc ∑ t : Fin n, _
          ≤ ∑ _t : Fin n, F_mod (kY j) (ε j) := by
            refine Finset.sum_le_sum fun t _ => ?_
            let Qt : Fin (kY j) × Fin (kY j) → ℝ := fun ab =>
              ∑ y2 : Fin n → Fin (kY j), ∑ y1 : Fin n → Fin (kY j), if y2 t = ab.1 ∧ y1 t = ab.2 then P21 (y2, y1) else 0
            have hQt_pmf : IsPmf Qt := by
              refine ⟨fun ab => Finset.sum_nonneg fun y2 _ => Finset.sum_nonneg fun y1 _ => by
                split_ifs <;> [exact hP21_pmf.1 _; exact le_refl 0], ?_⟩
              simp only [Qt, Fintype.sum_prod_type]
              have h1 : ∀ a, ∑ b : Fin (kY j), ∑ y2, ∑ y1, (if y2 t = a ∧ y1 t = b then P21 (y2, y1) else 0) =
                  ∑ y2, ∑ y1, if y2 t = a then P21 (y2, y1) else 0 := fun a => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                rw [Finset.sum_eq_single (y1 t) (fun b _ hne => by simp [Ne.symm hne])
                  (fun h => absurd (Finset.mem_univ _) h)]
                by_cases h : y2 t = a <;> simp [h]
              simp_rw [h1]; rw [Finset.sum_comm]
              have h2 : ∀ y2, ∑ a : Fin (kY j), ∑ y1, (if y2 t = a then P21 (y2, y1) else 0) = ∑ y1, P21 (y2, y1) := fun y2 => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => by
                  rw [Finset.sum_eq_single (y2 t) (fun a _ hne => by simp [Ne.symm hne])
                    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
              simp_rw [h2]; simpa [Fintype.sum_prod_type] using hP21_pmf.2
            have hQt_m2 : (fun b : Fin (kY j) => ∑ a : Fin (kY j), Qt (a, b)) =
                fun b : Fin (kY j) => ∑ y2 : Fin n → Fin (kY j), ∑ y1 : Fin n → Fin (kY j), if y1 t = b then P21 (y2, y1) else 0 := by
              ext b; simp only [Qt]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
              rw [Finset.sum_eq_single (y2 t) (fun a _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h)]
              by_cases h : y1 t = b <;> simp [h]
            have hQt_err : (∑ b : Fin (kY j), ∑ a : Fin (kY j), if b = a then 0 else Qt (a, b)) ≤ ε j := by
              have hswap : (∑ b : Fin (kY j), ∑ a : Fin (kY j), if b = a then 0 else Qt (a, b)) =
                  ∑ a : Fin (kY j), ∑ b : Fin (kY j), if a = b then 0 else
                    ∑ y1 : Fin n → Fin (kY j), ∑ y2 : Fin n → Fin (kY j), if y1 t = b ∧ y2 t = a then P12 (y1, y2) else 0 := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                by_cases hab : a = b
                · simp [hab]
                · rw [if_neg (Ne.symm hab), if_neg hab]; simp only [Qt, P21]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => by
                    simp only [and_comm]
              rw [hswap]; exact hcoord_err t
            have hf := entN_pair_cond_le_F_mod Qt hQt_pmf hQt_err
            rwa [hQt_m2] at hf
        _ = (n : ℝ) * F_mod (kY j) (ε j) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsharp := sharp_receiver_diff_of_coupling J hJ_pmf (c j) (β j) ((n : ℝ) * F_mod (kY j) (ε j))
      (hβ j) (mul_nonneg (Nat.cast_nonneg n) (F_mod_nonneg (kY j) (hε_nn' j))) hA hB
    rw [hEY1, hEY2, hEUY1, hEUY2] at hsharp
    linarith [hsharp]
  have hG_diff : G_k (tensorChanK T n) c β a q - G_k (tensorChanK T' n) c β a q =
      ∑ j : Fin k, (c j * (entN (margYk (tensorChanK T n) q j) - entN (margYk (tensorChanK T' n) q j)) -
        β j * (entN (margUYk (tensorChanK T n) q j) - entN (margUYk (tensorChanK T' n) q j))) := by
    simp only [G_k, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hG_diff, Finset.mul_sum]
  calc |∑ j : Fin k, _|
      ≤ ∑ j : Fin k, |c j * (entN (margYk (tensorChanK T n) q j) - entN (margYk (tensorChanK T' n) q j)) -
          β j * (entN (margUYk (tensorChanK T n) q j) - entN (margUYk (tensorChanK T' n) q j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, (n : ℝ) * (sharpWeight (c j) (β j) * F_mod (kY j) (ε j)) := Finset.sum_le_sum fun j _ => hterm j

/-- **Theorem 8 (Part 2 — Sharp Normalized Multi-Letter Value Continuity `M_tensor_power_tv_continuity`):**
For every `n ≥ 1`, `|M_k (T^{\otimes n}) / n - M_k (T'^{\otimes n}) / n| ≤ L_*(T, T')` (block-length independent!). -/
theorem M_tensor_power_tv_continuity {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j)
    (n : ℕ) (hn : 1 ≤ n) (a : Fin (Fintype.card (Fin n → Fin m)) → ℝ)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j) :
    |M_k (tensorChanK T n) c β a / (n : ℝ) - M_k (tensorChanK T' n) c β a / (n : ℝ)| ≤
      ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  have hm_n : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  have hT_n : ∀ j, IsStoch (tensorChanK T n j) := fun j => isStoch_tensorChan (hT j) n
  have hT'_n : ∀ j, IsStoch (tensorChanK T' n j) := fun j => isStoch_tensorChan (hT' j) n
  rcases G_k_subset_cardinality_reduction hm_n (tensorChanK T n) hT_n c β hβ hbc a with ⟨kU1, _, q1, _, _, hq1, _, hmax1⟩
  rcases G_k_subset_cardinality_reduction hm_n (tensorChanK T' n) hT'_n c β hβ hbc a with ⟨kU2, _, q2, _, _, hq2, _, hmax2⟩
  rw [M_k_eq_of_max (tensorChanK T n) c β a hq1 hmax1, M_k_eq_of_max (tensorChanK T' n) c β a hq2 hmax2]
  have hd1 := G_k_tensor_power_tv_continuity T T' hT hT' c β (fun j => by linarith [hβ j]) n a ε hε q1 hq1
  have hd2 := G_k_tensor_power_tv_continuity T T' hT hT' c β (fun j => by linarith [hβ j]) n a ε hε q2 hq2
  have h1 := hmax2 kU1 q1 hq1
  have h2 := hmax1 kU2 q2 hq2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  rw [abs_le] at hd1 hd2 ⊢
  constructor <;> linarith

/-- Regularized (multi-letter asymptotic) functional `M_reg T c β = sup_{n ≥ 1} M_k(T^{\otimes n}, a=0) / n`. -/
noncomputable def M_reg {k m : ℕ} {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (c β : Fin k → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK T n) c β 0 / (n : ℝ)}

lemma M_reg_bddAbove {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) :
    BddAbove {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK T n) c β 0 / (n : ℝ)} := by
  have hkY_pos : ∀ j : Fin k, 0 < kY j := fun j => by
    by_contra h; have h0 : kY j = 0 := by omega
    have h1 := (hT j).2 ⟨0, hm⟩
    have : IsEmpty (Fin (kY j)) := by rw [h0]; infer_instance
    simp at h1
  refine ⟨∑ j : Fin k, |c j| * Real.log (kY j : ℝ), ?_⟩
  rintro v ⟨n, hn, rfl⟩
  have hm_n : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  have hT_n : ∀ j, IsStoch (tensorChanK T n j) := fun j => isStoch_tensorChan (hT j) n
  rcases G_k_subset_cardinality_reduction hm_n (tensorChanK T n) hT_n c β hβ hbc 0 with ⟨kU, _, q, _, _, hq, _, hmax⟩
  rw [M_k_eq_of_max (tensorChanK T n) c β 0 hq hmax]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hn_pos]
  -- Bound `G_k(q) ≤ ∑ j, |c j| * n * log (kY j)` using `H(U) ≤ ∑ H(U_j) ≤ ∑ H(U_j, Y_j) ≤ ∑ β_j H(U_j, Y_j)`!
  have hmUall_pmf : IsPmf (margUall q) := ⟨margUall_nonneg hq, by simpa [margUall, Fintype.sum_prod_type] using hq.2⟩
  have hU_sub : entN (margUall q) ≤ ∑ j : Fin k, entN (margUk q j) := entN_pi_le_sum (margUall q) hmUall_pmf
  have hUY_ge : ∀ j : Fin k, entN (margUk q j) ≤ β j * entN (margUYk (tensorChanK T n) q j) := by
    intro j
    have hmUY_pmf : IsPmf (margUYk (tensorChanK T n) q j) := by
      refine ⟨margUYk_nonneg hT_n hq j, ?_⟩
      simp only [margUYk, Fintype.sum_prod_type]
      have h1 : ∀ uj, ∑ y, ∑ u : (∀ l : Fin k, Fin (kU l)),
          (if u j = uj then ∑ x, q (u, x) * tensorChanK T n j x y else 0) = margUk q j uj := fun uj => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT_n j).2 x, mul_one]
        · simp
      simp_rw [h1]; simp only [margUk]; rw [Finset.sum_comm]
      have h2 : ∀ u, ∑ uj : Fin (kU j), (if u j = uj then margUall q u else 0) = margUall q u := fun u => by
        rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h2]; exact hmUall_pmf.2
    have h1 := entN_marg_fst_le (margUYk (tensorChanK T n) q j) hmUY_pmf.1
    have hm1 : (fun uj => ∑ y, margUYk (tensorChanK T n) q j (uj, y)) = margUk q j := by
      ext uj; simp only [margUYk, margUk, margUall]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT_n j).2 x, mul_one]
      · simp
    rw [hm1] at h1
    have hnn := entN_nonneg _ hmUY_pmf
    nlinarith [hβ j]
  have hY_le : ∀ j : Fin k, c j * entN (margYk (tensorChanK T n) q j) ≤ |c j| * ((n : ℝ) * Real.log (kY j : ℝ)) := by
    intro j
    have : Nonempty (Fin (Fintype.card (Fin n → Fin (kY j)))) :=
      ⟨⟨0, Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hkY_pos j⟩⟩⟩⟩
    have hmY_pmf : IsPmf (margYk (tensorChanK T n) q j) := by
      refine ⟨margYk_nonneg hT_n hq j, ?_⟩
      simp only [margYk]; rw [Finset.sum_comm]
      have h1 : ∀ x, ∑ y, margXk q x * tensorChanK T n j x y = margXk q x := fun x => by
        rw [← Finset.mul_sum, (hT_n j).2 x, mul_one]
      simp_rw [h1]; simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
    have hnn := entN_nonneg _ hmY_pmf
    have hlog := entN_le_log_card _ hmY_pmf
    have hcard : (Fintype.card (Fin (Fintype.card (Fin n → Fin (kY j)))) : ℝ) = (kY j : ℝ) ^ n := by
      simp [Fintype.card_fin]
    rw [hcard, Real.log_pow] at hlog
    calc c j * entN (margYk (tensorChanK T n) q j)
        ≤ |c j| * entN (margYk (tensorChanK T n) q j) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
      _ ≤ |c j| * ((n : ℝ) * Real.log (kY j : ℝ)) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  have hsum_Y := Finset.sum_le_sum (s := Finset.univ) fun j _ => hY_le j
  have hsum_UY := Finset.sum_le_sum (s := Finset.univ) fun j _ => hUY_ge j
  simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hrhs : (∑ j : Fin k, |c j| * Real.log (kY j : ℝ)) * (n : ℝ) =
      ∑ j : Fin k, |c j| * ((n : ℝ) * Real.log (kY j : ℝ)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Theorem 8 (Part 3 — Sharp Regularized Multi-Letter Continuity `M_reg_tv_continuity`):**
`|M_reg T c β - M_reg T' c β| ≤ ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)`! -/
theorem M_reg_tv_continuity {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T T' : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j)) (hT' : ∀ j, IsStoch (T' j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (T' j x) ≤ ε j) :
    |M_reg T c β - M_reg T' c β| ≤ ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j) := by
  set L := ∑ j : Fin k, sharpWeight (c j) (β j) * F_mod (kY j) (ε j)
  have hne1 : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK T n) c β 0 / (n : ℝ)}.Nonempty :=
    ⟨M_k (tensorChanK T 1) c β 0 / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
  have hne2 : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK T' n) c β 0 / (n : ℝ)}.Nonempty :=
    ⟨M_k (tensorChanK T' 1) c β 0 / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
  have hbdd1 := M_reg_bddAbove hm T hT c β hβ hbc
  have hbdd2 := M_reg_bddAbove hm T' hT' c β hβ hbc
  have h1 : M_reg T c β ≤ M_reg T' c β + L := by
    apply csSup_le hne1
    rintro v ⟨n, hn, rfl⟩
    have hstep := M_tensor_power_tv_continuity hm T T' hT hT' c β hβ hbc n hn 0 ε hε
    have hmem : M_k (tensorChanK T' n) c β 0 / (n : ℝ) ≤ M_reg T' c β :=
      le_csSup hbdd2 ⟨n, hn, rfl⟩
    rw [abs_le] at hstep; linarith
  have h2 : M_reg T' c β ≤ M_reg T c β + L := by
    apply csSup_le hne2
    rintro v ⟨n, hn, rfl⟩
    have hstep := M_tensor_power_tv_continuity hm T T' hT hT' c β hβ hbc n hn 0 ε hε
    have hmem : M_k (tensorChanK T n) c β 0 / (n : ℝ) ≤ M_reg T c β :=
      le_csSup hbdd1 ⟨n, hn, rfl⟩
    rw [abs_le] at hstep; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 20. Application Corollary — Deterministic Tensorization & Near-Deterministic Non-Additivity Bound -/

/-- A deterministic `k`-receiver broadcast channel `Y_j = f j X`. -/
def detChan {k m : ℕ} {kY : Fin k → ℕ} (f : ∀ j : Fin k, Fin m → Fin (kY j))
    (j : Fin k) (x : Fin m) (y : Fin (kY j)) : ℝ :=
  if f j x = y then 1 else 0

lemma isStoch_detChan {k m : ℕ} {kY : Fin k → ℕ} (f : ∀ j : Fin k, Fin m → Fin (kY j))
    (j : Fin k) : IsStoch (detChan f j) :=
  ⟨fun x y => by dsimp [detChan]; split_ifs <;> norm_num, fun x => by simp [detChan]⟩

/-- General subadditivity of entropy over any finite product of finite types `∀ i : ι, α i`. -/
lemma entN_pi_type_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)]
    (p : (∀ i : ι, α i) → ℝ) (hp : IsPmf p) :
    entN p ≤ ∑ i : ι, entN (fun ai : α i => ∑ u : (∀ j : ι, α j), if u i = ai then p u else 0) := by
  let marg : ∀ i : ι, α i → ℝ := fun i ai => ∑ u, if u i = ai then p u else 0
  have hmarg_nn : ∀ i ai, 0 ≤ marg i ai := fun i ai =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hp.1 u; exact le_refl 0]
  have hmarg_ge : ∀ i u, p u ≤ marg i (u i) := fun i u => by
    have h := Finset.single_le_sum (f := fun u' => if u' i = u i then p u' else 0)
      (fun u' _ => by split_ifs <;> [exact hp.1 u'; exact le_refl 0]) (Finset.mem_univ u)
    simpa using h
  let prodM : (∀ i : ι, α i) → ℝ := fun u => ∏ i : ι, marg i (u i)
  have hprod_sum : ∑ u : (∀ i : ι, α i), prodM u = 1 := by
    simp only [prodM, ← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [marg]; rw [Finset.sum_comm]
    have h1 : ∀ u, ∑ ai : α i, (if u i = ai then p u else 0) = p u := fun u => by
      rw [Finset.sum_eq_single (u i) (fun ai _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp_rw [h1]; exact hp.2
  have hpt : ∀ u : (∀ i : ι, α i),
      Real.negMulLog (p u) ≤ -(p u * ∑ i : ι, Real.log (marg i (u i))) + (prodM u - p u) := fun u => by
    rcases eq_or_lt_of_le (hp.1 u) with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, neg_zero, sub_zero, zero_add]
      exact Finset.prod_nonneg fun i _ => hmarg_nn i (u i)
    · have hm_pos : ∀ i : ι, 0 < marg i (u i) := fun i => lt_of_lt_of_le hpos (hmarg_ge i u)
      have hprod_pos : 0 < prodM u := Finset.prod_pos fun i _ => hm_pos i
      have hlog := Real.log_le_sub_one_of_pos (div_pos hprod_pos hpos)
      rw [Real.log_div (ne_of_gt hprod_pos) (ne_of_gt hpos),
        Real.log_prod (fun i _ => ne_of_gt (hm_pos i))] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hsimp : p u * (prodM u / p u - 1) = prodM u - p u := by field_simp [ne_of_gt hpos]
      rw [hsimp] at hmul; simp only [Real.negMulLog]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hpt u
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum, hp.2, sub_self, add_zero] at hsum
  have hrhs : ∑ u : (∀ i : ι, α i), -(p u * ∑ i : ι, Real.log (marg i (u i))) = ∑ i : ι, entN (marg i) := by
    have h1 : ∀ u, -(p u * ∑ i : ι, Real.log (marg i (u i))) = ∑ i : ι, -(p u * Real.log (marg i (u i))) := fun u => by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [entN, Real.negMulLog]
    have h2 : ∀ ai : α i, -marg i ai * Real.log (marg i ai) =
        ∑ u : (∀ j : ι, α j), if u i = ai then -(p u * Real.log (marg i (u i))) else 0 := fun ai => by
      rw [neg_mul]; simp only [marg, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs with hu <;> simp [hu]
    simp_rw [h2]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (u i) (fun ai _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  rw [hrhs] at hsum; exact hsum

/-- Entropy of an `n`-fold i.i.d. product PMF equals `n * entN p`. -/
lemma entN_iid_prod {α : Type*} [Fintype α] (p : α → ℝ) (hp : IsPmf p) (n : ℕ) :
    entN (fun x : Fin n → α => ∏ t : Fin n, p (x t)) = (n : ℝ) * entN p := by
  have hterm : ∀ x : Fin n → α,
      Real.negMulLog (∏ t : Fin n, p (x t)) =
        ∑ t : Fin n, (∏ s ∈ Finset.univ.erase t, p (x s)) * Real.negMulLog (p (x t)) := fun x => by
    by_cases h0 : ∃ t0 : Fin n, p (x t0) = 0
    · rcases h0 with ⟨t0, ht0⟩
      have hprod0 : (∏ t : Fin n, p (x t)) = 0 := Finset.prod_eq_zero (Finset.mem_univ t0) ht0
      rw [hprod0, Real.negMulLog_zero]
      symm; refine Finset.sum_eq_zero fun t _ => ?_
      by_cases ht : t = t0
      · subst ht; simp [ht0]
      · have hprod0' : (∏ s ∈ Finset.univ.erase t, p (x s)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ht, Finset.mem_univ t0⟩) ht0
        simp [hprod0']
    · push Not at h0
      have hpos : ∀ t : Fin n, 0 < p (x t) := fun t => lt_of_le_of_ne (hp.1 _) (Ne.symm (h0 t))
      simp only [Real.negMulLog, Real.log_prod (fun t _ => ne_of_gt (hpos t)), neg_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]; ring
  simp only [entN, hterm]
  rw [Finset.sum_comm]
  have hcoord : ∀ t : Fin n,
      (∑ x : Fin n → α, (∏ s ∈ Finset.univ.erase t, p (x s)) * Real.negMulLog (p (x t))) = entN p := fun t => by
    let hsplit : (Fin n → α) ≃ α × ({s : Fin n // s ≠ t} → α) :=
      { toFun := fun x => (x t, fun s => x s.1)
        invFun := fun y s => if h : s = t then y.1 else y.2 ⟨s, h⟩
        left_inv := fun x => by ext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
        right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
    rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hprod_eq : ∀ r : ({s : Fin n // s ≠ t} → α),
        (∏ s ∈ Finset.univ.erase t, p (hsplit.symm (a, r) s)) = ∏ s : {s : Fin n // s ≠ t}, p (r s) := fun r => by
      symm
      refine Finset.prod_bij (fun (s : {s : Fin n // s ≠ t}) _ => s.1)
        (fun s _ => Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
        (fun s₁ _ s₂ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩)
        (fun s _ => by simp [hsplit, s.2])
    have hat : ∀ r : ({s : Fin n // s ≠ t} → α), hsplit.symm (a, r) t = a := fun r => by simp [hsplit]
    simp_rw [hprod_eq, hat, ← Finset.sum_mul, ← Fintype.prod_sum]
    have h1 : (∏ _s : {s : Fin n // s ≠ t}, ∑ b : α, p b) = 1 := Finset.prod_eq_one fun _ _ => hp.2
    rw [h1, one_mul]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

/-- Single-use tensor power `T^{\otimes 1}` has the exact same `M_k` as `T`. -/
lemma M_k_tensorChanK_one {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (c β : Fin k → ℝ) (hβ : ∀ j, 1 ≤ β j) (hbc : ∀ j, c j ≤ β j) :
    M_k (tensorChanK T 1) c β 0 = M_k T c β 0 := by
  let eX := Fintype.equivFin (Fin 1 → Fin m)
  let eX1 : Fin m ≃ Fin (Fintype.card (Fin 1 → Fin m)) :=
    (Equiv.funUnique (Fin 1) (Fin m)).symm.trans eX
  let eY1 : ∀ j : Fin k, Fin (kY j) ≃ Fin (Fintype.card (Fin 1 → Fin (kY j))) := fun j =>
    (Equiv.funUnique (Fin 1) (Fin (kY j))).symm.trans (Fintype.equivFin (Fin 1 → Fin (kY j)))
  have hT1_eq : ∀ j x y, tensorChanK T 1 j (eX1 x) (eY1 j y) = T j x y := fun j x y => by
    simp only [tensorChanK, tensorChan, eX1, eY1, eX, Equiv.trans_apply, Equiv.symm_apply_apply,
      Finset.univ_unique, Finset.prod_singleton, Equiv.funUnique_symm_apply, uniqueElim_default]
  have hbij : ∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
      let q1 : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (Fin 1 → Fin m))) → ℝ := fun z => q (z.1, eX1.symm z.2)
      IsPmf q1 ∧ G_k (tensorChanK T 1) c β 0 q1 = G_k T c β 0 q := by
    intro kU q hq q1
    have hpmf1 : IsPmf q1 := ⟨fun z => hq.1 _, by
      simp only [q1, Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x1, q (u, eX1.symm x1) = ∑ x, q (u, x) := fun u => Equiv.sum_comp eX1.symm (fun x => q (u, x))
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    have hmU : margUall q1 = margUall q := by
      ext u; simp only [margUall, q1]; exact Equiv.sum_comp eX1.symm (fun x => q (u, x))
    have hmX : ∀ x, margXk q1 (eX1 x) = margXk q x := fun x => by
      simp only [margXk, q1, Equiv.symm_apply_apply]
    have hmY : ∀ j, entN (margYk (tensorChanK T 1) q1 j) = entN (margYk T q j) := fun j => by
      simp only [entN]
      rw [← Equiv.sum_comp (eY1 j) (fun y1 => Real.negMulLog (margYk (tensorChanK T 1) q1 j y1))]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      simp only [margYk]
      rw [← Equiv.sum_comp eX1]
      refine Finset.sum_congr rfl fun x _ => by rw [hmX x, hT1_eq j x y]
    have hmUY : ∀ j, entN (margUYk (tensorChanK T 1) q1 j) = entN (margUYk T q j) := fun j => by
      simp only [entN, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uj _ => ?_
      rw [← Equiv.sum_comp (eY1 j) (fun y1 => Real.negMulLog (margUYk (tensorChanK T 1) q1 j (uj, y1)))]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      simp only [margUYk]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [← Equiv.sum_comp eX1]
        refine Finset.sum_congr rfl fun x _ => by simp only [q1, Equiv.symm_apply_apply, hT1_eq j x y]
      · rfl
    exact ⟨hpmf1, by simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hmU, hmY, hmUY]⟩
  have hm1 : 0 < Fintype.card (Fin 1 → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
  have hT1 : ∀ j, IsStoch (tensorChanK T 1 j) := fun j => isStoch_tensorChan (hT j) 1
  rcases G_k_subset_cardinality_reduction hm T hT c β hβ hbc 0 with ⟨kU0, _, q0, _, _, hq0, _, hmax0⟩
  rcases G_k_subset_cardinality_reduction hm1 (tensorChanK T 1) hT1 c β hβ hbc 0 with ⟨kU1, _, q1, _, _, hq1, _, hmax1⟩
  rw [M_k_eq_of_max T c β 0 hq0 hmax0, M_k_eq_of_max (tensorChanK T 1) c β 0 hq1 hmax1]
  apply le_antisymm
  · let q1_back : ((∀ i : Fin k, Fin (kU1 i)) × Fin m) → ℝ := fun z => q1 (z.1, eX1 z.2)
    have hq1_back_pmf : IsPmf q1_back := ⟨fun z => hq1.1 _, by
      simp only [q1_back, Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x, q1 (u, eX1 x) = ∑ x1, q1 (u, x1) := fun u => Equiv.sum_comp eX1 (fun x1 => q1 (u, x1))
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq1.2⟩
    have hEq := (hbij kU1 q1_back hq1_back_pmf).2
    have hself : (fun z : ((∀ i : Fin k, Fin (kU1 i)) × Fin (Fintype.card (Fin 1 → Fin m))) =>
        q1_back (z.1, eX1.symm z.2)) = q1 := by ext ⟨u, x1⟩; simp [q1_back]
    rw [hself] at hEq
    rw [hEq]; exact hmax0 kU1 q1_back hq1_back_pmf
  · rcases hbij kU0 q0 hq0 with ⟨hq01, hEq⟩
    rw [← hEq]; exact hmax1 kU0 _ hq01

/-- For any deterministic broadcast channel `detChan f` and Marton-type weights
(`β_j = 1`, `c_j = 1 - b_j`, `b_j ≥ 0`, `∑ b_j = 1`, `a = 0`),
`G_k(detChan f, q) ≤ H(Y_1, ..., Y_k) - ∑ j, b_j H(Y_j)`, with equality attained at `U_j = Y_j`! -/
lemma G_k_det_le_and_attain {k m : ℕ} {kY : Fin k → ℕ}
    (f : ∀ j : Fin k, Fin m → Fin (kY j))
    (b : Fin k → ℝ) (_hb_nn : ∀ j, 0 ≤ b j) :
    (∀ (kU : Fin k → ℕ) (q : ((∀ i : Fin k, Fin (kU i)) × Fin m) → ℝ), IsPmf q →
      G_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0 q ≤
        entN (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then margXk q x else 0) -
        ∑ j : Fin k, b j * entN (margYk (detChan f) q j)) ∧
    (∀ (pX : Fin m → ℝ), IsPmf pX →
      let q_opt : ((∀ j : Fin k, Fin (kY j)) × Fin m) → ℝ := fun z => if (fun j => f j z.2) = z.1 then pX z.2 else 0
      IsPmf q_opt ∧
      G_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0 q_opt =
        entN (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then pX x else 0) -
        ∑ j : Fin k, b j * entN (fun yj : Fin (kY j) => ∑ x : Fin m, if f j x = yj then pX x else 0)) := by
  constructor
  · intro kU q hq
    -- Joint PMF `pUY (u, y)` of `(U, Y)` where `Y = (f_1(X), ..., f_k(X))`
    let pUY : (∀ i : Fin k, Fin (kU i)) × (∀ j : Fin k, Fin (kY j)) → ℝ := fun uy =>
      ∑ x : Fin m, if (fun j => f j x) = uy.2 then q (uy.1, x) else 0
    have hpUY : IsPmf pUY := by
      refine ⟨fun uy => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
      simp only [pUY, Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ y : (∀ j : Fin k, Fin (kY j)), ∑ x : Fin m, (if (fun j => f j x) = y then q (u, x) else 0) =
          ∑ x : Fin m, q (u, x) := fun u => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_eq_single (fun j => f j x) (fun y _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
    let pY : (∀ j : Fin k, Fin (kY j)) → ℝ := fun y => ∑ x : Fin m, if (fun j => f j x) = y then margXk q x else 0
    have hU_le_UY : entN (margUall q) ≤ entN pUY := by
      have h1 := entN_marg_fst_le pUY hpUY.1
      have hm1 : (fun u => ∑ y, pUY (u, y)) = margUall q := by
        ext u; simp only [pUY, margUall]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_eq_single (fun j => f j x) (fun y _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      rwa [hm1] at h1
    -- `H(U, Y) - H(Y) ≤ ∑ j, (H(U_j, Y) - H(Y)) ≤ ∑ j, (H(U_j, Y_j) - H(Y_j))`
    let pYU : (∀ j : Fin k, Fin (kY j)) × (∀ i : Fin k, Fin (kU i)) → ℝ := fun yu => pUY (yu.2, yu.1)
    have hpYU : IsPmf pYU := ⟨fun yu => hpUY.1 _, by
      rw [← hpUY.2]; exact Equiv.sum_comp (Equiv.prodComm _ _) pUY⟩
    have hE_swap : entN pUY = entN pYU :=
      (Equiv.sum_comp (Equiv.prodComm _ _) (fun uy => Real.negMulLog (pUY uy))).symm
    have hmY_eq : ∀ y, ∑ u, pYU (y, u) = pY y := fun y => by
      simp only [pYU, pUY, pY, margXk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hchain := entN_joint_eq_add_cond pYU hpYU
    have hmYf : (fun y => ∑ u, pYU (y, u)) = pY := funext hmY_eq
    rw [hmYf] at hchain; simp_rw [hmY_eq] at hchain
    -- For each `y`, apply `entN_pi_le_sum` to `U | Y = y`, then average over `y`!
    let pUjY : ∀ j : Fin k, (∀ l : Fin k, Fin (kY l)) × Fin (kU j) → ℝ := fun j yuj =>
      ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = yuj.2 then pYU (yuj.1, u) else 0
    have hpUjY : ∀ j, IsPmf (pUjY j) := fun j => by
      refine ⟨fun yuj => Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hpYU.1 _; exact le_refl 0], ?_⟩
      simp only [pUjY, Fintype.sum_prod_type]
      have h1 : ∀ y, ∑ uj : Fin (kU j), ∑ u : (∀ l : Fin k, Fin (kU l)), (if u j = uj then pYU (y, u) else 0) =
          ∑ u, pYU (y, u) := fun y => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpYU.2
    have hcond_sub : entN pUY - entN pY ≤ ∑ j : Fin k, (entN (pUjY j) - entN pY) := by
      have hchain_j : ∀ j : Fin k, entN (pUjY j) - entN pY =
          ∑ y : (∀ l : Fin k, Fin (kY l)), pY y *
            entN (fun uj : Fin (kU j) => if pY y = 0 then 0 else pUjY j (y, uj) / pY y) := fun j => by
        have hc := entN_joint_eq_add_cond (pUjY j) (hpUjY j)
        have hmj : ∀ y, ∑ uj : Fin (kU j), pUjY j (y, uj) = pY y := fun y => by
          rw [← hmY_eq y]; simp only [pUjY]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        have hmjf : (fun y => ∑ uj : Fin (kU j), pUjY j (y, uj)) = pY := funext hmj
        rw [hmjf] at hc; simp_rw [hmj] at hc; linarith
      simp_rw [hchain_j]
      rw [hE_swap, hchain, add_sub_cancel_left, Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum]
      have hpY_nn : 0 ≤ pY y := by rw [← hmY_eq y]; exact Finset.sum_nonneg fun u _ => hpYU.1 _
      by_cases hy0 : pY y = 0
      · simp [hy0]
      · refine mul_le_mul_of_nonneg_left ?_ hpY_nn
        let qu : (∀ i : Fin k, Fin (kU i)) → ℝ := fun u => pYU (y, u) / pY y
        have hqu : IsPmf qu := ⟨fun u => div_nonneg (hpYU.1 _) hpY_nn, by
          simp only [qu, ← Finset.sum_div, hmY_eq y, div_self hy0]⟩
        have hle := entN_pi_le_sum qu hqu
        have h1 : (fun u => if pY y = 0 then 0 else pYU (y, u) / pY y) = qu := by ext u; simp [hy0, qu]
        rw [h1]
        refine hle.trans (le_of_eq (Finset.sum_congr rfl fun j _ => congrArg entN (funext fun uj => ?_)))
        simp only [hy0, ↓reduceIte, pUjY, qu, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    -- Conditioning reduces entropy: `H(U_j, Y) - H(Y) ≤ H(U_j, Y_j) - H(Y_j)` via `entN_cond_mi_nonneg`!
    have hdrop_j : ∀ j : Fin k, entN (pUjY j) - entN pY ≤ entN (margUYk (detChan f) q j) - entN (margYk (detChan f) q j) := by
      intro j
      let RestY := ∀ l : {l : Fin k // l ≠ j}, Fin (kY l.1)
      let eSplit : (∀ l : Fin k, Fin (kY l)) ≃ RestY × Fin (kY j) :=
        { toFun := fun y => (fun l => y l.1, y j)
          invFun := fun p l => if h : l = j then h ▸ p.2 else p.1 ⟨l, h⟩
          left_inv := fun y => by ext l; by_cases h : l = j <;> [subst h; simp [h]]; simp
          right_inv := fun ⟨r, yj⟩ => Prod.ext (funext fun l => by simp [l.2]) (by simp) }
      let p3 : Fin (kU j) × RestY × Fin (kY j) → ℝ := fun z => pUjY j (eSplit.symm (z.2.1, z.2.2), z.1)
      have hp3 : IsPmf p3 := by
        refine ⟨fun z => (hpUjY j).1 _, ?_⟩
        let e3 : Fin (kU j) × RestY × Fin (kY j) ≃ (∀ l : Fin k, Fin (kY l)) × Fin (kU j) :=
          { toFun := fun z => (eSplit.symm (z.2.1, z.2.2), z.1)
            invFun := fun yuj => (yuj.2, (eSplit yuj.1).1, (eSplit yuj.1).2)
            left_inv := fun ⟨uj, r, yj⟩ => by simp
            right_inv := fun ⟨y, uj⟩ => by simp }
        rw [← (hpUjY j).2]; exact Equiv.sum_comp e3 (pUjY j)
      have hmi := entN_cond_mi_nonneg p3 hp3
      have hE3 : entN p3 = entN (pUjY j) := by
        let e3 : Fin (kU j) × RestY × Fin (kY j) ≃ (∀ l : Fin k, Fin (kY l)) × Fin (kU j) :=
          { toFun := fun z => (eSplit.symm (z.2.1, z.2.2), z.1)
            invFun := fun yuj => (yuj.2, (eSplit yuj.1).1, (eSplit yuj.1).2)
            left_inv := fun ⟨uj, r, yj⟩ => by simp
            right_inv := fun ⟨y, uj⟩ => by simp }
        exact Equiv.sum_comp e3 (fun yuj => Real.negMulLog (pUjY j yuj))
      have hE_bc : entN (fun bc : RestY × Fin (kY j) => ∑ uj : Fin (kU j), p3 (uj, bc.1, bc.2)) = entN pY := by
        have hm : (fun bc : RestY × Fin (kY j) => ∑ uj : Fin (kU j), p3 (uj, bc.1, bc.2)) =
            fun bc => pY (eSplit.symm bc) := by
          ext ⟨r, yj⟩; simp only [p3, pUjY]; rw [← hmY_eq (eSplit.symm (r, yj)), Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        rw [hm]; exact Equiv.sum_comp eSplit.symm (fun y => Real.negMulLog (pY y))
      have hm_ac : (fun ac : Fin (kU j) × Fin (kY j) => ∑ r : RestY, p3 (ac.1, r, ac.2)) = margUYk (detChan f) q j := by
        ext ⟨uj, yj⟩
        have h1 : (∑ r : RestY, p3 (uj, r, yj)) = ∑ y : (∀ l : Fin k, Fin (kY l)), if y j = yj then pUjY j (y, uj) else 0 := by
          symm
          rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
          simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single yj (fun yj' _ hne => Finset.sum_eq_zero fun r _ => by simp [hne])
            (fun h => absurd (Finset.mem_univ yj) h)]
          simp only [↓reduceIte]; rfl
        rw [h1]; simp only [pUjY, pYU, pUY, margUYk, detChan]
        have hpull : ∀ y : (∀ l : Fin k, Fin (kY l)),
            (if y j = yj then ∑ u : (∀ l : Fin k, Fin (kU l)),
              (if u j = uj then ∑ x : Fin m, (if (fun l => f l x) = y then q (u, x) else 0) else 0) else 0) =
            ∑ u : (∀ l : Fin k, Fin (kU l)), if u j = uj then
              ∑ x : Fin m, if (fun l => f l x) = y ∧ y j = yj then q (u, x) else 0 else 0 := fun y => by
          by_cases hy : y j = yj
          · simp only [hy, ↓reduceIte, and_true]
          · simp only [hy, ↓reduceIte, and_false]; symm
            refine Finset.sum_eq_zero fun u _ => by split_ifs <;> simp
        simp_rw [hpull]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hpull2 : (∑ y : (∀ l : Fin k, Fin (kY l)), if u j = uj then
            ∑ x : Fin m, (if (fun l => f l x) = y ∧ y j = yj then q (u, x) else 0) else 0) =
            if u j = uj then ∑ x : Fin m, ∑ y : (∀ l : Fin k, Fin (kY l)),
              (if (fun l => f l x) = y ∧ y j = yj then q (u, x) else 0) else 0 := by
          by_cases hu : u j = uj
          · simp only [hu, ↓reduceIte]; exact Finset.sum_comm
          · simp [hu]
        rw [hpull2]
        split_ifs
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (fun l => f l x) (fun y _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases hfx : f j x = yj <;> simp [hfx]
        · rfl
      have hm_c : (fun yj : Fin (kY j) => ∑ uj : Fin (kU j), ∑ r : RestY, p3 (uj, r, yj)) = margYk (detChan f) q j := by
        ext yj
        have h1 : ∀ uj, ∑ r : RestY, p3 (uj, r, yj) = margUYk (detChan f) q j (uj, yj) := fun uj => congr_fun hm_ac (uj, yj)
        simp_rw [h1]; simp only [margUYk, margYk, margXk]; rw [Finset.sum_comm]
        have h2 : ∀ u, ∑ uj : Fin (kU j), (if u j = uj then ∑ x : Fin m, q (u, x) * detChan f j x yj else 0) =
            ∑ x : Fin m, q (u, x) * detChan f j x yj := fun u => by
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h2]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      rw [hE3, hE_bc, hm_ac, hm_c] at hmi; linarith
    have hsum_drop := Finset.sum_le_sum (s := Finset.univ) fun j _ => hdrop_j j
    rw [Finset.sum_sub_distrib] at hcond_sub
    simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul,
      sub_mul, Finset.sum_sub_distrib] at hsum_drop ⊢
    linarith
  · intro pX hpX q_opt
    have hpmf : IsPmf q_opt := ⟨fun z => by dsimp [q_opt]; split_ifs <;> [exact hpX.1 _; exact le_refl 0], by
      simp only [q_opt, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have h1 : ∀ x : Fin m, ∑ y : (∀ j : Fin k, Fin (kY j)), (if (fun j => f j x) = y then pX x else 0) = pX x := fun x => by
        rw [Finset.sum_eq_single (fun j => f j x) (fun y _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; exact hpX.2⟩
    have hmX : margXk q_opt = pX := by
      ext x; simp only [margXk, q_opt]
      rw [Finset.sum_eq_single (fun j => f j x) (fun y _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmU : margUall q_opt = fun y => ∑ x : Fin m, if (fun j => f j x) = y then pX x else 0 := rfl
    have hmY : ∀ j, margYk (detChan f) q_opt j = fun yj => ∑ x : Fin m, if f j x = yj then pX x else 0 := fun j => by
      ext yj; simp only [margYk, hmX, detChan, mul_ite, mul_one, mul_zero]
    have hmUY : ∀ j, entN (margUYk (detChan f) q_opt j) = entN (margYk (detChan f) q_opt j) := fun j => by
      have hdiag : ∀ (yj₁ yj₂ : Fin (kY j)), margUYk (detChan f) q_opt j (yj₁, yj₂) =
          if yj₁ = yj₂ then margYk (detChan f) q_opt j yj₂ else 0 := fun yj₁ yj₂ => by
        simp only [margUYk, q_opt, hmY j, detChan, mul_ite, mul_one, mul_zero]
        have hpull : ∀ u : (∀ l : Fin k, Fin (kY l)),
            (if u j = yj₁ then ∑ x : Fin m, (if f j x = yj₂ then if (fun l => f l x) = u then pX x else 0 else 0) else 0) =
            ∑ x : Fin m, if f j x = yj₂ ∧ (fun l => f l x) = u ∧ u j = yj₁ then pX x else 0 := fun u => by
          by_cases hu : u j = yj₁
          · simp only [hu, ↓reduceIte, and_true]
            refine Finset.sum_congr rfl fun x _ => by by_cases h1 : f j x = yj₂ <;> simp [h1]
          · simp only [hu, ↓reduceIte, and_false]; symm; exact Finset.sum_eq_zero fun _ _ => rfl
        simp_rw [hpull]; rw [Finset.sum_comm]
        by_cases heq : yj₁ = yj₂
        · subst heq; simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (fun l => f l x) (fun u _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases hfx : f j x = yj₁ <;> simp [hfx]
        · simp only [heq, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => ?_
          split_ifs with h
          · exact absurd (h.2.2.symm.trans ((congr_fun h.2.1 j).symm.trans h.1)) heq
          · rfl
      simp only [entN, Fintype.sum_prod_type, hdiag]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yj₂ _ => ?_
      rw [Finset.sum_eq_single yj₂ (fun yj₁ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ yj₂) h), if_pos rfl]
    refine ⟨hpmf, ?_⟩
    simp only [G_k, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul, hmU, hmUY,
      sub_mul, Finset.sum_sub_distrib, hmY]
    ring

/-- **Deterministic Tensorization (`deterministic_tensorizes`):**
For any deterministic broadcast channel `detChan f` and Marton-type weights
(`β_j = 1`, `c_j = 1 - b_j`, `b_j ≥ 0`, `∑ b_j = 1`, `a = 0`),
`M_k((detChan f)^{\otimes n}) = n * M_k(detChan f)` for all `n ≥ 1`, and hence
`M_reg(detChan f) = M_k(detChan f)`! -/
theorem deterministic_tensorizes {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (f : ∀ j : Fin k, Fin m → Fin (kY j))
    (b : Fin k → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1) :
    (∀ n : ℕ, 1 ≤ n →
      M_k (tensorChanK (detChan f) n) (fun j => 1 - b j) (fun _ => 1) 0 =
        (n : ℝ) * M_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0) ∧
    M_reg (detChan f) (fun j => 1 - b j) (fun _ => 1) =
      M_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0 := by
  have hbc : ∀ j, 1 - b j ≤ (1 : ℝ) := fun j => by linarith [hb_nn j]
  have hdet_n : ∀ n : ℕ, tensorChanK (detChan f) n =
      detChan (fun j x => Fintype.equivFin (Fin n → Fin (kY j))
        (fun t => f j ((Fintype.equivFin (Fin n → Fin m)).symm x t))) := fun n => by
    funext j x y
    simp only [tensorChanK, tensorChan, detChan]
    by_cases hEq : Fintype.equivFin (Fin n → Fin (kY j)) (fun t => f j ((Fintype.equivFin (Fin n → Fin m)).symm x t)) = y
    · rw [if_pos hEq]
      refine Finset.prod_eq_one fun t _ => ?_
      have ht : f j ((Fintype.equivFin (Fin n → Fin m)).symm x t) = (Fintype.equivFin (Fin n → Fin (kY j))).symm y t := by
        rw [← hEq, Equiv.symm_apply_apply]
      rw [if_pos ht]
    · rw [if_neg hEq]
      have hne_fun : (fun t => f j ((Fintype.equivFin (Fin n → Fin m)).symm x t)) ≠
          (Fintype.equivFin (Fin n → Fin (kY j))).symm y := fun h => hEq (by rw [h, Equiv.apply_symm_apply])
      rcases Function.ne_iff.mp hne_fun with ⟨t0, ht0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0)
  have htensor : ∀ n : ℕ, 1 ≤ n →
      M_k (tensorChanK (detChan f) n) (fun j => 1 - b j) (fun _ => 1) 0 =
        (n : ℝ) * M_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0 := by
    intro n hn
    have hm_n : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hT_n : ∀ j, IsStoch (tensorChanK (detChan f) n j) := fun j => isStoch_tensorChan (isStoch_detChan f j) n
    rcases G_k_subset_cardinality_reduction hm (detChan f) (isStoch_detChan f) (fun j => 1 - b j) (fun _ => 1)
      (fun _ => le_refl 1) hbc 0 with ⟨kU1, _, q1, _, _, hq1, _, hmax1⟩
    rcases G_k_subset_cardinality_reduction hm_n (tensorChanK (detChan f) n) hT_n (fun j => 1 - b j) (fun _ => 1)
      (fun _ => le_refl 1) hbc 0 with ⟨kUn, _, qn, _, _, hqn, _, hmaxn⟩
    rw [M_k_eq_of_max (detChan f) _ _ 0 hq1 hmax1, M_k_eq_of_max (tensorChanK (detChan f) n) _ _ 0 hqn hmaxn]
    apply le_antisymm
    · -- Upper bound `G_k(detChan f_n, qn) ≤ n * M_k(detChan f)` via `H(Y^n) - ∑ b_j H(Y_j^n) = ∑ b_j H(Y^n | Y_j^n)`!
      let eX := Fintype.equivFin (Fin n → Fin m)
      let eY : ∀ j : Fin k, (Fin n → Fin (kY j)) ≃ Fin (Fintype.card (Fin n → Fin (kY j))) :=
        fun j => Fintype.equivFin (Fin n → Fin (kY j))
      let fn : ∀ j : Fin k, Fin (Fintype.card (Fin n → Fin m)) → Fin (Fintype.card (Fin n → Fin (kY j))) :=
        fun j x => eY j (fun t => f j (eX.symm x t))
      have hle_n := (G_k_det_le_and_attain fn b hb_nn).1 kUn qn hqn
      rw [← hdet_n n] at hle_n
      -- Pull `pX_n` back to `Fin n → Fin m` and define joint PMF `pYn` on `Fin n → (∀ j, Fin (kY j))`
      let pXn : (Fin n → Fin m) → ℝ := fun x => margXk qn (eX x)
      have hpXn : IsPmf pXn := ⟨fun x => margXk_nonneg hqn _, by
        rw [Equiv.sum_comp eX (margXk qn)]; simp only [margXk]; rw [Finset.sum_comm]
        simpa [Fintype.sum_prod_type] using hqn.2⟩
      let pYn : (Fin n → (∀ j : Fin k, Fin (kY j))) → ℝ := fun y =>
        ∑ x : Fin n → Fin m, if (fun t j => f j (x t)) = y then pXn x else 0
      have hpYn : IsPmf pYn := ⟨fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hpXn.1 x; exact le_refl 0], by
        simp only [pYn]; rw [Finset.sum_comm]
        have h1 : ∀ x : Fin n → Fin m, ∑ y, (if (fun t j => f j (x t)) = y then pXn x else 0) = pXn x := fun x => by
          rw [Finset.sum_eq_single (fun t j => f j (x t)) (fun y _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h1]; exact hpXn.2⟩
      -- Equivalence `(∀ j, Fin (card (Fin n → Fin (kY j)))) ≃ (Fin n → (∀ j, Fin (kY j)))`
      let eFlip : (∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (kY j)))) ≃ (Fin n → (∀ j : Fin k, Fin (kY j))) :=
        { toFun := fun y t j => (eY j).symm (y j) t
          invFun := fun y j => eY j (fun t => y t j)
          left_inv := fun y => by ext j; simp
          right_inv := fun y => by ext t j; simp }
      have hEYn : entN (fun y : (∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (kY j)))) =>
          ∑ x, if (fun j => fn j x) = y then margXk qn x else 0) = entN pYn := by
        simp only [entN]
        rw [← Equiv.sum_comp eFlip.symm]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        rw [← Equiv.sum_comp eX]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (fun j => fn j (eX x)) = eFlip.symm y ↔ (fun t j => f j (x t)) = y := by
          constructor
          · intro h; funext t j
            have hj := congr_fun h j
            have := congrArg (fun z => (eY j).symm z t) hj
            simpa [fn, eFlip, eX] using this
          · intro h; funext j; simp only [fn, eFlip, eX, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
            congr 1; funext t; exact congr_fun (congr_fun h t) j
        simp [hiff, pXn]
      have hEYjn : ∀ j : Fin k, entN (margYk (tensorChanK (detChan f) n) qn j) =
          entN (fun yj : Fin n → Fin (kY j) => ∑ y : Fin n → (∀ l : Fin k, Fin (kY l)),
            if (fun t => y t j) = yj then pYn y else 0) := fun j => by
        simp only [entN]
        rw [hdet_n n, ← Equiv.sum_comp (eY j)]
        refine Finset.sum_congr rfl fun yj _ => congrArg Real.negMulLog ?_
        simp only [margYk, detChan, mul_ite, mul_one, mul_zero, pYn]
        rw [← Equiv.sum_comp eX]
        symm
        have hpull : ∀ y : Fin n → (∀ l : Fin k, Fin (kY l)),
            (if (fun t => y t j) = yj then ∑ x : Fin n → Fin m, if (fun t l => f l (x t)) = y then pXn x else 0 else 0) =
            ∑ x : Fin n → Fin m, if (fun t => y t j) = yj then if (fun t l => f l (x t)) = y then pXn x else 0 else 0 :=
          fun y => by split_ifs <;> simp
        simp_rw [hpull]; rw [Finset.sum_comm]
        have h1 : ∀ x : Fin n → Fin m, ∑ y : Fin n → (∀ l : Fin k, Fin (kY l)),
            (if (fun t => y t j) = yj then if (fun t l => f l (x t)) = y then pXn x else 0 else 0) =
            if fn j (eX x) = eY j yj then margXk qn (eX x) else 0 := fun x => by
          rw [Finset.sum_eq_single (fun t l => f l (x t)) (fun y _ hne => by split_ifs with h1 h2 <;> [exact absurd h2 (Ne.symm hne); rfl; rfl])
            (fun h => absurd (Finset.mem_univ _) h)]
          have hiff : (fun t => f j (x t)) = yj ↔ fn j (eX x) = eY j yj := by
            simp [fn, eX]
          simp [hiff, pXn]
        simp_rw [h1]; rfl
      -- Subadditivity across `t : Fin n`: for each `j`, `H(Y^n) - H(Y_j^n) ≤ ∑ t, (H(Y_t) - H(Y_{j,t}))`!
      let pYt : ∀ t : Fin n, (∀ j : Fin k, Fin (kY j)) → ℝ := fun t yt =>
        ∑ y : Fin n → (∀ j : Fin k, Fin (kY j)), if y t = yt then pYn y else 0
      let pYjt : ∀ (j : Fin k) (t : Fin n), Fin (kY j) → ℝ := fun j t yjt =>
        ∑ y : Fin n → (∀ l : Fin k, Fin (kY l)), if y t j = yjt then pYn y else 0
      have hsub_j : ∀ j : Fin k,
          entN pYn - entN (fun yj : Fin n → Fin (kY j) => ∑ y, if (fun t => y t j) = yj then pYn y else 0) ≤
          ∑ t : Fin n, (entN (pYt t) - entN (pYjt j t)) := by
        intro j
        let pJ : (Fin n → Fin (kY j)) × (Fin n → (∀ l : Fin k, Fin (kY l))) → ℝ := fun z =>
          if (fun t => z.2 t j) = z.1 then pYn z.2 else 0
        have hpJ : IsPmf pJ := ⟨fun z => by dsimp [pJ]; split_ifs <;> [exact hpYn.1 _; exact le_refl 0], by
          simp only [pJ, Fintype.sum_prod_type]; rw [Finset.sum_comm]
          have h1 : ∀ y, ∑ yj : Fin n → Fin (kY j), (if (fun t => y t j) = yj then pYn y else 0) = pYn y := fun y => by
            rw [Finset.sum_eq_single (fun t => y t j) (fun yj _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp_rw [h1]; exact hpYn.2⟩
        have hEJ : entN pJ = entN pYn := by
          simp only [entN, Fintype.sum_prod_type, pJ]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (fun t => y t j) (fun yj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        let mYj : (Fin n → Fin (kY j)) → ℝ := fun yj => ∑ y, if (fun t => y t j) = yj then pYn y else 0
        have hch := entN_joint_eq_add_cond pJ hpJ
        have hm1 : (fun yj => ∑ y, pJ (yj, y)) = mYj := rfl
        have hm1_pt : ∀ yj, ∑ y, pJ (yj, y) = mYj yj := fun _ => rfl
        rw [hEJ, hm1] at hch; simp_rw [hm1_pt] at hch
        -- Bound `H(Y^n | Y_j^n = yj) ≤ ∑ t, H(Y_t | Y_j^n = yj)` using `entN_pi_type_le_sum`!
        let pJt : ∀ t : Fin n, (Fin n → Fin (kY j)) × (∀ l : Fin k, Fin (kY l)) → ℝ := fun t z =>
          ∑ y : Fin n → (∀ l : Fin k, Fin (kY l)), if y t = z.2 then pJ (z.1, y) else 0
        have hpJt : ∀ t, IsPmf (pJt t) := fun t => ⟨fun z => Finset.sum_nonneg fun y _ => by
          split_ifs <;> [exact hpJ.1 _; exact le_refl 0], by
          simp only [pJt, Fintype.sum_prod_type]
          have h1 : ∀ yj, ∑ yt, ∑ y, (if y t = yt then pJ (yj, y) else 0) = ∑ y, pJ (yj, y) := fun yj => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_eq_single (y t) (fun yt _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpJ.2⟩
        have hsub1 : entN pYn - entN mYj ≤ ∑ t : Fin n, (entN (pJt t) - entN mYj) := by
          have hcht : ∀ t : Fin n, entN (pJt t) - entN mYj =
              ∑ yj : Fin n → Fin (kY j), mYj yj *
                entN (fun yt => if mYj yj = 0 then 0 else pJt t (yj, yt) / mYj yj) := fun t => by
            have hc := entN_joint_eq_add_cond (pJt t) (hpJt t)
            have hmt : ∀ yj, ∑ yt, pJt t (yj, yt) = mYj yj := fun yj => by
              simp only [pJt, mYj, pJ]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_eq_single (y t) (fun yt _ hne => by simp [Ne.symm hne])
                  (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
            have hmtf : (fun yj => ∑ yt, pJt t (yj, yt)) = mYj := funext hmt
            rw [hmtf] at hc; simp_rw [hmt] at hc; linarith
          simp_rw [hcht]
          rw [hch, add_sub_cancel_left, Finset.sum_comm]
          refine Finset.sum_le_sum fun yj _ => ?_
          rw [← Finset.mul_sum]
          have hmYj_nn : 0 ≤ mYj yj := Finset.sum_nonneg fun y _ => by split_ifs <;> [exact hpYn.1 y; exact le_refl 0]
          by_cases h0 : mYj yj = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ hmYj_nn
            let qy : (Fin n → (∀ l : Fin k, Fin (kY l))) → ℝ := fun y => pJ (yj, y) / mYj yj
            have hqy : IsPmf qy := ⟨fun y => div_nonneg (hpJ.1 _) hmYj_nn, by
              simp only [qy, ← Finset.sum_div]; exact div_self h0⟩
            have hle := entN_pi_type_le_sum qy hqy
            have h1 : (fun y => if mYj yj = 0 then 0 else pJ (yj, y) / mYj yj) = qy := by ext y; simp [h0, qy]
            rw [h1]
            refine hle.trans (le_of_eq (Finset.sum_congr rfl fun t _ => congrArg entN (funext fun yt => ?_)))
            simp only [h0, ↓reduceIte, pJt, qy, Finset.sum_div]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        -- Drop `Y_j^{(-t)}`: `H(Y_t, Y_j^n) - H(Y_j^n) ≤ H(Y_t) - H(Y_{j,t})` via `entN_cond_mi_nonneg`!
        have hdrop_t : ∀ t : Fin n, entN (pJt t) - entN mYj ≤ entN (pYt t) - entN (pYjt j t) := by
          intro t
          let RestT := {s : Fin n // s ≠ t} → Fin (kY j)
          let eSplitT : (Fin n → Fin (kY j)) ≃ RestT × Fin (kY j) :=
            { toFun := fun yj => (fun s => yj s.1, yj t)
              invFun := fun p s => if h : s = t then p.2 else p.1 ⟨s, h⟩
              left_inv := fun yj => by ext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
              right_inv := fun ⟨r, yjt⟩ => Prod.ext (funext fun s => by simp [s.2]) (by simp) }
          let p3 : (∀ l : Fin k, Fin (kY l)) × RestT × Fin (kY j) → ℝ := fun z =>
            pJt t (eSplitT.symm (z.2.1, z.2.2), z.1)
          have hp3 : IsPmf p3 := by
            refine ⟨fun z => (hpJt t).1 _, ?_⟩
            let e3 : (∀ l : Fin k, Fin (kY l)) × RestT × Fin (kY j) ≃ (Fin n → Fin (kY j)) × (∀ l : Fin k, Fin (kY l)) :=
              { toFun := fun z => (eSplitT.symm (z.2.1, z.2.2), z.1)
                invFun := fun yjyt => (yjyt.2, (eSplitT yjyt.1).1, (eSplitT yjyt.1).2)
                left_inv := fun ⟨yt, r, yjt⟩ => by simp
                right_inv := fun ⟨yj, yt⟩ => by simp }
            rw [← (hpJt t).2]; exact Equiv.sum_comp e3 (pJt t)
          have hmi := entN_cond_mi_nonneg p3 hp3
          have hE3 : entN p3 = entN (pJt t) := by
            let e3 : (∀ l : Fin k, Fin (kY l)) × RestT × Fin (kY j) ≃ (Fin n → Fin (kY j)) × (∀ l : Fin k, Fin (kY l)) :=
              { toFun := fun z => (eSplitT.symm (z.2.1, z.2.2), z.1)
                invFun := fun yjyt => (yjyt.2, (eSplitT yjyt.1).1, (eSplitT yjyt.1).2)
                left_inv := fun ⟨yt, r, yjt⟩ => by simp
                right_inv := fun ⟨yj, yt⟩ => by simp }
            exact Equiv.sum_comp e3 (fun z => Real.negMulLog (pJt t z))
          have hE_bc : entN (fun bc : RestT × Fin (kY j) => ∑ yt, p3 (yt, bc.1, bc.2)) = entN mYj := by
            have hm : (fun bc : RestT × Fin (kY j) => ∑ yt, p3 (yt, bc.1, bc.2)) = fun bc => mYj (eSplitT.symm bc) := by
              ext ⟨r, yjt⟩; simp only [p3, pJt, mYj, pJ]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_eq_single (y t) (fun yt _ hne => by simp [Ne.symm hne])
                  (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
            rw [hm]; exact Equiv.sum_comp eSplitT.symm (fun yj => Real.negMulLog (mYj yj))
          have hm_ac : ∀ (yt : ∀ l : Fin k, Fin (kY l)) (yjt : Fin (kY j)),
              ∑ r : RestT, p3 (yt, r, yjt) = if yt j = yjt then pYt t yt else 0 := fun yt yjt => by
            have h1 : (∑ r : RestT, p3 (yt, r, yjt)) = ∑ yj : Fin n → Fin (kY j), if yj t = yjt then pJt t (yj, yt) else 0 := by
              symm
              rw [← Equiv.sum_comp eSplitT.symm, Fintype.sum_prod_type]
              simp only [eSplitT, Equiv.coe_fn_symm_mk, ↓reduceDIte]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single yjt (fun yjt' _ hne => Finset.sum_eq_zero fun r _ => by simp [hne])
                (fun h => absurd (Finset.mem_univ yjt) h)]
              simp only [↓reduceIte]; rfl
            rw [h1]; simp only [pJt, pJ, pYt]
            have hpull : ∀ yj : Fin n → Fin (kY j),
                (if yj t = yjt then ∑ y, (if y t = yt then if (fun s => y s j) = yj then pYn y else 0 else 0) else 0) =
                ∑ y, if y t = yt ∧ (fun s => y s j) = yj ∧ yj t = yjt then pYn y else 0 := fun yj => by
              by_cases hyj : yj t = yjt
              · simp only [hyj, ↓reduceIte, and_true]
                refine Finset.sum_congr rfl fun y _ => by by_cases h1 : y t = yt <;> simp [h1]
              · simp only [hyj, ↓reduceIte, and_false]; symm; exact Finset.sum_eq_zero fun _ _ => rfl
            simp_rw [hpull]; rw [Finset.sum_comm]
            by_cases hyt : yt j = yjt
            · rw [if_pos hyt]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_eq_single (fun s => y s j) (fun yj _ hne => by simp [Ne.symm hne])
                (fun h => absurd (Finset.mem_univ _) h)]
              by_cases h1 : y t = yt
              · simp [h1, hyt]
              · simp [h1]
            · rw [if_neg hyt]
              refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun yj _ => ?_
              split_ifs with h
              · exact absurd (by rw [← h.1, congr_fun h.2.1 t, h.2.2]) hyt
              · rfl
          have hE_ac : entN (fun ac : (∀ l : Fin k, Fin (kY l)) × Fin (kY j) => ∑ r : RestT, p3 (ac.1, r, ac.2)) =
              entN (pYt t) := by
            simp only [entN, Fintype.sum_prod_type, hm_ac]
            refine Finset.sum_congr rfl fun yt _ => ?_
            rw [Finset.sum_eq_single (yt j) (fun yjt _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          have hm_c : (fun yjt : Fin (kY j) => ∑ yt, ∑ r : RestT, p3 (yt, r, yjt)) = pYjt j t := by
            ext yjt; simp_rw [hm_ac]; simp only [pYt, pYjt]
            have hpull : ∀ yt : (∀ l : Fin k, Fin (kY l)),
                (if yt j = yjt then ∑ y, if y t = yt then pYn y else 0 else 0) =
                ∑ y, if y t = yt ∧ yt j = yjt then pYn y else 0 := fun yt => by
              by_cases h : yt j = yjt <;> simp [h]
            simp_rw [hpull]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single (y t) (fun yt _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            by_cases h1 : y t j = yjt <;> simp [h1]
          rw [hE3, hE_bc, hE_ac, hm_c] at hmi; linarith
        exact hsub1.trans (Finset.sum_le_sum fun t _ => hdrop_t t)
      -- Combine over `j : Fin k` with weights `b j ≥ 0` (`∑ b j = 1`), then bound each `t` by `G_k(detChan f, q1)`!
      have hcomb : entN pYn - ∑ j : Fin k, b j * entN (fun yj : Fin n → Fin (kY j) =>
            ∑ y, if (fun t => y t j) = yj then pYn y else 0) ≤
          ∑ t : Fin n, (entN (pYt t) - ∑ j : Fin k, b j * entN (pYjt j t)) := by
        have h1 : entN pYn - ∑ j : Fin k, b j * entN (fun yj : Fin n → Fin (kY j) =>
              ∑ y, if (fun t => y t j) = yj then pYn y else 0) =
            ∑ j : Fin k, b j * (entN pYn - entN (fun yj : Fin n → Fin (kY j) =>
              ∑ y, if (fun t => y t j) = yj then pYn y else 0)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hb_sum, one_mul]
        have h2 : ∑ j : Fin k, b j * ∑ t : Fin n, (entN (pYt t) - entN (pYjt j t)) =
            ∑ t : Fin n, (entN (pYt t) - ∑ j : Fin k, b j * entN (pYjt j t)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hb_sum, one_mul]
        rw [h1, ← h2]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsub_j j) (hb_nn j)
      have hbound_t : ∀ t : Fin n, entN (pYt t) - ∑ j : Fin k, b j * entN (pYjt j t) ≤
          G_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0 q1 := by
        intro t
        let pXt : Fin m → ℝ := fun a => ∑ x : Fin n → Fin m, if x t = a then pXn x else 0
        have hpXt : IsPmf pXt := ⟨fun a => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hpXn.1 x; exact le_refl 0], by
          simp only [pXt]; rw [Finset.sum_comm]
          have h1 : ∀ x, ∑ a : Fin m, (if x t = a then pXn x else 0) = pXn x := fun x => by
            rw [Finset.sum_eq_single (x t) (fun a _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp_rw [h1]; exact hpXn.2⟩
        rcases (G_k_det_le_and_attain f b hb_nn).2 pXt hpXt with ⟨hq_t_pmf, hq_t_eq⟩
        have hYt_eq : pYt t = fun yt => ∑ a : Fin m, if (fun j => f j a) = yt then pXt a else 0 := by
          ext yt; simp only [pYt, pYn, pXt]
          have hpull1 : ∀ y : Fin n → (∀ j : Fin k, Fin (kY j)),
              (if y t = yt then ∑ x : Fin n → Fin m, if (fun s j => f j (x s)) = y then pXn x else 0 else 0) =
              ∑ x : Fin n → Fin m, if (fun s j => f j (x s)) = y ∧ y t = yt then pXn x else 0 := fun y => by
            by_cases h : y t = yt <;> simp [h]
          simp_rw [hpull1]; rw [Finset.sum_comm]
          have hL : ∀ x : Fin n → Fin m, ∑ y, (if (fun s j => f j (x s)) = y ∧ y t = yt then pXn x else 0) =
              if (fun j => f j (x t)) = yt then pXn x else 0 := fun x => by
            rw [Finset.sum_eq_single (fun s j => f j (x s)) (fun y _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            by_cases h : (fun j => f j (x t)) = yt <;> simp [h]
          simp_rw [hL]
          have hpull2 : ∀ a : Fin m, (if (fun j => f j a) = yt then ∑ x, if x t = a then pXn x else 0 else 0) =
              ∑ x, if x t = a ∧ (fun j => f j a) = yt then pXn x else 0 := fun a => by
            by_cases h : (fun j => f j a) = yt <;> simp [h]
          simp_rw [hpull2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x t) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : (fun j => f j (x t)) = yt <;> simp [h]
        have hYjt_eq : ∀ j, pYjt j t = fun yjt => ∑ a : Fin m, if f j a = yjt then pXt a else 0 := fun j => by
          ext yjt; simp only [pYjt, pYn, pXt]
          have hpull1 : ∀ y : Fin n → (∀ l : Fin k, Fin (kY l)),
              (if y t j = yjt then ∑ x : Fin n → Fin m, if (fun s l => f l (x s)) = y then pXn x else 0 else 0) =
              ∑ x : Fin n → Fin m, if (fun s l => f l (x s)) = y ∧ y t j = yjt then pXn x else 0 := fun y => by
            by_cases h : y t j = yjt <;> simp [h]
          simp_rw [hpull1]; rw [Finset.sum_comm]
          have hL : ∀ x : Fin n → Fin m, ∑ y, (if (fun s l => f l (x s)) = y ∧ y t j = yjt then pXn x else 0) =
              if f j (x t) = yjt then pXn x else 0 := fun x => by
            rw [Finset.sum_eq_single (fun s l => f l (x s)) (fun y _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            by_cases h : f j (x t) = yjt <;> simp [h]
          simp_rw [hL]
          have hpull2 : ∀ a : Fin m, (if f j a = yjt then ∑ x, if x t = a then pXn x else 0 else 0) =
              ∑ x, if x t = a ∧ f j a = yjt then pXn x else 0 := fun a => by
            by_cases h : f j a = yjt <;> simp [h]
          simp_rw [hpull2]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x t) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : f j (x t) = yjt <;> simp [h]
        rw [hYt_eq]; simp_rw [hYjt_eq, ← hq_t_eq]
        exact hmax1 kY _ hq_t_pmf
      have hsum_t := Finset.sum_le_sum (s := Finset.univ) fun t _ => hbound_t t
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_t
      rw [hEYn] at hle_n; simp_rw [hEYjn] at hle_n
      linarith
    · -- Lower bound `n * G_k(detChan f, q1) ≤ G_k(detChan f_n, qn)` via `n`-fold i.i.d. product of `margXk q1`!
      let pX1 : Fin m → ℝ := margXk q1
      have hpX1 : IsPmf pX1 := ⟨margXk_nonneg hq1, by
        simp only [pX1, margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq1.2⟩
      have h1_le := (G_k_det_le_and_attain f b hb_nn).1 kU1 q1 hq1
      let eX := Fintype.equivFin (Fin n → Fin m)
      let eY : ∀ j : Fin k, (Fin n → Fin (kY j)) ≃ Fin (Fintype.card (Fin n → Fin (kY j))) :=
        fun j => Fintype.equivFin (Fin n → Fin (kY j))
      let fn : ∀ j : Fin k, Fin (Fintype.card (Fin n → Fin m)) → Fin (Fintype.card (Fin n → Fin (kY j))) :=
        fun j x => eY j (fun t => f j (eX.symm x t))
      let pXn : Fin (Fintype.card (Fin n → Fin m)) → ℝ := fun x => ∏ t : Fin n, pX1 (eX.symm x t)
      have hpXn : IsPmf pXn := ⟨fun x => Finset.prod_nonneg fun t _ => hpX1.1 _, by
        rw [Equiv.sum_comp eX.symm (fun x : Fin n → Fin m => ∏ t : Fin n, pX1 (x t)), ← Fintype.prod_sum]
        exact Finset.prod_eq_one fun _ _ => hpX1.2⟩
      rcases (G_k_det_le_and_attain fn b hb_nn).2 pXn hpXn with ⟨hq_iid_pmf, hq_iid_eq⟩
      have hY1_pmf : IsPmf (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then pX1 x else 0) :=
        ⟨fun y => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hpX1.1 x; exact le_refl 0], by
          rw [Finset.sum_comm]
          have h1 : ∀ x : Fin m, ∑ y, (if (fun j => f j x) = y then pX1 x else 0) = pX1 x := fun x => by
            rw [Finset.sum_eq_single (fun j => f j x) (fun y _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp_rw [h1]; exact hpX1.2⟩
      have hYj1_pmf : ∀ j : Fin k, IsPmf (fun yj : Fin (kY j) => ∑ x : Fin m, if f j x = yj then pX1 x else 0) := fun j =>
        ⟨fun yj => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hpX1.1 x; exact le_refl 0], by
          rw [Finset.sum_comm]
          have h1 : ∀ x : Fin m, ∑ yj : Fin (kY j), (if f j x = yj then pX1 x else 0) = pX1 x := fun x => by
            rw [Finset.sum_eq_single (f j x) (fun yj _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp_rw [h1]; exact hpX1.2⟩
      let eFlip : (∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (kY j)))) ≃ (Fin n → (∀ j : Fin k, Fin (kY j))) :=
        { toFun := fun y t j => (eY j).symm (y j) t
          invFun := fun y j => eY j (fun t => y t j)
          left_inv := fun y => by ext j; simp
          right_inv := fun y => by ext t j; simp }
      have hEYn_iid : entN (fun y : (∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (kY j)))) =>
            ∑ x, if (fun j => fn j x) = y then pXn x else 0) =
          (n : ℝ) * entN (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then pX1 x else 0) := by
        rw [← entN_iid_prod _ hY1_pmf n]
        simp only [entN]
        rw [← Equiv.sum_comp eFlip.symm]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        rw [← Equiv.sum_comp eX]
        have hprod : (∏ t : Fin n, ∑ a : Fin m, if (fun j => f j a) = y t then pX1 a else 0) =
            ∑ x : Fin n → Fin m, ∏ t : Fin n, if (fun j => f j (x t)) = y t then pX1 (x t) else 0 :=
          Fintype.prod_sum _
        rw [hprod]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (fun j => fn j (eX x)) = eFlip.symm y ↔ ∀ t : Fin n, (fun j => f j (x t)) = y t := by
          constructor
          · intro h t; funext j
            have hj := congr_fun h j
            have := congrArg (fun z => (eY j).symm z t) hj
            simpa [fn, eFlip, eX] using this
          · intro h; funext j; simp only [fn, eFlip, eX, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
            congr 1; funext t; exact congr_fun (h t) j
        by_cases hall : ∀ t : Fin n, (fun j => f j (x t)) = y t
        · rw [if_pos (hiff.mpr hall)]
          simp only [pXn, eX, Equiv.symm_apply_apply]
          refine Finset.prod_congr rfl fun t _ => by rw [if_pos (hall t)]
        · rw [if_neg (fun h => hall (hiff.mp h))]
          push Not at hall; rcases hall with ⟨t0, ht0⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0)).symm
      have hEYjn_iid : ∀ j : Fin k, entN (fun yj : Fin (Fintype.card (Fin n → Fin (kY j))) =>
            ∑ x, if fn j x = yj then pXn x else 0) =
          (n : ℝ) * entN (fun yj : Fin (kY j) => ∑ x : Fin m, if f j x = yj then pX1 x else 0) := fun j => by
        rw [← entN_iid_prod _ (hYj1_pmf j) n]
        simp only [entN]
        rw [← Equiv.sum_comp (eY j)]
        refine Finset.sum_congr rfl fun yj _ => congrArg Real.negMulLog ?_
        rw [← Equiv.sum_comp eX]
        have hprod : (∏ t : Fin n, ∑ a : Fin m, if f j a = yj t then pX1 a else 0) =
            ∑ x : Fin n → Fin m, ∏ t : Fin n, if f j (x t) = yj t then pX1 (x t) else 0 :=
          Fintype.prod_sum _
        rw [hprod]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : fn j (eX x) = eY j yj ↔ ∀ t : Fin n, f j (x t) = yj t := by
          simp [fn, eX, funext_iff]
        by_cases hall : ∀ t : Fin n, f j (x t) = yj t
        · rw [if_pos (hiff.mpr hall)]
          simp only [pXn, eX, Equiv.symm_apply_apply]
          refine Finset.prod_congr rfl fun t _ => by rw [if_pos (hall t)]
        · rw [if_neg (fun h => hall (hiff.mp h))]
          push Not at hall; rcases hall with ⟨t0, ht0⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ t0) (if_neg ht0)).symm
      have hmargY1 : ∀ j, margYk (detChan f) q1 j = fun yj => ∑ x : Fin m, if f j x = yj then pX1 x else 0 := fun j => by
        ext yj; simp only [margYk, detChan, pX1, mul_ite, mul_one, mul_zero]
      simp_rw [hmargY1] at h1_le
      have hmax_n := hmaxn (fun j => Fintype.card (Fin n → Fin (kY j))) _ hq_iid_pmf
      rw [hdet_n n] at hmax_n ⊢
      rw [hq_iid_eq, hEYn_iid] at hmax_n
      simp_rw [hEYjn_iid] at hmax_n
      have hrhs_eq : (n : ℝ) * (entN (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then pX1 x else 0) -
          ∑ j : Fin k, b j * entN (fun yj : Fin (kY j) => ∑ x : Fin m, if f j x = yj then pX1 x else 0)) =
          (n : ℝ) * entN (fun y : (∀ j : Fin k, Fin (kY j)) => ∑ x : Fin m, if (fun j => f j x) = y then pX1 x else 0) -
          ∑ j : Fin k, b j * ((n : ℝ) * entN (fun yj : Fin (kY j) => ∑ x : Fin m, if f j x = yj then pX1 x else 0)) := by
        rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul := mul_le_mul_of_nonneg_left h1_le hn_nn
      dsimp only [pX1] at hrhs_eq hmax_n
      linarith
  refine ⟨htensor, ?_⟩
  have hconst : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK (detChan f) n) (fun j => 1 - b j) (fun _ => 1) 0 / (n : ℝ)} =
      {M_k (detChan f) (fun j => 1 - b j) (fun _ => 1) 0} := by
    ext v; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [htensor n hn, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    · rintro rfl
      refine ⟨1, le_refl 1, ?_⟩
      rw [htensor 1 (le_refl 1)]; norm_num
  dsimp [M_reg]; rw [hconst, csSup_singleton]

/-- **Crowning Application Corollary — Sharp Bound on Multi-Letter Non-Additivity Near Deterministic Channels:**
For any row-stochastic broadcast channel `T` within TV distance `ε_j` of a deterministic channel `detChan f`,
under Marton-type weights (`β_j = 1`, `c_j = 1 - b_j`, `b_j ≥ 0`, `∑ b_j = 1`, `a = 0`):
`0 ≤ M_reg(T) - M_k(T) ≤ 2 * ∑ j, F_mod (kY j) (ε j)`! -/
theorem near_deterministic_nonadditivity_bound {k m : ℕ} (hm : 0 < m) {kY : Fin k → ℕ}
    (T : ∀ j : Fin k, Fin m → Fin (kY j) → ℝ) (hT : ∀ j, IsStoch (T j))
    (f : ∀ j : Fin k, Fin m → Fin (kY j))
    (b : Fin k → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (detChan f j x) ≤ ε j) :
    0 ≤ M_reg T (fun j => 1 - b j) (fun _ => 1) - M_k T (fun j => 1 - b j) (fun _ => 1) 0 ∧
    M_reg T (fun j => 1 - b j) (fun _ => 1) - M_k T (fun j => 1 - b j) (fun _ => 1) 0 ≤
      2 * ∑ j : Fin k, F_mod (kY j) (ε j) := by
  have hbc : ∀ j, 1 - b j ≤ (1 : ℝ) := fun j => by linarith [hb_nn j]
  have hsw : ∀ j : Fin k, sharpWeight (1 - b j) 1 = 1 := fun j => by
    have hble1 : b j ≤ 1 := by
      have := Finset.single_le_sum (f := b) (fun l _ => hb_nn l) (Finset.mem_univ j)
      linarith
    exact sharpWeight_eq_beta (by linarith) (hbc j)
  have h1_le : M_k T (fun j => 1 - b j) (fun _ => 1) 0 ≤ M_reg T (fun j => 1 - b j) (fun _ => 1) := by
    have hbdd := M_reg_bddAbove hm T hT (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc
    have hmem := le_csSup hbdd ⟨1, le_refl 1, rfl⟩
    rw [M_k_tensorChanK_one hm T hT (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc] at hmem
    dsimp only [M_reg]
    simpa using hmem
  have hdet := (deterministic_tensorizes hm f b hb_nn hb_sum).2
  have hM1 := M_tv_continuity hm T (detChan f) hT (isStoch_detChan f) (fun j => 1 - b j) (fun _ => 1)
    (fun _ => le_refl 1) hbc 0 ε hε
  have hMreg := M_reg_tv_continuity hm T (detChan f) hT (isStoch_detChan f) (fun j => 1 - b j) (fun _ => 1)
    (fun _ => le_refl 1) hbc ε hε
  simp_rw [hsw, one_mul] at hM1 hMreg
  rw [abs_le] at hM1 hMreg
  exact ⟨by linarith, by linarith⟩

/-! ### 21. Theorem 9 — Noisy Product-Channel Tensorization & Near-Product Non-Additivity -/

/-- A noisy product broadcast channel on `X = ∀ j : Fin k, Fin (nA j)` with independent
receiver transition matrices `W j : Fin (nA j) → Fin (kY j) → ℝ`. -/
noncomputable def noisyProdChan {k : ℕ} {nA kY : Fin k → ℕ}
    (W : ∀ j : Fin k, Fin (nA j) → Fin (kY j) → ℝ) (j : Fin k)
    (x : Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))) (y : Fin (kY j)) : ℝ :=
  W j ((Fintype.equivFin (∀ l : Fin k, Fin (nA l))).symm x j) y

lemma isStoch_noisyProdChan {k : ℕ} {nA kY : Fin k → ℕ}
    (W : ∀ j : Fin k, Fin (nA j) → Fin (kY j) → ℝ) (hW : ∀ j, IsStoch (W j)) (j : Fin k) :
    IsStoch (noisyProdChan W j) :=
  ⟨fun _ y => (hW j).1 _ y, fun _ => (hW j).2 _⟩

/-- Entropy of an independent product PMF `∏ i, p i (x i)` equals `∑ i, entN (p i)`. -/
lemma entN_prod_indep {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i : ι, α i → ℝ) (hp : ∀ i, IsPmf (p i)) :
    entN (fun x : (∀ i : ι, α i) => ∏ i : ι, p i (x i)) = ∑ i : ι, entN (p i) := by
  have hterm : ∀ x : (∀ i : ι, α i),
      Real.negMulLog (∏ i : ι, p i (x i)) =
        ∑ i : ι, (∏ j ∈ Finset.univ.erase i, p j (x j)) * Real.negMulLog (p i (x i)) := fun x => by
    by_cases h0 : ∃ i0 : ι, p i0 (x i0) = 0
    · rcases h0 with ⟨i0, hi0⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i0) hi0, Real.negMulLog_zero]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i0
      · subst hi; simp [hi0]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i0⟩) hi0, zero_mul]
    · push Not at h0
      have hpos : ∀ i : ι, 0 < p i (x i) := fun i => lt_of_le_of_ne ((hp i).1 _) (Ne.symm (h0 i))
      simp only [Real.negMulLog, Real.log_prod (fun i _ => ne_of_gt (hpos i)), neg_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
  simp only [entN, hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let hsplit : (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) :=
    { toFun := fun x => (x i, fun j => x j.1)
      invFun := fun y j => if h : j = i then h ▸ y.1 else y.2 ⟨j, h⟩
      left_inv := fun x => by funext j; by_cases h : j = i <;> [subst h; simp [h]]; simp
      right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprod_eq : ∀ r : (∀ j : {j : ι // j ≠ i}, α j.1),
      (∏ j ∈ Finset.univ.erase i, p j (hsplit.symm (a, r) j)) = ∏ j : {j : ι // j ≠ i}, p j.1 (r j) := fun r => by
    rw [← Finset.prod_attach (Finset.univ.erase i)]
    refine Finset.prod_bij (fun j _ => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => Subtype.ext (Subtype.mk.inj h))
      (fun j _ => ⟨⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
      (fun j _ => by simp [hsplit, (Finset.mem_erase.mp j.2).1])
  have ha : ∀ r, hsplit.symm (a, r) i = a := fun _ => by simp [hsplit]
  simp_rw [hprod_eq, ha, ← Finset.sum_mul, ← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) y => p j.1 y)]
  rw [Finset.prod_eq_one fun j _ => (hp j.1).2, one_mul]

/-- Concavity of Shannon entropy: for any PMF `w : Fin m → ℝ` and row-stochastic channel `W`,
`∑ a, w a * H(W a) ≤ H(∑ a, w a * W a)`. -/
lemma avg_entN_le_entN_mixture {m d : ℕ} (w : Fin m → ℝ) (hw : IsPmf w)
    (W : Fin m → Fin d → ℝ) (hW : IsStoch W) :
    ∑ a : Fin m, w a * entN (W a) ≤ entN (fun y : Fin d => ∑ a : Fin m, w a * W a y) := by
  have hterm : ∀ y : Fin d, ∑ a : Fin m, w a * Real.negMulLog (W a y) ≤
      Real.negMulLog (∑ a : Fin m, w a * W a y) := fun y => by
    have h := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w) (p := fun a => W a y)
      (fun a _ => hw.1 a) hw.2 (fun a _ => Set.mem_Ici.mpr (hW.1 a y))
    simpa [smul_eq_mul] using h
  calc ∑ a : Fin m, w a * entN (W a)
      = ∑ a : Fin m, ∑ y : Fin d, w a * Real.negMulLog (W a y) :=
        Finset.sum_congr rfl fun a _ => by simp only [entN, Finset.mul_sum]
    _ = ∑ y : Fin d, ∑ a : Fin m, w a * Real.negMulLog (W a y) := Finset.sum_comm
    _ ≤ ∑ y : Fin d, Real.negMulLog (∑ a : Fin m, w a * W a y) := Finset.sum_le_sum fun y _ => hterm y

/-- Data-processing lower bound for conditional entropy across a Markov chain `U — A — Y`:
for any joint PMF `pUA` on `(U, A)` and channel `W : A → Δ(Y)`,
`∑ a, p_A(a) * H(W a) ≤ H(U, Y) - H(U)`. -/
lemma condEnt_UY_ge_avg_channel_ent {kU nA kY : ℕ} (pUA : Fin kU × Fin nA → ℝ) (hpUA : IsPmf pUA)
    (W : Fin nA → Fin kY → ℝ) (hW : IsStoch W) :
    ∑ a : Fin nA, (∑ u : Fin kU, pUA (u, a)) * entN (W a) ≤
      entN (fun uy : Fin kU × Fin kY => ∑ a : Fin nA, pUA (uy.1, a) * W a uy.2) -
      entN (fun u : Fin kU => ∑ a : Fin nA, pUA (u, a)) := by
  let pUY : Fin kU × Fin kY → ℝ := fun uy => ∑ a : Fin nA, pUA (uy.1, a) * W a uy.2
  have hpUY_pmf : IsPmf pUY := ⟨fun uy => Finset.sum_nonneg fun a _ => mul_nonneg (hpUA.1 _) (hW.1 a _), by
    simp only [pUY, Fintype.sum_prod_type]
    have h1 : ∀ u, ∑ y : Fin kY, ∑ a : Fin nA, pUA (u, a) * W a y = ∑ a : Fin nA, pUA (u, a) := fun u => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hW.2 a, mul_one]
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpUA.2⟩
  have hmU : (fun u : Fin kU => ∑ y : Fin kY, pUY (u, y)) = fun u => ∑ a : Fin nA, pUA (u, a) := by
    ext u; simp only [pUY]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, hW.2 a, mul_one]
  have hchain := entN_joint_eq_add_cond pUY hpUY_pmf
  have hmU_pt : ∀ u, ∑ y : Fin kY, pUY (u, y) = ∑ a : Fin nA, pUA (u, a) := congr_fun hmU
  rw [hmU] at hchain; simp_rw [hmU_pt] at hchain
  have hstep : ∀ u : Fin kU,
      ∑ a : Fin nA, pUA (u, a) * entN (W a) ≤
        (∑ a : Fin nA, pUA (u, a)) *
          entN (fun y : Fin kY => if (∑ a : Fin nA, pUA (u, a)) = 0 then 0 else pUY (u, y) / (∑ a : Fin nA, pUA (u, a))) := by
    intro u
    set pu := ∑ a : Fin nA, pUA (u, a)
    have hpu_nn : 0 ≤ pu := Finset.sum_nonneg fun a _ => hpUA.1 (u, a)
    by_cases h0 : pu = 0
    · have ha0 : ∀ a : Fin nA, pUA (u, a) = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hpUA.1 (u, a')).mp h0 a (Finset.mem_univ a)
      simp [h0, ha0]
    · have hpu_pos : 0 < pu := lt_of_le_of_ne hpu_nn (Ne.symm h0)
      let w : Fin nA → ℝ := fun a => pUA (u, a) / pu
      have hw : IsPmf w := ⟨fun a => div_nonneg (hpUA.1 _) (le_of_lt hpu_pos), by
        simp only [w, ← Finset.sum_div]; exact div_self h0⟩
      have hmix_eq : (fun y : Fin kY => if pu = 0 then 0 else pUY (u, y) / pu) =
          fun y : Fin kY => ∑ a : Fin nA, w a * W a y := by
        ext y; simp only [h0, ↓reduceIte, pUY, w, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hmix_eq]
      have hconc := mul_le_mul_of_nonneg_left (avg_entN_le_entN_mixture w hw W hW) (le_of_lt hpu_pos)
      have hlhs : pu * ∑ a : Fin nA, w a * entN (W a) = ∑ a : Fin nA, pUA (u, a) * entN (W a) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by dsimp [w]; field_simp [h0]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hstep u
  have hlhs_eq : ∑ a : Fin nA, (∑ u : Fin kU, pUA (u, a)) * entN (W a) =
      ∑ u : Fin kU, ∑ a : Fin nA, pUA (u, a) * entN (W a) := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  linarith

/-- Single-letter characterization of `G_k` on a noisy product channel `noisyProdChan W`
under Marton-type weights (`β_j = 1, c_j = 1 - b_j, a = 0`):
1. Every PMF `q` satisfies `G_k ≤ ∑ j, ((1 - b j) * H(Y_j) - ∑ a, pA_j(a) * H(W j a))`;
2. Every tuple of factor input PMFs `pA` is attained by the independent choice `U_j = A_j`. -/
lemma G_k_noisyProd_le_and_attain {k : ℕ} {nA kY : Fin k → ℕ}
    (W : ∀ j : Fin k, Fin (nA j) → Fin (kY j) → ℝ) (hW : ∀ j, IsStoch (W j))
    (b : Fin k → ℝ) :
    (∀ (kU : Fin k → ℕ) (q : ((∀ j : Fin k, Fin (kU j)) × Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))) → ℝ),
      IsPmf q →
      let eA := Fintype.equivFin (∀ l : Fin k, Fin (nA l))
      let pAj : ∀ j : Fin k, Fin (nA j) → ℝ := fun j a =>
        ∑ x : (∀ l : Fin k, Fin (nA l)), if x j = a then margXk q (eA x) else 0
      G_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 q ≤
        ∑ j : Fin k, ((1 - b j) * entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pAj j a * W j a y) -
          ∑ a : Fin (nA j), pAj j a * entN (W j a))) ∧
    (∀ (pA : ∀ j : Fin k, Fin (nA j) → ℝ), (∀ j, IsPmf (pA j)) →
      let eA := Fintype.equivFin (∀ l : Fin k, Fin (nA l))
      let q : ((∀ j : Fin k, Fin (nA j)) × Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))) → ℝ :=
        fun ux => if eA.symm ux.2 = ux.1 then ∏ j : Fin k, pA j (ux.1 j) else 0
      IsPmf q ∧
      G_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 q =
        ∑ j : Fin k, ((1 - b j) * entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pA j a * W j a y) -
          ∑ a : Fin (nA j), pA j a * entN (W j a))) := by
  let eA := Fintype.equivFin (∀ l : Fin k, Fin (nA l))
  constructor
  · intro kU q hq
    dsimp only
    let pAj : ∀ j : Fin k, Fin (nA j) → ℝ := fun j a =>
      ∑ x : (∀ l : Fin k, Fin (nA l)), if x j = a then margXk q (eA x) else 0
    have hmUall : IsPmf (margUall q) := ⟨margUall_nonneg hq, by simpa [margUall, Fintype.sum_prod_type] using hq.2⟩
    have hU_sub : entN (margUall q) ≤ ∑ j : Fin k, entN (margUk q j) := entN_pi_le_sum _ hmUall
    have hdp : ∀ j : Fin k, ∑ a : Fin (nA j), pAj j a * entN (W j a) ≤
        entN (margUYk (noisyProdChan W) q j) - entN (margUk q j) := by
      intro j
      let pUA : Fin (kU j) × Fin (nA j) → ℝ := fun ua =>
        ∑ u : (∀ l : Fin k, Fin (kU l)), ∑ x : (∀ l : Fin k, Fin (nA l)),
          if u j = ua.1 ∧ x j = ua.2 then q (u, eA x) else 0
      have hpUA : IsPmf pUA := by
        refine ⟨fun ua => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => by
          split_ifs <;> [exact hq.1 _; exact le_refl 0], ?_⟩
        simp only [pUA, Fintype.sum_prod_type]
        have h1 : ∀ uj, ∑ a : Fin (nA j), ∑ u, ∑ x, (if u j = uj ∧ x j = a then q (u, eA x) else 0) =
            ∑ u, ∑ x, if u j = uj then q (u, eA x) else 0 := fun uj => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : u j = uj <;> simp [h]
        simp_rw [h1]; rw [Finset.sum_comm]
        have h2 : ∀ u, ∑ uj : Fin (kU j), ∑ x, (if u j = uj then q (u, eA x) else 0) = ∑ x, q (u, eA x) := fun u => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
              (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h2]
        have h3 : ∀ u, ∑ x : (∀ l : Fin k, Fin (nA l)), q (u, eA x) = ∑ x, q (u, x) :=
          fun u => Equiv.sum_comp eA (fun x => q (u, x))
        simp_rw [h3]; simpa [Fintype.sum_prod_type] using hq.2
      have hmA' : ∀ a : Fin (nA j), ∑ uj : Fin (kU j), pUA (uj, a) = pAj j a := fun a => by
        simp only [pUA, pAj, margXk]
        have h1 : ∑ uj : Fin (kU j), ∑ u, ∑ x, (if u j = uj ∧ x j = a then q (u, eA x) else 0) =
            ∑ u, ∑ x, if x j = a then q (u, eA x) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (u j) (fun uj _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : x j = a <;> simp [h]
        rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      have hmU' : (fun uj : Fin (kU j) => ∑ a : Fin (nA j), pUA (uj, a)) = margUk q j := by
        ext uj; simp only [pUA, margUk, margUall]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        have h1 : ∀ x : (∀ l : Fin k, Fin (nA l)),
            (∑ a : Fin (nA j), if u j = uj ∧ x j = a then q (u, eA x) else 0) =
            if u j = uj then q (u, eA x) else 0 := fun x => by
          rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : u j = uj <;> simp [h]
        simp_rw [h1]
        by_cases h : u j = uj
        · simp only [h, ↓reduceIte]; exact Equiv.sum_comp eA (fun x => q (u, x))
        · simp [h]
      have hmUY' : (fun uy : Fin (kU j) × Fin (kY j) => ∑ a : Fin (nA j), pUA (uy.1, a) * W j a uy.2) =
          margUYk (noisyProdChan W) q j := by
        ext ⟨uj, y⟩; simp only [pUA, margUYk, noisyProdChan]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        have h1 : ∀ x : (∀ l : Fin k, Fin (nA l)),
            (∑ a : Fin (nA j), (if u j = uj ∧ x j = a then q (u, eA x) else 0) * W j a y) =
            if u j = uj then q (u, eA x) * W j (x j) y else 0 := fun x => by
          rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h)]
          by_cases h : u j = uj <;> simp [h]
        simp_rw [h1]
        by_cases h : u j = uj
        · simp only [h, ↓reduceIte]
          rw [← Equiv.sum_comp eA]; refine Finset.sum_congr rfl fun x _ => by simp [eA]
        · simp [h]
      have hge := condEnt_UY_ge_avg_channel_ent pUA hpUA (W j) (hW j)
      simp_rw [hmA'] at hge
      rwa [hmU', hmUY'] at hge
    have hY_eq : ∀ j : Fin k, margYk (noisyProdChan W) q j = fun y : Fin (kY j) => ∑ a : Fin (nA j), pAj j a * W j a y := fun j => by
      ext y; simp only [margYk, noisyProdChan, pAj]
      rw [← Equiv.sum_comp eA]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [eA]
    have hsum_dp := Finset.sum_le_sum (s := Finset.univ) fun j _ => hdp j
    rw [Finset.sum_sub_distrib] at hsum_dp
    simp only [G_k, one_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [hY_eq, Finset.sum_sub_distrib]
    linarith
  · intro pA hpA
    dsimp only
    let q : ((∀ j : Fin k, Fin (nA j)) × Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))) → ℝ :=
      fun ux => if eA.symm ux.2 = ux.1 then ∏ j : Fin k, pA j (ux.1 j) else 0
    have hq_pmf : IsPmf q := by
      refine ⟨fun ux => by dsimp [q]; split_ifs <;> [exact Finset.prod_nonneg fun j _ => (hpA j).1 _; exact le_refl 0], ?_⟩
      simp only [q, Fintype.sum_prod_type]
      have h1 : ∀ u, ∑ x, (if eA.symm x = u then ∏ j : Fin k, pA j (u j) else 0) = ∏ j : Fin k, pA j (u j) := fun u => by
        rw [Finset.sum_eq_single (eA u) (fun x _ hne => by
          have : eA.symm x ≠ u := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      simp_rw [h1, ← Fintype.prod_sum (fun j a => pA j a)]
      exact Finset.prod_eq_one fun j _ => (hpA j).2
    have hmUall : margUall q = fun u => ∏ j : Fin k, pA j (u j) := by
      ext u; simp only [margUall, q]
      rw [Finset.sum_eq_single (eA u) (fun x _ hne => by
        have : eA.symm x ≠ u := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
        simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hmX : ∀ x : (∀ l : Fin k, Fin (nA l)), margXk q (eA x) = ∏ j : Fin k, pA j (x j) := fun x => by
      simp only [margXk, q, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single x (fun u _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmAj : ∀ (j : Fin k) (a : Fin (nA j)),
        (∑ x : (∀ l : Fin k, Fin (nA l)), if x j = a then ∏ l : Fin k, pA l (x l) else 0) = pA j a := fun j a => by
      let hsplit : (∀ l : Fin k, Fin (nA l)) ≃ Fin (nA j) × (∀ l : {l : Fin k // l ≠ j}, Fin (nA l.1)) :=
        { toFun := fun x => (x j, fun l => x l.1)
          invFun := fun y l => if h : l = j then h ▸ y.1 else y.2 ⟨l, h⟩
          left_inv := fun x => by funext l; by_cases h : l = j <;> [subst h; simp [h]]; simp
          right_inv := fun ⟨a', r⟩ => Prod.ext (by simp) (funext fun l => by simp [l.2]) }
      rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
        (fun h => absurd (Finset.mem_univ a) h)]
      have hterm : ∀ r : (∀ l : {l : Fin k // l ≠ j}, Fin (nA l.1)),
          (if hsplit.symm (a, r) j = a then ∏ l : Fin k, pA l (hsplit.symm (a, r) l) else 0) =
          pA j a * ∏ l : {l : Fin k // l ≠ j}, pA l.1 (r l) := fun r => by
        have ha : hsplit.symm (a, r) j = a := by simp [hsplit]
        rw [if_pos ha, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ha]
        congr 1
        rw [← Finset.prod_attach (Finset.univ.erase j)]
        refine Finset.prod_bij (fun l _ => ⟨l.1, (Finset.mem_erase.mp l.2).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun l1 _ l2 _ h => Subtype.ext (Subtype.mk.inj h))
          (fun l _ => ⟨⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
          (fun l _ => by simp [hsplit, (Finset.mem_erase.mp l.2).1])
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum (fun (l : {l : Fin k // l ≠ j}) y => pA l.1 y)]
      rw [Finset.prod_eq_one fun l _ => (hpA l.1).2, mul_one]
    have hmY : ∀ j : Fin k, margYk (noisyProdChan W) q j = fun y : Fin (kY j) => ∑ a : Fin (nA j), pA j a * W j a y := fun j => by
      ext y; simp only [margYk, noisyProdChan]
      rw [← Equiv.sum_comp eA]
      simp_rw [hmX]; simp only [eA, Equiv.symm_apply_apply]
      have h1 : ∀ a : Fin (nA j), pA j a * W j a y =
          ∑ x : (∀ l : Fin k, Fin (nA l)), if x j = a then (∏ l : Fin k, pA l (x l)) * W j (x j) y else 0 := fun a => by
        rw [← hmAj j a, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by
          by_cases hx : x j = a <;> simp [hx]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmUY : ∀ j : Fin k, margUYk (noisyProdChan W) q j = fun uy => pA j uy.1 * W j uy.1 uy.2 := fun j => by
      ext ⟨a, y⟩; simp only [margUYk, noisyProdChan, q]
      have h1 : ∀ u : (∀ l : Fin k, Fin (nA l)),
          (if u j = a then ∑ x, (if eA.symm x = u then ∏ l : Fin k, pA l (u l) else 0) * W j (eA.symm x j) y else 0) =
          if u j = a then (∏ l : Fin k, pA l (u l)) * W j a y else 0 := fun u => by
        by_cases hu : u j = a
        · simp only [hu, ↓reduceIte]
          rw [Finset.sum_eq_single (eA u) (fun x _ hne => by
            have : eA.symm x ≠ u := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
            simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [hu]
        · simp [hu]
      simp only [eA] at h1 ⊢
      simp_rw [h1]
      have h2 : ∀ u : (∀ l : Fin k, Fin (nA l)),
          (if u j = a then (∏ l : Fin k, pA l (u l)) * W j a y else 0) =
          (if u j = a then ∏ l : Fin k, pA l (u l) else 0) * W j a y := fun u => by split_ifs <;> simp
      simp_rw [h2, ← Finset.sum_mul, hmAj j a]
    have hEUY : ∀ j : Fin k, entN (margUYk (noisyProdChan W) q j) =
        entN (pA j) + ∑ a : Fin (nA j), pA j a * entN (W j a) := fun j => by
      rw [hmUY j]
      have hpmf : IsPmf (fun uy : Fin (nA j) × Fin (kY j) => pA j uy.1 * W j uy.1 uy.2) :=
        ⟨fun uy => mul_nonneg ((hpA j).1 _) ((hW j).1 _ _), by
          simp only [Fintype.sum_prod_type]
          have h1 : ∀ a, ∑ y, pA j a * W j a y = pA j a := fun a => by rw [← Finset.mul_sum, (hW j).2 a, mul_one]
          simp_rw [h1]; exact (hpA j).2⟩
      have hch := entN_joint_eq_add_cond _ hpmf
      have hm1 : (fun a : Fin (nA j) => ∑ y : Fin (kY j), pA j a * W j a y) = pA j := by
        ext a; rw [← Finset.mul_sum, (hW j).2 a, mul_one]
      have hm1_pt : ∀ a, ∑ y : Fin (kY j), pA j a * W j a y = pA j a := congr_fun hm1
      rw [hm1] at hch; simp_rw [hm1_pt] at hch
      rw [hch]; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha0 : pA j a = 0
      · simp [ha0]
      · refine congrArg (pA j a * ·) (congrArg entN ?_)
        ext y; simp only [ha0, ↓reduceIte, mul_div_cancel_left₀ _ ha0]
    refine ⟨hq_pmf, ?_⟩
    change G_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 q = _
    simp only [G_k, one_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hmUall, entN_prod_indep pA hpA]
    simp_rw [hmY, hEUY]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

/-- **Theorem 9 (Part 1 — Exact Tensorization of Arbitrary Noisy Product Channels `noisy_product_tensorizes`):**
For ANY noisy product broadcast channel `noisyProdChan W` (with arbitrary stochastic factor channels `W j`)
and Marton-type weights (`β_j = 1`, `c_j = 1 - b_j`, `b_j ≥ 0`, `∑ b_j = 1`, `a = 0`):
1. `M_k ((noisyProdChan W)^{\otimes n}) = n * M_k (noisyProdChan W)` for all `n ≥ 1`, and
2. `M_reg (noisyProdChan W) = M_k (noisyProdChan W)`. -/
theorem noisy_product_tensorizes {k : ℕ} {nA kY : Fin k → ℕ}
    (hnA : ∀ j : Fin k, 0 < nA j)
    (W : ∀ j : Fin k, Fin (nA j) → Fin (kY j) → ℝ) (hW : ∀ j, IsStoch (W j))
    (b : Fin k → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1) :
    (∀ n : ℕ, 1 ≤ n →
      M_k (tensorChanK (noisyProdChan W) n) (fun j => 1 - b j) (fun _ => 1) 0 =
        (n : ℝ) * M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0) ∧
    M_reg (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) =
      M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 := by
  have hm : 0 < Fintype.card (∀ l : Fin k, Fin (nA l)) :=
    Fintype.card_pos_iff.mpr ⟨fun l => ⟨0, hnA l⟩⟩
  have hbc : ∀ j, 1 - b j ≤ (1 : ℝ) := fun j => by linarith [hb_nn j]
  have h1mb_nn : ∀ j : Fin k, 0 ≤ 1 - b j := fun j => by
    have := Finset.single_le_sum (f := b) (fun l _ => hb_nn l) (Finset.mem_univ j)
    linarith
  have htensor : ∀ n : ℕ, 1 ≤ n →
      M_k (tensorChanK (noisyProdChan W) n) (fun j => 1 - b j) (fun _ => 1) 0 =
        (n : ℝ) * M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 := by
    intro n hn
    have hm_n : 0 < Fintype.card (Fin n → Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hW_n : ∀ j, IsStoch (tensorChan (W j) n) := fun j => isStoch_tensorChan (hW j) n
    -- Bijection between `n`-letter input `Fin (card (Fin n → Fin (card (∀ l, Fin (nA l)))))` and `Fin (card (∀ l, Fin (card (Fin n → Fin (nA l)))))`
    let eA := Fintype.equivFin (∀ l : Fin k, Fin (nA l))
    let eAn : ∀ l : Fin k, (Fin n → Fin (nA l)) ≃ Fin (Fintype.card (Fin n → Fin (nA l))) :=
      fun l => Fintype.equivFin (Fin n → Fin (nA l))
    let eSwap : Fin (Fintype.card (Fin n → Fin (Fintype.card (∀ l : Fin k, Fin (nA l))))) ≃
                Fin (Fintype.card (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l))))) :=
      ((Fintype.equivFin _).symm.trans
        { toFun := fun f l => eAn l (fun t => eA.symm (f t) l)
          invFun := fun g t => eA (fun l => (eAn l).symm (g l) t)
          left_inv := fun f => by funext t; apply eA.symm.injective; funext l; simp
          right_inv := fun g => by funext l; apply (eAn l).symm.injective; funext t; simp }).trans
        (Fintype.equivFin _)
    have hchan_eq : ∀ (j : Fin k) x y,
        tensorChanK (noisyProdChan W) n j x y =
        noisyProdChan (fun l => tensorChan (W l) n) j (eSwap x) y := fun j x y => by
      simp only [tensorChanK, tensorChan, noisyProdChan, eSwap, Equiv.trans_apply,
        Equiv.coe_fn_mk, Equiv.symm_apply_apply, eA, eAn]
    -- Reindex `G_k` across `eSwap`
    have hG_reidx : ∀ (kU : Fin k → ℕ)
        (q : ((∀ l : Fin k, Fin (kU l)) × Fin (Fintype.card (Fin n → Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))))) → ℝ),
        G_k (tensorChanK (noisyProdChan W) n) (fun j => 1 - b j) (fun _ => 1) 0 q =
        G_k (noisyProdChan (fun l => tensorChan (W l) n)) (fun j => 1 - b j) (fun _ => 1) 0
          (fun ux => q (ux.1, eSwap.symm ux.2)) := by
      intro kU q
      have hUall : margUall (fun ux => q (ux.1, eSwap.symm ux.2)) = margUall q := by
        ext u; simp only [margUall]; exact Equiv.sum_comp eSwap.symm (fun x => q (u, x))
      have hY : ∀ j, margYk (noisyProdChan (fun l => tensorChan (W l) n)) (fun ux => q (ux.1, eSwap.symm ux.2)) j =
          margYk (tensorChanK (noisyProdChan W) n) q j := fun j => by
        ext y; simp only [margYk, margXk]
        rw [← Equiv.sum_comp eSwap]
        refine Finset.sum_congr rfl fun x _ => by rw [Equiv.symm_apply_apply, hchan_eq j x y]
      have hUY : ∀ j, margUYk (noisyProdChan (fun l => tensorChan (W l) n)) (fun ux => q (ux.1, eSwap.symm ux.2)) j =
          margUYk (tensorChanK (noisyProdChan W) n) q j := fun j => by
        ext ⟨uj, y⟩; simp only [margUYk]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [← Equiv.sum_comp eSwap]
          refine Finset.sum_congr rfl fun x _ => by rw [Equiv.symm_apply_apply, hchan_eq j x y]
        · rfl
      simp only [G_k, hUall, hY, hUY, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rcases G_k_subset_cardinality_reduction hm (noisyProdChan W) (isStoch_noisyProdChan W hW)
      (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc 0 with ⟨kU1, _, q1, _, _, hq1, _, hmax1⟩
    rcases G_k_subset_cardinality_reduction hm_n (tensorChanK (noisyProdChan W) n)
      (fun j => isStoch_tensorChan (isStoch_noisyProdChan W hW j) n)
      (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc 0 with ⟨kUn, _, qn, _, _, hqn, _, hmaxn⟩
    rw [M_k_eq_of_max (noisyProdChan W) _ _ _ hq1 hmax1,
      M_k_eq_of_max (tensorChanK (noisyProdChan W) n) _ _ _ hqn hmaxn]
    apply le_antisymm
    · -- Upper bound: `G_k (T^{\otimes n}, qn) ≤ n * G_k (T, q1)` via subadditivity of `H(Y_j^n)` + product channel entropy!
      let qn' : ((∀ j : Fin k, Fin (kUn j)) × Fin (Fintype.card (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l)))))) → ℝ :=
        fun ux => qn (ux.1, eSwap.symm ux.2)
      have hqn' : IsPmf qn' := ⟨fun ux => hqn.1 _, by
        simp only [qn', Fintype.sum_prod_type]
        have h1 : ∀ u, ∑ x, qn (u, eSwap.symm x) = ∑ x, qn (u, x) := fun u => Equiv.sum_comp eSwap.symm (fun x => qn (u, x))
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hqn.2⟩
      rw [hG_reidx kUn qn]
      have hle_n := (G_k_noisyProd_le_and_attain (fun l => tensorChan (W l) n) hW_n b).1 kUn qn' hqn'
      dsimp only at hle_n
      let eAll := Fintype.equivFin (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l))))
      let pAn : ∀ j : Fin k, (Fin n → Fin (nA j)) → ℝ := fun j an =>
        ∑ x : (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l)))),
          if x j = eAn j an then margXk qn' (eAll x) else 0
      have hpAn : ∀ j : Fin k, IsPmf (pAn j) := fun j => by
        refine ⟨fun an => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact margXk_nonneg hqn' _; exact le_refl 0], ?_⟩
        simp only [pAn]; rw [Finset.sum_comm]
        have h1 : ∀ x : (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l)))),
            ∑ an : Fin n → Fin (nA j), (if x j = eAn j an then margXk qn' (eAll x) else 0) = margXk qn' (eAll x) := fun x => by
          rw [Finset.sum_eq_single ((eAn j).symm (x j)) (fun an _ hne => by
            have : x j ≠ eAn j an := fun h => hne (by rw [h, Equiv.symm_apply_apply])
            simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        simp_rw [h1, Equiv.sum_comp eAll (margXk qn')]
        simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hqn'.2
      -- Marginal input PMF at coordinate `t`
      let pAt : Fin n → ∀ j : Fin k, Fin (nA j) → ℝ := fun t j a =>
        ∑ an : Fin n → Fin (nA j), if an t = a then pAn j an else 0
      have hpAt : ∀ t j, IsPmf (pAt t j) := fun t j => by
        refine ⟨fun a => Finset.sum_nonneg fun an _ => by split_ifs <;> [exact (hpAn j).1 _; exact le_refl 0], ?_⟩
        simp only [pAt]; rw [Finset.sum_comm]
        have h1 : ∀ an, ∑ a : Fin (nA j), (if an t = a then pAn j an else 0) = pAn j an := fun an => by
          rw [Finset.sum_eq_single (an t) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h1]; exact (hpAn j).2
      have hcoord_j : ∀ j : Fin k,
          (1 - b j) * entN (fun y : Fin (Fintype.card (Fin n → Fin (kY j))) =>
              ∑ a : Fin (Fintype.card (Fin n → Fin (nA j))),
                (∑ x, if x j = a then margXk qn' (eAll x) else 0) * tensorChan (W j) n a y) -
            ∑ a : Fin (Fintype.card (Fin n → Fin (nA j))),
              (∑ x, if x j = a then margXk qn' (eAll x) else 0) * entN (tensorChan (W j) n a) ≤
          ∑ t : Fin n, ((1 - b j) * entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pAt t j a * W j a y) -
            ∑ a : Fin (nA j), pAt t j a * entN (W j a)) := by
        intro j
        let eYn := Fintype.equivFin (Fin n → Fin (kY j))
        let pYn : (Fin n → Fin (kY j)) → ℝ := fun yn =>
          ∑ an : Fin n → Fin (nA j), pAn j an * ∏ t : Fin n, W j (an t) (yn t)
        have hpYn : IsPmf pYn := ⟨fun yn => Finset.sum_nonneg fun an _ =>
            mul_nonneg ((hpAn j).1 an) (Finset.prod_nonneg fun t _ => (hW j).1 _ _), by
          simp only [pYn]; rw [Finset.sum_comm]
          have h1 : ∀ an, ∑ yn : Fin n → Fin (kY j), pAn j an * ∏ t : Fin n, W j (an t) (yn t) = pAn j an := fun an => by
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t y => W j (an t) y),
              Finset.prod_eq_one fun t _ => (hW j).2 (an t), mul_one]
          simp_rw [h1]; exact (hpAn j).2⟩
        have hEYn : entN (fun y : Fin (Fintype.card (Fin n → Fin (kY j))) =>
              ∑ a : Fin (Fintype.card (Fin n → Fin (nA j))),
                (∑ x, if x j = a then margXk qn' (eAll x) else 0) * tensorChan (W j) n a y) = entN pYn := by
          simp only [entN]; rw [← Equiv.sum_comp eYn]
          refine Finset.sum_congr rfl fun yn _ => congrArg Real.negMulLog ?_
          rw [← Equiv.sum_comp (eAn j)]
          refine Finset.sum_congr rfl fun an _ => by
            simp only [pAn, tensorChan, eAn, eYn, Equiv.symm_apply_apply]
        have hY_sub : entN pYn ≤ ∑ t : Fin n, entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pAt t j a * W j a y) := by
          refine (entN_pi_type_le_sum pYn hpYn).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun t _ => congrArg entN ?_
          ext y; simp only [pYn, pAt]
          have hpull : ∀ yn : Fin n → Fin (kY j),
              (if yn t = y then ∑ an : Fin n → Fin (nA j), pAn j an * ∏ s : Fin n, W j (an s) (yn s) else 0) =
              ∑ an : Fin n → Fin (nA j), if yn t = y then pAn j an * ∏ s : Fin n, W j (an s) (yn s) else 0 := fun yn => by
            split_ifs <;> simp
          simp_rw [hpull]; rw [Finset.sum_comm]
          have h1 : ∀ an : Fin n → Fin (nA j),
              (∑ yn : Fin n → Fin (kY j), if yn t = y then pAn j an * ∏ s : Fin n, W j (an s) (yn s) else 0) =
              pAn j an * W j (an t) y := fun an => by
            let hsplit : (Fin n → Fin (kY j)) ≃ Fin (kY j) × ({s : Fin n // s ≠ t} → Fin (kY j)) :=
              { toFun := fun yn => (yn t, fun s => yn s.1)
                invFun := fun z s => if h : s = t then z.1 else z.2 ⟨s, h⟩
                left_inv := fun yn => by funext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
                right_inv := fun ⟨c, r⟩ => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
            rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single y (fun y' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
              (fun h => absurd (Finset.mem_univ y) h)]
            have hterm : ∀ r : ({s : Fin n // s ≠ t} → Fin (kY j)),
                (if hsplit.symm (y, r) t = y then pAn j an * ∏ s : Fin n, W j (an s) (hsplit.symm (y, r) s) else 0) =
                pAn j an * W j (an t) y * ∏ s : {s : Fin n // s ≠ t}, W j (an s.1) (r s) := fun r => by
              have hy : hsplit.symm (y, r) t = y := by simp [hsplit]
              rw [if_pos hy, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), hy, mul_assoc]
              congr 2
              rw [← Finset.prod_attach (Finset.univ.erase t)]
              refine Finset.prod_bij (fun s _ => ⟨s.1, (Finset.mem_erase.mp s.2).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun s1 _ s2 _ h => Subtype.ext (Subtype.mk.inj h))
                (fun s _ => ⟨⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
                (fun s _ => by simp [hsplit, (Finset.mem_erase.mp s.2).1])
            simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum (fun (s : {s : Fin n // s ≠ t}) z => W j (an s.1) z)]
            rw [Finset.prod_eq_one fun s _ => (hW j).2 (an s.1), mul_one]
          simp_rw [h1]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun an _ => ?_
          rw [Finset.sum_eq_single (an t) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        have hcond_eq : (∑ a : Fin (Fintype.card (Fin n → Fin (nA j))),
              (∑ x, if x j = a then margXk qn' (eAll x) else 0) * entN (tensorChan (W j) n a)) =
            ∑ t : Fin n, ∑ a : Fin (nA j), pAt t j a * entN (W j a) := by
          rw [← Equiv.sum_comp (eAn j)]
          have hrow : ∀ an : Fin n → Fin (nA j), entN (tensorChan (W j) n (eAn j an)) =
              ∑ t : Fin n, entN (W j (an t)) := fun an => by
            have h1 : entN (tensorChan (W j) n (eAn j an)) =
                entN (fun yn : Fin n → Fin (kY j) => ∏ t : Fin n, W j (an t) (yn t)) := by
              simp only [entN]; rw [← Equiv.sum_comp eYn]
              refine Finset.sum_congr rfl fun yn _ => by simp [tensorChan, eAn, eYn]
            rw [h1]; exact entN_prod_indep (fun t => W j (an t)) (fun t => ⟨(hW j).1 _, (hW j).2 _⟩)
          simp_rw [hrow, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          symm; simp only [pAt, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun an _ => ?_
          rw [Finset.sum_eq_single (an t) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
          simp only [pAn, Finset.sum_mul]
        rw [hEYn, hcond_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hmul := mul_le_mul_of_nonneg_left hY_sub (h1mb_nn j)
        linarith
      have hsum_j := Finset.sum_le_sum (s := Finset.univ) fun j _ => hcoord_j j
      rw [Finset.sum_comm] at hsum_j
      have hbound_t : ∀ t : Fin n,
          ∑ j : Fin k, ((1 - b j) * entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pAt t j a * W j a y) -
            ∑ a : Fin (nA j), pAt t j a * entN (W j a)) ≤
          G_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 q1 := fun t => by
        rcases (G_k_noisyProd_le_and_attain W hW b).2 (pAt t) (hpAt t) with ⟨hq_t_pmf, hq_t_eq⟩
        rw [← hq_t_eq]; exact hmax1 nA _ hq_t_pmf
      have hsum_t := Finset.sum_le_sum (s := Finset.univ) fun t _ => hbound_t t
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_t
      linarith
    · -- Lower bound: `n * G_k (T, q1) ≤ G_k (T^{\otimes n}, qn)` via `n`-fold i.i.d. product of factor marginals of `q1`!
      have h1_le := (G_k_noisyProd_le_and_attain W hW b).1 kU1 q1 hq1
      dsimp only at h1_le
      let pA1 : ∀ j : Fin k, Fin (nA j) → ℝ := fun j a =>
        ∑ x : (∀ l : Fin k, Fin (nA l)), if x j = a then margXk q1 (eA x) else 0
      have hpA1 : ∀ j : Fin k, IsPmf (pA1 j) := fun j => by
        refine ⟨fun a => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact margXk_nonneg hq1 _; exact le_refl 0], ?_⟩
        simp only [pA1]; rw [Finset.sum_comm]
        have h1 : ∀ x : (∀ l : Fin k, Fin (nA l)),
            ∑ a : Fin (nA j), (if x j = a then margXk q1 (eA x) else 0) = margXk q1 (eA x) := fun x => by
          rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h1, Equiv.sum_comp eA (margXk q1)]
        simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq1.2
      let pAn : ∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (nA j))) → ℝ := fun j an =>
        ∏ t : Fin n, pA1 j ((eAn j).symm an t)
      have hpAn : ∀ j : Fin k, IsPmf (pAn j) := fun j => ⟨fun an => Finset.prod_nonneg fun t _ => (hpA1 j).1 _, by
        rw [Equiv.sum_comp (eAn j).symm (fun an : Fin n → Fin (nA j) => ∏ t : Fin n, pA1 j (an t)),
          ← Fintype.prod_sum (fun _ a => pA1 j a)]
        exact Finset.prod_eq_one fun _ _ => (hpA1 j).2⟩
      rcases (G_k_noisyProd_le_and_attain (fun l => tensorChan (W l) n) hW_n b).2 pAn hpAn with ⟨hq_iid_pmf, hq_iid_eq⟩
      let q_iid_back : ((∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (nA j)))) ×
            Fin (Fintype.card (Fin n → Fin (Fintype.card (∀ l : Fin k, Fin (nA l)))))) → ℝ :=
        fun ux => if (Fintype.equivFin _).symm (eSwap ux.2) = ux.1 then ∏ j : Fin k, pAn j (ux.1 j) else 0
      have hq_iid_back_pmf : IsPmf q_iid_back := ⟨fun ux => by
          dsimp [q_iid_back]; split_ifs <;> [exact Finset.prod_nonneg fun j _ => (hpAn j).1 _; exact le_refl 0], by
        simp only [q_iid_back, Fintype.sum_prod_type]
        have h1 : ∀ u, ∑ x, (if (Fintype.equivFin _).symm (eSwap x) = u then ∏ j : Fin k, pAn j (u j) else 0) =
            ∑ x, (if (Fintype.equivFin _).symm x = u then ∏ j : Fin k, pAn j (u j) else 0) :=
          fun u => Equiv.sum_comp eSwap (fun x => if (Fintype.equivFin _).symm x = u then ∏ j : Fin k, pAn j (u j) else 0)
        simp_rw [h1]; simpa only [Fintype.sum_prod_type] using hq_iid_pmf.2⟩
      have hmax_n := hmaxn (fun j => Fintype.card (Fin n → Fin (nA j))) q_iid_back hq_iid_back_pmf
      rw [hG_reidx] at hmax_n
      have hback_eq : (fun ux : ((∀ j : Fin k, Fin (Fintype.card (Fin n → Fin (nA j)))) ×
              Fin (Fintype.card (∀ l : Fin k, Fin (Fintype.card (Fin n → Fin (nA l)))))) =>
              q_iid_back (ux.1, eSwap.symm ux.2)) =
          fun ux => if (Fintype.equivFin _).symm ux.2 = ux.1 then ∏ j : Fin k, pAn j (ux.1 j) else 0 := by
        ext ⟨u, x⟩; simp only [q_iid_back, Equiv.apply_symm_apply]
      rw [hback_eq, hq_iid_eq] at hmax_n
      have hiid_j : ∀ j : Fin k,
          (1 - b j) * entN (fun y : Fin (Fintype.card (Fin n → Fin (kY j))) => ∑ a, pAn j a * tensorChan (W j) n a y) -
            ∑ a, pAn j a * entN (tensorChan (W j) n a) =
          (n : ℝ) * ((1 - b j) * entN (fun y : Fin (kY j) => ∑ a : Fin (nA j), pA1 j a * W j a y) -
            ∑ a : Fin (nA j), pA1 j a * entN (W j a)) := by
        intro j
        let eYn := Fintype.equivFin (Fin n → Fin (kY j))
        let pY1 : Fin (kY j) → ℝ := fun y => ∑ a : Fin (nA j), pA1 j a * W j a y
        have hpY1 : IsPmf pY1 := ⟨fun y => Finset.sum_nonneg fun a _ => mul_nonneg ((hpA1 j).1 a) ((hW j).1 a y), by
          simp only [pY1]; rw [Finset.sum_comm]
          have h1 : ∀ a, ∑ y, pA1 j a * W j a y = pA1 j a := fun a => by rw [← Finset.mul_sum, (hW j).2 a, mul_one]
          simp_rw [h1]; exact (hpA1 j).2⟩
        have hEY : entN (fun y : Fin (Fintype.card (Fin n → Fin (kY j))) => ∑ a, pAn j a * tensorChan (W j) n a y) =
            (n : ℝ) * entN pY1 := by
          rw [← entN_iid_prod pY1 hpY1 n]
          simp only [entN]; rw [← Equiv.sum_comp eYn]
          refine Finset.sum_congr rfl fun yn _ => congrArg Real.negMulLog ?_
          rw [← Equiv.sum_comp (eAn j)]
          simp only [pAn, tensorChan, pY1, eAn, eYn, Equiv.symm_apply_apply]
          have h1 : ∀ an : Fin n → Fin (nA j),
              (∏ t : Fin n, pA1 j (an t)) * (∏ t : Fin n, W j (an t) (yn t)) =
              ∏ t : Fin n, pA1 j (an t) * W j (an t) (yn t) := fun an => (Finset.prod_mul_distrib).symm
          simp_rw [h1]; exact (Fintype.prod_sum (fun t a => pA1 j a * W j a (yn t))).symm
        have hEC : ∑ a, pAn j a * entN (tensorChan (W j) n a) =
            (n : ℝ) * ∑ a : Fin (nA j), pA1 j a * entN (W j a) := by
          rw [← Equiv.sum_comp (eAn j)]
          have hrow : ∀ an : Fin n → Fin (nA j), entN (tensorChan (W j) n (eAn j an)) =
              ∑ t : Fin n, entN (W j (an t)) := fun an => by
            have h1 : entN (tensorChan (W j) n (eAn j an)) =
                entN (fun yn : Fin n → Fin (kY j) => ∏ t : Fin n, W j (an t) (yn t)) := by
              simp only [entN]; rw [← Equiv.sum_comp eYn]
              refine Finset.sum_congr rfl fun yn _ => by simp [tensorChan, eAn, eYn]
            rw [h1]; exact entN_prod_indep (fun t => W j (an t)) (fun t => ⟨(hW j).1 _, (hW j).2 _⟩)
          simp_rw [hrow, pAn, Equiv.symm_apply_apply, Finset.mul_sum]; rw [Finset.sum_comm]
          have hcoord : ∀ t : Fin n,
              ∑ an : Fin n → Fin (nA j), (∏ s : Fin n, pA1 j (an s)) * entN (W j (an t)) =
              ∑ a : Fin (nA j), pA1 j a * entN (W j a) := fun t => by
            let hsplit : (Fin n → Fin (nA j)) ≃ Fin (nA j) × ({s : Fin n // s ≠ t} → Fin (nA j)) :=
              { toFun := fun an => (an t, fun s => an s.1)
                invFun := fun z s => if h : s = t then z.1 else z.2 ⟨s, h⟩
                left_inv := fun an => by funext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
                right_inv := fun ⟨c, r⟩ => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
            rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hterm : ∀ r : ({s : Fin n // s ≠ t} → Fin (nA j)),
                (∏ s : Fin n, pA1 j (hsplit.symm (a, r) s)) * entN (W j (hsplit.symm (a, r) t)) =
                (∏ s : {s : Fin n // s ≠ t}, pA1 j (r s)) * (pA1 j a * entN (W j a)) := fun r => by
              have ha : hsplit.symm (a, r) t = a := by simp [hsplit]
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ha]
              have hrest : (∏ s ∈ Finset.univ.erase t, pA1 j (hsplit.symm (a, r) s)) =
                  ∏ s : {s : Fin n // s ≠ t}, pA1 j (r s) := by
                rw [← Finset.prod_attach (Finset.univ.erase t)]
                refine Finset.prod_bij (fun s _ => ⟨s.1, (Finset.mem_erase.mp s.2).1⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun s1 _ s2 _ h => Subtype.ext (Subtype.mk.inj h))
                  (fun s _ => ⟨⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
                  (fun s _ => by simp [hsplit, (Finset.mem_erase.mp s.2).1])
              rw [hrest]; ring
            simp_rw [hterm, ← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : {s : Fin n // s ≠ t}) y => pA1 j y)]
            rw [Finset.prod_eq_one fun _ _ => (hpA1 j).2, one_mul]
          simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        rw [hEY, hEC]; ring
      simp_rw [hiid_j, ← Finset.mul_sum] at hmax_n
      have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg n)
      linarith
  refine ⟨htensor, ?_⟩
  have hconst : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = M_k (tensorChanK (noisyProdChan W) n) (fun j => 1 - b j) (fun _ => 1) 0 / (n : ℝ)} =
      {M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0} := by
    ext v; simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [htensor n hn, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    · rintro rfl
      refine ⟨1, le_refl 1, ?_⟩
      rw [htensor 1 (le_refl 1)]; norm_num
  dsimp [M_reg]; rw [hconst, csSup_singleton]

/-- **Theorem 9 (Part 2 — Near-Noisy-Product Non-Additivity Bound `near_noisy_product_nonadditivity_bound`):**
For ANY row-stochastic broadcast channel `T` within row TV distance `ε_j` of ANY noisy product channel
`noisyProdChan W`, under Marton-type weights (`β_j = 1`, `c_j = 1 - b_j`, `b_j ≥ 0`, `∑ b_j = 1`, `a = 0`):
`0 ≤ M_reg(T) - M_k(T) ≤ 2 * ∑ j, F_mod (kY j) (ε j)`! -/
theorem near_noisy_product_nonadditivity_bound {k : ℕ} {nA kY : Fin k → ℕ}
    (hnA : ∀ j : Fin k, 0 < nA j)
    (T : ∀ j : Fin k, Fin (Fintype.card (∀ l : Fin k, Fin (nA l))) → Fin (kY j) → ℝ)
    (hT : ∀ j, IsStoch (T j))
    (W : ∀ j : Fin k, Fin (nA j) → Fin (kY j) → ℝ) (hW : ∀ j, IsStoch (W j))
    (b : Fin k → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1)
    (ε : Fin k → ℝ) (hε : ∀ j x, tvDist (T j x) (noisyProdChan W j x) ≤ ε j) :
    0 ≤ M_reg T (fun j => 1 - b j) (fun _ => 1) - M_k T (fun j => 1 - b j) (fun _ => 1) 0 ∧
    M_reg T (fun j => 1 - b j) (fun _ => 1) - M_k T (fun j => 1 - b j) (fun _ => 1) 0 ≤
      2 * ∑ j : Fin k, F_mod (kY j) (ε j) := by
  have hm : 0 < Fintype.card (∀ l : Fin k, Fin (nA l)) :=
    Fintype.card_pos_iff.mpr ⟨fun l => ⟨0, hnA l⟩⟩
  have hbc : ∀ j, 1 - b j ≤ (1 : ℝ) := fun j => by linarith [hb_nn j]
  have hsw : ∀ j : Fin k, sharpWeight (1 - b j) 1 = 1 := fun j => by
    have hble1 : b j ≤ 1 := by
      have := Finset.single_le_sum (f := b) (fun l _ => hb_nn l) (Finset.mem_univ j)
      linarith
    exact sharpWeight_eq_beta (by linarith) (hbc j)
  have h1_le : M_k T (fun j => 1 - b j) (fun _ => 1) 0 ≤ M_reg T (fun j => 1 - b j) (fun _ => 1) := by
    have hbdd := M_reg_bddAbove hm T hT (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc
    have hmem := le_csSup hbdd ⟨1, le_refl 1, rfl⟩
    rw [M_k_tensorChanK_one hm T hT (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc] at hmem
    dsimp only [M_reg]
    simpa using hmem
  have hprod := (noisy_product_tensorizes hnA W hW b hb_nn hb_sum).2
  have hM1 := M_tv_continuity hm T (noisyProdChan W) hT (isStoch_noisyProdChan W hW)
    (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc 0 ε hε
  have hMreg := M_reg_tv_continuity hm T (noisyProdChan W) hT (isStoch_noisyProdChan W hW)
    (fun j => 1 - b j) (fun _ => 1) (fun _ => le_refl 1) hbc ε hε
  simp_rw [hsw, one_mul] at hM1 hMreg
  rw [abs_le] at hM1 hMreg
  exact ⟨by linarith, by linarith⟩

/-! ### 22. Exact Sharpness of `L_*` at Both Single-Letter and Regularized Levels (`continuity_modulus_sharp`) -/

/-- `d`-ary symmetric channel with error probability `ε`. -/
noncomputable def symChan (d : ℕ) (ε : ℝ) (a y : Fin d) : ℝ :=
  if y = a then 1 - ε else ε / ((d - 1 : ℕ) : ℝ)

/-- **Exact Sharpness of `L_*` (`continuity_modulus_sharp`):**
For any `k`, output alphabets `d j ≥ 2`, error rates `0 ≤ ε j ≤ 1 - 1 / d j`, and Marton-type
weights `b j ≥ 0, ∑ b j = 1`, comparing the symmetric noisy product channel `T` against the
noiseless product channel `T_hat` achieves **exact equality** in both `M_tv_continuity` and
`M_reg_tv_continuity`:
`|M_k T - M_k T_hat| = |M_reg T - M_reg T_hat| = ∑ j, F_mod (d j) (ε j) = L_*(T, T_hat)`. -/
theorem continuity_modulus_sharp {k : ℕ} (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j)
    (ε : Fin k → ℝ) (hε0 : ∀ j, 0 ≤ ε j) (hε1 : ∀ j, ε j ≤ 1 - (d j : ℝ)⁻¹)
    (b : Fin k → ℝ) (hb_nn : ∀ j, 0 ≤ b j) (hb_sum : ∑ j : Fin k, b j = 1) :
    let W : ∀ j : Fin k, Fin (d j) → Fin (d j) → ℝ := fun j => symChan (d j) (ε j)
    let W_hat : ∀ j : Fin k, Fin (d j) → Fin (d j) → ℝ := fun j => symChan (d j) 0
    (∀ j, IsStoch (noisyProdChan W j)) ∧
    (∀ j, IsStoch (noisyProdChan W_hat j)) ∧
    (∀ j x, tvDist (noisyProdChan W j x) (noisyProdChan W_hat j x) = ε j) ∧
    |M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 -
     M_k (noisyProdChan W_hat) (fun j => 1 - b j) (fun _ => 1) 0| =
      ∑ j : Fin k, sharpWeight (1 - b j) 1 * F_mod (d j) (ε j) ∧
    |M_reg (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) -
     M_reg (noisyProdChan W_hat) (fun j => 1 - b j) (fun _ => 1)| =
      ∑ j : Fin k, sharpWeight (1 - b j) 1 * F_mod (d j) (ε j) := by
  let W : ∀ j : Fin k, Fin (d j) → Fin (d j) → ℝ := fun j => symChan (d j) (ε j)
  let W_hat : ∀ j : Fin k, Fin (d j) → Fin (d j) → ℝ := fun j => symChan (d j) 0
  have hd_pos : ∀ j, 0 < d j := fun j => by have := hd j; omega
  have hd1_pos : ∀ j, (0 : ℝ) < ((d j - 1 : ℕ) : ℝ) := fun j => Nat.cast_pos.mpr (by have := hd j; omega)
  have hε_le1 : ∀ j, ε j ≤ 1 := fun j => by
    have : (0 : ℝ) < (d j : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hd_pos j))
    linarith [hε1 j]
  have hsym_stoch : ∀ (j : Fin k) (e : ℝ), 0 ≤ e → e ≤ 1 → IsStoch (symChan (d j) e) := fun j e he0 he1 => by
    refine ⟨fun a y => by dsimp [symChan]; split_ifs <;> [linarith; exact div_nonneg he0 (le_of_lt (hd1_pos j))], fun a => ?_⟩
    dsimp [symChan]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
    have hrest : ∑ y ∈ Finset.univ.erase a, (if y = a then 1 - e else e / ((d j - 1 : ℕ) : ℝ)) =
        ∑ _y ∈ Finset.univ.erase a, (e / ((d j - 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun y hy => if_neg (Finset.mem_erase.mp hy).1
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt (hd1_pos j))]
    ring
  have hW : ∀ j, IsStoch (W j) := fun j => hsym_stoch j (ε j) (hε0 j) (hε_le1 j)
  have hWhat : ∀ j, IsStoch (W_hat j) := fun j => hsym_stoch j 0 (le_refl 0) zero_le_one
  have htv : ∀ j x, tvDist (noisyProdChan W j x) (noisyProdChan W_hat j x) = ε j := fun j x => by
    set a := (Fintype.equivFin (∀ l : Fin k, Fin (d l))).symm x j
    dsimp [tvDist, noisyProdChan, W, W_hat, symChan]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl, if_pos rfl]
    have hrest : ∑ y ∈ Finset.univ.erase a, |(if y = a then 1 - ε j else ε j / ((d j - 1 : ℕ) : ℝ)) -
        (if y = a then (1 : ℝ) - 0 else 0 / ((d j - 1 : ℕ) : ℝ))| = ε j := by
      have h1 : ∀ y ∈ Finset.univ.erase a, |(if y = a then 1 - ε j else ε j / ((d j - 1 : ℕ) : ℝ)) -
          (if y = a then (1 : ℝ) - 0 else 0 / ((d j - 1 : ℕ) : ℝ))| = ε j / ((d j - 1 : ℕ) : ℝ) := fun y hy => by
        rw [if_neg (Finset.mem_erase.mp hy).1, if_neg (Finset.mem_erase.mp hy).1, zero_div, sub_zero,
          abs_of_nonneg (div_nonneg (hε0 j) (le_of_lt (hd1_pos j)))]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt (hd1_pos j))]
    rw [hrest, (by ring : 1 - ε j - (1 - 0) = -ε j), abs_neg, abs_of_nonneg (hε0 j)]; ring
  -- Exact row entropy of `symChan (d j) e` equals `F_mod (d j) e` for `0 ≤ e ≤ 1 - 1 / d j`!
  have hrow_ent : ∀ (j : Fin k) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1 - (d j : ℝ)⁻¹) (a : Fin (d j)),
      entN (symChan (d j) e a) = F_mod (d j) e := fun j e he0 he1 a => by
    have hd_not1 : ¬ d j ≤ 1 := by have := hd j; omega
    simp only [entN, symChan, F_mod, hd_not1, ↓reduceIte, he1, binEnt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
    have hrest : ∑ y ∈ Finset.univ.erase a, Real.negMulLog (if y = a then 1 - e else e / ((d j - 1 : ℕ) : ℝ)) =
        Real.negMulLog e + e * Real.log ((d j - 1 : ℕ) : ℝ) := by
      have h1 : ∀ y ∈ Finset.univ.erase a,
          Real.negMulLog (if y = a then 1 - e else e / ((d j - 1 : ℕ) : ℝ)) =
          Real.negMulLog (e / ((d j - 1 : ℕ) : ℝ)) := fun y hy => by rw [if_neg (Finset.mem_erase.mp hy).1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases he : e = 0
      · simp [he]
      · simp only [Real.negMulLog, Real.log_div he (ne_of_gt (hd1_pos j))]
        have hne : ((d j - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (hd1_pos j)
        field_simp [hne]; ring
    rw [hrest]; ring
  -- Exact value `M_k (noisyProdChan (fun j => symChan (d j) (e j))) = ∑ j, ((1 - b j) * log (d j) - F_mod (d j) (e j))`!
  have hM_exact : ∀ (e : Fin k → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1 - (d j : ℝ)⁻¹),
      M_k (noisyProdChan (fun j => symChan (d j) (e j))) (fun j => 1 - b j) (fun _ => 1) 0 =
        ∑ j : Fin k, ((1 - b j) * Real.log (d j : ℝ) - F_mod (d j) (e j)) := by
    intro e he0 he1
    let Ws := fun j => symChan (d j) (e j)
    have hWs : ∀ j, IsStoch (Ws j) := fun j => hsym_stoch j (e j) (he0 j) (by
      have : (0 : ℝ) < (d j : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hd_pos j))
      linarith [he1 j])
    have h1mb_nn : ∀ j : Fin k, 0 ≤ 1 - b j := fun j => by
      have := Finset.single_le_sum (f := b) (fun l _ => hb_nn l) (Finset.mem_univ j)
      linarith
    -- Uniform input `pUnif j a = 1 / d j` attains `∑ j, ((1 - b j) * log (d j) - F_mod (d j) (e j))`!
    let pUnif : ∀ j : Fin k, Fin (d j) → ℝ := fun j _ => 1 / (d j : ℝ)
    have hpUnif : ∀ j, IsPmf (pUnif j) := fun j =>
      ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), by
        have hne : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd_pos j))
        simp [pUnif, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne]⟩
    rcases (G_k_noisyProd_le_and_attain Ws hWs b).2 pUnif hpUnif with ⟨hqU_pmf, hqU_eq⟩
    have hU_val : G_k (noisyProdChan Ws) (fun j => 1 - b j) (fun _ => 1) 0
        (fun ux => if (Fintype.equivFin _).symm ux.2 = ux.1 then ∏ j, pUnif j (ux.1 j) else 0) =
        ∑ j : Fin k, ((1 - b j) * Real.log (d j : ℝ) - F_mod (d j) (e j)) := by
      rw [hqU_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmix_unif : (fun y : Fin (d j) => ∑ a : Fin (d j), pUnif j a * Ws j a y) = pUnif j := by
        ext y; simp only [pUnif, Ws, symChan]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), if_pos rfl]
        have hrest : ∑ a ∈ Finset.univ.erase y, 1 / (d j : ℝ) * (if y = a then 1 - e j else e j / ((d j - 1 : ℕ) : ℝ)) =
            1 / (d j : ℝ) * e j := by
          have h1 : ∀ a ∈ Finset.univ.erase y, 1 / (d j : ℝ) * (if y = a then 1 - e j else e j / ((d j - 1 : ℕ) : ℝ)) =
              1 / (d j : ℝ) * (e j / ((d j - 1 : ℕ) : ℝ)) := fun a ha => by
            rw [if_neg (Ne.symm (Finset.mem_erase.mp ha).1)]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm ((d j - 1 : ℕ) : ℝ),
            mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hd1_pos j))]
        rw [hrest]; ring
      have hE_unif : entN (pUnif j) = Real.log (d j : ℝ) := by
        simp only [entN, pUnif, Real.negMulLog, one_div, Real.log_inv, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hne : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hd_pos j))
        field_simp [hne]
      have havg : ∑ a : Fin (d j), pUnif j a * entN (Ws j a) = F_mod (d j) (e j) := by
        simp_rw [Ws, hrow_ent j (e j) (he0 j) (he1 j), ← Finset.sum_mul, (hpUnif j).2, one_mul]
      rw [hmix_unif, hE_unif, havg]
    have hmax : ∀ (kU : Fin k → ℕ)
        (q : ((∀ i : Fin k, Fin (kU i)) × Fin (Fintype.card (∀ l : Fin k, Fin (d l)))) → ℝ), IsPmf q →
        G_k (noisyProdChan Ws) (fun j => 1 - b j) (fun _ => 1) 0 q ≤
        G_k (noisyProdChan Ws) (fun j => 1 - b j) (fun _ => 1) 0
          (fun ux => if (Fintype.equivFin _).symm ux.2 = ux.1 then ∏ j, pUnif j (ux.1 j) else 0) := by
      intro kU q hq
      rw [hU_val]
      refine ((G_k_noisyProd_le_and_attain Ws hWs b).1 kU q hq).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      let eA := Fintype.equivFin (∀ l : Fin k, Fin (d l))
      let pAj : Fin (d j) → ℝ := fun a => ∑ x : (∀ l : Fin k, Fin (d l)), if x j = a then margXk q (eA x) else 0
      have hpAj : IsPmf pAj := ⟨fun a => Finset.sum_nonneg fun x _ => by
          split_ifs <;> [exact margXk_nonneg hq _; exact le_refl 0], by
        simp only [pAj]; rw [Finset.sum_comm]
        have h1 : ∀ x : (∀ l : Fin k, Fin (d l)), ∑ a : Fin (d j), (if x j = a then margXk q (eA x) else 0) = margXk q (eA x) := fun x => by
          rw [Finset.sum_eq_single (x j) (fun a _ hne => by simp [Ne.symm hne])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h1, Equiv.sum_comp eA (margXk q)]
        simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2⟩
      have hmix_pmf : IsPmf (fun y : Fin (d j) => ∑ a : Fin (d j), pAj a * Ws j a y) :=
        ⟨fun y => Finset.sum_nonneg fun a _ => mul_nonneg (hpAj.1 a) ((hWs j).1 a y), by
          rw [Finset.sum_comm]
          have h1 : ∀ a, ∑ y, pAj a * Ws j a y = pAj a := fun a => by rw [← Finset.mul_sum, (hWs j).2 a, mul_one]
          simp_rw [h1]; exact hpAj.2⟩
      have : Nonempty (Fin (d j)) := ⟨⟨0, hd_pos j⟩⟩
      have hle_log : entN (fun y : Fin (d j) => ∑ a : Fin (d j), pAj a * Ws j a y) ≤ Real.log (d j : ℝ) := by
        simpa [Fintype.card_fin] using entN_le_log_card _ hmix_pmf
      have havg : ∑ a : Fin (d j), pAj a * entN (Ws j a) = F_mod (d j) (e j) := by
        simp_rw [Ws, hrow_ent j (e j) (he0 j) (he1 j), ← Finset.sum_mul, hpAj.2, one_mul]
      dsimp only
      have hmul := mul_le_mul_of_nonneg_left hle_log (h1mb_nn j)
      linarith
    rw [M_k_eq_of_max (noisyProdChan Ws) _ _ _ hqU_pmf hmax, hU_val]
  have hF0 : ∀ j, F_mod (d j) 0 = 0 := fun j => by
    have hd_not1 : ¬ d j ≤ 1 := by have := hd j; omega
    have h0le : (0 : ℝ) ≤ 1 - (d j : ℝ)⁻¹ := (hε0 j).trans (hε1 j)
    simp [F_mod, hd_not1, h0le, binEnt]
  have hsw : ∀ j : Fin k, sharpWeight (1 - b j) 1 = 1 := fun j => by
    have hble1 : b j ≤ 1 := by
      have := Finset.single_le_sum (f := b) (fun l _ => hb_nn l) (Finset.mem_univ j)
      linarith
    exact sharpWeight_eq_beta (by linarith) (by linarith [hb_nn j])
  have hdiff : M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 -
      M_k (noisyProdChan W_hat) (fun j => 1 - b j) (fun _ => 1) 0 =
      -(∑ j : Fin k, F_mod (d j) (ε j)) := by
    rw [hM_exact ε hε0 hε1, hM_exact (fun _ => 0) (fun _ => le_refl 0) (fun j => (hε0 j).trans (hε1 j))]
    simp_rw [hF0, sub_zero, Finset.sum_sub_distrib]; ring
  have hsum_nn : 0 ≤ ∑ j : Fin k, F_mod (d j) (ε j) :=
    Finset.sum_nonneg fun j _ => F_mod_nonneg (d j) (hε0 j)
  have hM_abs : |M_k (noisyProdChan W) (fun j => 1 - b j) (fun _ => 1) 0 -
      M_k (noisyProdChan W_hat) (fun j => 1 - b j) (fun _ => 1) 0| =
      ∑ j : Fin k, sharpWeight (1 - b j) 1 * F_mod (d j) (ε j) := by
    rw [hdiff, abs_neg, abs_of_nonneg hsum_nn]
    refine Finset.sum_congr rfl fun j _ => by rw [hsw j, one_mul]
  have hreg1 := (noisy_product_tensorizes hd_pos W hW b hb_nn hb_sum).2
  have hreg2 := (noisy_product_tensorizes hd_pos W_hat hWhat b hb_nn hb_sum).2
  exact ⟨isStoch_noisyProdChan W hW, isStoch_noisyProdChan W_hat hWhat, htv, hM_abs, by rwa [hreg1, hreg2]⟩

/-! ### 23. Singleton Additive-Threshold Necessity (`additive_threshold_necessary_singleton`) -/

/-- **Singleton Necessity of the Additive Threshold (`additive_threshold_necessary_singleton`):**
For `k = 2`, `m ≥ 2`, `Y_0 = X` (noiseless, `r_0 = m`), `Y_1 = const` (`kY 1 = 1`),
`β = (1, 1)`, `c_0 = 1 - b_0` with `0 < b_0 < 1`, `c_1 = 1`, `a = 0`:
on the singleton subset `S = {0}` we have `∑_{i ∈ S} (β_i - c_i) = b_0 < 1` and
`r_0 - d_{0} = 1`, yet `M_2(T) = (1 - b_0) * log m > 0`, whereas **every** PMF with `|U_0| ≤ 1`
achieves `G_2(q) ≤ 0 < M_2(T)`! Thus the bound `∑_{i ∈ S} |U_i| ≤ ∑_{i ∈ S} r_i - d_S` strictly
fails when `∑_{i ∈ S} (β_i - c_i) < 1`. -/
theorem additive_threshold_necessary_singleton {m : ℕ} (hm : 2 ≤ m)
    (b0 : ℝ) (hb0 : 0 < b0) (hb1 : b0 < 1) :
    let kY : Fin 2 → ℕ := fun j => match j with | ⟨0, _⟩ => m | ⟨1, _⟩ => 1
    let T : ∀ j : Fin 2, Fin m → Fin (kY j) → ℝ :=
      fun j => match j with
        | ⟨0, _⟩ => fun x y => if x = y then 1 else 0
        | ⟨1, _⟩ => fun _ _ => 1
    let c : Fin 2 → ℝ := ![1 - b0, 1]
    let β : Fin 2 → ℝ := ![1, 1]
    (∀ j, IsStoch (T j)) ∧
    receiverRank (T 0) = m ∧
    commonObsDim T {0} = m - 1 ∧
    0 < (1 - b0) * Real.log (m : ℝ) ∧
    (1 - b0) * Real.log (m : ℝ) ≤ M_k T c β 0 ∧
    (∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin m) → ℝ),
      IsPmf q → kU 0 ≤ 1 → G_k T c β 0 q ≤ 0) := by
  let kY : Fin 2 → ℕ := fun j => match j with | ⟨0, _⟩ => m | ⟨1, _⟩ => 1
  let T : ∀ j : Fin 2, Fin m → Fin (kY j) → ℝ :=
    fun j => match j with
      | ⟨0, _⟩ => fun x y => if x = y then 1 else 0
      | ⟨1, _⟩ => fun _ _ => 1
  let c : Fin 2 → ℝ := ![1 - b0, 1]
  let β : Fin 2 → ℝ := ![1, 1]
  have hm_pos : 0 < m := by omega
  have hT : ∀ j, IsStoch (T j) := fun j => by
    fin_cases j
    · exact ⟨fun x y => by dsimp [T]; split_ifs <;> norm_num, fun x => by simp [T]⟩
    · exact ⟨fun _ _ => zero_le_one, fun _ => by simp [T]⟩
  -- `receiverRank (T 0) = m` (identity matrix has full rank `m`)
  have hr0 : receiverRank (T 0) = m := by
    have hker : LinearMap.ker (receiverMap (T 0)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      ext y
      have h0 : receiverMap (T 0) v y = 0 := congr_fun (LinearMap.mem_ker.mp hv) y
      simp only [receiverMap, LinearMap.coe_mk, AddHom.coe_mk, T] at h0
      rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h),
        if_pos rfl, mul_one] at h0
      exact h0
    have hrn := LinearMap.finrank_range_add_finrank_ker (receiverMap (T 0))
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  -- `commonObsDim T {0} = m - 1`
  have hd0 : commonObsDim T {0} = m - 1 := by
    have hinf : commonObsSubspace T {0} = obsSpace (T 0) := by simp [commonObsSubspace]
    have hsurj : obsSpace (T 0) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      -- Since `obsMap (T 0) : zeroSumSubspace m →ₗ[ℝ] (Fin m → ℝ)` is the subtype inclusion, extend `f` to `Fin m → ℝ`!
      have hex : ∃ g : (Fin m → ℝ) →ₗ[ℝ] ℝ, g.comp (obsMap (T 0)) = f := by
        have hinj : Function.Injective (obsMap (T 0)) := by
          intro a b hab
          apply Subtype.ext; ext y
          have h1 := congr_fun hab y
          simp only [obsMap, LinearMap.domRestrict_apply, receiverMap, LinearMap.coe_mk, AddHom.coe_mk, T] at h1
          rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h),
            Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h),
            if_pos rfl, mul_one, mul_one] at h1
          exact h1
        have hleft := LinearMap.exists_leftInverse_of_injective (obsMap (T 0)) (LinearMap.ker_eq_bot.mpr hinj)
        rcases hleft with ⟨L, hL⟩
        refine ⟨f.comp L, ?_⟩
        ext v
        have hLv : L ((obsMap (T 0)) v) = v := LinearMap.ext_iff.mp hL v
        simp [LinearMap.comp_apply, hLv]
      rcases hex with ⟨g, hg⟩
      exact ⟨g, hg⟩
    have hfin_z : Module.finrank ℝ (zeroSumSubspace m) = m - 1 := by
      have h1 := finrank_obsRange hm_pos (hT 0)
      rw [hr0] at h1
      have hinj : Function.Injective (obsMap (T 0)) := by
        intro a b hab
        apply Subtype.ext; ext y
        have h2 := congr_fun hab y
        simp only [obsMap, LinearMap.domRestrict_apply, receiverMap, LinearMap.coe_mk, AddHom.coe_mk, T] at h2
        rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h),
          Finset.sum_eq_single y (fun x _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ y) h),
          if_pos rfl, mul_one, mul_one] at h2
        exact h2
      have hker : LinearMap.ker (obsMap (T 0)) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hrn := LinearMap.finrank_range_add_finrank_ker (obsMap (T 0))
      rw [hker, finrank_bot, add_zero] at hrn
      have h1' : Module.finrank ℝ (LinearMap.range (obsMap (T 0))) + 1 = m := h1
      omega
    dsimp [commonObsDim]; rw [hinf, hsurj, finrank_top, Subspace.dual_finrank_eq, hfin_z]
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have hval_pos : 0 < (1 - b0) * Real.log (m : ℝ) := mul_pos (by linarith) hlog_pos
  -- Attainment of `(1 - b0) * log m` at uniform `U_0 = X, U_1 = 0`
  have hval_le_M : (1 - b0) * Real.log (m : ℝ) ≤ M_k T c β 0 := by
    let kU : Fin 2 → ℕ := fun i => match i with | ⟨0, _⟩ => m | ⟨1, _⟩ => 1
    let qU : ((∀ i : Fin 2, Fin (kU i)) × Fin m) → ℝ := fun ux =>
      if ux.1 0 = ux.2 then 1 / (m : ℝ) else 0
    have hqU : IsPmf qU := by
      refine ⟨fun ux => by dsimp [qU]; split_ifs <;> [exact div_nonneg zero_le_one (Nat.cast_nonneg _); exact le_refl 0], ?_⟩
      simp only [qU, Fintype.sum_prod_type]
      have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)),
          ∑ x : Fin m, (if u 0 = x then 1 / (m : ℝ) else 0) = 1 / (m : ℝ) := fun u => by
        rw [Finset.sum_eq_single (u 0) (fun x _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_two]
      simp only [kU, Fintype.card_fin, mul_one, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))
    have hmX : margXk qU = fun _ => 1 / (m : ℝ) := by
      ext x; simp only [margXk, qU]
      let u0 : ∀ i : Fin 2, Fin (kU i) := fun i => match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => 0
      rw [Finset.sum_eq_single u0 (fun u _ hne => by
        have h0 : u 0 ≠ x := fun h => hne (by
          funext i; fin_cases i
          · exact h
          · exact Subsingleton.elim _ _)
        simp [h0]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmUall : margUall qU = fun _ => 1 / (m : ℝ) := by
      ext u; simp only [margUall, qU]
      rw [Finset.sum_eq_single (u 0) (fun x _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmY0 : margYk T qU 0 = fun _ => 1 / (m : ℝ) := by
      ext y; simp only [margYk, hmX, T]
      rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ y) h), if_pos rfl, mul_one]
    have hmY1 : margYk T qU 1 = fun _ => 1 := by
      ext y; simp only [margYk, hmX, T, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))
    have hmUY0 : margUYk T qU 0 = fun uy => if uy.1 = uy.2 then 1 / (m : ℝ) else 0 := by
      ext ⟨u0, y⟩; simp only [margUYk, qU, T]
      let u_pt : ∀ i : Fin 2, Fin (kU i) := fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => 0
      rw [Finset.sum_eq_single u_pt (fun u _ hne => by
        have h0 : u 0 ≠ u0 := fun h => hne (by
          funext i; fin_cases i
          · exact h
          · exact Subsingleton.elim _ _)
        simp [h0]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      rw [Finset.sum_eq_single y (fun x _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ y) h), if_pos rfl, mul_one]
    have hmUY1 : margUYk T qU 1 = fun _ => 1 := by
      ext ⟨u1, y1⟩; simp only [margUYk, qU, T, mul_one]
      have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)),
          (if u 1 = u1 then ∑ x : Fin m, if u 0 = x then 1 / (m : ℝ) else 0 else 0) = 1 / (m : ℝ) := fun u => by
        rw [if_pos (Subsingleton.elim _ _), Finset.sum_eq_single (u 0) (fun x _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fin.prod_univ_two]
      simp only [kU, Fintype.card_fin, mul_one, nsmul_eq_mul]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hm_pos))
    have hE_unif : entN (fun _ : Fin m => 1 / (m : ℝ)) = Real.log (m : ℝ) := by
      simp only [entN, Real.negMulLog, one_div, Real.log_inv, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      field_simp [hne]
    have hE_Uall : entN (margUall qU) = Real.log (m : ℝ) := by
      rw [hmUall]
      simp only [entN, Real.negMulLog, one_div, Real.log_inv, Finset.sum_const, Finset.card_univ,
        Fintype.card_pi, Fin.prod_univ_two, kU, Fintype.card_fin, mul_one, nsmul_eq_mul]
      have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      field_simp [hne]
    have hE_UY0 : entN (margUYk T qU 0) = Real.log (m : ℝ) := by
      rw [hmUY0]; simp only [entN, Fintype.sum_prod_type]
      have h1 : ∀ u0 : Fin m, ∑ y : Fin m, Real.negMulLog (if u0 = y then 1 / (m : ℝ) else 0) =
          Real.negMulLog (1 / (m : ℝ)) := fun u0 => by
        rw [Finset.sum_eq_single u0 (fun y _ hne => by simp [Ne.symm hne])
          (fun h => absurd (Finset.mem_univ u0) h), if_pos rfl]
      exact (Finset.sum_congr rfl fun u0 _ => h1 u0).trans hE_unif
    have hE_Y1 : entN (margYk T qU 1) = 0 := by rw [hmY1]; simp [entN, kY]
    have hE_UY1 : entN (margUYk T qU 1) = 0 := by
      rw [hmUY1]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hG_qU : G_k T c β 0 qU = (1 - b0) * Real.log (m : ℝ) := by
      simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
      rw [hmY0, hE_unif, hE_Y1, hE_Uall, hE_UY0, hE_UY1]; ring
    have hbc : ∀ j, c j ≤ β j := fun j => by fin_cases j <;> (simp [c, β]; try linarith)
    have hβ1 : ∀ j, 1 ≤ β j := fun j => by fin_cases j <;> simp [β]
    rcases G_k_subset_cardinality_reduction hm_pos T hT c β hβ1 hbc 0 with ⟨kUm, _, qm, _, _, hqm, _, hmaxm⟩
    rw [M_k_eq_of_max T c β 0 hqm hmaxm, ← hG_qU]
    exact hmaxm kU qU hqU
  -- Upper bound `G_k T c β 0 q ≤ 0` whenever `kU 0 ≤ 1`!
  have hle0 : ∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin m) → ℝ),
      IsPmf q → kU 0 ≤ 1 → G_k T c β 0 q ≤ 0 := by
    intro kU q hq hk0
    have hk0_eq : kU 0 = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk0 with h0 | h1
      · exfalso
        have : IsEmpty (∀ i : Fin 2, Fin (kU i)) := ⟨fun u => Fin.elim0 (h0 ▸ u 0)⟩
        have := hq.2; simp at this
      · exact h1
    have hU0_uniq : ∀ u : (∀ i : Fin 2, Fin (kU i)), u 0 = ⟨0, by omega⟩ := fun u =>
      Fin.ext (by have := (u 0).2; omega)
    have hE_Y1 : entN (margYk T q 1) = 0 := by
      have hm1 : margYk T q 1 = fun _ => 1 := by
        ext y; simp only [margYk, margXk, T, mul_one]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
      rw [hm1]; simp [entN, kY]
    have hE_UY0 : entN (margUYk T q 0) = entN (margYk T q 0) := by
      simp only [entN, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (kU 0))
        (fun a _ hne => absurd (Fin.ext (by have := a.2; omega)) hne) (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      simp only [margUYk, margYk, margXk]
      have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)),
          (if u 0 = ⟨0, by omega⟩ then ∑ x : Fin m, q (u, x) * T 0 x y else 0) =
          ∑ x : Fin m, q (u, x) * T 0 x y := fun u => if_pos (hU0_uniq u)
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    have hE_Uall_eq : entN (margUall q) = entN (margUk q 1) := by
      let eU : (∀ i : Fin 2, Fin (kU i)) ≃ Fin (kU 1) :=
        { toFun := fun u => u 1
          invFun := fun u1 i => if h : i = 0 then h ▸ (⟨0, by omega⟩ : Fin (kU 0)) else (by
            have h1 : i = 1 := by fin_cases i <;> [exact absurd rfl h; rfl]
            exact h1 ▸ u1)
          left_inv := fun u => by
            funext i; fin_cases i
            · simpa using (hU0_uniq u).symm
            · have hne : (1 : Fin 2) ≠ 0 := by decide
              simp [hne]
          right_inv := fun _ => by
            have hne : (1 : Fin 2) ≠ 0 := by decide
            simp [hne] }
      simp only [entN]; rw [← Equiv.sum_comp eU.symm]
      refine Finset.sum_congr rfl fun u1 _ => congrArg Real.negMulLog ?_
      simp only [margUk]
      rw [Finset.sum_eq_single (eU.symm u1) (fun u _ hne => by
        have : u 1 ≠ u1 := fun h => hne (by
          funext i; fin_cases i
          · exact hU0_uniq u
          · exact h)
        simp [this]) (fun h => absurd (Finset.mem_univ _) h), if_pos (by rfl : eU.symm u1 1 = u1)]
    have hE_U1_le : entN (margUk q 1) ≤ entN (margUYk T q 1) := by
      have hle := entN_marg_fst_le (margUYk T q 1) (margUYk_nonneg hT hq 1)
      have hm1 : (fun u1 => ∑ y : Fin (kY 1), margUYk T q 1 (u1, y)) = margUk q 1 := by
        ext u1; simp only [margUYk, margUk, margUall]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by
          split_ifs
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hT 1).2 x, mul_one]
          · simp
      rwa [hm1] at hle
    have hY0_nn : 0 ≤ entN (margYk T q 0) := entN_nonneg _ ⟨margYk_nonneg hT hq 0, by
      simp only [margYk]; rw [Finset.sum_comm]
      have h1 : ∀ x, ∑ y, margXk q x * T 0 x y = margXk q x := fun x => by rw [← Finset.mul_sum, (hT 0).2 x, mul_one]
      simp_rw [h1]; simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2⟩
    simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    rw [hE_Y1, hE_UY0, hE_Uall_eq]
    have hbY : 0 ≤ b0 * entN (margYk T q 0) := mul_nonneg (le_of_lt hb0) hY0_nn
    linarith
  exact ⟨hT, hr0, hd0, hval_pos, hval_le_M, hle0⟩

/-! ### 24. Factor-2 Sharpness of the Surrogate Optimizer Guarantee (`surrogate_factor_two_sharp`) -/

/-- **Factor-2 Sharpness of `surrogate_optimizer_guarantee` (`surrogate_factor_two_sharp`):**
For `0 < ε ≤ 1/2`, on binary input `{0, 1}` with receiver 1 alternating between noiseless and
`[1 - ε, ε]` (`T̂₁ = [[1, 0], [1 - ε, ε]]`, `T₁ = [[1 - ε, ε], [1, 0]]`), receiver 2 constant
(`d₂ = 1`), weights `β = (1, 1)`, `c = (0, 1)`, and shaping `a = (0, binEnt ε)`:
1. `T` and `T̂` are row-stochastic with row TV distances `(ε, 0)`;
2. The point-mass PMF `q̂` concentrated on `X = 0` is a global maximizer of `G_k T̂ c β a`;
3. `M_k T c β a - G_k T c β a q̂ = 2 * binEnt ε = 2 * ∑ j, sharpWeight (c j) (β j) * F_mod (kY j) (ε_vec j)`.
Hence the factor `2` in `surrogate_optimizer_guarantee` cannot be uniformly improved! -/
theorem surrogate_factor_two_sharp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let kY : Fin 2 → ℕ := fun j => match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
    let T_hat : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ := fun j => match j with
      | ⟨0, _⟩ => fun x y => if x = 0 then (if y = 0 then 1 else 0) else (if y = 0 then 1 - ε else ε)
      | ⟨1, _⟩ => fun _ _ => 1
    let T : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ := fun j => match j with
      | ⟨0, _⟩ => fun x y => if x = 0 then (if y = 0 then 1 - ε else ε) else (if y = 0 then 1 else 0)
      | ⟨1, _⟩ => fun _ _ => 1
    let c : Fin 2 → ℝ := ![0, 1]
    let β : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := ![0, binEnt ε]
    let ε_vec : Fin 2 → ℝ := ![ε, 0]
    let kU_hat : Fin 2 → ℕ := fun _ => 1
    let q_hat : ((∀ i : Fin 2, Fin (kU_hat i)) × Fin 2) → ℝ := fun ux => if ux.2 = 0 then 1 else 0
    (∀ j, IsStoch (T j)) ∧
    (∀ j, IsStoch (T_hat j)) ∧
    (∀ j x, tvDist (T j x) (T_hat j x) = ε_vec j) ∧
    IsPmf q_hat ∧
    (∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → G_k T_hat c β a q ≤ G_k T_hat c β a q_hat) ∧
    M_k T c β a - G_k T c β a q_hat =
      2 * ∑ j : Fin 2, sharpWeight (c j) (β j) * F_mod (kY j) (ε_vec j) := by
  let kY : Fin 2 → ℕ := fun j => match j with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
  let T_hat : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ := fun j => match j with
    | ⟨0, _⟩ => fun x y => if x = 0 then (if y = 0 then 1 else 0) else (if y = 0 then 1 - ε else ε)
    | ⟨1, _⟩ => fun _ _ => 1
  let T : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ := fun j => match j with
    | ⟨0, _⟩ => fun x y => if x = 0 then (if y = 0 then 1 - ε else ε) else (if y = 0 then 1 else 0)
    | ⟨1, _⟩ => fun _ _ => 1
  let c : Fin 2 → ℝ := ![0, 1]
  let β : Fin 2 → ℝ := ![1, 1]
  let a : Fin 2 → ℝ := ![0, binEnt ε]
  let ε_vec : Fin 2 → ℝ := ![ε, 0]
  let kU_hat : Fin 2 → ℕ := fun _ => 1
  let q_hat : ((∀ i : Fin 2, Fin (kU_hat i)) × Fin 2) → ℝ := fun ux => if ux.2 = 0 then 1 else 0
  have hT : ∀ j, IsStoch (T j) := fun j => by
    fin_cases j
    · refine ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [T] <;> linarith, fun x => ?_⟩
      change ∑ y : Fin 2, T 0 x y = 1
      fin_cases x <;> (rw [Fin.sum_univ_two]; simp [T])
    · exact ⟨fun _ _ => zero_le_one, fun _ => by simp [T]⟩
  have hThat : ∀ j, IsStoch (T_hat j) := fun j => by
    fin_cases j
    · refine ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [T_hat] <;> linarith, fun x => ?_⟩
      change ∑ y : Fin 2, T_hat 0 x y = 1
      fin_cases x <;> (rw [Fin.sum_univ_two]; simp [T_hat])
    · exact ⟨fun _ _ => zero_le_one, fun _ => by simp [T_hat]⟩
  have htv : ∀ j x, tvDist (T j x) (T_hat j x) = ε_vec j := fun j x => by
    fin_cases j
    · change (1 / 2 : ℝ) * ∑ y : Fin 2, |T 0 x y - T_hat 0 x y| = ε
      fin_cases x
      · rw [Fin.sum_univ_two]; simp [T, T_hat]; rw [abs_of_pos hε0]; ring
      · rw [Fin.sum_univ_two]; simp [T, T_hat]; rw [abs_of_pos hε0]; ring
    · simp [tvDist, T, T_hat, ε_vec]
  -- General upper bound for any channel `S` with `S 1 = const 1`:
  -- `G_k S ![0, 1] ![1, 1] a q ≤ ∑ x, margXk q x * (a x - entN (S 0 x))`
  have hG_upper : ∀ (S : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ) (hS : ∀ j, IsStoch (S j))
      (hS1 : ∀ x y, S 1 x y = 1) (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → G_k S c β a q ≤ ∑ x : Fin 2, margXk q x * (a x - entN (S 0 x)) := by
    intro S hS hS1 kU q hq
    have hmUall : IsPmf (margUall q) := ⟨margUall_nonneg hq, by simpa [margUall, Fintype.sum_prod_type] using hq.2⟩
    have hU_sub : entN (margUall q) ≤ entN (margUk q 0) + entN (margUk q 1) := by
      have h := entN_pi_le_sum (margUall q) hmUall
      rw [Fin.sum_univ_two] at h; exact h
    have hE_Y1 : entN (margYk S q 1) = 0 := by
      have hm1 : margYk S q 1 = fun _ => 1 := by
        ext y; simp only [margYk, margXk, hS1, mul_one]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
      rw [hm1]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hE_UY1 : entN (margUYk S q 1) = entN (margUk q 1) := by
      simp only [entN, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Finset.sum_eq_single (0 : Fin (kY 1)) (fun y _ hne => absurd (Subsingleton.elim y 0) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      congr 1; simp only [margUYk, margUk, margUall, hS1, mul_one]
    let pUX : Fin (kU 0) × Fin 2 → ℝ := fun ux =>
      ∑ u : (∀ i : Fin 2, Fin (kU i)), if u 0 = ux.1 then q (u, ux.2) else 0
    have hpUX : IsPmf pUX := ⟨fun ux => Finset.sum_nonneg fun u _ => by split_ifs <;> [exact hq.1 _; exact le_refl 0], by
      simp only [pUX, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      have h1 : ∀ x : Fin 2, ∑ u0 : Fin (kU 0), ∑ u, (if u 0 = u0 then q (u, x) else 0) = ∑ u, q (u, x) := fun x => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_eq_single (u 0) (fun u0 _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2⟩
    have hdp := condEnt_UY_ge_avg_channel_ent pUX hpUX (S 0) (hS 0)
    have hmX_eq : ∀ x : Fin 2, ∑ u0 : Fin (kU 0), pUX (u0, x) = margXk q x := fun x => by
      simp only [pUX, margXk]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.sum_eq_single (u 0) (fun u0 _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmU0_eq : (fun u0 : Fin (kU 0) => ∑ x : Fin 2, pUX (u0, x)) = margUk q 0 := by
      ext u0; simp only [pUX, margUk, margUall]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hmUY0_eq : (fun uy : Fin (kU 0) × Fin (kY 0) => ∑ x : Fin 2, pUX (uy.1, x) * S 0 x uy.2) = margUYk S q 0 := by
      ext ⟨u0, y⟩; simp only [pUX, margUYk]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    simp_rw [hmX_eq] at hdp; rw [hmU0_eq, hmUY0_eq] at hdp
    rw [Fin.sum_univ_two] at hdp
    simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
    rw [hE_Y1, hE_UY1]
    simp only [mul_sub]
    linarith
  -- Point-mass evaluation helper: for `q_pt x0 (u, x) = if x = x0 then 1 else 0` on `kU = ![1, 1]`,
  -- `G_k S c β a (q_pt x0) = a x0 - entN (S 0 x0)`
  have hG_pt : ∀ (S : ∀ j : Fin 2, Fin 2 → Fin (kY j) → ℝ) (hS : ∀ j, IsStoch (S j))
      (hS1 : ∀ x y, S 1 x y = 1) (x0 : Fin 2),
      let q_pt : ((∀ i : Fin 2, Fin (kU_hat i)) × Fin 2) → ℝ := fun ux => if ux.2 = x0 then 1 else 0
      IsPmf q_pt ∧ G_k S c β a q_pt = a x0 - entN (S 0 x0) := by
    intro S hS hS1 x0
    let q_pt : ((∀ i : Fin 2, Fin (kU_hat i)) × Fin 2) → ℝ := fun ux => if ux.2 = x0 then 1 else 0
    have hcard_u : Fintype.card (∀ i : Fin 2, Fin (kU_hat i)) = 1 := by
      rw [Fintype.card_pi, Fin.prod_univ_two]; simp [kU_hat]
    have hq_pt : IsPmf q_pt := ⟨fun ux => by dsimp [q_pt]; split_ifs <;> norm_num, by
      simp only [q_pt, Fintype.sum_prod_type]
      change (∑ _u : (∀ i : Fin 2, Fin (kU_hat i)), ∑ x : Fin 2, if x = x0 then (1 : ℝ) else 0) = 1
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, hcard_u]; norm_num⟩
    have hmX : ∀ x : Fin 2, margXk q_pt x = if x = x0 then 1 else 0 := fun x => by
      change (∑ _u : (∀ i : Fin 2, Fin (kU_hat i)), (if x = x0 then (1 : ℝ) else 0)) = _
      rw [Finset.sum_const, Finset.card_univ, hcard_u, one_smul]
    have hE_Uall : entN (margUall q_pt) = 0 := by
      have hm : margUall q_pt = fun _ => 1 := by ext u; simp [margUall, q_pt]
      rw [hm]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hE_Y1 : entN (margYk S q_pt 1) = 0 := by
      have hm : margYk S q_pt 1 = fun _ => 1 := by ext y; simp [margYk, hmX, hS1]
      rw [hm]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hE_UY1 : entN (margUYk S q_pt 1) = 0 := by
      have hm : margUYk S q_pt 1 = fun _ => 1 := by
        ext ⟨u1, y1⟩; simp only [margUYk, q_pt, hS1, mul_one]
        rw [Finset.sum_eq_single (fun _ => 0) (fun u _ hne => absurd (Subsingleton.elim u _) hne)
          (fun h => absurd (Finset.mem_univ _) h), if_pos (Subsingleton.elim _ _)]; simp
      rw [hm]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hE_UY0 : entN (margUYk S q_pt 0) = entN (S 0 x0) := by
      simp only [entN, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin (kU_hat 0)) (fun u _ hne => absurd (Subsingleton.elim u 0) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      simp only [margUYk, q_pt]
      rw [Finset.sum_eq_single (fun _ => 0) (fun u _ hne => absurd (Subsingleton.elim u _) hne)
        (fun h => absurd (Finset.mem_univ _) h), if_pos (Subsingleton.elim _ _)]
      simp
    refine ⟨hq_pt, ?_⟩
    simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
    rw [hE_Y1, hE_Uall, hE_UY0, hE_UY1]
    have hlin : ∑ x : Fin 2, margXk q_pt x * a x = a x0 := by
      simp_rw [hmX]; simp
    simp only [Fin.sum_univ_two] at hlin ⊢
    linarith
  -- Compute row entropies of `T 0` and `T_hat 0`
  have hE_T0_0 : entN (T 0 0) = binEnt ε := by
    change ∑ y : Fin 2, Real.negMulLog (T 0 0 y) = binEnt ε
    rw [Fin.sum_univ_two]; simp [T, binEnt]; ring
  have hE_T0_1 : entN (T 0 1) = 0 := by
    change ∑ y : Fin 2, Real.negMulLog (T 0 1 y) = 0
    rw [Fin.sum_univ_two]; simp [T]
  have hE_That0_0 : entN (T_hat 0 0) = 0 := by
    change ∑ y : Fin 2, Real.negMulLog (T_hat 0 0 y) = 0
    rw [Fin.sum_univ_two]; simp [T_hat]
  have hE_That0_1 : entN (T_hat 0 1) = binEnt ε := by
    change ∑ y : Fin 2, Real.negMulLog (T_hat 0 1 y) = binEnt ε
    rw [Fin.sum_univ_two]; simp [T_hat, binEnt]; ring
  have hbin_nn : 0 ≤ binEnt ε := add_nonneg (Real.negMulLog_nonneg (le_of_lt hε0) (by linarith))
    (Real.negMulLog_nonneg (by linarith) (by linarith))
  -- Global optimality of `q_hat` on `T_hat` (value `0`)
  rcases hG_pt T_hat hThat (fun _ _ => rfl) 0 with ⟨hq_hat_pmf, hG_That_qhat⟩
  rw [hE_That0_0] at hG_That_qhat
  simp only [a, Matrix.cons_val_zero, sub_self] at hG_That_qhat
  have hmax_hat : ∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → G_k T_hat c β a q ≤ G_k T_hat c β a q_hat := by
    intro kU q hq
    rw [hG_That_qhat]
    have hle := hG_upper T_hat hThat (fun _ _ => rfl) kU q hq
    simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, hE_That0_0, hE_That0_1] at hle
    linarith
  -- Value of `q_hat` on `T` is `-binEnt ε`, and `M_k T c β a = binEnt ε` (attained at `x0 = 1`)
  rcases hG_pt T hT (fun _ _ => rfl) 0 with ⟨_, hG_T_qhat⟩
  rw [hE_T0_0] at hG_T_qhat
  simp only [a, Matrix.cons_val_zero, zero_sub] at hG_T_qhat
  rcases hG_pt T hT (fun _ _ => rfl) 1 with ⟨hq_star_pmf, hG_T_qstar⟩
  rw [hE_T0_1] at hG_T_qstar
  simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at hG_T_qstar
  have hmax_T : ∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → G_k T c β a q ≤ G_k T c β a (fun ux : ((∀ i : Fin 2, Fin (kU_hat i)) × Fin 2) => if ux.2 = 1 then 1 else 0) := by
    intro kU q hq
    rw [hG_T_qstar]
    have hle := hG_upper T hT (fun _ _ => rfl) kU q hq
    simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, hE_T0_0, hE_T0_1] at hle
    have hp0 : 0 ≤ margXk q 0 := margXk_nonneg hq 0
    have hp1 : margXk q 1 ≤ 1 := by
      have hsum : margXk q 0 + margXk q 1 = 1 := by
        have : ∑ x : Fin 2, margXk q x = 1 := by simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2
        simpa [Fin.sum_univ_two] using this
      linarith
    have h1 : margXk q 0 * (0 - binEnt ε) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith)
    have h2 : margXk q 1 * (binEnt ε - 0) ≤ binEnt ε := by nlinarith
    linarith
  have hM_T : M_k T c β a = binEnt ε := by
    rw [M_k_eq_of_max T c β a hq_star_pmf hmax_T, hG_T_qstar]
  -- Compute `L_*(T, T_hat) = binEnt ε`
  have hL_eq : ∑ j : Fin 2, sharpWeight (c j) (β j) * F_mod (kY j) (ε_vec j) = binEnt ε := by
    rw [Fin.sum_univ_two]
    simp only [c, β, kY, ε_vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsw0 : sharpWeight 0 1 = 1 := sharpWeight_eq_beta (le_refl 0) zero_le_one
    have hsw1 : sharpWeight 1 1 = 1 := sharpWeight_eq_beta zero_le_one (le_refl 1)
    have hF0 : F_mod 2 ε = binEnt ε := by
      have hle : ε ≤ 1 - (2 : ℝ)⁻¹ := by norm_num; linarith
      simp [F_mod, hle]
    have hF1 : F_mod 1 0 = 0 := by simp [F_mod]
    rw [hsw0, hsw1, hF0, hF1]; ring
  exact ⟨hT, hThat, htv, hq_hat_pmf, hmax_hat, by rw [hM_T, hG_T_qhat, hL_eq]; ring⟩

/-! ### 25. Sharpness of Common-Observable Correction `d_S > 0` on Strictly Positive Noisy Channels (`common_obs_noisy_sharp`) -/

/-- Strict monotonicity of binary entropy `binEnt` on `(0, 1/2)`. -/
lemma binEnt_strictMono_Ioo {p₁ p₂ : ℝ} (hp1 : 0 < p₁) (hp12 : p₁ < p₂) (hp2 : p₂ < 1 / 2) :
    binEnt p₁ < binEnt p₂ := by
  -- Write `p₂ = (1 - t) * p₁ + t * (1/2)` with `t ∈ (0, 1)` and apply strict concavity of `negMulLog`!
  have hdenom : 0 < 1 / 2 - p₁ := by linarith
  let t : ℝ := (p₂ - p₁) / (1 / 2 - p₁)
  have ht0 : 0 < t := div_pos (by linarith) hdenom
  have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
  have hconv : (1 - t) * p₁ + t * (1 / 2) = p₂ := by
    have h1 : (1 - t) * p₁ + t * (1 / 2) = p₁ + t * (1 / 2 - p₁) := by ring
    rw [h1]; dsimp [t]; rw [div_mul_cancel₀ _ (ne_of_gt hdenom)]; ring
  have hconv1 : (1 - t) * (1 - p₁) + t * (1 - 1 / 2) = 1 - p₂ := by linarith
  -- Compare `binEnt p₁` vs `binEnt (1/2) = log 2` using `log u ≤ u - 1` (strictly for `u ≠ 1`)
  have hlt_half : binEnt p₁ < binEnt (1 / 2) := by
    have h1 : Real.log (1 / (2 * p₁)) < 1 / (2 * p₁) - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        intro heq
        have hne : 2 * p₁ ≠ 0 := by positivity
        rw [div_eq_one_iff_eq hne] at heq; linarith)
    have h2 : Real.log (1 / (2 * (1 - p₁))) < 1 / (2 * (1 - p₁)) - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos zero_lt_one (by linarith)) (by
        intro heq
        have hne : 2 * (1 - p₁) ≠ 0 := by linarith
        rw [div_eq_one_iff_eq hne] at heq; linarith)
    have hm1 := mul_lt_mul_of_pos_left h1 hp1
    have hm2 := mul_lt_mul_of_pos_left h2 (show 0 < 1 - p₁ by linarith)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul two_ne_zero (ne_of_gt hp1)] at hm1
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub,
      Real.log_mul two_ne_zero (ne_of_gt (show 0 < 1 - p₁ by linarith))] at hm2
    have hs1 : p₁ * (1 / (2 * p₁) - 1) = 1 / 2 - p₁ := by
      have hne : p₁ ≠ 0 := ne_of_gt hp1; field_simp
    have hs2 : (1 - p₁) * (1 / (2 * (1 - p₁)) - 1) = 1 / 2 - (1 - p₁) := by
      have hne : 1 - p₁ ≠ 0 := by linarith
      field_simp
    rw [hs1] at hm1; rw [hs2] at hm2
    have hhalf : binEnt (1 / 2) = Real.log 2 := by
      simp only [binEnt, Real.negMulLog]
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]; ring
    rw [hhalf]; simp only [binEnt, Real.negMulLog]; linarith
  have hc1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (le_of_lt hp1))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 1 - t) (le_of_lt ht0) (by ring : (1 - t) + t = 1)
  have hc2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 - p₁))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)) (by linarith : 0 ≤ 1 - t) (le_of_lt ht0) (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, hconv, hconv1] at hc1 hc2
  dsimp [binEnt] at *
  nlinarith

/-- **Sharpness of `d_S > 0` on Strictly Positive Noisy Channels (`common_obs_noisy_sharp`):**
On binary input `X` with two strictly positive BSCs `BSC(p₁)` and `BSC(p₂)` (`0 < p₁ < p₂ < 1/2`),
and positive Marton weights `b₁, b₂ > 0` (`b₁ + b₂ = 1`, `c_j = 1 - b_j`, `β_j = 1`, `a = 0`):
1. Every transition entry is strictly positive (no nonconstant channel-wide Gács–Körner component);
2. `r_Y = r_Z = 2` and `d_{Y,Z} = 1`, so Theorem 3 yields `|U| + |V| ≤ 2 + 2 - 1 = 3 < 4`;
3. `M_2(T) ≥ -binEnt p₁` (attained at `|U| = 2, |V| = 1`), whereas **every** PMF with `|U| + |V| ≤ 2`
   achieves `G_2(q) < -binEnt p₁ ≤ M_2(T)`. Hence `|U| + |V| = 3` is strictly required! -/
theorem common_obs_noisy_sharp {p₁ p₂ b₁ b₂ : ℝ}
    (hp1 : 0 < p₁) (hp12 : p₁ < p₂) (hp2 : p₂ < 1 / 2)
    (hb1 : 0 < b₁) (hb2 : 0 < b₂) (hbsum : b₁ + b₂ = 1) :
    let T : Fin 2 → Fin 2 → Fin 2 → ℝ := fun j => match j with
      | ⟨0, _⟩ => symChan 2 p₁
      | ⟨1, _⟩ => symChan 2 p₂
    let c : Fin 2 → ℝ := ![1 - b₁, 1 - b₂]
    let β : Fin 2 → ℝ := ![1, 1]
    (∀ j, IsStoch (T j)) ∧
    (∀ j x y, 0 < T j x y) ∧
    receiverRank (T 0) = 2 ∧
    receiverRank (T 1) = 2 ∧
    commonObsDim T Finset.univ = 1 ∧
    -binEnt p₁ ≤ M_k T c β 0 ∧
    (∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → kU 0 + kU 1 ≤ 2 → G_k T c β 0 q < -binEnt p₁) := by
  let T : ∀ j : Fin 2, Fin 2 → Fin 2 → ℝ := fun j => match j with
    | ⟨0, _⟩ => symChan 2 p₁
    | ⟨1, _⟩ => symChan 2 p₂
  let c : Fin 2 → ℝ := ![1 - b₁, 1 - b₂]
  let β : Fin 2 → ℝ := ![1, 1]
  have hsym2 : ∀ (p : ℝ), 0 < p → p < 1 / 2 →
      IsStoch (symChan 2 p) ∧ (∀ x y : Fin 2, 0 < symChan 2 p x y) ∧
      receiverRank (symChan 2 p) = 2 ∧ obsSpace (symChan 2 p) = ⊤ := by
    intro p hp0 hp12'
    have hst : IsStoch (symChan 2 p) :=
      ⟨fun x y => by fin_cases x <;> fin_cases y <;> simp [symChan] <;> linarith,
       fun x => by fin_cases x <;> (rw [Fin.sum_univ_two]; simp [symChan])⟩
    have hpos : ∀ x y : Fin 2, 0 < symChan 2 p x y := fun x y => by
      fin_cases x <;> fin_cases y <;> simp [symChan] <;> linarith
    have hinj : Function.Injective (receiverMap (symChan 2 p)) := by
      intro u v huv
      have h0 := congr_fun huv 0
      have h1 := congr_fun huv 1
      simp [receiverMap, Fin.sum_univ_two, symChan] at h0 h1
      have hsum : (u 0 - v 0) + (u 1 - v 1) = 0 := by linarith
      have hdiff : (1 - 2 * p) * ((u 0 - v 0) - (u 1 - v 1)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · ext x; fin_cases x <;> dsimp <;> linarith
    have hker : LinearMap.ker (receiverMap (symChan 2 p)) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hrk : receiverRank (symChan 2 p) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (receiverMap (symChan 2 p))
      rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    have hobs : obsSpace (symChan 2 p) = ⊤ := by
      rw [eq_top_iff]; intro f _
      have hinj_obs : Function.Injective (obsMap (symChan 2 p)) := fun a b hab =>
        Subtype.ext (hinj hab)
      rcases LinearMap.exists_leftInverse_of_injective (obsMap (symChan 2 p))
        (LinearMap.ker_eq_bot.mpr hinj_obs) with ⟨L, hL⟩
      refine ⟨f.comp L, ?_⟩
      ext v; have hLv : L ((obsMap (symChan 2 p)) v) = v := LinearMap.ext_iff.mp hL v
      simp [LinearMap.comp_apply, hLv]
    exact ⟨hst, hpos, hrk, hobs⟩
  rcases hsym2 p₁ hp1 (hp12.trans hp2) with ⟨hT0, hpos0, hr0, hobs0⟩
  rcases hsym2 p₂ (hp1.trans hp12) hp2 with ⟨hT1, hpos1, hr1, hobs1⟩
  have hT : ∀ j, IsStoch (T j) := fun j => by fin_cases j <;> [exact hT0; exact hT1]
  have hpos : ∀ j x y, 0 < T j x y := fun j x y => by fin_cases j <;> [exact hpos0 x y; exact hpos1 x y]
  have hd : commonObsDim T Finset.univ = 1 := by
    have htop : commonObsSubspace T Finset.univ = ⊤ := by
      rw [eq_top_iff]; intro f _
      simp only [commonObsSubspace, Submodule.mem_iInf]
      intro j _; fin_cases j
      · rw [hobs0]; trivial
      · rw [hobs1]; trivial
    have hfin_z : Module.finrank ℝ (zeroSumSubspace 2) = 1 := by
      have h1 := finrank_obsRange (show 0 < 2 by omega) hT0
      rw [hr0] at h1
      have hinj_obs : Function.Injective (obsMap (T 0)) := by
        intro a b hab
        have hker : LinearMap.ker (receiverMap (T 0)) = ⊥ := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (receiverMap (T 0))
          rw [show Module.finrank ℝ (LinearMap.range (receiverMap (T 0))) = 2 from hr0,
            Module.finrank_fin_fun] at hrn
          exact Submodule.finrank_eq_zero.mp (by omega)
        exact Subtype.ext (LinearMap.ker_eq_bot.mp hker hab)
      have hrn := LinearMap.finrank_range_add_finrank_ker (obsMap (T 0))
      rw [LinearMap.ker_eq_bot.mpr hinj_obs, finrank_bot, add_zero] at hrn
      have h1' : Module.finrank ℝ (LinearMap.range (obsMap (T 0))) + 1 = 2 := h1
      omega
    dsimp [commonObsDim]; rw [htop, finrank_top, Subspace.dual_finrank_eq, hfin_z]
  -- Row entropy of `symChan 2 p` is `binEnt p`
  have hrow_ent : ∀ (p : ℝ) (x : Fin 2), entN (symChan 2 p x) = binEnt p := fun p x => by
    fin_cases x
    · simp [entN, symChan, binEnt, Fin.sum_univ_two]; ring
    · simp [entN, symChan, binEnt, Fin.sum_univ_two]
  -- Attainment of `-binEnt p₁` at `kU = ![2, 1]` with uniform `U₀ = X, U₁ = 0`
  have hval_le_M : -binEnt p₁ ≤ M_k T c β 0 := by
    let kU : Fin 2 → ℕ := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1
    let qU : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ := fun ux => if ux.1 0 = ux.2 then 1 / 2 else 0
    have hcard_u : Fintype.card (∀ i : Fin 2, Fin (kU i)) = 2 := by
      rw [Fintype.card_pi, Fin.prod_univ_two]; simp [kU]
    have hqU : IsPmf qU := ⟨fun ux => by dsimp [qU]; split_ifs <;> norm_num, by
      simp only [qU, Fintype.sum_prod_type]
      have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)), ∑ x : Fin 2, (if u 0 = x then (1 / 2 : ℝ) else 0) = 1 / 2 := fun u => by
        rw [Finset.sum_eq_single (u 0) (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, hcard_u]; norm_num⟩
    have hmX : margXk qU = fun _ => 1 / 2 := by
      ext x; simp only [margXk, qU]
      let u0 : ∀ i : Fin 2, Fin (kU i) := fun i => match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => 0
      rw [Finset.sum_eq_single u0 (fun u _ hne => by
        have h0 : u 0 ≠ x := fun h => hne (by funext i; fin_cases i <;> [exact h; exact Subsingleton.elim _ _])
        simp [h0]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmUall : margUall qU = fun _ => 1 / 2 := by
      ext u; simp only [margUall, qU]
      rw [Finset.sum_eq_single (u 0) (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    have hmY_unif : ∀ j : Fin 2, margYk T qU j = fun _ => 1 / 2 := fun j => by
      ext y; simp only [margYk, hmX, Fin.sum_univ_two]
      fin_cases j <;> fin_cases y <;> (simp [T, symChan]; ring)
    have hE_unif2 : entN (fun _ : Fin 2 => (1 / 2 : ℝ)) = Real.log 2 := by
      simp only [entN, Real.negMulLog, Fin.sum_univ_two, one_div, Real.log_inv]; ring
    have hE_Uall : entN (margUall qU) = Real.log 2 := by
      rw [hmUall]; simp only [entN, Finset.sum_const, Finset.card_univ, hcard_u, nsmul_eq_mul,
        Real.negMulLog, one_div, Real.log_inv]; ring
    have hE_UY1 : entN (margUYk T qU 1) = Real.log 2 := by
      have hm : margUYk T qU 1 = fun _ => 1 / 2 := by
        ext ⟨u1, y1⟩; simp only [margUYk, qU]
        have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)),
            (if u 1 = u1 then ∑ x : Fin 2, (if u 0 = x then (1 / 2 : ℝ) else 0) * T 1 x y1 else 0) =
            (1 / 2 : ℝ) * T 1 (u 0) y1 := fun u => by
          rw [if_pos (Subsingleton.elim _ _), Finset.sum_eq_single (u 0)
            (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        simp_rw [h1]
        let e0 : (∀ i : Fin 2, Fin (kU i)) ≃ Fin 2 :=
          { toFun := fun u => u 0
            invFun := fun a i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => 0
            left_inv := fun u => by funext i; fin_cases i <;> [rfl; exact Subsingleton.elim _ _]
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp e0.symm]
        fin_cases y1 <;> (rw [Fin.sum_univ_two]; simp [e0, T, symChan]; ring)
      rw [hm]; simp only [entN, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin (kU 1)) (fun u _ hne => absurd (Subsingleton.elim u 0) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact hE_unif2
    have hE_UY0 : entN (margUYk T qU 0) = Real.log 2 + binEnt p₁ := by
      have hm : margUYk T qU 0 = fun uy => (1 / 2 : ℝ) * symChan 2 p₁ uy.1 uy.2 := by
        ext ⟨u0, y0⟩; simp only [margUYk, qU]
        let u_pt : ∀ i : Fin 2, Fin (kU i) := fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => 0
        rw [Finset.sum_eq_single u_pt (fun u _ hne => by
          have h0 : u 0 ≠ u0 := fun h => hne (by funext i; fin_cases i <;> [exact h; exact Subsingleton.elim _ _])
          simp [h0]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
        dsimp [u_pt]
        rw [Finset.sum_eq_single u0 (fun x _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      rw [hm]
      have hpmf : IsPmf (fun uy : Fin 2 × Fin 2 => (1 / 2 : ℝ) * symChan 2 p₁ uy.1 uy.2) :=
        ⟨fun uy => mul_nonneg (by norm_num) (hT0.1 _ _), by
          simp only [Fintype.sum_prod_type]
          have h1 : ∀ a : Fin 2, ∑ y : Fin 2, (1 / 2 : ℝ) * symChan 2 p₁ a y = 1 / 2 := fun a => by
            rw [← Finset.mul_sum, hT0.2 a, mul_one]
          simp_rw [h1, Fin.sum_univ_two]; norm_num⟩
      have hch := entN_joint_eq_add_cond _ hpmf
      have hm1 : (fun a : Fin 2 => ∑ y : Fin 2, (1 / 2 : ℝ) * symChan 2 p₁ a y) = fun _ => 1 / 2 := by
        ext a; rw [← Finset.mul_sum, hT0.2 a, mul_one]
      have hm1_pt : ∀ a : Fin 2, ∑ y : Fin 2, (1 / 2 : ℝ) * symChan 2 p₁ a y = 1 / 2 := congr_fun hm1
      rw [hm1, hE_unif2] at hch; simp_rw [hm1_pt] at hch
      rw [hch]; congr 1
      have hterm : ∀ a : Fin 2, (1 / 2 : ℝ) * entN (fun y : Fin 2 =>
          if (1 / 2 : ℝ) = 0 then 0 else ((1 / 2 : ℝ) * symChan 2 p₁ a y) / (1 / 2 : ℝ)) =
          (1 / 2 : ℝ) * binEnt p₁ := fun a => by
        have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
        simp only [hne, ↓reduceIte, mul_div_cancel_left₀ _ hne, hrow_ent]
      simp_rw [hterm, Fin.sum_univ_two]; ring
    have hG_qU : G_k T c β 0 qU = -binEnt p₁ := by
      simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
      rw [hmY_unif 0, hmY_unif 1, hE_unif2, hE_Uall, hE_UY0, hE_UY1]
      have : (1 - b₁) * Real.log 2 + (1 - b₂) * Real.log 2 = Real.log 2 := by
        rw [← add_mul, show (1 - b₁) + (1 - b₂) = 1 by linarith, one_mul]
      linarith
    have hbc : ∀ j, c j ≤ β j := fun j => by fin_cases j <;> (simp [c, β]; linarith)
    have hβ1 : ∀ j, 1 ≤ β j := fun j => by fin_cases j <;> simp [β]
    rcases G_k_subset_cardinality_reduction (show 0 < 2 by omega) T hT c β hβ1 hbc 0 with ⟨kUm, _, qm, _, _, hqm, _, hmaxm⟩
    rw [M_k_eq_of_max T c β 0 hqm hmaxm, ← hG_qU]
    exact hmaxm kU qU hqU
  -- Strict upper bound for any `kU 0 + kU 1 ≤ 2`
  have hstrict : ∀ (kU : Fin 2 → ℕ) (q : ((∀ i : Fin 2, Fin (kU i)) × Fin 2) → ℝ),
      IsPmf q → kU 0 + kU 1 ≤ 2 → G_k T c β 0 q < -binEnt p₁ := by
    intro kU q hq hsum2
    have hk_pos : ∀ i : Fin 2, 0 < kU i := fun i => by
      by_contra h; have h0 : kU i = 0 := by omega
      have : IsEmpty (∀ l : Fin 2, Fin (kU l)) := ⟨fun u => Fin.elim0 (h0 ▸ u i)⟩
      have := hq.2; simp at this
    have hk0 : kU 0 = 1 := by have := hk_pos 0; have := hk_pos 1; omega
    have hk1 : kU 1 = 1 := by have := hk_pos 0; have := hk_pos 1; omega
    have hU0_sub : Subsingleton (Fin (kU 0)) := ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
    have hU1_sub : Subsingleton (Fin (kU 1)) := ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
    have hU_sub : Subsingleton (∀ i : Fin 2, Fin (kU i)) :=
      ⟨fun u v => funext fun i => by fin_cases i <;> [exact hU0_sub.elim _ _; exact hU1_sub.elim _ _]⟩
    have hE_Uall : entN (margUall q) = 0 := by
      have hm : margUall q = fun _ => 1 := by
        ext u; simp only [margUall]
        have htot := hq.2; simp only [Fintype.sum_prod_type] at htot
        rw [Finset.sum_eq_single u (fun u' _ hne => absurd (Subsingleton.elim u' u) hne)
          (fun h => absurd (Finset.mem_univ u) h)] at htot
        exact htot
      rw [hm]; exact Finset.sum_eq_zero fun _ _ => Real.negMulLog_one
    have hE_UY_eq : ∀ j : Fin 2, entN (margUYk T q j) = entN (margYk T q j) := fun j => by
      have hsub_j : Subsingleton (Fin (kU j)) := by fin_cases j <;> [exact hU0_sub; exact hU1_sub]
      let u0 : Fin (kU j) := ⟨0, hk_pos j⟩
      simp only [entN, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u0 (fun a _ hne => absurd (Subsingleton.elim a u0) hne)
        (fun h => absurd (Finset.mem_univ u0) h)]
      refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
      simp only [margUYk, margYk, margXk]
      have h1 : ∀ u : (∀ i : Fin 2, Fin (kU i)),
          (if u j = u0 then ∑ x : Fin 2, q (u, x) * T j x y else 0) = ∑ x : Fin 2, q (u, x) * T j x y :=
        fun u => if_pos (Subsingleton.elim _ _)
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    have hpX : IsPmf (margXk q) := ⟨margXk_nonneg hq, by
      simp only [margXk]; rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hq.2⟩
    have hY0_ge : binEnt p₁ ≤ entN (margYk T q 0) := by
      have hc := avg_entN_le_entN_mixture (margXk q) hpX (T 0) hT0
      have havg : ∑ x : Fin 2, margXk q x * entN (T 0 x) = binEnt p₁ := by
        simp_rw [show ∀ x, entN (T 0 x) = binEnt p₁ from fun x => hrow_ent p₁ x, ← Finset.sum_mul, hpX.2, one_mul]
      rwa [havg] at hc
    have hY1_ge : binEnt p₂ ≤ entN (margYk T q 1) := by
      have hc := avg_entN_le_entN_mixture (margXk q) hpX (T 1) hT1
      have havg : ∑ x : Fin 2, margXk q x * entN (T 1 x) = binEnt p₂ := by
        simp_rw [show ∀ x, entN (T 1 x) = binEnt p₂ from fun x => hrow_ent p₂ x, ← Finset.sum_mul, hpX.2, one_mul]
      rwa [havg] at hc
    have hbin_lt : binEnt p₁ < binEnt p₂ := binEnt_strictMono_Ioo hp1 hp12 hp2
    simp only [G_k, Fin.sum_univ_two, c, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    rw [hE_Uall, hE_UY_eq 0, hE_UY_eq 1]
    have hEq : (1 - b₁) * entN (margYk T q 0) + (1 - b₂) * entN (margYk T q 1) + 0 -
        (entN (margYk T q 0) + entN (margYk T q 1)) =
        -(b₁ * entN (margYk T q 0) + b₂ * entN (margYk T q 1)) := by ring
    rw [hEq]
    have h1 : b₁ * binEnt p₁ ≤ b₁ * entN (margYk T q 0) := mul_le_mul_of_nonneg_left hY0_ge (le_of_lt hb1)
    have h2 : b₂ * binEnt p₁ < b₂ * entN (margYk T q 1) := mul_lt_mul_of_pos_left (hbin_lt.trans_le hY1_ge) hb2
    have h3 : b₁ * binEnt p₁ + b₂ * binEnt p₁ = binEnt p₁ := by rw [← add_mul, hbsum, one_mul]
    linarith
  exact ⟨hT, hpos, hr0, hr1, hd, hval_le_M, hstrict⟩

/-! ### 26. Operational Marton Sum-Rate TV Continuity & Non-Additivity Bound (`marton_sum_rate_tv_continuity`, `marton_sum_rate_nonadditivity_bound`) -/

/-- Operational 2-receiver Marton sum-rate objective for a joint PMF `q` on `(W, U, V, X)`:
`min (I(W; Y)) (I(W; Z)) + I(U; Y | W) + I(V; Z | W) - I(U; V | W)`. -/
noncomputable def martonObj {m d₁ d₂ kW kU kV : ℕ}
    (T₁ : Fin m → Fin d₁ → ℝ) (T₂ : Fin m → Fin d₂ → ℝ)
    (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ) : ℝ :=
  let pW : Fin kW → ℝ := fun w => ∑ u, ∑ v, ∑ x, q (w, u, v, x)
  let pWU : Fin kW × Fin kU → ℝ := fun wu => ∑ v, ∑ x, q (wu.1, wu.2, v, x)
  let pWV : Fin kW × Fin kV → ℝ := fun wv => ∑ u, ∑ x, q (wv.1, u, wv.2, x)
  let pWUV : Fin kW × Fin kU × Fin kV → ℝ := fun wuv => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, x)
  let pY : Fin d₁ → ℝ := fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y
  let pZ : Fin d₂ → ℝ := fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z
  let pWY : Fin kW × Fin d₁ → ℝ := fun wy => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * T₁ x wy.2
  let pWZ : Fin kW × Fin d₂ → ℝ := fun wz => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂ x wz.2
  let pWUY : Fin kW × Fin kU × Fin d₁ → ℝ := fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2
  let pWVZ : Fin kW × Fin kV × Fin d₂ → ℝ := fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2
  let IWY := entN pW + entN pY - entN pWY
  let IWZ := entN pW + entN pZ - entN pWZ
  let IUY_W := entN pWU + entN pWY - entN pW - entN pWUY
  let IVZ_W := entN pWV + entN pWZ - entN pW - entN pWVZ
  let IUV_W := entN pWU + entN pWV - entN pW - entN pWUV
  min IWY IWZ + IUY_W + IVZ_W - IUV_W

/-- Operational 2-receiver Marton sum-rate `S_M(T₁, T₂) = sup_{kW, kU, kV, q} martonObj T₁ T₂ q`. -/
noncomputable def martonSumRate {m d₁ d₂ : ℕ}
    (T₁ : Fin m → Fin d₁ → ℝ) (T₂ : Fin m → Fin d₂ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ),
    IsPmf q ∧ v = martonObj T₁ T₂ q}

/-- Regularized (asymptotic multi-letter) operational Marton sum-rate
`S_M^{(∞)}(T₁, T₂) = sup_{n ≥ 1} S_M(T₁^{\otimes n}, T₂^{\otimes n}) / n`. -/
noncomputable def martonSumRate_reg {m d₁ d₂ : ℕ}
    (T₁ : Fin m → Fin d₁ → ℝ) (T₂ : Fin m → Fin d₂ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) / (n : ℝ)}

/-- 4-variable coupling cancellation lemma for `|(H(W, Y₁) - H(W, Y₂)) - (H(W, U, Y₁) - H(W, U, Y₂))| ≤ F`:
if `H(Y₁ | Y₂) ≤ F` and `H(Y₂ | Y₁) ≤ F`, then `0 ≤ A_{UW} ≤ A_W ≤ A_0 ≤ F` and `0 ≤ B_{UW} ≤ B_W ≤ B_0 ≤ F`. -/
lemma cond_diff_le_of_coupling {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (J : α × β × γ × γ → ℝ) (hJ : IsPmf J) (F : ℝ)
    (hA : entN (fun yy : γ × γ => ∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)) -
          entN (fun y2 : γ => ∑ w : α, ∑ u : β, ∑ y1 : γ, J (w, u, y1, y2)) ≤ F)
    (hB : entN (fun yy : γ × γ => ∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)) -
          entN (fun y1 : γ => ∑ w : α, ∑ u : β, ∑ y2 : γ, J (w, u, y1, y2)) ≤ F) :
    |(entN (fun wy1 : α × γ => ∑ u : β, ∑ y2 : γ, J (wy1.1, u, wy1.2, y2)) -
      entN (fun wy2 : α × γ => ∑ u : β, ∑ y1 : γ, J (wy2.1, u, y1, wy2.2))) -
     (entN (fun wuy1 : α × β × γ => ∑ y2 : γ, J (wuy1.1, wuy1.2.1, wuy1.2.2, y2)) -
      entN (fun wuy2 : α × β × γ => ∑ y1 : γ, J (wuy2.1, wuy2.2.1, y1, wuy2.2.2)))| ≤ F := by
  let pWY12 : α × γ × γ → ℝ := fun z => ∑ u : β, J (z.1, u, z.2.1, z.2.2)
  have hpWY12_pmf : IsPmf pWY12 := ⟨fun z => Finset.sum_nonneg fun u _ => hJ.1 _, by
    simp only [pWY12, Fintype.sum_prod_type]
    have h1 : ∀ w : α, ∑ y1 : γ, ∑ y2 : γ, ∑ u : β, J (w, u, y1, y2) = ∑ u : β, ∑ y1 : γ, ∑ y2 : γ, J (w, u, y1, y2) := fun w => by
      have hi : ∀ y1 : γ, ∑ y2 : γ, ∑ u : β, J (w, u, y1, y2) = ∑ u : β, ∑ y2 : γ, J (w, u, y1, y2) := fun _ => Finset.sum_comm
      simp_rw [hi]; exact Finset.sum_comm
    simp_rw [h1]; simpa [Fintype.sum_prod_type] using hJ.2⟩
  set A0 := entN (fun yy : γ × γ => ∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)) -
            entN (fun y2 : γ => ∑ w : α, ∑ u : β, ∑ y1 : γ, J (w, u, y1, y2))
  set B0 := entN (fun yy : γ × γ => ∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)) -
            entN (fun y1 : γ => ∑ w : α, ∑ u : β, ∑ y2 : γ, J (w, u, y1, y2))
  set AW := entN pWY12 - entN (fun wy2 : α × γ => ∑ u : β, ∑ y1 : γ, J (wy2.1, u, y1, wy2.2))
  set BW := entN pWY12 - entN (fun wy1 : α × γ => ∑ u : β, ∑ y2 : γ, J (wy1.1, u, wy1.2, y2))
  set AUW := entN J - entN (fun wuy2 : α × β × γ => ∑ y1 : γ, J (wuy2.1, wuy2.2.1, y1, wuy2.2.2))
  set BUW := entN J - entN (fun wuy1 : α × β × γ => ∑ y2 : γ, J (wuy1.1, wuy1.2.1, wuy1.2.2, y2))
  -- `0 ≤ AUW` and `0 ≤ BUW` via `entN_marg_fst_le`
  have hAUW_nn : 0 ≤ AUW := by
    let e : (α × β × γ) × γ ≃ α × β × γ × γ :=
      { toFun := fun z => (z.1.1, z.1.2.1, z.2, z.1.2.2)
        invFun := fun z => ((z.1, z.2.1, z.2.2.2), z.2.2.1)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hle := entN_marg_fst_le (fun z : (α × β × γ) × γ => J (e z)) (fun z => hJ.1 _)
    have hEq : entN (fun z : (α × β × γ) × γ => J (e z)) = entN J := by
      simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    rw [hEq] at hle; exact sub_nonneg.mpr hle
  have hBUW_nn : 0 ≤ BUW := by
    let e : (α × β × γ) × γ ≃ α × β × γ × γ :=
      { toFun := fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2)
        invFun := fun z => ((z.1, z.2.1, z.2.2.1), z.2.2.2)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hle := entN_marg_fst_le (fun z : (α × β × γ) × γ => J (e z)) (fun z => hJ.1 _)
    have hEq : entN (fun z : (α × β × γ) × γ => J (e z)) = entN J := by
      simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    rw [hEq] at hle; exact sub_nonneg.mpr hle
  -- `AUW ≤ AW` via `entN_cond_mi_nonneg` with `(β, γ, α × γ)`
  have hAUW_le : AUW ≤ AW := by
    let e : β × γ × (α × γ) ≃ α × β × γ × γ :=
      { toFun := fun z => (z.2.2.1, z.1, z.2.1, z.2.2.2)
        invFun := fun z => (z.2.1, z.2.2.1, (z.1, z.2.2.2))
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => J (e z)) := ⟨fun z => hJ.1 _, (Equiv.sum_comp e J).trans hJ.2⟩
    have hmi := entN_cond_mi_nonneg (fun z => J (e z)) hpmf
    have hEJ : entN (fun z => J (e z)) = entN J := by simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    have hE_uwy2 : entN (fun ac : β × (α × γ) => ∑ y1 : γ, J (e (ac.1, y1, ac.2))) =
        entN (fun wuy2 : α × β × γ => ∑ y1 : γ, J (wuy2.1, wuy2.2.1, y1, wuy2.2.2)) := by
      let e1 : β × (α × γ) ≃ α × β × γ :=
        { toFun := fun z => (z.2.1, z.1, z.2.2)
          invFun := fun z => (z.2.1, (z.1, z.2.2))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wuy2 => Real.negMulLog (∑ y1 : γ, J (wuy2.1, wuy2.2.1, y1, wuy2.2.2)))
    have hE_wy12 : entN (fun bc : γ × (α × γ) => ∑ u : β, J (e (u, bc.1, bc.2))) = entN pWY12 := by
      let e2 : γ × (α × γ) ≃ α × γ × γ :=
        { toFun := fun z => (z.2.1, z.1, z.2.2)
          invFun := fun z => (z.2.1, (z.1, z.2.2))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      simp only [entN, e, pWY12, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e2 (fun z => Real.negMulLog (∑ u : β, J (z.1, u, z.2.1, z.2.2)))
    rw [hEJ, hE_uwy2, hE_wy12] at hmi; simp only [e, Equiv.coe_fn_mk] at hmi
    linarith
  -- `BUW ≤ BW` symmetrically
  have hBUW_le : BUW ≤ BW := by
    let e : β × γ × (α × γ) ≃ α × β × γ × γ :=
      { toFun := fun z => (z.2.2.1, z.1, z.2.2.2, z.2.1)
        invFun := fun z => (z.2.1, z.2.2.2, (z.1, z.2.2.1))
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => J (e z)) := ⟨fun z => hJ.1 _, (Equiv.sum_comp e J).trans hJ.2⟩
    have hmi := entN_cond_mi_nonneg (fun z => J (e z)) hpmf
    have hEJ : entN (fun z => J (e z)) = entN J := by simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (J z))
    have hE_uwy1 : entN (fun ac : β × (α × γ) => ∑ y2 : γ, J (e (ac.1, y2, ac.2))) =
        entN (fun wuy1 : α × β × γ => ∑ y2 : γ, J (wuy1.1, wuy1.2.1, wuy1.2.2, y2)) := by
      let e1 : β × (α × γ) ≃ α × β × γ :=
        { toFun := fun z => (z.2.1, z.1, z.2.2)
          invFun := fun z => (z.2.1, (z.1, z.2.2))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wuy1 => Real.negMulLog (∑ y2 : γ, J (wuy1.1, wuy1.2.1, wuy1.2.2, y2)))
    have hE_wy12 : entN (fun bc : γ × (α × γ) => ∑ u : β, J (e (u, bc.1, bc.2))) = entN pWY12 := by
      let e2 : γ × (α × γ) ≃ α × γ × γ :=
        { toFun := fun z => (z.2.1, z.2.2, z.1)
          invFun := fun z => (z.2.2, (z.1, z.2.1))
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      simp only [entN, e, pWY12, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e2 (fun z => Real.negMulLog (∑ u : β, J (z.1, u, z.2.1, z.2.2)))
    rw [hEJ, hE_uwy1, hE_wy12] at hmi; simp only [e, Equiv.coe_fn_mk] at hmi
    linarith
  -- `AW ≤ A0` and `BW ≤ B0` via `entN_cond_mi_nonneg` on `pWY12`
  have hAW_le : AW ≤ A0 := by
    have hmi := entN_cond_mi_nonneg pWY12 hpWY12_pmf
    have h1 : (fun c : γ => ∑ w : α, ∑ y1 : γ, pWY12 (w, y1, c)) = fun y2 => ∑ w : α, ∑ u : β, ∑ y1 : γ, J (w, u, y1, y2) := by
      ext y2; simp only [pWY12]; refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
    have h2 : (fun ac : α × γ => ∑ y1 : γ, pWY12 (ac.1, y1, ac.2)) = fun wy2 => ∑ u : β, ∑ y1 : γ, J (wy2.1, u, y1, wy2.2) := by
      ext ⟨w, y2⟩; simp only [pWY12]; exact Finset.sum_comm
    rw [h1, h2] at hmi; dsimp only [pWY12] at hmi; linarith
  have hBW_le : BW ≤ B0 := by
    let eSwap : α × γ × γ ≃ α × γ × γ :=
      { toFun := fun z => (z.1, z.2.2, z.2.1)
        invFun := fun z => (z.1, z.2.2, z.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => pWY12 (eSwap z)) := ⟨fun z => hpWY12_pmf.1 _, (Equiv.sum_comp eSwap pWY12).trans hpWY12_pmf.2⟩
    have hmi := entN_cond_mi_nonneg (fun z => pWY12 (eSwap z)) hpmf
    have hEJ : entN (fun z => pWY12 (eSwap z)) = entN pWY12 := by
      simp only [entN]; exact Equiv.sum_comp eSwap (fun z => Real.negMulLog (pWY12 z))
    have hE12 : entN (fun bc : γ × γ => ∑ w : α, pWY12 (eSwap (w, bc.1, bc.2))) =
        entN (fun yy : γ × γ => ∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)) := by
      simp only [entN, eSwap, pWY12, Equiv.coe_fn_mk]
      exact Equiv.sum_comp (Equiv.prodComm γ γ) (fun yy => Real.negMulLog (∑ w : α, ∑ u : β, J (w, u, yy.1, yy.2)))
    have h1 : (fun c : γ => ∑ w : α, ∑ y2 : γ, pWY12 (eSwap (w, y2, c))) =
        fun y1 => ∑ w : α, ∑ u : β, ∑ y2 : γ, J (w, u, y1, y2) := by
      ext y1; simp only [eSwap, pWY12, Equiv.coe_fn_mk]; refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
    have h2 : (fun ac : α × γ => ∑ y2 : γ, pWY12 (eSwap (ac.1, y2, ac.2))) =
        fun wy1 => ∑ u : β, ∑ y2 : γ, J (wy1.1, u, wy1.2, y2) := by
      ext ⟨w, y1⟩; simp only [eSwap, pWY12, Equiv.coe_fn_mk]; exact Finset.sum_comm
    rw [hEJ, hE12, h1, h2] at hmi; linarith
  have hdiff_eq : (entN (fun wy1 : α × γ => ∑ u : β, ∑ y2 : γ, J (wy1.1, u, wy1.2, y2)) -
                   entN (fun wy2 : α × γ => ∑ u : β, ∑ y1 : γ, J (wy2.1, u, y1, wy2.2))) -
                  (entN (fun wuy1 : α × β × γ => ∑ y2 : γ, J (wuy1.1, wuy1.2.1, wuy1.2.2, y2)) -
                   entN (fun wuy2 : α × β × γ => ∑ y1 : γ, J (wuy2.1, wuy2.2.1, y1, wuy2.2.2))) =
                  (AW - AUW) - (BW - BUW) := by ring
  rw [hdiff_eq, abs_le]
  constructor <;> linarith

/-- Uniform continuity of `martonObj` under any coupling with `H(Y_i | Y'_i) ≤ F_i` and `H(Y'_i | Y_i) ≤ F_i`. -/
lemma martonObj_diff_le_of_couplings {m d₁ d₂ kW kU kV : ℕ}
    (T₁ T₁' : Fin m → Fin d₁ → ℝ) (T₂ T₂' : Fin m → Fin d₂ → ℝ)
    (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ) (F₁ F₂ : ℝ) (hF1 : 0 ≤ F₁) (hF2 : 0 ≤ F₂)
    (J₁ : Fin kW × Fin kU × Fin d₁ × Fin d₁ → ℝ) (hJ₁ : IsPmf J₁)
    (hJ1_m1 : (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ y2, J₁ (wuy.1, wuy.2.1, wuy.2.2, y2)) =
              fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2)
    (hJ1_m2 : (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ y1, J₁ (wuy.1, wuy.2.1, y1, wuy.2.2)) =
              fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁' x wuy.2.2)
    (hJ1_A : entN (fun yy : Fin d₁ × Fin d₁ => ∑ w, ∑ u, J₁ (w, u, yy.1, yy.2)) -
             entN (fun y2 : Fin d₁ => ∑ w, ∑ u, ∑ y1, J₁ (w, u, y1, y2)) ≤ F₁)
    (hJ1_B : entN (fun yy : Fin d₁ × Fin d₁ => ∑ w, ∑ u, J₁ (w, u, yy.1, yy.2)) -
             entN (fun y1 : Fin d₁ => ∑ w, ∑ u, ∑ y2, J₁ (w, u, y1, y2)) ≤ F₁)
    (J₂ : Fin kW × Fin kV × Fin d₂ × Fin d₂ → ℝ) (hJ₂ : IsPmf J₂)
    (hJ2_m1 : (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ z2, J₂ (wvz.1, wvz.2.1, wvz.2.2, z2)) =
              fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2)
    (hJ2_m2 : (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ z1, J₂ (wvz.1, wvz.2.1, z1, wvz.2.2)) =
              fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂' x wvz.2.2)
    (hJ2_A : entN (fun zz : Fin d₂ × Fin d₂ => ∑ w, ∑ v, J₂ (w, v, zz.1, zz.2)) -
             entN (fun z2 : Fin d₂ => ∑ w, ∑ v, ∑ z1, J₂ (w, v, z1, z2)) ≤ F₂)
    (hJ2_B : entN (fun zz : Fin d₂ × Fin d₂ => ∑ w, ∑ v, J₂ (w, v, zz.1, zz.2)) -
             entN (fun z1 : Fin d₂ => ∑ w, ∑ v, ∑ z2, J₂ (w, v, z1, z2)) ≤ F₂) :
    |martonObj T₁ T₂ q - martonObj T₁' T₂' q| ≤ F₁ + F₂ := by
  -- 4 bounds: `|(H(Y) - H(Y')) - (H(W,U,Y) - H(W,U,Y'))| ≤ F₁`, `|(H(W,Y) - H(W,Y')) - (H(W,U,Y) - H(W,U,Y'))| ≤ F₁`, and symmetric for `Z`!
  have hcond1 := cond_diff_le_of_coupling J₁ hJ₁ F₁ hJ1_A hJ1_B
  have hcond2 := cond_diff_le_of_coupling J₂ hJ₂ F₂ hJ2_A hJ2_B
  have hmarg1 : |(entN (fun y1 : Fin d₁ => ∑ w, ∑ u, ∑ y2, J₁ (w, u, y1, y2)) -
                  entN (fun y2 : Fin d₁ => ∑ w, ∑ u, ∑ y1, J₁ (w, u, y1, y2))) -
                 (entN (fun wuy1 : Fin kW × Fin kU × Fin d₁ => ∑ y2, J₁ (wuy1.1, wuy1.2.1, wuy1.2.2, y2)) -
                  entN (fun wuy2 : Fin kW × Fin kU × Fin d₁ => ∑ y1, J₁ (wuy2.1, wuy2.2.1, y1, wuy2.2.2)))| ≤ F₁ := by
    let e : (Fin kW × Fin kU) × Fin d₁ × Fin d₁ ≃ Fin kW × Fin kU × Fin d₁ × Fin d₁ :=
      { toFun := fun z => (z.1.1, z.1.2, z.2.1, z.2.2)
        invFun := fun z => ((z.1, z.2.1), z.2.2.1, z.2.2.2)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => J₁ (e z)) := ⟨fun z => hJ₁.1 _, (Equiv.sum_comp e J₁).trans hJ₁.2⟩
    have hsh := sharp_receiver_diff_of_coupling (fun z => J₁ (e z)) hpmf 1 1 F₁ zero_le_one hF1
      (by simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hJ1_A)
      (by simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hJ1_B)
    rw [sharpWeight_eq_beta zero_le_one (le_refl 1), one_mul] at hsh
    have hEq1 : entN (fun uy1 : (Fin kW × Fin kU) × Fin d₁ => ∑ y2, J₁ (e (uy1.1, uy1.2, y2))) =
        entN (fun wuy1 : Fin kW × Fin kU × Fin d₁ => ∑ y2, J₁ (wuy1.1, wuy1.2.1, wuy1.2.2, y2)) := by
      let e1 : (Fin kW × Fin kU) × Fin d₁ ≃ Fin kW × Fin kU × Fin d₁ := Equiv.prodAssoc _ _ _
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wuy1 => Real.negMulLog (∑ y2, J₁ (wuy1.1, wuy1.2.1, wuy1.2.2, y2)))
    have hEq2 : entN (fun uy2 : (Fin kW × Fin kU) × Fin d₁ => ∑ y1, J₁ (e (uy2.1, y1, uy2.2))) =
        entN (fun wuy2 : Fin kW × Fin kU × Fin d₁ => ∑ y1, J₁ (wuy2.1, wuy2.2.1, y1, wuy2.2.2)) := by
      let e1 : (Fin kW × Fin kU) × Fin d₁ ≃ Fin kW × Fin kU × Fin d₁ := Equiv.prodAssoc _ _ _
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wuy2 => Real.negMulLog (∑ y1, J₁ (wuy2.1, wuy2.2.1, y1, wuy2.2.2)))
    rw [hEq1, hEq2] at hsh
    simpa only [one_mul, Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hsh
  have hmarg2 : |(entN (fun z1 : Fin d₂ => ∑ w, ∑ v, ∑ z2, J₂ (w, v, z1, z2)) -
                  entN (fun z2 : Fin d₂ => ∑ w, ∑ v, ∑ z1, J₂ (w, v, z1, z2))) -
                 (entN (fun wvz1 : Fin kW × Fin kV × Fin d₂ => ∑ z2, J₂ (wvz1.1, wvz1.2.1, wvz1.2.2, z2)) -
                  entN (fun wvz2 : Fin kW × Fin kV × Fin d₂ => ∑ z1, J₂ (wvz2.1, wvz2.2.1, z1, wvz2.2.2)))| ≤ F₂ := by
    let e : (Fin kW × Fin kV) × Fin d₂ × Fin d₂ ≃ Fin kW × Fin kV × Fin d₂ × Fin d₂ :=
      { toFun := fun z => (z.1.1, z.1.2, z.2.1, z.2.2)
        invFun := fun z => ((z.1, z.2.1), z.2.2.1, z.2.2.2)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => J₂ (e z)) := ⟨fun z => hJ₂.1 _, (Equiv.sum_comp e J₂).trans hJ₂.2⟩
    have hsh := sharp_receiver_diff_of_coupling (fun z => J₂ (e z)) hpmf 1 1 F₂ zero_le_one hF2
      (by simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hJ2_A)
      (by simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hJ2_B)
    rw [sharpWeight_eq_beta zero_le_one (le_refl 1), one_mul] at hsh
    have hEq1 : entN (fun vz1 : (Fin kW × Fin kV) × Fin d₂ => ∑ z2, J₂ (e (vz1.1, vz1.2, z2))) =
        entN (fun wvz1 : Fin kW × Fin kV × Fin d₂ => ∑ z2, J₂ (wvz1.1, wvz1.2.1, wvz1.2.2, z2)) := by
      let e1 : (Fin kW × Fin kV) × Fin d₂ ≃ Fin kW × Fin kV × Fin d₂ := Equiv.prodAssoc _ _ _
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wvz1 => Real.negMulLog (∑ z2, J₂ (wvz1.1, wvz1.2.1, wvz1.2.2, z2)))
    have hEq2 : entN (fun vz2 : (Fin kW × Fin kV) × Fin d₂ => ∑ z1, J₂ (e (vz2.1, z1, vz2.2))) =
        entN (fun wvz2 : Fin kW × Fin kV × Fin d₂ => ∑ z1, J₂ (wvz2.1, wvz2.2.1, z1, wvz2.2.2)) := by
      let e1 : (Fin kW × Fin kV) × Fin d₂ ≃ Fin kW × Fin kV × Fin d₂ := Equiv.prodAssoc _ _ _
      simp only [entN, e, Equiv.coe_fn_mk]
      exact Equiv.sum_comp e1 (fun wvz2 => Real.negMulLog (∑ z1, J₂ (wvz2.1, wvz2.2.1, z1, wvz2.2.2)))
    rw [hEq1, hEq2] at hsh
    simpa only [one_mul, Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using hsh
  -- Rewrite marginals in `hcond1, hcond2, hmarg1, hmarg2` to match `martonObj`
  have hY1 : (fun y1 : Fin d₁ => ∑ w, ∑ u, ∑ y2, J₁ (w, u, y1, y2)) = fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y := by
    ext y; refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => congr_fun hJ1_m1 (w, u, y)
  have hY2 : (fun y2 : Fin d₁ => ∑ w, ∑ u, ∑ y1, J₁ (w, u, y1, y2)) = fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁' x y := by
    ext y; refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => congr_fun hJ1_m2 (w, u, y)
  have hWY1 : (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ y2, J₁ (wy.1, u, wy.2, y2)) = fun wy => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * T₁ x wy.2 := by
    ext ⟨w, y⟩; refine Finset.sum_congr rfl fun u _ => congr_fun hJ1_m1 (w, u, y)
  have hWY2 : (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ y1, J₁ (wy.1, u, y1, wy.2)) = fun wy => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * T₁' x wy.2 := by
    ext ⟨w, y⟩; refine Finset.sum_congr rfl fun u _ => congr_fun hJ1_m2 (w, u, y)
  have hZ1 : (fun z1 : Fin d₂ => ∑ w, ∑ v, ∑ z2, J₂ (w, v, z1, z2)) = fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z := by
    ext z; refine Finset.sum_congr rfl fun w _ => by
      have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => congr_fun hJ2_m1 (w, v, z)
      exact h.trans Finset.sum_comm
  have hZ2 : (fun z2 : Fin d₂ => ∑ w, ∑ v, ∑ z1, J₂ (w, v, z1, z2)) = fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂' x z := by
    ext z; refine Finset.sum_congr rfl fun w _ => by
      have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => congr_fun hJ2_m2 (w, v, z)
      exact h.trans Finset.sum_comm
  have hWZ1 : (fun wz : Fin kW × Fin d₂ => ∑ v, ∑ z2, J₂ (wz.1, v, wz.2, z2)) = fun wz => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂ x wz.2 := by
    ext ⟨w, z⟩
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => congr_fun hJ2_m1 (w, v, z)
    exact h.trans Finset.sum_comm
  have hWZ2 : (fun wz : Fin kW × Fin d₂ => ∑ v, ∑ z1, J₂ (wz.1, v, z1, wz.2)) = fun wz => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂' x wz.2 := by
    ext ⟨w, z⟩
    have h := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => congr_fun hJ2_m2 (w, v, z)
    exact h.trans Finset.sum_comm
  rw [hY1, hY2, hJ1_m1, hJ1_m2] at hmarg1
  rw [hWY1, hWY2, hJ1_m1, hJ1_m2] at hcond1
  rw [hZ1, hZ2, hJ2_m1, hJ2_m2] at hmarg2
  rw [hWZ1, hWZ2, hJ2_m1, hJ2_m2] at hcond2
  -- Expand `martonObj` as `min B₁ B₂` and bound `|min a₁ a₂ - min b₁ b₂| ≤ max |a₁ - b₁| |a₂ - b₂|`!
  have hmin_add : ∀ a b c : ℝ, min a b + c = min (a + c) (b + c) := fun a b c => by
    rcases le_total a b with h | h <;> [rw [min_eq_left h, min_eq_left (by linarith)]; rw [min_eq_right h, min_eq_right (by linarith)]]
  have hM_eq : ∀ (S₁ : Fin m → Fin d₁ → ℝ) (S₂ : Fin m → Fin d₂ → ℝ),
      martonObj S₁ S₂ q = min
        (entN (fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * S₁ x y) +
         entN (fun wz : Fin kW × Fin d₂ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * S₂ x wz.2) +
         entN (fun wuv : Fin kW × Fin kU × Fin kV => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, x)) -
         entN (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * S₁ x wuy.2.2) -
         entN (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * S₂ x wvz.2.2))
        (entN (fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * S₂ x z) +
         entN (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * S₁ x wy.2) +
         entN (fun wuv : Fin kW × Fin kU × Fin kV => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, x)) -
         entN (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * S₁ x wuy.2.2) -
         entN (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * S₂ x wvz.2.2)) := by
    intro S₁ S₂; dsimp only [martonObj]
    rw [add_assoc, add_sub_assoc, hmin_add]
    congr 1 <;> ring
  rw [hM_eq T₁ T₂, hM_eq T₁' T₂']
  have hmin_diff : ∀ a₁ a₂ b₁ b₂ B : ℝ, |a₁ - b₁| ≤ B → |a₂ - b₂| ≤ B → |min a₁ a₂ - min b₁ b₂| ≤ B := by
    intro a₁ a₂ b₁ b₂ B h1 h2
    rw [abs_le] at h1 h2 ⊢
    rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith
  apply hmin_diff
  · rw [abs_le] at hmarg1 hcond2 ⊢; constructor <;> linarith
  · rw [abs_le] at hmarg2 hcond1 ⊢; constructor <;> linarith

/-- Boundedness of `martonObj T₁ T₂ q ≤ log d₁ + log d₂` (hence `martonSumRate` is well-defined). -/
lemma martonObj_le_log_sum {m d₁ d₂ kW kU kV : ℕ} (hm : 0 < m)
    (T₁ : Fin m → Fin d₁ → ℝ) (hT₁ : IsStoch T₁)
    (T₂ : Fin m → Fin d₂ → ℝ) (hT₂ : IsStoch T₂)
    (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ) (hq : IsPmf q) :
    martonObj T₁ T₂ q ≤ Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) := by
  have hd1_pos : 0 < d₁ := by
    by_contra h; have h0 : d₁ = 0 := by omega
    have : IsEmpty (Fin d₁) := by rw [h0]; infer_instance
    have := hT₁.2 ⟨0, hm⟩; simp at this
  have hd2_pos : 0 < d₂ := by
    by_contra h; have h0 : d₂ = 0 := by omega
    have : IsEmpty (Fin d₂) := by rw [h0]; infer_instance
    have := hT₂.2 ⟨0, hm⟩; simp at this
  have : Nonempty (Fin d₁) := ⟨⟨0, hd1_pos⟩⟩
  have : Nonempty (Fin d₂) := ⟨⟨0, hd2_pos⟩⟩
  -- Use `martonObj ≤ H(Y) + (H(W, Z) - H(W, V, Z)) + (H(W, U, V) - H(W, U, Y))`?
  -- Even simpler: `I(W;Y) + I(U;Y|W) = H(Y) + H(W,U) - H(W,U,Y) ≤ H(Y) ≤ log d₁` (since `H(W,U) ≤ H(W,U,Y)`),
  -- and `I(V;Z|W) - I(U;V|W) = H(W,Z) - H(W,V,Z) + H(W,U,V) - H(W,U) ≤ H(W,Z) - H(W) ≤ H(Z) ≤ log d₂`!
  -- Wait: `H(W,U,V) - H(W,U) ≤ H(W,V) - H(W)` (by `entN_cond_mi_nonneg`!), and `H(W,V) ≤ H(W,V,Z)`!
  -- So `I(V;Z|W) - I(U;V|W) = (H(W,Z) - H(W)) + (H(W,U,V) - H(W,U) - H(W,V) + H(W)) + (H(W,V) - H(W,V,Z)) ≤ H(W,Z) - H(W) ≤ H(Z)`!
  let pWUV : Fin kW × Fin kU × Fin kV → ℝ := fun wuv => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, x)
  have hpWUV : IsPmf pWUV := ⟨fun _ => Finset.sum_nonneg fun _ _ => hq.1 _, by
    simpa [pWUV, Fintype.sum_prod_type] using hq.2⟩
  -- 1. `H(W, U, V) + H(W) ≤ H(W, U) + H(W, V)` via `entN_cond_mi_nonneg`
  have hmi_UV : entN (fun w : Fin kW => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) + entN pWUV ≤
      entN (fun wu : Fin kW × Fin kU => ∑ v, ∑ x, q (wu.1, wu.2, v, x)) +
      entN (fun wv : Fin kW × Fin kV => ∑ u, ∑ x, q (wv.1, u, wv.2, x)) := by
    let e : Fin kU × Fin kV × Fin kW ≃ Fin kW × Fin kU × Fin kV :=
      { toFun := fun z => (z.2.2, z.1, z.2.1)
        invFun := fun z => (z.2.1, z.2.2, z.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hpmf : IsPmf (fun z => pWUV (e z)) := ⟨fun z => hpWUV.1 _, (Equiv.sum_comp e pWUV).trans hpWUV.2⟩
    have hmi := entN_cond_mi_nonneg (fun z => pWUV (e z)) hpmf
    have hE0 : entN (fun z => pWUV (e z)) = entN pWUV := by simp only [entN]; exact Equiv.sum_comp e (fun z => Real.negMulLog (pWUV z))
    have hE1 : entN (fun ac : Fin kU × Fin kW => ∑ v, pWUV (e (ac.1, v, ac.2))) =
        entN (fun wu : Fin kW × Fin kU => ∑ v, ∑ x, q (wu.1, wu.2, v, x)) := by
      simp only [entN, e, pWUV, Equiv.coe_fn_mk]
      exact Equiv.sum_comp (Equiv.prodComm _ _) (fun wu => Real.negMulLog (∑ v, ∑ x, q (wu.1, wu.2, v, x)))
    have hE2 : entN (fun bc : Fin kV × Fin kW => ∑ u, pWUV (e (u, bc.1, bc.2))) =
        entN (fun wv : Fin kW × Fin kV => ∑ u, ∑ x, q (wv.1, u, wv.2, x)) := by
      simp only [entN, e, pWUV, Equiv.coe_fn_mk]
      exact Equiv.sum_comp (Equiv.prodComm _ _) (fun wv => Real.negMulLog (∑ u, ∑ x, q (wv.1, u, wv.2, x)))
    rw [hE0, hE1, hE2] at hmi; simpa only [e, pWUV, Equiv.coe_fn_mk] using hmi
  -- 2. `H(W, U) ≤ H(W, U, Y)` and `H(W, V) ≤ H(W, V, Z)`
  have hWU_le : entN (fun wu : Fin kW × Fin kU => ∑ v, ∑ x, q (wu.1, wu.2, v, x)) ≤
      entN (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2) := by
    let p : (Fin kW × Fin kU) × Fin d₁ → ℝ := fun z => ∑ v, ∑ x, q (z.1.1, z.1.2, v, x) * T₁ x z.2
    have hle := entN_marg_fst_le p (fun z => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 _) (hT₁.1 _ _))
    have hm1 : (fun wu : Fin kW × Fin kU => ∑ y : Fin d₁, p (wu, y)) = fun wu => ∑ v, ∑ x, q (wu.1, wu.2, v, x) := by
      ext ⟨w, u⟩; simp only [p]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₁.2 x, mul_one]
    have hEp : entN p = entN (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2) := by
      simp only [entN, p]; exact Equiv.sum_comp (Equiv.prodAssoc _ _ _) (fun wuy => Real.negMulLog (∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2))
    rwa [hm1, hEp] at hle
  have hWV_le : entN (fun wv : Fin kW × Fin kV => ∑ u, ∑ x, q (wv.1, u, wv.2, x)) ≤
      entN (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2) := by
    let p : (Fin kW × Fin kV) × Fin d₂ → ℝ := fun z => ∑ u, ∑ x, q (z.1.1, u, z.1.2, x) * T₂ x z.2
    have hle := entN_marg_fst_le p (fun z => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 _) (hT₂.1 _ _))
    have hm1 : (fun wv : Fin kW × Fin kV => ∑ z : Fin d₂, p (wv, z)) = fun wv => ∑ u, ∑ x, q (wv.1, u, wv.2, x) := by
      ext ⟨w, v⟩; simp only [p]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₂.2 x, mul_one]
    have hEp : entN p = entN (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2) := by
      simp only [entN, p]; exact Equiv.sum_comp (Equiv.prodAssoc _ _ _) (fun wvz => Real.negMulLog (∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2))
    rwa [hm1, hEp] at hle
  -- 3. `H(W, Z) ≤ H(W) + H(Z)` via `entN_cond_mi_nonneg` with `Unit`
  have hWZ_sub : entN (fun wz : Fin kW × Fin d₂ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂ x wz.2) ≤
      entN (fun w : Fin kW => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) +
      entN (fun z : Fin d₂ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z) := by
    let Q3 : Fin kW × Fin d₂ × Unit → ℝ := fun a => ∑ u, ∑ v, ∑ x, q (a.1, u, v, x) * T₂ x a.2.1
    have hQ3 : IsPmf Q3 := ⟨fun a => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hq.1 _) (hT₂.1 _ _), by
      simp only [Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      have h1 : ∀ w, ∑ z, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z = ∑ u, ∑ v, ∑ x, q (w, u, v, x) := fun w => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₂.2 x, mul_one]
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    have hmi := entN_cond_mi_nonneg Q3 hQ3
    have hC0 : entN (fun _ : Unit => ∑ w : Fin kW, ∑ z : Fin d₂, Q3 (w, z, ())) = 0 := by
      have h1 : (∑ w : Fin kW, ∑ z : Fin d₂, Q3 (w, z, ())) = 1 := by
        simpa [Fintype.sum_prod_type] using hQ3.2
      simp [entN, h1]
    have hEQ3 : entN Q3 = entN (fun wz : Fin kW × Fin d₂ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂ x wz.2) := by
      simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    have hEA : entN (fun ac : Fin kW × Unit => ∑ z : Fin d₂, Q3 (ac.1, z, ac.2)) =
        entN (fun w : Fin kW => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) := by
      simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun w _ => congrArg Real.negMulLog ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₂.2 x, mul_one]
    have hEB : entN (fun bc : Fin d₂ × Unit => ∑ w : Fin kW, Q3 (w, bc.1, bc.2)) =
        entN (fun z : Fin d₂ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z) := by
      simp only [entN, Q3, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
    rw [hC0, hEQ3, hEA, hEB, zero_add] at hmi; exact hmi
  -- 4. `H(Y) ≤ log d₁` and `H(Z) ≤ log d₂`
  have hY_le : entN (fun y : Fin d₁ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y) ≤ Real.log (d₁ : ℝ) := by
    have hpmf : IsPmf (fun y : Fin d₁ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y) :=
      ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (hq.1 _) (hT₁.1 _ _), by
        rw [Finset.sum_comm]
        have h1 : ∀ w, ∑ y, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y = ∑ u, ∑ v, ∑ x, q (w, u, v, x) := fun w => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₁.2 x, mul_one]
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    simpa [Fintype.card_fin] using entN_le_log_card _ hpmf
  have hZ_le : entN (fun z : Fin d₂ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z) ≤ Real.log (d₂ : ℝ) := by
    have hpmf : IsPmf (fun z : Fin d₂ => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z) :=
      ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => mul_nonneg (hq.1 _) (hT₂.1 _ _), by
        rw [Finset.sum_comm]
        have h1 : ∀ w, ∑ z, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z = ∑ u, ∑ v, ∑ x, q (w, u, v, x) := fun w => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hT₂.2 x, mul_one]
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    simpa [Fintype.card_fin] using entN_le_log_card _ hpmf
  dsimp only [martonObj]
  have hmin_le : min (entN (fun w => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) +
                      entN (fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y) -
                      entN (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * T₁ x wy.2))
                     (entN (fun w => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) +
                      entN (fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₂ x z) -
                      entN (fun wz : Fin kW × Fin d₂ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * T₂ x wz.2)) ≤
                 entN (fun w => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) +
                 entN (fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * T₁ x y) -
                 entN (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * T₁ x wy.2) := min_le_left _ _
  dsimp only [pWUV] at hmi_UV
  linarith

/-- **Operational Marton Sum-Rate TV Continuity (`marton_sum_rate_tv_continuity`):**
For any two 2-receiver broadcast channels `(T₁, T₂)` and `(T₁', T₂')` with worst-case row TV
distances `≤ ε₁, ε₂`:
`|martonSumRate T₁ T₂ - martonSumRate T₁' T₂'| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂`. -/
theorem marton_sum_rate_tv_continuity {m d₁ d₂ : ℕ} (hm : 0 < m)
    (T₁ T₁' : Fin m → Fin d₁ → ℝ) (T₂ T₂' : Fin m → Fin d₂ → ℝ)
    (hT₁ : IsStoch T₁) (hT₁' : IsStoch T₁') (hT₂ : IsStoch T₂) (hT₂' : IsStoch T₂')
    (ε₁ ε₂ : ℝ) (hε₁ : ∀ x, tvDist (T₁ x) (T₁' x) ≤ ε₁) (hε₂ : ∀ x, tvDist (T₂ x) (T₂' x) ≤ ε₂) :
    |martonSumRate T₁ T₂ - martonSumRate T₁' T₂'| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂ := by
  have hε1_nn : 0 ≤ ε₁ := (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε₁ ⟨0, hm⟩)
  have hε2_nn : 0 ≤ ε₂ := (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε₂ ⟨0, hm⟩)
  -- Pointwise bound `|martonObj T₁ T₂ q - martonObj T₁' T₂' q| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂`
  have hpt : ∀ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ), IsPmf q →
      |martonObj T₁ T₂ q - martonObj T₁' T₂' q| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂ := by
    intro kW kU kV q hq
    -- Helper to build the conditional maximal coupling `J` for a single receiver
    have hbuild : ∀ {d kA kB : ℕ} (S S' : Fin m → Fin d → ℝ) (hS : IsStoch S) (hS' : IsStoch S')
        (ε : ℝ) (hε : ∀ x, tvDist (S x) (S' x) ≤ ε) (pABX : Fin kA × Fin kB × Fin m → ℝ) (hpABX : IsPmf pABX),
        ∃ J : Fin kA × Fin kB × Fin d × Fin d → ℝ, IsPmf J ∧
          ((fun aby : Fin kA × Fin kB × Fin d => ∑ y2, J (aby.1, aby.2.1, aby.2.2, y2)) =
            fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * S x aby.2.2) ∧
          ((fun aby : Fin kA × Fin kB × Fin d => ∑ y1, J (aby.1, aby.2.1, y1, aby.2.2)) =
            fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * S' x aby.2.2) ∧
          (entN (fun yy : Fin d × Fin d => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
           entN (fun y2 : Fin d => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2)) ≤ F_mod d ε) ∧
          (entN (fun yy : Fin d × Fin d => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
           entN (fun y1 : Fin d => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2)) ≤ F_mod d ε) := by
      intro d kA kB S S' hS hS' ε hε pABX hpABX
      have hspec := fun x => maxCouplingRow_spec ⟨hS.1 x, hS.2 x⟩ ⟨hS'.1 x, hS'.2 x⟩
      let J : Fin kA × Fin kB × Fin d × Fin d → ℝ := fun z =>
        ∑ x : Fin m, pABX (z.1, z.2.1, x) * maxCouplingRow (S x) (S' x) (z.2.2.1, z.2.2.2)
      have hJ_pmf : IsPmf J := ⟨fun z => Finset.sum_nonneg fun x _ => mul_nonneg (hpABX.1 _) ((hspec x).1 _), by
        simp only [J, Fintype.sum_prod_type]
        have h1 : ∀ a b, ∑ y1 : Fin d, ∑ y2 : Fin d, ∑ x : Fin m, pABX (a, b, x) * maxCouplingRow (S x) (S' x) (y1, y2) =
            ∑ x : Fin m, pABX (a, b, x) := fun a b => by
          have hi : ∀ y1, ∑ y2 : Fin d, ∑ x : Fin m, pABX (a, b, x) * maxCouplingRow (S x) (S' x) (y1, y2) =
              ∑ x : Fin m, pABX (a, b, x) * S x y1 := fun y1 => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hspec x).2.1 y1]
          simp_rw [hi]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hS.2 x, mul_one]
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpABX.2⟩
      have hm1 : (fun aby : Fin kA × Fin kB × Fin d => ∑ y2, J (aby.1, aby.2.1, aby.2.2, y2)) =
          fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * S x aby.2.2 := by
        ext ⟨a, b, y1⟩; simp only [J]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hspec x).2.1 y1]
      have hm2 : (fun aby : Fin kA × Fin kB × Fin d => ∑ y1, J (aby.1, aby.2.1, y1, aby.2.2)) =
          fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * S' x aby.2.2 := by
        ext ⟨a, b, y2⟩; simp only [J]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (hspec x).2.2.1 y2]
      let P12 : Fin d × Fin d → ℝ := fun yy => ∑ a, ∑ b, J (a, b, yy.1, yy.2)
      have hP12_pmf : IsPmf P12 := ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hJ_pmf.1 _, by
        simp only [P12, Fintype.sum_prod_type]
        calc ∑ y1 : Fin d, ∑ y2 : Fin d, ∑ a : Fin kA, ∑ b : Fin kB, J (a, b, y1, y2)
            = ∑ y1 : Fin d, ∑ a : Fin kA, ∑ y2 : Fin d, ∑ b : Fin kB, J (a, b, y1, y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin kA, ∑ y1 : Fin d, ∑ y2 : Fin d, ∑ b : Fin kB, J (a, b, y1, y2) := Finset.sum_comm
          _ = ∑ a : Fin kA, ∑ y1 : Fin d, ∑ b : Fin kB, ∑ y2 : Fin d, J (a, b, y1, y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin kA, ∑ b : Fin kB, ∑ y1 : Fin d, ∑ y2 : Fin d, J (a, b, y1, y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = 1 := by simpa [Fintype.sum_prod_type] using hJ_pmf.2⟩
      let pX : Fin m → ℝ := fun x => ∑ a, ∑ b, pABX (a, b, x)
      have hpX_sum : ∑ x : Fin m, pX x = 1 := by
        simp only [pX]
        calc ∑ x : Fin m, ∑ a : Fin kA, ∑ b : Fin kB, pABX (a, b, x)
            = ∑ a : Fin kA, ∑ x : Fin m, ∑ b : Fin kB, pABX (a, b, x) := Finset.sum_comm
          _ = ∑ a : Fin kA, ∑ b : Fin kB, ∑ x : Fin m, pABX (a, b, x) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = 1 := by simpa [Fintype.sum_prod_type] using hpABX.2
      have hP12_eq : ∀ y1 y2, P12 (y1, y2) = ∑ x : Fin m, pX x * maxCouplingRow (S x) (S' x) (y1, y2) := fun y1 y2 => by
        simp only [P12, J, pX, Finset.sum_mul]
        calc ∑ a : Fin kA, ∑ b : Fin kB, ∑ x : Fin m, pABX (a, b, x) * maxCouplingRow (S x) (S' x) (y1, y2)
            = ∑ a : Fin kA, ∑ x : Fin m, ∑ b : Fin kB, pABX (a, b, x) * maxCouplingRow (S x) (S' x) (y1, y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : Fin m, ∑ a : Fin kA, ∑ b : Fin kB, pABX (a, b, x) * maxCouplingRow (S x) (S' x) (y1, y2) := Finset.sum_comm
      have herr_le : (∑ y2 : Fin d, ∑ y1 : Fin d, if y2 = y1 then 0 else P12 (y1, y2)) ≤ ε := by
        simp_rw [hP12_eq]
        have hpull : ∀ y2 y1, (if y2 = y1 then (0 : ℝ) else ∑ x : Fin m, pX x * maxCouplingRow (S x) (S' x) (y1, y2)) =
            ∑ x : Fin m, if y2 = y1 then 0 else pX x * maxCouplingRow (S x) (S' x) (y1, y2) := fun _ _ => by split_ifs <;> simp
        simp_rw [hpull]
        have hsw : ∀ y2, ∑ y1 : Fin d, ∑ x : Fin m, (if y2 = y1 then (0 : ℝ) else pX x * maxCouplingRow (S x) (S' x) (y1, y2)) =
            ∑ x : Fin m, ∑ y1 : Fin d, if y2 = y1 then 0 else pX x * maxCouplingRow (S x) (S' x) (y1, y2) := fun _ => Finset.sum_comm
        simp_rw [hsw]; rw [Finset.sum_comm]
        have hrew : ∀ x : Fin m, (∑ y2 : Fin d, ∑ y1 : Fin d, if y2 = y1 then (0 : ℝ) else pX x * maxCouplingRow (S x) (S' x) (y1, y2)) =
            pX x * tvDist (S x) (S' x) := fun x => by
          rw [← (hspec x).2.2.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y1 _ => by split_ifs <;> simp
        simp_rw [hrew]
        calc ∑ x : Fin m, pX x * tvDist (S x) (S' x)
            ≤ ∑ x : Fin m, pX x * ε := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hε x) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpABX.1 _)
          _ = ε := by rw [← Finset.sum_mul, hpX_sum, one_mul]
      have hA : entN P12 - entN (fun y2 : Fin d => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2)) ≤ F_mod d ε := by
        have hEq : (fun y2 : Fin d => ∑ y1 : Fin d, P12 (y1, y2)) = fun y2 => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2) := by
          ext y2; simp only [P12]
          calc ∑ y1 : Fin d, ∑ a : Fin kA, ∑ b : Fin kB, J (a, b, y1, y2)
              = ∑ a : Fin kA, ∑ y1 : Fin d, ∑ b : Fin kB, J (a, b, y1, y2) := Finset.sum_comm
            _ = ∑ a : Fin kA, ∑ b : Fin kB, ∑ y1 : Fin d, J (a, b, y1, y2) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [← hEq]; exact entN_pair_cond_le_F_mod P12 hP12_pmf herr_le
      have hB : entN P12 - entN (fun y1 : Fin d => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2)) ≤ F_mod d ε := by
        let P21 : Fin d × Fin d → ℝ := fun yy => P12 (yy.2, yy.1)
        have hP21 : IsPmf P21 := ⟨fun _ => hP12_pmf.1 _, (Equiv.sum_comp (Equiv.prodComm _ _) P12).trans hP12_pmf.2⟩
        have hEP : entN P21 = entN P12 := by simp only [entN, P21]; exact Equiv.sum_comp (Equiv.prodComm _ _) (fun yy => Real.negMulLog (P12 yy))
        have hEq : (fun y1 : Fin d => ∑ y2 : Fin d, P21 (y2, y1)) = fun y1 => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2) := by
          ext y1; simp only [P21, P12]
          calc ∑ y2 : Fin d, ∑ a : Fin kA, ∑ b : Fin kB, J (a, b, y1, y2)
              = ∑ a : Fin kA, ∑ y2 : Fin d, ∑ b : Fin kB, J (a, b, y1, y2) := Finset.sum_comm
            _ = ∑ a : Fin kA, ∑ b : Fin kB, ∑ y2 : Fin d, J (a, b, y1, y2) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        have herr21 : (∑ y1 : Fin d, ∑ y2 : Fin d, if y1 = y2 then 0 else P21 (y2, y1)) ≤ ε := by
          have hsw : (∑ y1 : Fin d, ∑ y2 : Fin d, if y1 = y2 then 0 else P21 (y2, y1)) =
              ∑ y2 : Fin d, ∑ y1 : Fin d, if y2 = y1 then 0 else P12 (y1, y2) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y1 _ => by simp only [P21, eq_comm]
          rw [hsw]; exact herr_le
        have hf := entN_pair_cond_le_F_mod P21 hP21 herr21
        rwa [hEP, hEq] at hf
      exact ⟨J, hJ_pmf, hm1, hm2, hA, hB⟩
    let pWUX : Fin kW × Fin kU × Fin m → ℝ := fun z => ∑ v, q (z.1, z.2.1, v, z.2.2)
    have hpWUX : IsPmf pWUX := ⟨fun _ => Finset.sum_nonneg fun _ _ => hq.1 _, by
      simp only [pWUX, Fintype.sum_prod_type]
      have h1 : ∀ w u, ∑ x, ∑ v, q (w, u, v, x) = ∑ v, ∑ x, q (w, u, v, x) := fun _ _ => Finset.sum_comm
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    let pWVX : Fin kW × Fin kV × Fin m → ℝ := fun z => ∑ u, q (z.1, u, z.2.1, z.2.2)
    have hpWVX : IsPmf pWVX := ⟨fun _ => Finset.sum_nonneg fun _ _ => hq.1 _, by
      simp only [pWVX, Fintype.sum_prod_type]
      have h1 : ∀ w, ∑ v, ∑ x, ∑ u, q (w, u, v, x) = ∑ u, ∑ v, ∑ x, q (w, u, v, x) := fun w => by
        have hi : ∀ v, ∑ x, ∑ u, q (w, u, v, x) = ∑ u, ∑ x, q (w, u, v, x) := fun _ => Finset.sum_comm
        simp_rw [hi]; exact Finset.sum_comm
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
    rcases hbuild T₁ T₁' hT₁ hT₁' ε₁ hε₁ pWUX hpWUX with ⟨J₁, hJ₁, hm1_1, hm1_2, hA1, hB1⟩
    rcases hbuild T₂ T₂' hT₂ hT₂' ε₂ hε₂ pWVX hpWVX with ⟨J₂, hJ₂, hm2_1, hm2_2, hA2, hB2⟩
    have hm1_1' : (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ y2, J₁ (wuy.1, wuy.2.1, wuy.2.2, y2)) =
        fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁ x wuy.2.2 := by
      rw [hm1_1]; ext ⟨w, u, y⟩; simp only [pWUX, Finset.sum_mul]; exact Finset.sum_comm
    have hm1_2' : (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ y1, J₁ (wuy.1, wuy.2.1, y1, wuy.2.2)) =
        fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * T₁' x wuy.2.2 := by
      rw [hm1_2]; ext ⟨w, u, y⟩; simp only [pWUX, Finset.sum_mul]; exact Finset.sum_comm
    have hm2_1' : (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ z2, J₂ (wvz.1, wvz.2.1, wvz.2.2, z2)) =
        fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂ x wvz.2.2 := by
      rw [hm2_1]; ext ⟨w, v, z⟩; simp only [pWVX, Finset.sum_mul]; exact Finset.sum_comm
    have hm2_2' : (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ z1, J₂ (wvz.1, wvz.2.1, z1, wvz.2.2)) =
        fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * T₂' x wvz.2.2 := by
      rw [hm2_2]; ext ⟨w, v, z⟩; simp only [pWVX, Finset.sum_mul]; exact Finset.sum_comm
    exact martonObj_diff_le_of_couplings T₁ T₁' T₂ T₂' q (F_mod d₁ ε₁) (F_mod d₂ ε₂)
      (F_mod_nonneg d₁ hε1_nn) (F_mod_nonneg d₂ hε2_nn) J₁ hJ₁ hm1_1' hm1_2' hA1 hB1 J₂ hJ₂ hm2_1' hm2_2' hA2 hB2
  -- Take `sSup` over all `(kW, kU, kV, q)`
  let q0 : Fin 1 × Fin 1 × Fin 1 × Fin m → ℝ := fun z => if z.2.2.2 = ⟨0, hm⟩ then 1 else 0
  have hq0 : IsPmf q0 := ⟨fun z => by dsimp [q0]; split_ifs <;> norm_num, by
    simp only [q0, Fintype.sum_prod_type]; simp⟩
  have hne1 : {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ), IsPmf q ∧ v = martonObj T₁ T₂ q}.Nonempty :=
    ⟨martonObj T₁ T₂ q0, 1, 1, 1, q0, hq0, rfl⟩
  have hne2 : {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ), IsPmf q ∧ v = martonObj T₁' T₂' q}.Nonempty :=
    ⟨martonObj T₁' T₂' q0, 1, 1, 1, q0, hq0, rfl⟩
  have hbdd1 : BddAbove {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ), IsPmf q ∧ v = martonObj T₁ T₂ q} :=
    ⟨Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ), by rintro _ ⟨_, _, _, q, hq, rfl⟩; exact martonObj_le_log_sum hm T₁ hT₁ T₂ hT₂ q hq⟩
  have hbdd2 : BddAbove {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin m → ℝ), IsPmf q ∧ v = martonObj T₁' T₂' q} :=
    ⟨Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ), by rintro _ ⟨_, _, _, q, hq, rfl⟩; exact martonObj_le_log_sum hm T₁' hT₁' T₂' hT₂' q hq⟩
  have h1 : martonSumRate T₁ T₂ ≤ martonSumRate T₁' T₂' + (F_mod d₁ ε₁ + F_mod d₂ ε₂) := by
    apply csSup_le hne1; rintro _ ⟨kW, kU, kV, q, hq, rfl⟩
    have hd := hpt kW kU kV q hq; rw [abs_le] at hd
    have hmem : martonObj T₁' T₂' q ≤ martonSumRate T₁' T₂' := le_csSup hbdd2 ⟨kW, kU, kV, q, hq, rfl⟩
    linarith
  have h2 : martonSumRate T₁' T₂' ≤ martonSumRate T₁ T₂ + (F_mod d₁ ε₁ + F_mod d₂ ε₂) := by
    apply csSup_le hne2; rintro _ ⟨kW, kU, kV, q, hq, rfl⟩
    have hd := hpt kW kU kV q hq; rw [abs_le] at hd
    have hmem : martonObj T₁ T₂ q ≤ martonSumRate T₁ T₂ := le_csSup hbdd1 ⟨kW, kU, kV, q, hq, rfl⟩
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Operational Marton Sum-Rate Non-Additivity Gap Bound (`marton_sum_rate_nonadditivity_bound`):**
For any 2-receiver channel `(T₁, T₂)` within row TV distances `(ε₁, ε₂)` of ANY channel `(T₁', T₂')`
whose operational Marton sum-rate tensorizes (`martonSumRate_reg T₁' T₂' = martonSumRate T₁' T₂'`):
`0 ≤ martonSumRate_reg T₁ T₂ - martonSumRate T₁ T₂ ≤ 2 * (F_mod d₁ ε₁ + F_mod d₂ ε₂)`. -/
theorem marton_sum_rate_nonadditivity_bound {m d₁ d₂ : ℕ} (hm : 0 < m)
    (T₁ T₁' : Fin m → Fin d₁ → ℝ) (T₂ T₂' : Fin m → Fin d₂ → ℝ)
    (hT₁ : IsStoch T₁) (hT₁' : IsStoch T₁') (hT₂ : IsStoch T₂) (hT₂' : IsStoch T₂')
    (ε₁ ε₂ : ℝ) (hε₁ : ∀ x, tvDist (T₁ x) (T₁' x) ≤ ε₁) (hε₂ : ∀ x, tvDist (T₂ x) (T₂' x) ≤ ε₂)
    (htensor : martonSumRate_reg T₁' T₂' = martonSumRate T₁' T₂') :
    0 ≤ martonSumRate_reg T₁ T₂ - martonSumRate T₁ T₂ ∧
    martonSumRate_reg T₁ T₂ - martonSumRate T₁ T₂ ≤ 2 * (F_mod d₁ ε₁ + F_mod d₂ ε₂) := by
  have hε1_nn : 0 ≤ ε₁ := (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε₁ ⟨0, hm⟩)
  have hε2_nn : 0 ≤ ε₂ := (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hε₂ ⟨0, hm⟩)
  -- Step 1: Normalized `n`-letter continuity `|S_M(T^{\otimes n})/n - S_M(T'^{\otimes n})/n| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂`
  have htensor_cont : ∀ n : ℕ, 1 ≤ n →
      |martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) / (n : ℝ) -
       martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) / (n : ℝ)| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂ := by
    intro n hn
    have hm_n : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Helper to build the coordinatewise `n`-letter maximal coupling for a single receiver
    have hbuild_n : ∀ {d kA kB : ℕ} (S S' : Fin m → Fin d → ℝ) (hS : IsStoch S) (hS' : IsStoch S')
        (ε : ℝ) (hε : ∀ x, tvDist (S x) (S' x) ≤ ε)
        (pABX : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin m)) → ℝ) (hpABX : IsPmf pABX),
        ∃ J : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) → ℝ, IsPmf J ∧
          ((fun aby : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) => ∑ y2, J (aby.1, aby.2.1, aby.2.2, y2)) =
            fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * tensorChan S n x aby.2.2) ∧
          ((fun aby : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) => ∑ y1, J (aby.1, aby.2.1, y1, aby.2.2)) =
            fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * tensorChan S' n x aby.2.2) ∧
          (entN (fun yy : Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
           entN (fun y2 : Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2)) ≤ (n : ℝ) * F_mod d ε) ∧
          (entN (fun yy : Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
           entN (fun y1 : Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2)) ≤ (n : ℝ) * F_mod d ε) := by
      intro d kA kB S S' hS hS' ε hε pABX hpABX
      let eX := Fintype.equivFin (Fin n → Fin m)
      let eY := Fintype.equivFin (Fin n → Fin d)
      have hspec := fun x => maxCouplingRow_spec ⟨hS.1 x, hS.2 x⟩ ⟨hS'.1 x, hS'.2 x⟩
      let J : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) → ℝ := fun z =>
        ∑ x : Fin n → Fin m, pABX (z.1, z.2.1, eX x) *
          ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (eY.symm z.2.2.1 t, eY.symm z.2.2.2 t)
      have hprod_m1 : ∀ (x : Fin n → Fin m) (y1 : Fin n → Fin d),
          ∑ y2 : Fin n → Fin d, (∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t)) =
            ∏ t : Fin n, S (x t) (y1 t) := fun x y1 => by
        rw [← Fintype.prod_sum (fun t y => maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y))]
        exact Finset.prod_congr rfl fun t _ => (hspec (x t)).2.1 (y1 t)
      have hprod_m2 : ∀ (x : Fin n → Fin m) (y2 : Fin n → Fin d),
          ∑ y1 : Fin n → Fin d, (∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t)) =
            ∏ t : Fin n, S' (x t) (y2 t) := fun x y2 => by
        rw [← Fintype.prod_sum (fun t y => maxCouplingRow (S (x t)) (S' (x t)) (y, y2 t))]
        exact Finset.prod_congr rfl fun t _ => (hspec (x t)).2.2.1 (y2 t)
      have hm1 : (fun aby : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) => ∑ y2, J (aby.1, aby.2.1, aby.2.2, y2)) =
          fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * tensorChan S n x aby.2.2 := by
        ext ⟨a, b, y1⟩; simp only [J, tensorChan]; rw [← Equiv.sum_comp eX, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Equiv.sum_comp eY]
        simp only [eX, eY, Equiv.symm_apply_apply]; rw [hprod_m1 x]
      have hm2 : (fun aby : Fin kA × Fin kB × Fin (Fintype.card (Fin n → Fin d)) => ∑ y1, J (aby.1, aby.2.1, y1, aby.2.2)) =
          fun aby => ∑ x, pABX (aby.1, aby.2.1, x) * tensorChan S' n x aby.2.2 := by
        ext ⟨a, b, y2⟩; simp only [J, tensorChan]; rw [← Equiv.sum_comp eX, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, ← Equiv.sum_comp eY]
        simp only [eX, eY, Equiv.symm_apply_apply]; rw [hprod_m2 x]
      have hJ_pmf : IsPmf J := ⟨fun z => Finset.sum_nonneg fun x _ =>
          mul_nonneg (hpABX.1 _) (Finset.prod_nonneg fun t _ => (hspec _).1 _), by
        simp only [Fintype.sum_prod_type]
        have h1 : ∀ a b, ∑ y1, ∑ y2, J (a, b, y1, y2) = ∑ x, pABX (a, b, x) := fun a b => by
          have hi : ∀ y1, ∑ y2, J (a, b, y1, y2) = ∑ x, pABX (a, b, x) * tensorChan S n x y1 :=
            fun y1 => congr_fun hm1 (a, b, y1)
          simp_rw [hi]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (isStoch_tensorChan hS n).2 x, mul_one]
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hpABX.2⟩
      let pX : (Fin n → Fin m) → ℝ := fun x => ∑ a, ∑ b, pABX (a, b, eX x)
      have hpX_sum : ∑ x : Fin n → Fin m, pX x = 1 := by
        simp only [pX]; rw [Equiv.sum_comp eX (fun x => ∑ a, ∑ b, pABX (a, b, x))]
        rw [Finset.sum_comm]
        have h1 : ∑ a : Fin kA, ∑ x, ∑ b : Fin kB, pABX (a, b, x) =
            ∑ a : Fin kA, ∑ b : Fin kB, ∑ x, pABX (a, b, x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        simpa [Fintype.sum_prod_type] using h1.trans (by simpa [Fintype.sum_prod_type] using hpABX.2)
      let P12 : (Fin n → Fin d) × (Fin n → Fin d) → ℝ := fun yy =>
        ∑ x : Fin n → Fin m, pX x * ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (yy.1 t, yy.2 t)
      have hP12_match : ∀ y1 y2, (∑ a, ∑ b, J (a, b, eY y1, eY y2)) = P12 (y1, y2) := fun y1 y2 => by
        simp only [J, P12, pX, Finset.sum_mul, eY, Equiv.symm_apply_apply]
        calc ∑ a : Fin kA, ∑ b : Fin kB, ∑ x : Fin n → Fin m, pABX (a, b, eX x) * ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t)
            = ∑ a : Fin kA, ∑ x : Fin n → Fin m, ∑ b : Fin kB, pABX (a, b, eX x) * ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : Fin n → Fin m, ∑ a : Fin kA, ∑ b : Fin kB, pABX (a, b, eX x) * ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t) := Finset.sum_comm
      have hP12_pmf : IsPmf P12 := ⟨fun yy => Finset.sum_nonneg fun x _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpABX.1 _)
            (Finset.prod_nonneg fun t _ => (hspec _).1 _), by
        simp only [P12, Fintype.sum_prod_type]
        have h1 : ∀ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, ∑ x : Fin n → Fin m,
            pX x * ∏ t : Fin n, maxCouplingRow (S (x t)) (S' (x t)) (y1 t, y2 t) =
            ∑ x : Fin n → Fin m, pX x * ∏ t : Fin n, S (x t) (y1 t) := fun y1 => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hprod_m1 x y1]
        simp_rw [h1]; rw [Finset.sum_comm]
        have h2 : ∀ x : Fin n → Fin m, ∑ y1 : Fin n → Fin d, pX x * ∏ t : Fin n, S (x t) (y1 t) = pX x := fun x => by
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t y => S (x t) y), Finset.prod_eq_one fun t _ => hS.2 (x t), mul_one]
        simp_rw [h2]; exact hpX_sum⟩
      have hcoord_err : ∀ t : Fin n,
          (∑ b : Fin d, ∑ a : Fin d, if b = a then 0 else
            ∑ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) ≤ ε := by
        intro t
        have hcoord_P : ∀ a b : Fin d,
            (∑ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) =
            ∑ x : Fin n → Fin m, pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b) := fun a b => by
          simp only [P12]
          have hpull : ∀ y1 y2 : Fin n → Fin d,
              (if y1 t = a ∧ y2 t = b then ∑ x : Fin n → Fin m, pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (y1 s, y2 s) else 0) =
              ∑ x : Fin n → Fin m, if y1 t = a ∧ y2 t = b then pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (y1 s, y2 s) else 0 :=
            fun _ _ => by split_ifs <;> simp
          simp_rw [hpull]
          have hsw : ∀ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, ∑ x : Fin n → Fin m,
              (if y1 t = a ∧ y2 t = b then pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (y1 s, y2 s) else 0) =
              ∑ x : Fin n → Fin m, ∑ y2 : Fin n → Fin d,
              if y1 t = a ∧ y2 t = b then pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (y1 s, y2 s) else 0 :=
            fun _ => Finset.sum_comm
          simp_rw [hsw]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          let hsplit : (Fin n → Fin d) ≃ Fin d × ({s : Fin n // s ≠ t} → Fin d) :=
            { toFun := fun y => (y t, fun s => y s.1)
              invFun := fun z s => if h : s = t then z.1 else z.2 ⟨s, h⟩
              left_inv := fun y => by funext s; by_cases h : s = t <;> [subst h; simp [h]]; simp
              right_inv := fun ⟨c, r⟩ => Prod.ext (by simp) (funext fun s => by simp [s.2]) }
          rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a (fun a' _ hne => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
            (fun h => absurd (Finset.mem_univ a) h)]
          have hinner : ∀ r1 : ({s : Fin n // s ≠ t} → Fin d),
              (∑ y2 : Fin n → Fin d, if hsplit.symm (a, r1) t = a ∧ y2 t = b then
                pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (hsplit.symm (a, r1) s, y2 s) else 0) =
              pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b) * ∏ s : {s : Fin n // s ≠ t}, S (x s.1) (r1 s) := fun r1 => by
            rw [← Equiv.sum_comp hsplit.symm, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single b (fun b' _ hne => Finset.sum_eq_zero fun _ _ => by simp [hsplit, hne])
              (fun h => absurd (Finset.mem_univ b) h)]
            have hterm : ∀ r2 : ({s : Fin n // s ≠ t} → Fin d),
                (if hsplit.symm (a, r1) t = a ∧ hsplit.symm (b, r2) t = b then
                  pX x * ∏ s : Fin n, maxCouplingRow (S (x s)) (S' (x s)) (hsplit.symm (a, r1) s, hsplit.symm (b, r2) s) else 0) =
                pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b) *
                  ∏ s : {s : Fin n // s ≠ t}, maxCouplingRow (S (x s.1)) (S' (x s.1)) (r1 s, r2 s) := fun r2 => by
              have ha1 : hsplit.symm (a, r1) t = a := by simp [hsplit]
              have hb1 : hsplit.symm (b, r2) t = b := by simp [hsplit]
              rw [if_pos ⟨ha1, hb1⟩, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ha1, hb1, mul_assoc]
              congr 2
              rw [← Finset.prod_attach (Finset.univ.erase t)]
              refine Finset.prod_bij (fun s _ => ⟨s.1, (Finset.mem_erase.mp s.2).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun s1 _ s2 _ h => Subtype.ext (Subtype.mk.inj h))
                (fun s _ => ⟨⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩)
                (fun s _ => by simp [hsplit, (Finset.mem_erase.mp s.2).1])
            simp_rw [hterm, ← Finset.mul_sum,
              ← Fintype.prod_sum (fun (s : {s : Fin n // s ≠ t}) y => maxCouplingRow (S (x s.1)) (S' (x s.1)) (r1 s, y))]
            congr 1; exact Finset.prod_congr rfl fun s _ => (hspec (x s.1)).2.1 (r1 s)
          simp_rw [hinner, ← Finset.mul_sum, ← Fintype.prod_sum (fun (s : {s : Fin n // s ≠ t}) y => S (x s.1) y)]
          rw [Finset.prod_eq_one fun s _ => hS.2 (x s.1), mul_one]
        simp_rw [hcoord_P]
        have hpull : ∀ b a, (if b = a then (0 : ℝ) else ∑ x : Fin n → Fin m, pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b)) =
            ∑ x : Fin n → Fin m, if b = a then 0 else pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b) := fun _ _ => by split_ifs <;> simp
        simp_rw [hpull]
        have hsw : ∀ b, ∑ a : Fin d, ∑ x : Fin n → Fin m, (if b = a then (0 : ℝ) else pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b)) =
            ∑ x : Fin n → Fin m, ∑ a : Fin d, if b = a then 0 else pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b) := fun _ => Finset.sum_comm
        simp_rw [hsw]; rw [Finset.sum_comm]
        have hrew : ∀ x : Fin n → Fin m,
            (∑ b : Fin d, ∑ a : Fin d, if b = a then (0 : ℝ) else pX x * maxCouplingRow (S (x t)) (S' (x t)) (a, b)) =
            pX x * tvDist (S (x t)) (S' (x t)) := fun x => by
          rw [← (hspec (x t)).2.2.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        simp_rw [hrew]
        calc ∑ x : Fin n → Fin m, pX x * tvDist (S (x t)) (S' (x t))
            ≤ ∑ x : Fin n → Fin m, pX x * ε := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hε (x t)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hpABX.1 _)
          _ = ε := by rw [← Finset.sum_mul, hpX_sum, one_mul]
      have hEP12 : entN (fun yy : Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) = entN P12 := by
        simp only [entN]; rw [← Equiv.sum_comp (Equiv.prodCongr eY eY)]
        refine Finset.sum_congr rfl fun ⟨y1, y2⟩ _ => congrArg Real.negMulLog (hP12_match y1 y2)
      have hEY2 : entN (fun y2 => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2)) = entN (fun y2 => ∑ y1, P12 (y1, y2)) := by
        simp only [entN]; rw [← Equiv.sum_comp eY]
        refine Finset.sum_congr rfl fun y2 _ => congrArg Real.negMulLog ?_
        calc ∑ a : Fin kA, ∑ b : Fin kB, ∑ y1, J (a, b, y1, eY y2)
            = ∑ a : Fin kA, ∑ b : Fin kB, ∑ y1 : Fin n → Fin d, J (a, b, eY y1, eY y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Equiv.sum_comp eY _).symm
          _ = ∑ a : Fin kA, ∑ y1 : Fin n → Fin d, ∑ b : Fin kB, J (a, b, eY y1, eY y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y1 : Fin n → Fin d, ∑ a : Fin kA, ∑ b : Fin kB, J (a, b, eY y1, eY y2) := Finset.sum_comm
          _ = ∑ y1 : Fin n → Fin d, P12 (y1, y2) := Finset.sum_congr rfl fun y1 _ => hP12_match y1 y2
      have hEY1 : entN (fun y1 => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2)) = entN (fun y1 => ∑ y2, P12 (y1, y2)) := by
        simp only [entN]; rw [← Equiv.sum_comp eY]
        refine Finset.sum_congr rfl fun y1 _ => congrArg Real.negMulLog ?_
        calc ∑ a : Fin kA, ∑ b : Fin kB, ∑ y2, J (a, b, eY y1, y2)
            = ∑ a : Fin kA, ∑ b : Fin kB, ∑ y2 : Fin n → Fin d, J (a, b, eY y1, eY y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Equiv.sum_comp eY _).symm
          _ = ∑ a : Fin kA, ∑ y2 : Fin n → Fin d, ∑ b : Fin kB, J (a, b, eY y1, eY y2) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y2 : Fin n → Fin d, ∑ a : Fin kA, ∑ b : Fin kB, J (a, b, eY y1, eY y2) := Finset.sum_comm
          _ = ∑ y2 : Fin n → Fin d, P12 (y1, y2) := Finset.sum_congr rfl fun y2 _ => hP12_match y1 y2
      have hA : entN (fun yy : Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
          entN (fun y2 : Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, ∑ y1, J (a, b, y1, y2)) ≤ (n : ℝ) * F_mod d ε := by
        rw [hEP12, hEY2]
        refine (entN_cond_pi_le_sum n P12 hP12_pmf).trans ?_
        calc ∑ t : Fin n, _
            ≤ ∑ _t : Fin n, F_mod d ε := Finset.sum_le_sum fun t _ => by
              let Pt : Fin d × Fin d → ℝ := fun ab =>
                ∑ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, if y1 t = ab.1 ∧ y2 t = ab.2 then P12 (y1, y2) else 0
              have hPt_pmf : IsPmf Pt := ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact hP12_pmf.1 _; exact le_refl 0], by
                simp only [Pt, Fintype.sum_prod_type]
                have h1 : ∀ a, ∑ b : Fin d, ∑ y1, ∑ y2, (if y1 t = a ∧ y2 t = b then P12 (y1, y2) else 0) =
                    ∑ y1, ∑ y2, if y1 t = a then P12 (y1, y2) else 0 := fun a => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                  rw [Finset.sum_eq_single (y2 t) (fun b _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
                  by_cases h : y1 t = a <;> simp [h]
                simp_rw [h1]; rw [Finset.sum_comm]
                have h2 : ∀ y1, ∑ a : Fin d, ∑ y2, (if y1 t = a then P12 (y1, y2) else 0) = ∑ y2, P12 (y1, y2) := fun y1 => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => by
                    rw [Finset.sum_eq_single (y1 t) (fun a _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
                simp_rw [h2]; simpa [Fintype.sum_prod_type] using hP12_pmf.2⟩
              have hPt_m2 : (fun b : Fin d => ∑ a : Fin d, Pt (a, b)) =
                  fun b : Fin d => ∑ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, if y2 t = b then P12 (y1, y2) else 0 := by
                ext b; simp only [Pt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                rw [Finset.sum_eq_single (y1 t) (fun a _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
                by_cases h : y2 t = b <;> simp [h]
              have hf := entN_pair_cond_le_F_mod Pt hPt_pmf (hcoord_err t)
              rwa [hPt_m2] at hf
          _ = (n : ℝ) * F_mod d ε := by simp [Finset.sum_const, nsmul_eq_mul]
      have hB : entN (fun yy : Fin (Fintype.card (Fin n → Fin d)) × Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, J (a, b, yy.1, yy.2)) -
          entN (fun y1 : Fin (Fintype.card (Fin n → Fin d)) => ∑ a, ∑ b, ∑ y2, J (a, b, y1, y2)) ≤ (n : ℝ) * F_mod d ε := by
        rw [hEP12, hEY1]
        let P21 : (Fin n → Fin d) × (Fin n → Fin d) → ℝ := fun yy => P12 (yy.2, yy.1)
        have hP21 : IsPmf P21 := ⟨fun _ => hP12_pmf.1 _, (Equiv.sum_comp (Equiv.prodComm _ _) P12).trans hP12_pmf.2⟩
        have hEP : entN P21 = entN P12 := by simp only [entN, P21]; exact Equiv.sum_comp (Equiv.prodComm _ _) (fun yy => Real.negMulLog (P12 yy))
        rw [← hEP]
        refine (entN_cond_pi_le_sum n P21 hP21).trans ?_
        calc ∑ t : Fin n, _
            ≤ ∑ _t : Fin n, F_mod d ε := Finset.sum_le_sum fun t _ => by
              let Qt : Fin d × Fin d → ℝ := fun ab =>
                ∑ y2 : Fin n → Fin d, ∑ y1 : Fin n → Fin d, if y2 t = ab.1 ∧ y1 t = ab.2 then P21 (y2, y1) else 0
              have hQt_pmf : IsPmf Qt := ⟨fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact hP21.1 _; exact le_refl 0], by
                simp only [Qt, Fintype.sum_prod_type]
                have h1 : ∀ a, ∑ b : Fin d, ∑ y2, ∑ y1, (if y2 t = a ∧ y1 t = b then P21 (y2, y1) else 0) =
                    ∑ y2, ∑ y1, if y2 t = a then P21 (y2, y1) else 0 := fun a => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                  rw [Finset.sum_eq_single (y1 t) (fun b _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
                  by_cases h : y2 t = a <;> simp [h]
                simp_rw [h1]; rw [Finset.sum_comm]
                have h2 : ∀ y2, ∑ a : Fin d, ∑ y1, (if y2 t = a then P21 (y2, y1) else 0) = ∑ y1, P21 (y2, y1) := fun y2 => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => by
                    rw [Finset.sum_eq_single (y2 t) (fun a _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
                simp_rw [h2]; simpa [Fintype.sum_prod_type] using hP21.2⟩
              have hQt_m2 : (fun b : Fin d => ∑ a : Fin d, Qt (a, b)) =
                  fun b : Fin d => ∑ y2 : Fin n → Fin d, ∑ y1 : Fin n → Fin d, if y1 t = b then P21 (y2, y1) else 0 := by
                ext b; simp only [Qt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y2 _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
                rw [Finset.sum_eq_single (y2 t) (fun a _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
                by_cases h : y1 t = b <;> simp [h]
              have hQt_err : (∑ b : Fin d, ∑ a : Fin d, if b = a then 0 else Qt (a, b)) ≤ ε := by
                have hsw : (∑ b : Fin d, ∑ a : Fin d, if b = a then 0 else Qt (a, b)) =
                    ∑ a : Fin d, ∑ b : Fin d, if a = b then 0 else
                      ∑ y1 : Fin n → Fin d, ∑ y2 : Fin n → Fin d, if y1 t = b ∧ y2 t = a then P12 (y1, y2) else 0 := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  by_cases hab : a = b
                  · simp [hab]
                  · rw [if_neg (Ne.symm hab), if_neg hab]; simp only [Qt, P21]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => by simp only [and_comm]
                rw [hsw]; exact hcoord_err t
              have hf := entN_pair_cond_le_F_mod Qt hQt_pmf hQt_err
              rwa [hQt_m2] at hf
          _ = (n : ℝ) * F_mod d ε := by simp [Finset.sum_const, nsmul_eq_mul]
      exact ⟨J, hJ_pmf, hm1, hm2, hA, hB⟩
    have hpt_n : ∀ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ), IsPmf q →
        |martonObj (tensorChan T₁ n) (tensorChan T₂ n) q - martonObj (tensorChan T₁' n) (tensorChan T₂' n) q| ≤
          (n : ℝ) * F_mod d₁ ε₁ + (n : ℝ) * F_mod d₂ ε₂ := by
      intro kW kU kV q hq
      let pWUX : Fin kW × Fin kU × Fin (Fintype.card (Fin n → Fin m)) → ℝ := fun z => ∑ v, q (z.1, z.2.1, v, z.2.2)
      have hpWUX : IsPmf pWUX := ⟨fun _ => Finset.sum_nonneg fun _ _ => hq.1 _, by
        simp only [pWUX, Fintype.sum_prod_type]
        have h1 : ∀ w u, ∑ x, ∑ v, q (w, u, v, x) = ∑ v, ∑ x, q (w, u, v, x) := fun _ _ => Finset.sum_comm
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
      let pWVX : Fin kW × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ := fun z => ∑ u, q (z.1, u, z.2.1, z.2.2)
      have hpWVX : IsPmf pWVX := ⟨fun _ => Finset.sum_nonneg fun _ _ => hq.1 _, by
        simp only [pWVX, Fintype.sum_prod_type]
        have h1 : ∀ w, ∑ v, ∑ x, ∑ u, q (w, u, v, x) = ∑ u, ∑ v, ∑ x, q (w, u, v, x) := fun w => by
          have hi : ∀ v, ∑ x, ∑ u, q (w, u, v, x) = ∑ u, ∑ x, q (w, u, v, x) := fun _ => Finset.sum_comm
          simp_rw [hi]; exact Finset.sum_comm
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2⟩
      rcases hbuild_n T₁ T₁' hT₁ hT₁' ε₁ hε₁ pWUX hpWUX with ⟨J₁, hJ₁, hm1_1, hm1_2, hA1, hB1⟩
      rcases hbuild_n T₂ T₂' hT₂ hT₂' ε₂ hε₂ pWVX hpWVX with ⟨J₂, hJ₂, hm2_1, hm2_2, hA2, hB2⟩
      have hm1_1' : (fun wuy : Fin kW × Fin kU × Fin (Fintype.card (Fin n → Fin d₁)) => ∑ y2, J₁ (wuy.1, wuy.2.1, wuy.2.2, y2)) =
          fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * tensorChan T₁ n x wuy.2.2 := by
        rw [hm1_1]; ext ⟨w, u, y⟩; simp only [pWUX, Finset.sum_mul]; exact Finset.sum_comm
      have hm1_2' : (fun wuy : Fin kW × Fin kU × Fin (Fintype.card (Fin n → Fin d₁)) => ∑ y1, J₁ (wuy.1, wuy.2.1, y1, wuy.2.2)) =
          fun wuy => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * tensorChan T₁' n x wuy.2.2 := by
        rw [hm1_2]; ext ⟨w, u, y⟩; simp only [pWUX, Finset.sum_mul]; exact Finset.sum_comm
      have hm2_1' : (fun wvz : Fin kW × Fin kV × Fin (Fintype.card (Fin n → Fin d₂)) => ∑ z2, J₂ (wvz.1, wvz.2.1, wvz.2.2, z2)) =
          fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * tensorChan T₂ n x wvz.2.2 := by
        rw [hm2_1]; ext ⟨w, v, z⟩; simp only [pWVX, Finset.sum_mul]; exact Finset.sum_comm
      have hm2_2' : (fun wvz : Fin kW × Fin kV × Fin (Fintype.card (Fin n → Fin d₂)) => ∑ z1, J₂ (wvz.1, wvz.2.1, z1, wvz.2.2)) =
          fun wvz => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * tensorChan T₂' n x wvz.2.2 := by
        rw [hm2_2]; ext ⟨w, v, z⟩; simp only [pWVX, Finset.sum_mul]; exact Finset.sum_comm
      exact martonObj_diff_le_of_couplings (tensorChan T₁ n) (tensorChan T₁' n) (tensorChan T₂ n) (tensorChan T₂' n) q
        ((n : ℝ) * F_mod d₁ ε₁) ((n : ℝ) * F_mod d₂ ε₂)
        (mul_nonneg (Nat.cast_nonneg n) (F_mod_nonneg d₁ hε1_nn))
        (mul_nonneg (Nat.cast_nonneg n) (F_mod_nonneg d₂ hε2_nn))
        J₁ hJ₁ hm1_1' hm1_2' hA1 hB1 J₂ hJ₂ hm2_1' hm2_2' hA2 hB2
    let q0 : Fin 1 × Fin 1 × Fin 1 × Fin (Fintype.card (Fin n → Fin m)) → ℝ := fun z => if z.2.2.2 = ⟨0, hm_n⟩ then 1 else 0
    have hq0 : IsPmf q0 := ⟨fun z => by dsimp [q0]; split_ifs <;> norm_num, by simp only [q0, Fintype.sum_prod_type]; simp⟩
    have hne1 : {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ),
        IsPmf q ∧ v = martonObj (tensorChan T₁ n) (tensorChan T₂ n) q}.Nonempty :=
      ⟨martonObj (tensorChan T₁ n) (tensorChan T₂ n) q0, 1, 1, 1, q0, hq0, rfl⟩
    have hne2 : {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ),
        IsPmf q ∧ v = martonObj (tensorChan T₁' n) (tensorChan T₂' n) q}.Nonempty :=
      ⟨martonObj (tensorChan T₁' n) (tensorChan T₂' n) q0, 1, 1, 1, q0, hq0, rfl⟩
    have hbdd1 : BddAbove {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ),
        IsPmf q ∧ v = martonObj (tensorChan T₁ n) (tensorChan T₂ n) q} :=
      ⟨Real.log (Fintype.card (Fin n → Fin d₁) : ℝ) + Real.log (Fintype.card (Fin n → Fin d₂) : ℝ), by
        rintro _ ⟨_, _, _, q, hq, rfl⟩
        exact martonObj_le_log_sum hm_n _ (isStoch_tensorChan hT₁ n) _ (isStoch_tensorChan hT₂ n) q hq⟩
    have hbdd2 : BddAbove {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ),
        IsPmf q ∧ v = martonObj (tensorChan T₁' n) (tensorChan T₂' n) q} :=
      ⟨Real.log (Fintype.card (Fin n → Fin d₁) : ℝ) + Real.log (Fintype.card (Fin n → Fin d₂) : ℝ), by
        rintro _ ⟨_, _, _, q, hq, rfl⟩
        exact martonObj_le_log_sum hm_n _ (isStoch_tensorChan hT₁' n) _ (isStoch_tensorChan hT₂' n) q hq⟩
    have h1 : martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) ≤
        martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) + ((n : ℝ) * F_mod d₁ ε₁ + (n : ℝ) * F_mod d₂ ε₂) := by
      apply csSup_le hne1; rintro _ ⟨kW, kU, kV, q, hq, rfl⟩
      have hd := hpt_n kW kU kV q hq; rw [abs_le] at hd
      have hmem : martonObj (tensorChan T₁' n) (tensorChan T₂' n) q ≤ martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) :=
        le_csSup hbdd2 ⟨kW, kU, kV, q, hq, rfl⟩
      linarith
    have h2 : martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) ≤
        martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) + ((n : ℝ) * F_mod d₁ ε₁ + (n : ℝ) * F_mod d₂ ε₂) := by
      apply csSup_le hne2; rintro _ ⟨kW, kU, kV, q, hq, rfl⟩
      have hd := hpt_n kW kU kV q hq; rw [abs_le] at hd
      have hmem : martonObj (tensorChan T₁ n) (tensorChan T₂ n) q ≤ martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) :=
        le_csSup hbdd1 ⟨kW, kU, kV, q, hq, rfl⟩
      linarith
    rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, abs_le]
    constructor <;> linarith
  -- Step 2: Regularized continuity `|S_M^{(∞)}(T) - S_M^{(∞)}(T')| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂`
  have hbdd_reg : ∀ (S₁ : Fin m → Fin d₁ → ℝ) (S₂ : Fin m → Fin d₂ → ℝ), IsStoch S₁ → IsStoch S₂ →
      BddAbove {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = martonSumRate (tensorChan S₁ n) (tensorChan S₂ n) / (n : ℝ)} := by
    intro S₁ S₂ hS₁ hS₂
    refine ⟨Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ), ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have hm_n : 0 < Fintype.card (Fin n → Fin m) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hm⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    let q0 : Fin 1 × Fin 1 × Fin 1 × Fin (Fintype.card (Fin n → Fin m)) → ℝ := fun z => if z.2.2.2 = ⟨0, hm_n⟩ then 1 else 0
    have hq0 : IsPmf q0 := ⟨fun z => by dsimp [q0]; split_ifs <;> norm_num, by simp only [q0, Fintype.sum_prod_type]; simp⟩
    have hne : {v : ℝ | ∃ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin n → Fin m)) → ℝ),
        IsPmf q ∧ v = martonObj (tensorChan S₁ n) (tensorChan S₂ n) q}.Nonempty :=
      ⟨martonObj (tensorChan S₁ n) (tensorChan S₂ n) q0, 1, 1, 1, q0, hq0, rfl⟩
    apply csSup_le hne; rintro _ ⟨_, _, _, q, hq, rfl⟩
    have hle := martonObj_le_log_sum hm_n _ (isStoch_tensorChan hS₁ n) _ (isStoch_tensorChan hS₂ n) q hq
    have hc1 : (Fintype.card (Fin n → Fin d₁) : ℝ) = (d₁ : ℝ) ^ n := by simp [Fintype.card_fin]
    have hc2 : (Fintype.card (Fin n → Fin d₂) : ℝ) = (d₂ : ℝ) ^ n := by simp [Fintype.card_fin]
    rw [hc1, hc2, Real.log_pow, Real.log_pow] at hle
    linarith
  have hreg_cont : |martonSumRate_reg T₁ T₂ - martonSumRate_reg T₁' T₂'| ≤ F_mod d₁ ε₁ + F_mod d₂ ε₂ := by
    have hne1 : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) / (n : ℝ)}.Nonempty :=
      ⟨martonSumRate (tensorChan T₁ 1) (tensorChan T₂ 1) / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
    have hne2 : {v : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v = martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) / (n : ℝ)}.Nonempty :=
      ⟨martonSumRate (tensorChan T₁' 1) (tensorChan T₂' 1) / ((1 : ℕ) : ℝ), 1, le_refl 1, rfl⟩
    have h1 : martonSumRate_reg T₁ T₂ ≤ martonSumRate_reg T₁' T₂' + (F_mod d₁ ε₁ + F_mod d₂ ε₂) := by
      apply csSup_le hne1; rintro _ ⟨n, hn, rfl⟩
      have hd := htensor_cont n hn; rw [abs_le] at hd
      have hmem : martonSumRate (tensorChan T₁' n) (tensorChan T₂' n) / (n : ℝ) ≤ martonSumRate_reg T₁' T₂' :=
        le_csSup (hbdd_reg T₁' T₂' hT₁' hT₂') ⟨n, hn, rfl⟩
      linarith
    have h2 : martonSumRate_reg T₁' T₂' ≤ martonSumRate_reg T₁ T₂ + (F_mod d₁ ε₁ + F_mod d₂ ε₂) := by
      apply csSup_le hne2; rintro _ ⟨n, hn, rfl⟩
      have hd := htensor_cont n hn; rw [abs_le] at hd
      have hmem : martonSumRate (tensorChan T₁ n) (tensorChan T₂ n) / (n : ℝ) ≤ martonSumRate_reg T₁ T₂ :=
        le_csSup (hbdd_reg T₁ T₂ hT₁ hT₂) ⟨n, hn, rfl⟩
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Step 3: `martonSumRate T₁ T₂ = martonSumRate (tensorChan T₁ 1) (tensorChan T₂ 1) ≤ martonSumRate_reg T₁ T₂`
  have h1_eq : martonSumRate (tensorChan T₁ 1) (tensorChan T₂ 1) = martonSumRate T₁ T₂ := by
    let eX : Fin (Fintype.card (Fin 1 → Fin m)) ≃ Fin m :=
      (Fintype.equivFin (Fin 1 → Fin m)).symm.trans (Equiv.funUnique (Fin 1) (Fin m))
    let eY1 : Fin (Fintype.card (Fin 1 → Fin d₁)) ≃ Fin d₁ :=
      (Fintype.equivFin (Fin 1 → Fin d₁)).symm.trans (Equiv.funUnique (Fin 1) (Fin d₁))
    let eY2 : Fin (Fintype.card (Fin 1 → Fin d₂)) ≃ Fin d₂ :=
      (Fintype.equivFin (Fin 1 → Fin d₂)).symm.trans (Equiv.funUnique (Fin 1) (Fin d₂))
    have hT1_1 : ∀ x y, tensorChan T₁ 1 x y = T₁ (eX x) (eY1 y) := fun x y => by
      simp [tensorChan, eX, eY1]
    have hT2_1 : ∀ x y, tensorChan T₂ 1 x y = T₂ (eX x) (eY2 y) := fun x y => by
      simp [tensorChan, eX, eY2]
    have hobj_eq : ∀ (kW kU kV : ℕ) (q : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin 1 → Fin m)) → ℝ),
        martonObj (tensorChan T₁ 1) (tensorChan T₂ 1) q =
        martonObj T₁ T₂ (fun z => q (z.1, z.2.1, z.2.2.1, eX.symm z.2.2.2)) := by
      intro kW kU kV q
      dsimp only [martonObj]
      have hsumX : ∀ (f : Fin (Fintype.card (Fin 1 → Fin m)) → ℝ), (∑ x, f x) = ∑ x : Fin m, f (eX.symm x) :=
        fun f => (Equiv.sum_comp eX.symm f).symm
      have hEY : entN (fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * tensorChan T₁ 1 x y) =
          entN (fun y => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, eX.symm x) * T₁ x y) := by
        simp only [entN]; rw [← Equiv.sum_comp eY1.symm]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT1_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEZ : entN (fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, x) * tensorChan T₂ 1 x z) =
          entN (fun z => ∑ w, ∑ u, ∑ v, ∑ x, q (w, u, v, eX.symm x) * T₂ x z) := by
        simp only [entN]; rw [← Equiv.sum_comp eY2.symm]
        refine Finset.sum_congr rfl fun z _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT2_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEWY : entN (fun wy : Fin kW × _ => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, x) * tensorChan T₁ 1 x wy.2) =
          entN (fun wy : Fin kW × Fin d₁ => ∑ u, ∑ v, ∑ x, q (wy.1, u, v, eX.symm x) * T₁ x wy.2) := by
        simp only [entN, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Equiv.sum_comp eY1.symm]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT1_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEWZ : entN (fun wz : Fin kW × _ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, x) * tensorChan T₂ 1 x wz.2) =
          entN (fun wz : Fin kW × Fin d₂ => ∑ u, ∑ v, ∑ x, q (wz.1, u, v, eX.symm x) * T₂ x wz.2) := by
        simp only [entN, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Equiv.sum_comp eY2.symm]
        refine Finset.sum_congr rfl fun z _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT2_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEWUY : entN (fun wuy : Fin kW × Fin kU × _ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, x) * tensorChan T₁ 1 x wuy.2.2) =
          entN (fun wuy : Fin kW × Fin kU × Fin d₁ => ∑ v, ∑ x, q (wuy.1, wuy.2.1, v, eX.symm x) * T₁ x wuy.2.2) := by
        simp only [entN, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.sum_comp eY1.symm]
        refine Finset.sum_congr rfl fun y _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT1_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEWVZ : entN (fun wvz : Fin kW × Fin kV × _ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, x) * tensorChan T₂ 1 x wvz.2.2) =
          entN (fun wvz : Fin kW × Fin kV × Fin d₂ => ∑ u, ∑ x, q (wvz.1, u, wvz.2.1, eX.symm x) * T₂ x wvz.2.2) := by
        simp only [entN, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
        rw [← Equiv.sum_comp eY2.symm]
        refine Finset.sum_congr rfl fun z _ => congrArg Real.negMulLog ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hsumX]; refine Finset.sum_congr rfl fun x _ => by rw [hT2_1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hEW : (fun w : Fin kW => ∑ u, ∑ v, ∑ x, q (w, u, v, x)) = fun w => ∑ u, ∑ v, ∑ x, q (w, u, v, eX.symm x) := by
        ext w; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsumX _
      have hEWU : (fun wu : Fin kW × Fin kU => ∑ v, ∑ x, q (wu.1, wu.2, v, x)) = fun wu => ∑ v, ∑ x, q (wu.1, wu.2, v, eX.symm x) := by
        ext ⟨w, u⟩; refine Finset.sum_congr rfl fun v _ => hsumX _
      have hEWV : (fun wv : Fin kW × Fin kV => ∑ u, ∑ x, q (wv.1, u, wv.2, x)) = fun wv => ∑ u, ∑ x, q (wv.1, u, wv.2, eX.symm x) := by
        ext ⟨w, v⟩; refine Finset.sum_congr rfl fun u _ => hsumX _
      have hEWUV : (fun wuv : Fin kW × Fin kU × Fin kV => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, x)) =
          fun wuv => ∑ x, q (wuv.1, wuv.2.1, wuv.2.2, eX.symm x) := by
        ext ⟨w, u, v⟩; exact hsumX _
      rw [hEY, hEZ, hEWY, hEWZ, hEWUY, hEWVZ, hEW, hEWU, hEWV, hEWUV]
    dsimp only [martonSumRate]
    congr 1; ext v; change (∃ kW kU kV q, _) ↔ (∃ kW kU kV q, _)
    constructor
    · rintro ⟨kW, kU, kV, q, hq, rfl⟩
      refine ⟨kW, kU, kV, fun z => q (z.1, z.2.1, z.2.2.1, eX.symm z.2.2.2), ?_, hobj_eq kW kU kV q⟩
      refine ⟨fun z => hq.1 _, ?_⟩
      simp only [Fintype.sum_prod_type]
      have h1 : ∀ w u v, ∑ x : Fin m, q (w, u, v, eX.symm x) = ∑ x, q (w, u, v, x) :=
        fun w u v => Equiv.sum_comp eX.symm (fun x => q (w, u, v, x))
      simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
    · rintro ⟨kW, kU, kV, q, hq, rfl⟩
      let q' : Fin kW × Fin kU × Fin kV × Fin (Fintype.card (Fin 1 → Fin m)) → ℝ := fun z => q (z.1, z.2.1, z.2.2.1, eX z.2.2.2)
      refine ⟨kW, kU, kV, q', ⟨fun _ => hq.1 _, ?_⟩, ?_⟩
      · simp only [q', Fintype.sum_prod_type]
        have h1 : ∀ w u v, ∑ x, q (w, u, v, eX x) = ∑ x : Fin m, q (w, u, v, x) :=
          fun w u v => Equiv.sum_comp eX (fun x => q (w, u, v, x))
        simp_rw [h1]; simpa [Fintype.sum_prod_type] using hq.2
      · rw [hobj_eq kW kU kV q']; congr 1; ext ⟨w, u, v, x⟩; simp [q']
  have h1_le : martonSumRate T₁ T₂ ≤ martonSumRate_reg T₁ T₂ := by
    have hmem := le_csSup (hbdd_reg T₁ T₂ hT₁ hT₂) ⟨1, le_refl 1, rfl⟩
    rw [h1_eq] at hmem; simpa [martonSumRate_reg] using hmem
  have hM1 := marton_sum_rate_tv_continuity hm T₁ T₁' T₂ T₂' hT₁ hT₁' hT₂ hT₂' ε₁ ε₂ hε₁ hε₂
  rw [abs_le] at hM1 hreg_cont
  exact ⟨by linarith, by linarith⟩

end CoupledKLCardinality

#print axioms CoupledKLCardinality.G_gen_cardinality_reduction_strict
#print axioms CoupledKLCardinality.G_gen_cardinality_reduction
#print axioms CoupledKLCardinality.G_T_cardinality_reduction
#print axioms CoupledKLCardinality.AGN_2019_theorem3
#print axioms CoupledKLCardinality.AGN_2019_theorem3_full
#print axioms CoupledKLCardinality.two_receiver_rank_bound_sharp
#print axioms CoupledKLCardinality.finrank_weighted_coupling_eq
#print axioms CoupledKLCardinality.G_k_subset_cardinality_reduction
#print axioms CoupledKLCardinality.G_k_chain_rule
#print axioms CoupledKLCardinality.G_k_common_component_approx
#print axioms CoupledKLCardinality.condEntCY_le_fano
#print axioms CoupledKLCardinality.G_k_common_component_exact
#print axioms CoupledKLCardinality.k_receiver_product_bound_sharp
#print axioms CoupledKLCardinality.M_common_component_approx
#print axioms CoupledKLCardinality.G_k_common_component_exact_card
#print axioms CoupledKLCardinality.entN_tv_continuity
#print axioms CoupledKLCardinality.G_k_tv_continuity
#print axioms CoupledKLCardinality.M_tv_continuity
#print axioms CoupledKLCardinality.surrogate_optimizer_guarantee
#print axioms CoupledKLCardinality.tensor_power_receiverRank
#print axioms CoupledKLCardinality.tensor_power_commonObsDim
#print axioms CoupledKLCardinality.G_k_tensor_power_cardinality_reduction
#print axioms CoupledKLCardinality.G_k_tensor_power_tv_continuity
#print axioms CoupledKLCardinality.M_tensor_power_tv_continuity
#print axioms CoupledKLCardinality.M_reg_tv_continuity
#print axioms CoupledKLCardinality.deterministic_tensorizes
#print axioms CoupledKLCardinality.near_deterministic_nonadditivity_bound
#print axioms CoupledKLCardinality.noisy_product_tensorizes
#print axioms CoupledKLCardinality.near_noisy_product_nonadditivity_bound
#print axioms CoupledKLCardinality.continuity_modulus_sharp
#print axioms CoupledKLCardinality.additive_threshold_necessary_singleton
#print axioms CoupledKLCardinality.surrogate_factor_two_sharp
#print axioms CoupledKLCardinality.common_obs_noisy_sharp
#print axioms CoupledKLCardinality.marton_sum_rate_tv_continuity
#print axioms CoupledKLCardinality.marton_sum_rate_nonadditivity_bound
