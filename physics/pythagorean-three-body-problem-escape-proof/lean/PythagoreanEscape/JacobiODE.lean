import PythagoreanEscape.Vec2
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exact Jacobi Coordinates, Equations of Motion, and Energy Conservation

Defines the exact 8D Jacobi-coordinate ODEs for Burrau's Pythagorean three-body problem
(`m₁ = 3, m₂ = 4, m₃ = 5`, `G = 1`), binary energy `E23`, binary angular momentum `L23`,
total energy `totalEnergy`, and proves exact conservation `totalEnergy(t) = totalEnergy(T)`
and the tidal-torque identity `d/dt L23 = (20/3) * (-r × R) * (|d₁|⁻³ - |d₂|⁻³)`.
-/

noncomputable section

namespace PythagoreanEscape

/-- Pairwise displacement `d₀ = q₃ - q₂ = r`. -/
def d0 (r : Vec2) : Vec2 := r

/-- Pairwise displacement `d₁ = q₂ - q₁ = -R - (5/9) r`. -/
def d1 (r R : Vec2) : Vec2 := -R - ((5 / 9 : ℝ) • r)

/-- Pairwise displacement `d₂ = q₃ - q₁ = -R + (4/9) r`. -/
def d2 (r R : Vec2) : Vec2 := -R + ((4 / 9 : ℝ) • r)

/-- Exact Jacobi acceleration `r̈ = -9 d₀/|d₀|³ + 3 (d₁/|d₁|³ - d₂/|d₂|³)`. -/
noncomputable def acc_r (r R : Vec2) : Vec2 :=
  ((-9 : ℝ) / norm2 (d0 r) ^ 3) • d0 r +
    ((3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R -
    ((3 : ℝ) / norm2 (d2 r R) ^ 3) • d2 r R

/-- Exact Jacobi acceleration `R̈ = (16/3) d₁/|d₁|³ + (20/3) d₂/|d₂|³`. -/
noncomputable def acc_R (r R : Vec2) : Vec2 :=
  ((16 / 3 : ℝ) / norm2 (d1 r R) ^ 3) • d1 r R +
    ((20 / 3 : ℝ) / norm2 (d2 r R) ^ 3) • d2 r R

/-- Binary energy `E₂₃ = (10/9) |ṙ|² - 20 / |r|`. -/
noncomputable def E23 (r r' : Vec2) : ℝ :=
  (10 / 9 : ℝ) * normSq r' - 20 / norm2 r

/-- Binary angular momentum `L₂₃ = (20/9) (r × ṙ)`. -/
def L23 (r r' : Vec2) : ℝ :=
  (20 / 9 : ℝ) * cross r r'

/-- Total energy `E = (10/9)|ṙ|² + (9/8)|Ṙ|² - 20/|d₀| - 12/|d₁| - 15/|d₂|`. -/
noncomputable def totalEnergy (r r' R R' : Vec2) : ℝ :=
  (10 / 9 : ℝ) * normSq r' + (9 / 8 : ℝ) * normSq R' -
    20 / norm2 (d0 r) - 12 / norm2 (d1 r R) - 15 / norm2 (d2 r R)

/-- Exact conserved energy of Burrau's Pythagorean three-body initial-value problem. -/
def pythagoreanEnergy : ℝ := -769 / 60

/-- Exact energy decomposition `E = E₂₃ + (9/8)|Ṙ|² - 12/|d₁| - 15/|d₂|`. -/
lemma totalEnergy_eq_E23 (r r' R R' : Vec2) :
    totalEnergy r r' R R' = E23 r r' + (9 / 8 : ℝ) * normSq R' -
      12 / norm2 (d1 r R) - 15 / norm2 (d2 r R) := by
  unfold totalEnergy E23 d0
  ring

/-- A collision-free `C²` solution of the Pythagorean three-body Jacobi ODEs on a set `S ⊆ ℝ`. -/
structure IsJacobiSolution (r r' R R' : ℝ → Vec2) (S : Set ℝ) : Prop where
  deriv_r : ∀ t ∈ S, HasDerivAt r (r' t) t
  deriv_r' : ∀ t ∈ S, HasDerivAt r' (acc_r (r t) (R t)) t
  deriv_R : ∀ t ∈ S, HasDerivAt R (R' t) t
  deriv_R' : ∀ t ∈ S, HasDerivAt R' (acc_R (r t) (R t)) t
  d0_pos : ∀ t ∈ S, 0 < norm2 (d0 (r t))
  d1_pos : ∀ t ∈ S, 0 < norm2 (d1 (r t) (R t))
  d2_pos : ∀ t ∈ S, 0 < norm2 (d2 (r t) (R t))

/-- Exact zero derivative of `totalEnergy` along any Jacobi solution. -/
theorem hasDerivAt_totalEnergy {r r' R R' : ℝ → Vec2} {S : Set ℝ}
    (hsol : IsJacobiSolution r r' R R' S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => totalEnergy (r s) (r' s) (R s) (R' s)) 0 t := by
  have hr := hsol.deriv_r t ht
  have hr' := hsol.deriv_r' t ht
  have hR := hsol.deriv_R t ht
  have hR' := hsol.deriv_R' t ht
  have hd0_pos := hsol.d0_pos t ht
  have hd1_pos := hsol.d1_pos t ht
  have hd2_pos := hsol.d2_pos t ht
  have hd1_deriv : HasDerivAt (fun s => d1 (r s) (R s)) (-R' t - (5 / 9 : ℝ) • r' t) t :=
    hR.neg.sub (hr.const_smul (5 / 9 : ℝ))
  have hd2_deriv : HasDerivAt (fun s => d2 (r s) (R s)) (-R' t + (4 / 9 : ℝ) • r' t) t :=
    hR.neg.add (hr.const_smul (4 / 9 : ℝ))
  have hK1 := (hasDerivAt_normSq hr').const_mul (10 / 9 : ℝ)
  have hK2 := (hasDerivAt_normSq hR').const_mul (9 / 8 : ℝ)
  have hU0 := (hasDerivAt_inv_norm2 hr hd0_pos).const_mul (20 : ℝ)
  have hU1 := (hasDerivAt_inv_norm2 hd1_deriv hd1_pos).const_mul (12 : ℝ)
  have hU2 := (hasDerivAt_inv_norm2 hd2_deriv hd2_pos).const_mul (15 : ℝ)
  have hcomb := (((hK1.add hK2).sub hU0).sub hU1).sub hU2
  have hfun : (fun s => totalEnergy (r s) (r' s) (R s) (R' s)) =
      (((((fun y => (10 / 9 : ℝ) * normSq (r' y)) + fun y => (9 / 8 : ℝ) * normSq (R' y)) -
        fun y => 20 * (norm2 (r y))⁻¹) - fun y => 12 * (norm2 (d1 (r y) (R y)))⁻¹) -
        fun y => 15 * (norm2 (d2 (r y) (R y)))⁻¹) := by
    ext s
    unfold totalEnergy d0
    simp only [Pi.add_apply, Pi.sub_apply, div_eq_mul_inv]
  rw [hfun]
  exact hcomb.congr_deriv (by
    unfold acc_r acc_R d0 d1 d2 dot
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring)

/-- Energy conservation along any Jacobi solution on an interval `[T, b]`. -/
theorem totalEnergy_eq_of_Icc {r r' R R' : ℝ → Vec2} {S : Set ℝ}
    (hsol : IsJacobiSolution r r' R R' S) {T b : ℝ} (hTb : T ≤ b)
    (hsub : Set.Icc T b ⊆ S) :
    totalEnergy (r b) (r' b) (R b) (R' b) = totalEnergy (r T) (r' T) (R T) (R' T) := by
  let Efun : ℝ → ℝ := fun s => totalEnergy (r s) (r' s) (R s) (R' s)
  have hd : ∀ t ∈ Set.Icc T b, HasDerivAt Efun 0 t :=
    fun t ht => hasDerivAt_totalEnergy hsol (hsub ht)
  have hmono : MonotoneOn Efun (Set.Icc T b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc T b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
  have hanti : AntitoneOn Efun (Set.Icc T b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc T b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
  exact le_antisymm
    (hanti (Set.left_mem_Icc.mpr hTb) (Set.right_mem_Icc.mpr hTb) hTb)
    (hmono (Set.left_mem_Icc.mpr hTb) (Set.right_mem_Icc.mpr hTb) hTb)

/-- Exact tidal torque identity:
`d/dt L₂₃(t) = (20/3) * (-cross (r t) (R t)) * (|d₁|⁻³ - |d₂|⁻³)`. -/
theorem hasDerivAt_L23 {r r' R R' : ℝ → Vec2} {S : Set ℝ}
    (hsol : IsJacobiSolution r r' R R' S) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s => L23 (r s) (r' s))
      ((20 / 3 : ℝ) * (-cross (r t) (R t)) *
        ((norm2 (d1 (r t) (R t)) ^ 3)⁻¹ - (norm2 (d2 (r t) (R t)) ^ 3)⁻¹)) t := by
  have h := (hasDerivAt_cross (hsol.deriv_r t ht) (hsol.deriv_r' t ht)).const_mul (20 / 9 : ℝ)
  exact h.congr_deriv (by
    unfold acc_r d0 d1 d2 cross
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring)

/-- Exact initial energy of Burrau's Pythagorean three-body problem:
`r(0) = (3, 0)`, `R(0) = (4/3, 4)`, `ṙ(0) = Ṙ(0) = (0, 0)` has `E = -769 / 60`. -/
theorem initial_energy_eq :
    totalEnergy (3, 0) (0, 0) (4 / 3, 4) (0, 0) = pythagoreanEnergy := by
  have hd0 : norm2 (d0 (3, 0)) = 3 := by
    unfold norm2 normSq d0
    rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd1 : norm2 (d1 (3, 0) (4 / 3, 4)) = 5 := by
    unfold norm2 normSq d1
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [show (-(4 / 3 : ℝ) - 5 / 9 * 3) ^ 2 + (-4 - 5 / 9 * 0) ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hd2 : norm2 (d2 (3, 0) (4 / 3, 4)) = 4 := by
    unfold norm2 normSq d2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    rw [show (-(4 / 3 : ℝ) + 4 / 9 * 3) ^ 2 + (-4 + 4 / 9 * 0) ^ 2 = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  unfold totalEnergy pythagoreanEnergy normSq
  rw [hd0, hd1, hd2]
  norm_num

/-- Exact energy at time `T ≥ 0` for any collision-free Jacobi solution starting from
Burrau's initial state at `t = 0`. -/
theorem totalEnergy_at_T_of_initial {r r' R R' : ℝ → Vec2} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsJacobiSolution r r' R R' (Set.Icc 0 T))
    (hr0 : r 0 = (3, 0)) (hr'0 : r' 0 = (0, 0))
    (hR0 : R 0 = (4 / 3, 4)) (hR'0 : R' 0 = (0, 0)) :
    totalEnergy (r T) (r' T) (R T) (R' T) = pythagoreanEnergy := by
  rw [totalEnergy_eq_of_Icc hsol hT Set.Subset.rfl, hr0, hr'0, hR0, hR'0]
  exact initial_energy_eq

end PythagoreanEscape
