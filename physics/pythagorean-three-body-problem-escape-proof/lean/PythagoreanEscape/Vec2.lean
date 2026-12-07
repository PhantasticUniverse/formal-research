import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Euclidean Vector Algebra & Calculus Primitives

Lightweight `ℝ × ℝ` vector operations (`dot`, `cross`, `normSq`, `norm2`), Cauchy–Schwarz,
triangle inequalities, and `HasDerivAt` rules for norms, radial speeds, and cross products.
-/

namespace PythagoreanEscape

/-- Planar vector in `ℝ²`. -/
abbrev Vec2 := ℝ × ℝ

/-- Standard Euclidean inner product on `ℝ²`. -/
def dot (u v : Vec2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar scalar cross product `u × v = u₁ v₂ - u₂ v₁`. -/
def cross (u v : Vec2) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean norm `|u|²`. -/
def normSq (u : Vec2) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Euclidean norm `|u| = √(u₁² + u₂²)`. -/
noncomputable def norm2 (u : Vec2) : ℝ := Real.sqrt (normSq u)

lemma normSq_nonneg (u : Vec2) : 0 ≤ normSq u := by
  unfold normSq; positivity

lemma norm2_nonneg (u : Vec2) : 0 ≤ norm2 u :=
  Real.sqrt_nonneg _

lemma norm2_sq (u : Vec2) : norm2 u ^ 2 = normSq u :=
  Real.sq_sqrt (normSq_nonneg u)

lemma normSq_pos_iff (u : Vec2) : 0 < normSq u ↔ 0 < norm2 u := by
  constructor
  · intro h; exact Real.sqrt_pos.mpr h
  · intro h; exact Real.sqrt_pos.mp h

lemma norm2_pos_iff_ne_zero (u : Vec2) : 0 < norm2 u ↔ u ≠ (0, 0) := by
  rw [← normSq_pos_iff, normSq]
  constructor
  · intro h h0
    subst h0
    norm_num at h
  · intro h
    by_contra hle
    push Not at hle
    have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact h (Prod.ext h1 h2)

lemma dot_sq_add_cross_sq (u v : Vec2) :
    dot u v ^ 2 + cross u v ^ 2 = normSq u * normSq v := by
  unfold dot cross normSq
  ring

lemma abs_dot_le (u v : Vec2) : |dot u v| ≤ norm2 u * norm2 v := by
  have h1 : dot u v ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    nlinarith [dot_sq_add_cross_sq u v, sq_nonneg (cross u v)]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm2_nonneg u) (norm2_nonneg v))] at h2
  exact h2

lemma abs_cross_le (u v : Vec2) : |cross u v| ≤ norm2 u * norm2 v := by
  have h1 : cross u v ^ 2 ≤ (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    nlinarith [dot_sq_add_cross_sq u v, sq_nonneg (dot u v)]
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm2_nonneg u) (norm2_nonneg v))] at h2
  exact h2

lemma norm2_neg (u : Vec2) : norm2 (-u) = norm2 u := by
  unfold norm2 normSq
  congr 1
  simp [Prod.fst_neg, Prod.snd_neg]

lemma norm2_smul (c : ℝ) (u : Vec2) : norm2 (c • u) = |c| * norm2 u := by
  unfold norm2 normSq
  have h : (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
  change Real.sqrt ((c * u.1) ^ 2 + (c * u.2) ^ 2) = |c| * Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma norm2_add_le (u v : Vec2) : norm2 (u + v) ≤ norm2 u + norm2 v := by
  have h1 : normSq (u + v) ≤ (norm2 u + norm2 v) ^ 2 := by
    have hdot : dot u v ≤ norm2 u * norm2 v := le_trans (le_abs_self _) (abs_dot_le u v)
    have hexp : normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
      unfold normSq dot
      change (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2 = _
      ring
    rw [hexp, add_sq, norm2_sq, norm2_sq]
    linarith
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (add_nonneg (norm2_nonneg u) (norm2_nonneg v))] at h2
  exact h2

lemma norm2_sub_ge (u v : Vec2) : norm2 u - norm2 v ≤ norm2 (u - v) := by
  have h := norm2_add_le (u - v) v
  rw [sub_add_cancel] at h
  linarith

lemma abs_norm2_sub_le (u v : Vec2) : |norm2 u - norm2 v| ≤ norm2 (u - v) := by
  rw [abs_le]
  constructor
  · have h := norm2_sub_ge v u
    have heq : v - u = -(u - v) := by ext <;> simp
    rw [heq, norm2_neg] at h
    linarith
  · exact norm2_sub_ge u v

lemma hasDerivAt_dot {f g : ℝ → Vec2} {f' g' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  have hf1 : HasDerivAt (fun s => (f s).1) f'.1 t := hf.fst
  have hf2 : HasDerivAt (fun s => (f s).2) f'.2 t := hf.snd
  have hg1 : HasDerivAt (fun s => (g s).1) g'.1 t := hg.fst
  have hg2 : HasDerivAt (fun s => (g s).2) g'.2 t := hg.snd
  have h := (hf1.mul hg1).add (hf2.mul hg2)
  exact h.congr_deriv (by unfold dot; ring)

lemma hasDerivAt_cross {f g : ℝ → Vec2} {f' g' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => cross (f s) (g s)) (cross f' (g t) + cross (f t) g') t := by
  have hf1 : HasDerivAt (fun s => (f s).1) f'.1 t := hf.fst
  have hf2 : HasDerivAt (fun s => (f s).2) f'.2 t := hf.snd
  have hg1 : HasDerivAt (fun s => (g s).1) g'.1 t := hg.fst
  have hg2 : HasDerivAt (fun s => (g s).2) g'.2 t := hg.snd
  have h := (hf1.mul hg2).sub (hf2.mul hg1)
  exact h.congr_deriv (by unfold cross; ring)

lemma hasDerivAt_normSq {f : ℝ → Vec2} {f' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => normSq (f s)) (2 * dot (f t) f') t := by
  have h := hasDerivAt_dot hf hf
  convert h using 1
  · ext s; unfold normSq dot; ring
  · unfold dot; ring

lemma hasDerivAt_norm2 {f : ℝ → Vec2} {f' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hpos : 0 < norm2 (f t)) :
    HasDerivAt (fun s => norm2 (f s)) (dot (f t) f' / norm2 (f t)) t := by
  have hsq_pos : 0 < normSq (f t) := (normSq_pos_iff (f t)).mpr hpos
  have h := (hasDerivAt_normSq hf).sqrt (ne_of_gt hsq_pos)
  exact h.congr_deriv (by
    unfold norm2
    have hne : Real.sqrt (normSq (f t)) ≠ 0 := ne_of_gt hpos
    field_simp [hne])

lemma hasDerivAt_inv_norm2 {f : ℝ → Vec2} {f' : Vec2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hpos : 0 < norm2 (f t)) :
    HasDerivAt (fun s => (norm2 (f s))⁻¹) (-dot (f t) f' / (norm2 (f t)) ^ 3) t := by
  have hne : norm2 (f t) ≠ 0 := ne_of_gt hpos
  have h := (hasDerivAt_norm2 hf hpos).inv hne
  exact h.congr_deriv (by field_simp [hne])

lemma hasDerivAt_radialSpeed {R R' : ℝ → Vec2} {R'' : Vec2} {t : ℝ}
    (hR : HasDerivAt R (R' t) t) (hR' : HasDerivAt R' R'' t)
    (hpos : 0 < norm2 (R t)) :
    HasDerivAt (fun s => dot (R s) (R' s) / norm2 (R s))
      ((dot (R t) R'' + cross (R t) (R' t) ^ 2 / normSq (R t)) / norm2 (R t)) t := by
  have hne : norm2 (R t) ≠ 0 := ne_of_gt hpos
  have hsq_ne : normSq (R t) ≠ 0 := ne_of_gt ((normSq_pos_iff (R t)).mpr hpos)
  have hnum := hasDerivAt_dot hR hR'
  have hden := hasDerivAt_norm2 hR hpos
  have hq := hnum.div hden hne
  exact hq.congr_deriv (by
    have hself : dot (R' t) (R' t) = normSq (R' t) := by unfold dot normSq; ring
    have hlag := dot_sq_add_cross_sq (R t) (R' t)
    have hsq := norm2_sq (R t)
    field_simp [hne, hsq_ne]
    rw [hself]
    nlinarith [hsq, hlag])

end PythagoreanEscape
