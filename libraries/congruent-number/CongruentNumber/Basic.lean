import Mathlib

/-!
# Congruent-Number Elliptic Curves: Core Definitions

Defines the shared congruent-number Weierstrass curve `CongruentNumber.congCurve n`
(`y² = x³ - n² x` over `ℚ`), its discriminant and `j = 1728` invariant identity `c₄³ = 1728 Δ`,
and the four classical Fermat–Genocchi non-congruent families `CongruentNumber.IsFermatGenocchi`.
-/

namespace CongruentNumber

/-- The congruent-number Weierstrass curve `E_n : y² = x³ - n² x` over `ℚ`. -/
abbrev congCurve (n : ℕ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩

lemma congCurve_Δ (n : ℕ) : (congCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma congCurve_Δ_ne_zero {n : ℕ} (hn : n ≠ 0) : (congCurve n).Δ ≠ 0 := by
  rw [congCurve_Δ]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  positivity

lemma congCurve_c₄ (n : ℕ) : (congCurve n).c₄ = 48 * (n : ℚ) ^ 2 := by
  simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

lemma congCurve_c₄_cube (n : ℕ) : (congCurve n).c₄ ^ 3 = 1728 * (congCurve n).Δ := by
  rw [congCurve_c₄, congCurve_Δ]
  ring

/-- The four classical Fermat–Genocchi non-congruent families:
`d = 1`, `d = 2`, prime `d ≡ 3 (mod 8)`, or `d = 2p` with prime `p ≡ 5 (mod 8)`. -/
def IsFermatGenocchi (d : ℕ) : Prop :=
  d = 1 ∨ d = 2 ∨ (d.Prime ∧ d % 8 = 3) ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ d = 2 * p

end CongruentNumber
