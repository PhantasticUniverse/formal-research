import CongruentNumber.SquareStripping
import CongruentNumber.FermatGenocchi

/-!
# Combined Consequences: Square-Multiple Non-Congruent Families

Combines square-stripping Mordell–Weil invariance (`SquareStripping`) with Fermat–Genocchi
elementary infinite descent (`FermatGenocchi`) to show that every square multiple `n = b² d`
(`b ≠ 0`) of a Fermat–Genocchi integer `d` has purely 2-torsion rational Mordell–Weil group
`E_n(ℚ)[2] = E_n(ℚ)`.
-/

namespace CongruentNumber

/-- **Combined Square-Stripping + Fermat–Genocchi Theorem:**
For every `n = b² d` with `b ≠ 0` and `d` in any of the four classical Fermat–Genocchi families
(`d = 1`, `d = 2`, prime `d ≡ 3 (mod 8)`, or `d = 2p` with prime `p ≡ 5 (mod 8)`), every rational
point `P ∈ E_n(ℚ)` satisfies `2 • P = 0`. -/
theorem two_nsmul_eq_zero_of_sq_mul_fermat_genocchi {d b n : ℕ}
    (hb : b ≠ 0) (hbd : b ^ 2 * d = n) (hd : IsFermatGenocchi d)
    (P : (congCurve n).toAffine.Point) :
    (2 : ℕ) • P = 0 := by
  let e := pointAddEquiv_of_sq_mul hb hbd
  have h : (2 : ℕ) • e P = 0 := two_nsmul_eq_zero_of_fermat_genocchi hd (e P)
  rw [← map_nsmul] at h
  exact e.injective (h.trans (map_zero e).symm)

end CongruentNumber
