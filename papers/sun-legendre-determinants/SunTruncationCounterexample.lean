import Mathlib

namespace SunTruncationCounterexample

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Equation (3.25) of arXiv:2405.03626v8 at p = 7 and (x,y,z,w) = (0,0,1,0).
Its proposed right-hand side vanishes because x = 0. -/
theorem determinant_at_seven :
    (Matrix.of fun j k : Fin 3 =>
      legendreSym 7 ((j.val : ℤ) + k.val) +
      legendreSym 7 ((j.val : ℤ) - k.val) +
      legendreSym 7 (k.val : ℤ)).det = -8 := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

#print axioms determinant_at_seven

end SunTruncationCounterexample
