import Bridge
import Grid
import Prune

/-!
Use Zihanbubu's two reductions and two proved first hypotheses
to derive William7743's finite-obstruction hypothesis from CycleSamples.
-/
namespace LeafBridge

/-- Conditional implication only. CycleSamples remains open. -/
theorem finite_obstruction_of_cycle : CycleSamples →
    OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H1 := by
  intro h
  exact OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1.main Grid
    (OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.main Prune
      (robust_of_cycle h))

end LeafBridge

#print axioms LeafBridge.finite_obstruction_of_cycle
