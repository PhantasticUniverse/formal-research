import StepanovElliptic.DifferentialOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Stepanov Auxiliary-Polynomial Coefficient Kernel Construction

Constructs a nonzero coefficient pair `(c, d)` in the kernel of Stepanov's linear derivative-vanishing
system whenever `m * (I + J + 2 * m) < 2 * (J * I)`, parameterized by opaque dimensions `(I J m : ℕ)`
to keep kernel elaboration fast.
-/

namespace StepanovElliptic

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Existence of a nonzero coefficient vector `(c, d)` in the kernel of Stepanov's linear map,
parameterized by opaque dimensions `(I J m : ℕ)` to avoid `whnf` blow-up. -/
lemma exists_stepanov_coeffs (f : (ZMod ℓ)[X]) (ε : ZMod ℓ) (I J m : ℕ)
    (hf : f.natDegree ≤ 3) (hdim : m * (I + J + 2 * m) < 2 * (J * I)) :
    ∃ (c d : Fin J → Fin I → ZMod ℓ), (c, d) ≠ 0 ∧
      ∀ k < m,
        ∑ j : Fin J,
          (U_op f k (∑ i : Fin I, C (c j i) * X ^ (i : ℕ)) +
            C ε * V_op f k (∑ i : Fin I, C (d j i) * X ^ (i : ℕ))) * X ^ (j : ℕ) = 0 := by
  let mkPoly : (Fin I → ZMod ℓ) →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
    { toFun := fun c => ∑ i : Fin I, C (c i) * X ^ (i : ℕ)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
          Finset.mul_sum, mul_assoc] }
  let evalPoly (k : ℕ) :
      ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) →ₗ[ZMod ℓ] (ZMod ℓ)[X] :=
    { toFun := fun cd => ∑ j : Fin J,
        (U_op f k (mkPoly (fun i => cd.1 (j, i))) +
          C ε * V_op f k (mkPoly (fun i => cd.2 (j, i)))) * X ^ (j : ℕ)
      map_add' := fun cd₁ cd₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : mkPoly (fun i => cd₁.1 (j, i) + cd₂.1 (j, i)) =
            mkPoly (fun i => cd₁.1 (j, i)) + mkPoly (fun i => cd₂.1 (j, i)) := mkPoly.map_add _ _
        have h2 : mkPoly (fun i => cd₁.2 (j, i) + cd₂.2 (j, i)) =
            mkPoly (fun i => cd₁.2 (j, i)) + mkPoly (fun i => cd₂.2 (j, i)) := mkPoly.map_add _ _
        rw [h1, h2, map_add, map_add]
        ring
      map_smul' := fun r cd => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : mkPoly (fun i => r • cd.1 (j, i)) =
            r • mkPoly (fun i => cd.1 (j, i)) := mkPoly.map_smul r _
        have h2 : mkPoly (fun i => r • cd.2 (j, i)) =
            r • mkPoly (fun i => cd.2 (j, i)) := mkPoly.map_smul r _
        rw [h1, h2, map_smul, map_smul, smul_eq_C_mul, smul_eq_C_mul]
        ring }
  let Φ : ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) →ₗ[ZMod ℓ]
      (Fin m × Fin (I + J + 2 * m) → ZMod ℓ) :=
    { toFun := fun cd kr => (evalPoly kr.1 cd).coeff kr.2
      map_add' := fun cd₁ cd₂ => by ext kr; simp [map_add]
      map_smul' := fun s cd => by ext kr; simp [map_smul] }
  have hfinrank_lt :
      Module.finrank (ZMod ℓ) (Fin m × Fin (I + J + 2 * m) → ZMod ℓ) <
      Module.finrank (ZMod ℓ) ((Fin J × Fin I → ZMod ℓ) × (Fin J × Fin I → ZMod ℓ)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hker : ∃ cd, cd ≠ 0 ∧ Φ cd = 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro cd hcd
      by_contra hne
      exact hall cd hne hcd
    exact not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hfinrank_lt
  obtain ⟨cd, hcd_ne, hΦ_zero⟩ := hker
  refine ⟨fun j i => cd.1 (j, i), fun j i => cd.2 (j, i), ?_, ?_⟩
  · intro h0
    apply hcd_ne
    ext ⟨j, i⟩
    · exact congrFun (congrFun (congrArg Prod.fst h0) j) i
    · exact congrFun (congrFun (congrArg Prod.snd h0) j) i
  · intro k hk
    have hmk_deg : ∀ v : Fin I → ZMod ℓ, (mkPoly v).natDegree < I ∨ mkPoly v = 0 := by
      intro v
      by_cases h0 : mkPoly v = 0
      · exact Or.inr h0
      · left
        have hle : ∀ r, I ≤ r → (mkPoly v).coeff r = 0 := fun r hr => by
          simp only [mkPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
            coeff_X_pow]
          refine Finset.sum_eq_zero fun i _ => ?_
          have : r ≠ (i : ℕ) := by omega
          simp [this]
        by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr h0 (hle _ hge)
    ext r
    simp only [coeff_zero]
    by_cases hr : r < I + J + 2 * m
    · have := congrFun hΦ_zero (⟨k, hk⟩, ⟨r, hr⟩)
      simpa [Φ, evalPoly, mkPoly] using this
    · change (evalPoly k cd).coeff r = 0
      simp only [evalPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_mul_X_pow']
      split_ifs with hge
      · rw [coeff_add]
        have hu := natDegree_U_op_lt k hf (hmk_deg (fun i => cd.1 (j, i)))
        have hv := natDegree_V_op_lt k hf (hmk_deg (fun i => cd.2 (j, i)))
        have h1 : (U_op f k (mkPoly (fun i => cd.1 (j, i)))).coeff (r - j) = 0 := by
          rcases hu with hu | hu
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · rw [hu, coeff_zero]
        have h2 : (C ε * V_op f k (mkPoly (fun i => cd.2 (j, i)))).coeff (r - j) = 0 := by
          rw [coeff_C_mul]
          rcases hv with hv | hv
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
          · rw [hv, coeff_zero, mul_zero]
        rw [h1, h2, add_zero]
      · rfl

end StepanovElliptic
