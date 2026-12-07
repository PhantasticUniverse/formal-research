import StepanovElliptic.CharacterBounds
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
# Stepanov Point-Count Bounds for Elliptic Curves over Prime Fields

Transports an arbitrary elliptic Weierstrass curve `W` over any finite field `F` of prime
cardinality `ℓ ≥ 4096` to short Weierstrass form over `ZMod ℓ`, applies Euler's criterion and
`stepanov_card_le_sqrt`, and proves:
- `card_weierstrass_sub_bound_sqrt`: `|ℓ + 1 - #E(𝔽_ℓ)| ≤ 13 * √ℓ` (square-root asymptotic order
  of Stepanov 1969);
- `card_weierstrass_sub_bound`: `|ℓ + 1 - #E(𝔽_ℓ)| ≤ 13 * ℓ^(3/4)` (immediate corollary).
-/

namespace StepanovElliptic

open Polynomial

/-- Any finite field `F` of prime cardinality `ℓ` has characteristic `ℓ`. -/
private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : CharP F ℓ := by
  have hadd : addOrderOf (1 : F) ∣ ℓ := hcard ▸ addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hadd).resolve_left hne1
  exact ⟨fun n => by rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]⟩

/-- Canonical ring isomorphism `ZMod ℓ ≃+* F` for a finite field `F` of prime cardinality `ℓ`. -/
private noncomputable def ringEquivZMod {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : ZMod ℓ ≃+* F := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP F ℓ := charP_of_card_prime hℓ hcard
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine RingEquiv.ofBijective (ZMod.castHom (dvd_refl ℓ) F) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨(ZMod.castHom (dvd_refl ℓ) F).injective, by rw [ZMod.card, hcard]⟩

/-- Elementary Euler's criterion over `ZMod ℓ` (odd prime `ℓ`): for `a ≠ 0`,
`a ^ ((ℓ - 1) / 2) = 1 ↔ ∃ y : ZMod ℓ, y ^ 2 = a`. -/
private lemma euler_criterion {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ % 2 = 1)
    {a : ZMod ℓ} (ha : a ≠ 0) :
    a ^ ((ℓ - 1) / 2) = 1 ↔ ∃ y : ZMod ℓ, y ^ 2 = a := by
  set e := (ℓ - 1) / 2
  have hℓ_gt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have he2 : 2 * e = ℓ - 1 := by omega
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  constructor
  · intro hpow
    -- Count nonzero squares vs roots of `X ^ e - 1`
    let S_sq : Finset (ZMod ℓ) := (Finset.univ.filter (fun y : ZMod ℓ => y ≠ 0)).image (fun y => y ^ 2)
    let S_rt : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => x ^ e = 1)
    have hsub : S_sq ⊆ S_rt := by
      intro x hx
      simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← pow_mul, he2, ZMod.pow_card_sub_one_eq_one hy]
    have hrt_le : S_rt.card ≤ e := by
      let g : (ZMod ℓ)[X] := X ^ e - 1
      have hg_ne : g ≠ 0 := by
        intro h0
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff e) h0
        simp only [g, coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one, coeff_zero] at this
        have he0 : e ≠ 0 := by omega
        simp [he0] at this
      have hg_deg : g.natDegree ≤ e := by
        calc g.natDegree ≤ max (X ^ e : (ZMod ℓ)[X]).natDegree (1 : (ZMod ℓ)[X]).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max e 0 := max_le_max (by simp) (by simp)
          _ = e := by omega
      have hsub_roots : S_rt.val ⊆ g.roots := by
        intro x hx
        rw [Finset.mem_val] at hx
        simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [mem_roots hg_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self]
      calc S_rt.card = S_rt.val.card := rfl
        _ ≤ g.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S_rt.nodup |>.mpr hsub_roots)
        _ ≤ g.natDegree := card_roots' g
        _ ≤ e := hg_deg
    have hsq_eq : 2 * S_sq.card = ℓ - 1 := by
      let nz : Finset (ZMod ℓ) := Finset.univ.filter (fun y : ZMod ℓ => y ≠ 0)
      have hnz_card : nz.card = ℓ - 1 := by
        have : nz = Finset.univ.erase (0 : ZMod ℓ) := by
          ext y; simp [nz]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hfib : ∀ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 := by
        intro x hx
        simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hpair : nz.filter (fun z => z ^ 2 = y ^ 2) = {y, -y} := by
          ext z
          simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro ⟨_, hz⟩
            exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
          · rintro (rfl | rfl)
            · exact ⟨hy, rfl⟩
            · exact ⟨neg_ne_zero.mpr hy, neg_sq y⟩
        rw [hpair, Finset.card_pair]
        intro heq
        have h2y : (2 : ZMod ℓ) * y = 0 := by
          calc (2 : ZMod ℓ) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod ℓ => y ^ 2)
        (s := nz) (t := S_sq) (fun y hy => Finset.mem_image_of_mem _ hy)
      rw [hnz_card] at hsum
      have hsum2 : ∑ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 * S_sq.card := by
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hcard_eq : S_sq.card = S_rt.card := by
      have hle : S_sq.card ≤ S_rt.card := Finset.card_le_card hsub
      omega
    have heq : S_sq = S_rt := Finset.eq_of_subset_of_card_le hsub (by omega)
    have ha_mem : a ∈ S_sq := by
      rw [heq]
      simp [S_rt, hpow]
    simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
    obtain ⟨y, _, hy⟩ := ha_mem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun h0 => ha (by rw [h0, zero_pow (by norm_num)])
    rw [← pow_mul, he2, ZMod.pow_card_sub_one_eq_one hy]

/-- Main Stepanov point-count bound for any elliptic Weierstrass curve over a finite field `F`
of prime cardinality `ℓ ≥ 4096`. -/
theorem card_weierstrass_sub_bound_sqrt {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_ge : 4096 ≤ ℓ)
    (hcard : Fintype.card F = ℓ) :
    |((ℓ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))| ≤ 13 * Real.sqrt (ℓ : ℝ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ_odd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h3ne : (3 : ZMod ℓ) ≠ 0 := by
    rw [show (3 : ZMod ℓ) = ((3 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  -- Step 1: Transport `W` from `F` to `ZMod ℓ` via `e : ZMod ℓ ≃+* F`.
  let e : ZMod ℓ ≃+* F := ringEquivZMod hℓ hcard
  let W0 : WeierstrassCurve (ZMod ℓ) := W.map e.symm.toRingHom
  have hcard_map : Nat.card W.toAffine.Point = Nat.card W0.toAffine.Point := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e.symm x) (e.symm y) <|
              (W.toAffine.map_nonsingular e.symm.injective x y).mpr h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e x) (e y) <| by
              have h1 : (W.toAffine.map e.symm.toRingHom).Nonsingular (e.symm (e x)) (e.symm (e y)) := by
                simpa [W0, WeierstrassCurve.Affine.map] using h
              exact (W.toAffine.map_nonsingular e.symm.injective (e x) (e y)).mp h1
        left_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp
        right_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp }
  rw [hcard_map]
  -- Step 2: Every solution of `W0.toAffine.Equation` is nonsingular because `W0` is elliptic.
  have : W0.IsElliptic := by
    have hΔ : W0.Δ = e.symm W.Δ := by
      simp [W0, WeierstrassCurve.map_Δ]
    exact ⟨by rw [hΔ]; exact IsUnit.map e.symm.toRingHom ⟨W.Δ', W.coe_Δ'⟩⟩
  -- Step 3: Bijection between `W0.toAffine.Point` and `Option {(x, y) | y^2 = x^3 + A x + B}`.
  let c₂ : ZMod ℓ := W0.a₂ + W0.a₁ ^ 2 / 4
  let c₄ : ZMod ℓ := W0.a₄ + W0.a₁ * W0.a₃ / 2
  let c₆ : ZMod ℓ := W0.a₆ + W0.a₃ ^ 2 / 4
  let r : ZMod ℓ := c₂ / 3
  let A : ZMod ℓ := c₄ - 3 * r ^ 2
  let B : ZMod ℓ := c₆ - c₄ * r + 2 * r ^ 3
  let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
  have hshort_iff : ∀ x y : ZMod ℓ,
      W0.toAffine.Equation x y ↔
        (y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 = f.eval (x + r) := by
    intro x y
    rw [WeierstrassCurve.Affine.equation_iff]
    have h4ne : (4 : ZMod ℓ) ≠ 0 := by
      have : (4 : ZMod ℓ) = 2 * 2 := by ring
      rw [this]; exact mul_ne_zero h2ne h2ne
    have hid : (y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 - f.eval (x + r) =
        (y ^ 2 + W0.a₁ * x * y + W0.a₃ * y) - (x ^ 3 + W0.a₂ * x ^ 2 + W0.a₄ * x + W0.a₆) := by
      simp only [f, eval_add, eval_pow, eval_mul, eval_X, eval_C, A, B, r, c₂, c₄, c₆]
      field_simp [h2ne, h3ne, h4ne]
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (b := f.eval (x + r)), hid]
  let Sol : Finset (ZMod ℓ × ZMod ℓ) :=
    Finset.univ.filter (fun p : ZMod ℓ × ZMod ℓ => p.2 ^ 2 = f.eval p.1)
  have hpoint_card : Nat.card W0.toAffine.Point = 1 + Sol.card := by
    have heq : W0.toAffine.Point ≃ Option {p : ZMod ℓ × ZMod ℓ // p ∈ Sol} :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h =>
            some ⟨(x + r, y + (W0.a₁ * x + W0.a₃) / 2), by
              simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hshort_iff x y).mp h.left⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨(u, v), hu⟩ =>
            .some (u - r) (v - (W0.a₁ * (u - r) + W0.a₃) / 2) <| by
              have heq_uv : W0.toAffine.Equation (u - r) (v - (W0.a₁ * (u - r) + W0.a₃) / 2) := by
                rw [hshort_iff]
                simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                simpa [sub_add_cancel] using hu
              exact W0.toAffine.equation_iff_nonsingular.mp heq_uv
        left_inv := fun P => by
          cases P with
          | zero => rfl
          | some x y h => simp
        right_inv := fun o => by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨⟨u, v⟩, hu⟩
            simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    omega
  -- Step 4: Partition `ZMod ℓ` into `S0`, `Sp`, `Sm` and relate `Sol.card` to `Sp`, `Sm`.
  set e_exp := (ℓ - 1) / 2
  let S0 : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x = 0)
  let Sp : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = 1)
  let Sm : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = -1)
  have he_ne0 : e_exp ≠ 0 := by omega
  have hdisj_0p : Disjoint S0 Sp := by
    rw [Finset.disjoint_left]
    intro x hx0 hxp
    simp only [S0, Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hxp
    rw [hx0, zero_pow he_ne0] at hxp
    exact zero_ne_one hxp
  have hdisj_0m : Disjoint S0 Sm := by
    rw [Finset.disjoint_left]
    intro x hx0 hxm
    simp only [S0, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hxm
    rw [hx0, zero_pow he_ne0] at hxm
    exact zero_ne_one (neg_eq_zero.mp hxm.symm).symm
  have hdisj_pm : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]
    intro x hxp hxm
    simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxm
    have h20 : (2 : ZMod ℓ) = 0 := by linear_combination hxm - hxp
    exact h2ne h20
  have hunion : S0 ∪ (Sp ∪ Sm) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, Sp, Sm, Finset.mem_filter,
      true_and]
    by_cases h0 : f.eval x = 0
    · exact Or.inl h0
    · right
      have hsq : (f.eval x ^ e_exp) ^ 2 = 1 := by
        rw [← pow_mul, show e_exp * 2 = ℓ - 1 by omega, ZMod.pow_card_sub_one_eq_one h0]
      exact sq_eq_one_iff.mp hsq
  have hpart_card : S0.card + Sp.card + Sm.card = ℓ := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_0p, hdisj_0m⟩),
      Finset.card_union_of_disjoint hdisj_pm, Finset.card_univ, ZMod.card] at h1
    omega
  have hSol_card : Sol.card = 2 * Sp.card + S0.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sol)
      (t := (Finset.univ : Finset (ZMod ℓ))) (fun _ _ => Finset.mem_univ _)
    have hfib_eq : ∀ x : ZMod ℓ, (Sol.filter (fun p => p.1 = x)).card =
        (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
      intro x
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h2
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(x, y), by simp [Sol, hy], rfl⟩
    rw [hfib, Finset.sum_congr rfl (fun x _ => hfib_eq x)]
    have hsplit : ∑ x : ZMod ℓ, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        ∑ x ∈ S0 ∪ (Sp ∪ Sm), (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
      rw [hunion]
    rw [hsplit, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_0p, hdisj_0m⟩),
      Finset.sum_union hdisj_pm]
    have hsum0 : ∑ x ∈ S0, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        S0.card := by
      have : ∀ x ∈ S0, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 1 := by
        intro x hx
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have : Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x) = {0} := by
          ext y; simp [hx]
        rw [this, Finset.card_singleton]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hsump : ∑ x ∈ Sp, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
        2 * Sp.card := by
      have : ∀ x ∈ Sp, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 2 := by
        intro x hx
        simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hfx_ne : f.eval x ≠ 0 := by
          intro h0; rw [h0, zero_pow he_ne0] at hx; exact zero_ne_one hx
        obtain ⟨y, hy⟩ := (euler_criterion hℓ_odd hfx_ne).mp hx
        have hy_ne : y ≠ 0 := fun h0 => hfx_ne (by rw [← hy, h0, zero_pow (by norm_num)])
        have hpair : Finset.univ.filter (fun z : ZMod ℓ => z ^ 2 = f.eval x) = {y, -y} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, ← hy]
          exact sq_eq_sq_iff_eq_or_eq_neg
        rw [hpair, Finset.card_pair]
        intro heq
        have h2y : (2 : ZMod ℓ) * y = 0 := by
          calc (2 : ZMod ℓ) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy_ne
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumm : ∑ x ∈ Sm, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hfx_ne : f.eval x ≠ 0 := by
        intro h0; rw [h0, zero_pow he_ne0] at hx
        exact zero_ne_one (neg_eq_zero.mp hx.symm).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      have h1 := (euler_criterion hℓ_odd hfx_ne).mpr ⟨y, hy⟩
      have h20 : (2 : ZMod ℓ) = 0 := by linear_combination hx - h1
      exact h2ne h20
    rw [hsum0, hsump, hsumm]
    omega
  have hS0_le : S0.card ≤ 3 := by
    have hf_deg : f.natDegree = 3 := by
      have h1 : (C A * X + C B).natDegree ≤ 1 := by
        calc (C A * X + C B).natDegree
            ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
          _ = 1 := by decide
      have : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
      rw [this, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
        natDegree_X_pow]
    have hf_ne : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf_deg; omega
    have hsub_roots : S0.val ⊆ f.roots := by
      intro x hx
      rw [Finset.mem_val] at hx
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [mem_roots hf_ne, IsRoot.def]
      exact hx
    calc S0.card = S0.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S0.nodup |>.mpr hsub_roots)
      _ ≤ f.natDegree := card_roots' f
      _ = 3 := hf_deg
  -- Step 5: Apply Stepanov's upper bound to both `Sp` (`ε = 1`) and `Sm` (`ε = -1`).
  -- Step 5: Apply Stepanov's square-root upper bound to both `Sp` (`ε = 1`) and `Sm` (`ε = -1`).
  have hp_le : (Sp.card : ℝ) ≤ (ℓ : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ) :=
    stepanov_card_le_sqrt hℓ_ge A B 1 (Or.inl rfl)
  have hm_le : (Sm.card : ℝ) ≤ (ℓ : ℝ) / 2 + (99 / 16 : ℝ) * Real.sqrt (ℓ : ℝ) :=
    stepanov_card_le_sqrt hℓ_ge A B (-1) (Or.inr rfl)
  have h3_le : (3 : ℝ) ≤ (5 / 8 : ℝ) * Real.sqrt (ℓ : ℝ) := by
    have h4096 : (4096 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
    have hsqrt : (64 : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt h4096
      have h2 : Real.sqrt (4096 : ℝ) = 64 := by
        rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have hS0_real : (S0.card : ℝ) ≤ 3 := by exact_mod_cast hS0_le
  have hpart_real : (S0.card : ℝ) + (Sp.card : ℝ) + (Sm.card : ℝ) = (ℓ : ℝ) := by
    exact_mod_cast hpart_card
  have hN_real : (Nat.card W0.toAffine.Point : ℝ) = 1 + 2 * (Sp.card : ℝ) + (S0.card : ℝ) := by
    rw [hpoint_card, hSol_card]
    push_cast; ring
  have habs_cast :
      ((|((ℓ : ℤ) + 1 - (Nat.card W0.toAffine.Point : ℤ))| : ℤ) : ℝ) =
        |(ℓ : ℝ) + 1 - (Nat.card W0.toAffine.Point : ℝ)| := by
    push_cast; rfl
  rw [habs_cast, hN_real, abs_le]
  constructor <;> linarith

/-- Immediate `ℓ^(3/4)` corollary of `card_weierstrass_sub_bound_sqrt`. -/
theorem card_weierstrass_sub_bound {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ_ge : 4096 ≤ ℓ)
    (hcard : Fintype.card F = ℓ) :
    |((ℓ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))| ≤ 13 * ((ℓ : ℝ) ^ (3 / 4 : ℝ)) := by
  have h := card_weierstrass_sub_bound_sqrt W hℓ hℓ_ge hcard
  have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hsqrt_le : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hℓ_ge1 (by norm_num)
  linarith

end StepanovElliptic
