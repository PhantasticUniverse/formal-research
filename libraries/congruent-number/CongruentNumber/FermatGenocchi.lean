import CongruentNumber.Basic

/-!
# Fermat–Genocchi Elementary Infinite Descent for Non-Congruent Numbers

Proves via elementary infinite descent (without Galois cohomology) that for any `d` in the four
classical Fermat–Genocchi families (`d = 1`, `d = 2`, prime `d ≡ 3 (mod 8)`, or `d = 2p` with
prime `p ≡ 5 (mod 8)`), every rational point `P` on `congCurve d : y² = x³ - d² x` satisfies
`2 • P = 0`.

The rational-square reduction uses the multiplication-by-two x-coordinate formula
`x([2]P) = ((x² + d²) / (2y))²` (degree 4), yielding `r² - d = s²` and `r² + d = t²` in `ℚ`.
-/

namespace FermatDescent

/- ## Section 1: Elementary Modular Arithmetic & Coprime Square-Factorization Lemmas -/

private lemma sq_mod_two (k : ℕ) : k ^ 2 % 2 = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma sq_mod_four (k : ℕ) : k ^ 2 % 4 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 2 = 4 * q ^ 2 := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

private lemma sq_mod_eight (k : ℕ) : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
  set q := k / 4
  have hk : k = 4 * q + k % 4 := (Nat.div_add_mod k 4).symm
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · left
    have : k ^ 2 = 8 * (2 * q ^ 2) := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega
  · right; right
    have : k ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hk, h]; ring
    omega
  · right; left
    have : k ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by rw [hk, h]; ring
    omega

private lemma odd_sq_mod_eight {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
  have h8 := sq_mod_eight k
  have h4 := sq_mod_four k
  simp only [hk, one_ne_zero, ↓reduceIte] at h4
  omega

private lemma pow4_mod_eight (k : ℕ) : k ^ 4 % 8 = if k % 2 = 0 then 0 else 1 := by
  set q := k / 2
  have hk : k = 2 * q + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h]; simp only [↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4) := by rw [hk, h]; ring
    omega
  · rw [h]; simp only [one_ne_zero, ↓reduceIte]
    have : k ^ 4 = 8 * (2 * q ^ 4 + 4 * q ^ 3 + 3 * q ^ 2 + q) + 1 := by rw [hk, h]; ring
    omega

/-- If `a` and `b` are coprime and `a * b = k ^ 2`, then both `a` and `b` are squares. -/
lemma coprime_mul_eq_sq {a b k : ℕ} (hcop : a.Coprime b) (h : a * b = k ^ 2) :
    (∃ x : ℕ, a = x ^ 2) ∧ (∃ y : ℕ, b = y ^ 2) := by
  have h1 : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  have h2 : IsUnit (gcd b a) := by
    change IsUnit (Nat.gcd b a)
    rw [hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨x, hx⟩ := exists_associated_pow_of_mul_eq_pow h1 h
  obtain ⟨y, hy⟩ := exists_associated_pow_of_mul_eq_pow h2 (by rw [mul_comm]; exact h)
  rw [associated_iff_eq] at hx hy
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- If `p` is prime, `a.Coprime b`, and `a * b = p * k ^ 2`, then either `a = p * x^2, b = y^2`
or `a = x^2, b = p * y^2`. -/
lemma coprime_mul_eq_prime_mul_sq {p a b k : ℕ} (hp : p.Prime) (hcop : a.Coprime b)
    (h : a * b = p * k ^ 2) :
    (∃ x y : ℕ, a = p * x ^ 2 ∧ b = y ^ 2) ∨ (∃ x y : ℕ, a = x ^ 2 ∧ b = p * y ^ 2) := by
  have hdvd : p ∣ a * b := ⟨k ^ 2, h⟩
  rcases hp.dvd_mul.mp hdvd with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · left
    have h1 : a' * b = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a'.Coprime b := (Nat.coprime_mul_iff_left.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩
  · right
    have h1 : a * b' = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
    have hcop' : a.Coprime b' := (Nat.coprime_mul_iff_right.mp hcop).2
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hcop' h1
    exact ⟨x, y, rfl, rfl⟩

/-- Four pairwise coprime numbers whose product is a square are all squares. -/
lemma four_coprime_sq {a b c d k : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = k ^ 2) :
    (∃ x, a = x ^ 2) ∧ (∃ y, b = y ^ 2) ∧ (∃ z, c = z ^ 2) ∧ (∃ w, d = w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := coprime_mul_eq_sq h1 (by linarith)
  obtain ⟨ha, hb⟩ := coprime_mul_eq_sq hab hu
  obtain ⟨hc, hd⟩ := coprime_mul_eq_sq hcd hv
  exact ⟨ha, hb, hc, hd⟩

/-- Four pairwise coprime numbers whose product is `p * k ^ 2` (`p` prime) have exactly one
factor of the form `p * □` and the other three squares. -/
lemma four_coprime_prime_mul_sq {p a b c d k : ℕ} (hp : p.Prime)
    (hab : a.Coprime b) (hac : a.Coprime c) (had : a.Coprime d)
    (hbc : b.Coprime c) (hbd : b.Coprime d) (hcd : c.Coprime d)
    (h : a * b * c * d = p * k ^ 2) :
    (∃ x y z w, a = p * x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = p * y ^ 2 ∧ c = z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = p * z ^ 2 ∧ d = w ^ 2) ∨
    (∃ x y z w, a = x ^ 2 ∧ b = y ^ 2 ∧ c = z ^ 2 ∧ d = p * w ^ 2) := by
  have h1 : (a * b).Coprime (c * d) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_right hac had) (Nat.Coprime.mul_right hbc hbd)
  rcases coprime_mul_eq_prime_mul_sq hp h1 (by linarith) with ⟨u, v, huv1, huv2⟩ | ⟨u, v, huv1, huv2⟩
  · obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := coprime_mul_eq_sq hcd huv2
    rcases coprime_mul_eq_prime_mul_sq hp hab huv1 with ⟨x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    · exact Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩)
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := coprime_mul_eq_sq hab huv1
    rcases coprime_mul_eq_prime_mul_sq hp hcd huv2 with ⟨z, w, rfl, rfl⟩ | ⟨z, w, rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, w, rfl, rfl, rfl, rfl⟩))

/- ## Section 2: Primitive Pythagorean Triple Parameterization over `ℕ` -/

/-- Any primitive Pythagorean triple `X^2 + Y^2 = Z^2` in `ℕ` with `0 < X, 0 < Y` admits
coprime `m > n > 0` of opposite parity such that `Z = m^2 + n^2` and
`X * Y = 2 * m * n * (m - n) * (m + n)`. -/
lemma primitive_pythagorean_nat {X Y Z : ℕ} (hcop : X.Coprime Y) (hX : 0 < X) (hY : 0 < Y)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m.Coprime n ∧ (m + n) % 2 = 1 ∧
      Z = m ^ 2 + n ^ 2 ∧ X * Y = 2 * m * n * (m - n) * (m + n) := by
  have hpt : PythagoreanTriple (X : ℤ) (Y : ℤ) (Z : ℤ) := by
    unfold PythagoreanTriple
    simp only [← sq]
    exact_mod_cast hpyth
  have hgcd : Int.gcd (X : ℤ) (Y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  have hclass := hpt.isPrimitiveClassified_of_coprime hgcd
  obtain ⟨mZ, nZ, hm1, hcopZ, hpar⟩ := hclass
  let m := mZ.natAbs
  let n := nZ.natAbs
  have hm_sq : (m : ℤ) ^ 2 = mZ ^ 2 := Int.natAbs_sq mZ
  have hn_sq : (n : ℤ) ^ 2 = nZ ^ 2 := Int.natAbs_sq nZ
  have hZ_eq : Z = m ^ 2 + n ^ 2 := by
    have hZ2 : (Z : ℤ) ^ 2 = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ^ 2 := by
      rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      · have : (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 = (Z : ℤ) ^ 2 := by exact_mod_cast hpyth
        push_cast; nlinarith only [this, hx, hy, hm_sq, hn_sq]
    have hZ_int : (Z : ℤ) = ((m ^ 2 + n ^ 2 : ℕ) : ℤ) := by nlinarith only [hZ2, Int.natCast_nonneg Z, Int.natCast_nonneg (m ^ 2 + n ^ 2)]
    exact_mod_cast hZ_int
  have hXY : X * Y = 2 * m * n * (m ^ 2 - n ^ 2) ∨ X * Y = 2 * m * n * (n ^ 2 - m ^ 2) := by
    have hprod_abs : X * Y = 2 * m * n * (mZ ^ 2 - nZ ^ 2).natAbs := by
      have hprod : ((X * Y : ℕ) : ℤ) = (mZ ^ 2 - nZ ^ 2) * (2 * mZ * nZ) := by
        rcases hm1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · push_cast; rw [hx, hy]
        · push_cast; rw [hx, hy]; ring
      have habs := congrArg Int.natAbs hprod
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at habs
      change X * Y = (mZ ^ 2 - nZ ^ 2).natAbs * (2 * m * n) at habs
      linarith only [habs]
    by_cases hmn : n ≤ m
    · left
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = m ^ 2 - n ^ 2 := by
        rw [← hm_sq, ← hn_sq]
        have h1 : ((m ^ 2 - n ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - (n : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hmn 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
    · right
      have hsub : (mZ ^ 2 - nZ ^ 2).natAbs = n ^ 2 - m ^ 2 := by
        rw [← hm_sq, ← hn_sq, ← Int.natAbs_neg, neg_sub]
        have hnm : m ≤ n := by omega
        have h1 : ((n ^ 2 - m ^ 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - (m : ℤ) ^ 2 := by
          rw [Nat.cast_sub (Nat.pow_le_pow_left hnm 2)]; push_cast; rfl
        rw [← h1, Int.natAbs_natCast]
      rw [hsub] at hprod_abs; exact hprod_abs
  have hcop_mn : m.Coprime n := by
    simpa [Nat.Coprime, m, n, Int.gcd] using hcopZ
  have hpar_mn : (m + n) % 2 = 1 := by
    have hmod_abs : ∀ z : ℤ, ∀ r : ℕ, z % 2 = (r : ℤ) → z.natAbs % 2 = r % 2 := by
      intro z r hz
      have h1 : ((z.natAbs ^ 2 : ℕ) : ℤ) % 2 = ((r ^ 2 : ℕ) : ℤ) % 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq, Nat.cast_pow, sq, sq, Int.mul_emod, hz]
      have h2 : z.natAbs ^ 2 % 2 = r ^ 2 % 2 := by exact_mod_cast h1
      rw [sq_mod_two, sq_mod_two] at h2
      exact h2
    rcases hpar with ⟨hm_par, hn_par⟩ | ⟨hm_par, hn_par⟩
    · have := hmod_abs mZ 0 hm_par; have := hmod_abs nZ 1 hn_par; omega
    · have := hmod_abs mZ 1 hm_par; have := hmod_abs nZ 0 hn_par; omega
  rcases hXY with hxy | hxy
  · have hpos : 0 < 2 * m * n * (m ^ 2 - n ^ 2) := by rw [← hxy]; positivity
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : n < m := by
      by_contra h; push Not at h
      have : m ^ 2 - n ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hZ_eq, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring
  · have hpos : 0 < 2 * m * n * (n ^ 2 - m ^ 2) := by rw [← hxy]; positivity
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hpos; simp at hpos
    have hlt : m < n := by
      by_contra h; push Not at h
      have : n ^ 2 - m ^ 2 = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)
      rw [this] at hpos; simp at hpos
    refine ⟨n, m, hm_pos, hlt, hcop_mn.symm, by omega, by linarith, ?_⟩
    rw [hxy, Nat.sq_sub_sq]; ring

/-- Pairwise coprimality of `m, n, m - n, m + n` when `m.Coprime n`, `n < m`, and `(m + n) % 2 = 1`. -/
lemma coprime_four_of_pyth {m n : ℕ} (hlt : n < m) (hcop : m.Coprime n) (hpar : (m + n) % 2 = 1) :
    m.Coprime (m - n) ∧ m.Coprime (m + n) ∧ n.Coprime (m - n) ∧ n.Coprime (m + n) ∧
    (m - n).Coprime (m + n) := by
  have hm_sub : m.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpn : p ∣ n := by
      have h1 : p ∣ m - (m - n) := Nat.dvd_sub hpm hpms
      rwa [Nat.sub_sub_self (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hm_add : m.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_left] using hcop
  have hn_sub : n.Coprime (m - n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpms : p ∣ m - n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpm : p ∣ m := by
      have h1 : p ∣ (m - n) + n := dvd_add hpms hpn
      rwa [Nat.sub_add_cancel (by omega)] at h1
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  have hn_add : n.Coprime (m + n) := by
    simpa [Nat.coprime_add_self_right] using hcop.symm
  have hsub_add : (m - n).Coprime (m + n) := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ m - n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ m + n := hpd.trans (Nat.gcd_dvd_right _ _)
    have hp_odd : p ≠ 2 := by rintro rfl; omega
    have hp_2m : p ∣ 2 * m := by
      have : (m - n) + (m + n) = 2 * m := by omega
      rw [← this]; exact dvd_add hp1 hp2
    have hp_2n : p ∣ 2 * n := by
      have : (m + n) - (m - n) = 2 * n := by omega
      rw [← this]; exact Nat.dvd_sub hp2 hp1
    have hpm : p ∣ m := (hp.dvd_mul.mp hp_2m).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hpn : p ∣ n := (hp.dvd_mul.mp hp_2n).resolve_left (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
  exact ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩

/- ## Section 3: Helper Mod-8 Contradiction for `r^4 + s^4 = p * a^2` (`p ≡ 5 mod 8`) -/

private lemma no_r4_s4_mod8 {p a b c e : ℕ} (hp5 : p % 8 = 5) (ha_odd : a % 2 = 1)
    (hc_odd : c % 2 = 1) (he_odd : e % 2 = 1) (hcop : c.Coprime e)
    (h1 : c ^ 2 + 2 * b ^ 2 = p * a ^ 2) (h2 : p * a ^ 2 + 2 * b ^ 2 = e ^ 2) : False := by
  have hle : c ≤ e := by nlinarith only [h1, h2]
  let x := (e + c) / 2
  let y := (e - c) / 2
  have hxe : x + y = e := by omega
  have hxc : x = y + c := by omega
  have hxy_mul : x * y = b ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
  have hxy_cop : x.Coprime y := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : q ∣ x := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqy : q ∣ y := hqd.trans (Nat.gcd_dvd_right _ _)
    have hqe : q ∣ e := hxe ▸ dvd_add hqx hqy
    have hqc : q ∣ c := by
      have : x - y = c := by omega
      rw [← this]; exact Nat.dvd_sub hqx hqy
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqc hqe)
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hxy_cop hxy_mul
  have hrs_eq : r ^ 4 + s ^ 4 = p * a ^ 2 := by
    have hsum : x ^ 2 + y ^ 2 = p * a ^ 2 := by nlinarith only [h1, h2, hxe, hxc]
    rw [hr, hs] at hsum
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring, show (s ^ 2) ^ 2 = s ^ 4 by ring]
  have hrs_par : (r + s) % 2 = 1 := by
    have hre : r ^ 2 + s ^ 2 = e := by omega
    have := sq_mod_two r
    have := sq_mod_two s
    omega
  have hlhs : (r ^ 4 + s ^ 4) % 8 = 1 := by
    have h1' := pow4_mod_eight r
    have h2' := pow4_mod_eight s
    have hr_c : r ^ 4 % 8 = if r % 2 = 0 then 0 else 1 := h1'
    have hs_c : s ^ 4 % 8 = if s % 2 = 0 then 0 else 1 := h2'
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [hr, hs] at hr_c hs_c <;> omega
  have hrhs : (p * a ^ 2) % 8 = 5 := by
    rw [Nat.mul_mod, hp5, odd_sq_mod_eight ha_odd]
  rw [hrs_eq] at hlhs
  omega

/- ## Section 4: Main Fermat–Genocchi Infinite Descent Theorem -/

/-- For `d ∈ {1, 2}`, `d = p` (prime `p ≡ 3 mod 8`), or `d = 2 * p` (prime `p ≡ 5 mod 8`),
there are no `u, v, w, z : ℕ` with `0 < w`, `z.Coprime w`, `u^2 + d * w^2 = z^2`, and
`z^2 + d * w^2 = v^2`. -/
theorem no_congruent_squares {d : ℕ}
    (hd : d = 1 ∨ d = 2 ∨ (d.Prime ∧ d % 8 = 3) ∨ ∃ p : ℕ, p.Prime ∧ p % 8 = 5 ∧ d = 2 * p) :
    ∀ z u v w : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False := by
  have hd_sf : ¬ 4 ∣ d := by
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · decide
    · decide
    · omega
    · omega
  have hd_pos : 0 < d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, _, rfl⟩
    · omega
    · omega
    · exact hp.pos
    · exact Nat.mul_pos (by omega) hp.pos
  have hd_sqfree : Squarefree d := by
    rcases hd with rfl | rfl | ⟨hp, _⟩ | ⟨p, hp, hp8, rfl⟩
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact hp.squarefree
    · rw [Nat.squarefree_mul (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by omega) h; omega))]
      exact ⟨Nat.prime_two.squarefree, hp.squarefree⟩
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro u v w hw hcop hu hv
    have hz_pos : 0 < z := by nlinarith only [hu, hw, hd_pos]
    have hz_odd : z % 2 = 1 := by
      by_contra hze
      have hz0 : z % 2 = 0 := by omega
      have hz4 : z ^ 2 % 4 = 0 := by simpa [hz0] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4
        have h4dw : 4 ∣ d * w ^ 2 := by omega
        have h2w : 2 ∣ w := by
          by_contra hw2
          have hw1 : w % 2 = 1 := by omega
          have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
          have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
          omega
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (by omega) h2w)
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv1, one_ne_zero, ↓reduceIte] at hu4 hv4; omega
    have huv_odd : u % 2 = 1 ∧ v % 2 = 1 := by
      have hz4 : z ^ 2 % 4 = 1 := by simpa [hz_odd] using sq_mod_four z
      have hu4 := sq_mod_four u
      have hv4 := sq_mod_four v
      rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
      rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
      · simp only [hu0, hv0, ↓reduceIte] at hu4 hv4; omega
      · simp only [hu0, hv1, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · simp only [hu1, hv0, ↓reduceIte, one_ne_zero] at hu4 hv4; omega
      · exact ⟨hu1, hv1⟩
    have hw_even : 2 ∣ w := by
      have hu8 : u ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.1
      have hv8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight huv_odd.2
      have h4dw : 4 ∣ d * w ^ 2 := by omega
      by_contra hw2
      have hw1 : w % 2 = 1 := by omega
      have hw4 : w ^ 2 % 4 = 1 := by simpa [hw1] using sq_mod_four w
      have : (d * w ^ 2) % 4 = d % 4 := by rw [Nat.mul_mod, hw4]; simp
      omega
    have huv_lt : u < v := by nlinarith only [hu, hv, hw, hd_pos]
    let X := (v + u) / 2
    let Y := (v - u) / 2
    have hXv : X + Y = v := by omega
    have hXu : X = Y + u := by omega
    have hX_pos : 0 < X := by omega
    have hY_pos : 0 < Y := by omega
    have hpyth : X ^ 2 + Y ^ 2 = z ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_eq : 2 * X * Y = d * w ^ 2 := by nlinarith only [hu, hv, hXv, hXu]
    have hXY_cop : X.Coprime Y := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqX : q ∣ X := hqd.trans (Nat.gcd_dvd_left _ _)
      have hqY : q ∣ Y := hqd.trans (Nat.gcd_dvd_right _ _)
      have hqz2 : q ∣ z ^ 2 := by rw [← hpyth]; exact dvd_add (dvd_pow hqX (by omega)) (dvd_pow hqY (by omega))
      have hqz : q ∣ z := hq.dvd_of_dvd_pow hqz2
      have hq2 : q ≠ 2 := by rintro rfl; omega
      have hq2_dw : q ^ 2 ∣ d * w ^ 2 := by
        rw [← hXY_eq, sq]
        have : 2 * X * Y = 2 * (X * Y) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hqX hqY) 2
      have hqw : q ∣ w := by
        by_contra hnqw
        have hcop_qw : (q ^ 2).Coprime (w ^ 2) := (hq.coprime_iff_not_dvd.mpr hnqw).pow 2 2
        have hq2d : q ^ 2 ∣ d := hcop_qw.dvd_of_dvd_mul_right hq2_dw
        exact hq.not_isUnit (hd_sqfree q (by simpa [sq] using hq2d))
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqz hqw)
    obtain ⟨m, n, hn_pos, hlt, hcop_mn, hpar_mn, hz_eq, hXY_mn⟩ :=
      primitive_pythagorean_nat hXY_cop hX_pos hY_pos hpyth
    obtain ⟨hm_sub, hm_add, hn_sub, hn_add, hsub_add⟩ := coprime_four_of_pyth hlt hcop_mn hpar_mn
    let W := w / 2
    have h2W : 2 * W = w := by obtain ⟨k, hk⟩ := hw_even; omega
    have hW_pos : 0 < W := by omega
    have h4eq : m * n * (m - n) * (m + n) = d * W ^ 2 := by
      have h1 : 2 * X * Y = 4 * (m * n * (m - n) * (m + n)) := by
        rw [show 2 * X * Y = 2 * (X * Y) by ring, hXY_mn]; ring
      have h2 : d * w ^ 2 = 4 * (d * W ^ 2) := by
        rw [← h2W]; ring
      omega
    have hsub_odd : (m - n) % 2 = 1 := by omega
    have hadd_odd : (m + n) % 2 = 1 := hpar_mn
    have hcop_sq : ∀ {x y : ℕ}, (x ^ 2).Coprime (y ^ 2) → x.Coprime y := fun h =>
      (Nat.coprime_pow_left_iff (by omega) _ _).mp ((Nat.coprime_pow_right_iff (by omega) _ _).mp h)
    rcases hd with rfl | rfl | ⟨hp, hp8⟩ | ⟨p, hp, hp8, rfl⟩
    · -- Case 1: `d = 1`
      rw [one_mul] at h4eq
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨e, he⟩⟩ :=
        four_coprime_sq hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq
      have ha_lt : a < z := by
        have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
        have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
        have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
      have hab_cop : a.Coprime b := hcop_sq (ha ▸ hb ▸ hcop_mn)
      exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
    · -- Case 2: `d = 2`
      rcases four_coprime_prime_mul_sq Nat.prime_two hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
        have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
        omega
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · omega
      · omega
    · -- Case 3: `d = p` prime, `p ≡ 3 (mod 8)`
      have hd2 : d % 2 = 1 := by omega
      rcases four_coprime_prime_mul_sq hp hcop_mn hm_sub hm_add hn_sub hn_add hsub_add h4eq with
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
        ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
      · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha4 := sq_mod_four a
        have hd4 : d % 4 = 3 := by omega
        have hda4 : (d * a ^ 2) % 4 = 1 := by omega
        rw [Nat.mul_mod, hd4] at hda4
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
          (simp [h] at ha4; rw [ha4] at hda4; omega)
      · have ha_lt : a < z := by
          have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
          have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
          have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
        have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
        have hab_cop : a.Coprime b :=
          hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn)).2
        exact ih a ha_lt c e b hb_pos hab_cop (by omega) (by omega)
      · have hc1 : c % 2 = 1 := by
          have : (d * c ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
        have hdc8 : (d * c ^ 2) % 8 = 3 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
        have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
        have ha8 := sq_mod_eight a
        have hb8 := sq_mod_eight b
        omega
      · have he1 : e % 2 = 1 := by
          have : (d * e ^ 2) % 2 = 1 := by omega
          rw [Nat.mul_mod, sq_mod_two, hd2, one_mul, Nat.mod_mod] at this; exact this
        have hde4 : (d * e ^ 2) % 4 = 3 := by
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          rw [Nat.mul_mod, he4]; omega
        have ha4 := sq_mod_four a
        have hb4 := sq_mod_four b
        have ha_cases : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] at ha4 <;> omega
        have hb_cases : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h] at hb4 <;> omega
        omega
    · -- Case 4: `d = 2 * p`, `p` prime, `p ≡ 5 (mod 8)`
      have hp2 : p % 2 = 1 := by omega
      by_cases hm_even : m % 2 = 0
      · let m' := m / 2
        have hm2 : m = 2 * m' := by omega
        have h4eq' : m' * n * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m' * n * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hm2]; ring
          omega
        have hcop_m'n : m'.Coprime n := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hcop_mn
        have hcop_m's : m'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_sub
        have hcop_m'a : m'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hm_add
        rcases four_coprime_prime_mul_sq hp hcop_m'n hcop_m's hcop_m'a hn_sub hn_add hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hc4 : c ^ 2 % 4 = 1 := by simpa [hc1] using sq_mod_four c
          have he4 : e ^ 2 % 4 = 1 := by simpa [he1] using sq_mod_four e
          omega
        · have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have he8 : e ^ 2 % 8 = 1 := odd_sq_mod_eight he1
          have ha8 := sq_mod_eight a
          omega
        · have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc8 : c ^ 2 % 8 = 1 := odd_sq_mod_eight hc1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have ha8 := sq_mod_eight a
          omega
      · let n' := n / 2
        have hn2 : n = 2 * n' := by omega
        have h4eq' : m * n' * (m - n) * (m + n) = p * W ^ 2 := by
          have h1 : 2 * (m * n' * (m - n) * (m + n)) = 2 * (p * W ^ 2) := by
            rw [← mul_assoc 2 p (W ^ 2), ← h4eq, hn2]; ring
          omega
        have hcop_mn' : m.Coprime n' := Nat.Coprime.coprime_dvd_right ⟨2, by omega⟩ hcop_mn
        have hcop_n's : n'.Coprime (m - n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_sub
        have hcop_n'a : n'.Coprime (m + n) := Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ hn_add
        rcases four_coprime_prime_mul_sq hp hcop_mn' hm_sub hm_add hcop_n's hcop_n'a hsub_add h4eq' with
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩ |
          ⟨a, b, c, e, ha, hb, hc, he⟩ | ⟨a, b, c, e, ha, hb, hc, he⟩
        · have ha1 : a % 2 = 1 := by
            have : (p * a ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have hc1 : c % 2 = 1 := by have := sq_mod_two c; omega
          have he1 : e % 2 = 1 := by have := sq_mod_two e; omega
          have hce_cop : c.Coprime e := hcop_sq (hc ▸ he ▸ hsub_add)
          exact no_r4_s4_mod8 (b := b) hp8 ha1 hc1 he1 hce_cop (by omega) (by omega)
        · have ha_lt : a < z := by
            have h1 : a ≤ m := by rw [ha]; exact Nat.le_self_pow (by omega) a
            have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
            have h3 : 0 < n ^ 2 := Nat.pow_pos hn_pos; omega
          have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; simp at hb; omega
          have hab_cop : a.Coprime b :=
            hcop_sq (Nat.coprime_mul_iff_right.mp (ha ▸ hb ▸ hcop_mn')).2
          exact ih a ha_lt c e b hb_pos hab_cop (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have hc1 : c % 2 = 1 := by
            have : (p * c ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpc8 : (p * c ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight hc1]
          have hb8 := sq_mod_eight b
          omega
        · have ha1 : a % 2 = 1 := by have := sq_mod_two a; omega
          have he1 : e % 2 = 1 := by
            have : (p * e ^ 2) % 2 = 1 := by omega
            rw [Nat.mul_mod, sq_mod_two, hp2, one_mul, Nat.mod_mod] at this; exact this
          have ha8 : a ^ 2 % 8 = 1 := odd_sq_mod_eight ha1
          have hpe8 : (p * e ^ 2) % 8 = 5 := by rw [Nat.mul_mod, hp8, odd_sq_mod_eight he1]
          have hb8 := sq_mod_eight b
          omega

end FermatDescent

namespace ECToSquares

/-- If the square of a rational number `q` equals an integer `n`, then `q.den = 1`. -/
lemma rat_den_eq_one_of_sq_eq_int {q : ℚ} {n : ℤ} (h : q ^ 2 = (n : ℚ)) : q.den = 1 := by
  have h1 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have h2 : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨n * q.den, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have hnat : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hnat)
  have hcop2 : IsCoprime (q.den : ℤ) (q.num ^ 2) := hcop.pow_right
  have hu : IsUnit (q.den : ℤ) := isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hnat_u : q.den = 1 := by
    have := Int.natAbs_eq_iff.mp (Int.isUnit_iff_natAbs_eq.mp hu)
    omega
  exact hnat_u

/-- If `q ^ 2 = (n : ℚ)` for `n : ℕ`, then `q.num.natAbs ^ 2 = n`. -/
lemma rat_num_natAbs_sq_eq_of_sq_eq_nat {q : ℚ} {n : ℕ} (h : q ^ 2 = (n : ℚ)) :
    q.num.natAbs ^ 2 = n := by
  have hden : q.den = 1 := rat_den_eq_one_of_sq_eq_int (n := (n : ℤ)) (by simpa using h)
  have hq : q = (q.num : ℚ) := by
    rw [← Rat.num_div_den q, hden]
    simp
  rw [hq] at h
  have hz : q.num ^ 2 = (n : ℤ) := by exact_mod_cast h
  have hnat : (q.num.natAbs : ℤ) ^ 2 = (n : ℤ) := by
    rw [Int.natAbs_sq, hz]
  exact_mod_cast hnat

/-- **Elliptic-curve-to-congruent-squares bridge:**
    If there are no coprime `u, v, w, z : ℕ` (`0 < w`) with `u^2 + d*w^2 = z^2` and
    `z^2 + d*w^2 = v^2`, then every rational point on `E_d : y^2 = x^3 - d^2 x` has order
    dividing `2`. -/
theorem two_nsmul_eq_zero_of_no_congruent_squares (d : ℕ)
    (hno : ∀ u v w z : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False)
    (P : (⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point) :
    (2 : ℕ) • P = 0 := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -((d : ℚ) ^ 2), 0⟩
  cases P with
  | zero =>
    change (2 : ℕ) • (0 : W.toAffine.Point) = 0
    exact nsmul_zero 2
  | some x y hns =>
    have hy2 : y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x := by
      have heq := hns.left
      simp only [WeierstrassCurve.Affine.equation_iff] at heq
      linarith
    by_cases hy0 : y = 0
    · -- When `y = 0`, `-P = P`, so `2 • P = P + P = P + (-P) = 0`.
      have hneg : -(WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some x y hns := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        congr 1
        simp [WeierstrassCurve.Affine.negY, hy0]
      rw [two_nsmul]
      nth_rw 2 [← hneg]
      exact add_neg_cancel _
    · -- When `y ≠ 0`, build `r^2 - d = s^2` and `r^2 + d = t^2` in `ℚ`, then clear denominators!
      exfalso
      let r : ℚ := (x ^ 2 + (d : ℚ) ^ 2) / (2 * y)
      let s : ℚ := (x ^ 2 - 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
      let t : ℚ := (x ^ 2 + 2 * (d : ℚ) * x - (d : ℚ) ^ 2) / (2 * y)
      have h2y : (2 : ℚ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
      have hrs : r ^ 2 - (d : ℚ) = s ^ 2 := by
        dsimp only [r, s]
        field_simp [h2y]
        linear_combination -4 * (d : ℚ) * hy2
      have hrt : r ^ 2 + (d : ℚ) = t ^ 2 := by
        dsimp only [r, t]
        field_simp [h2y]
        linear_combination 4 * (d : ℚ) * hy2
      let w : ℕ := r.den
      let z : ℕ := r.num.natAbs
      have hw_pos : 0 < w := r.pos
      have hzw_cop : z.Coprime w := r.reduced
      have hrw_sq : (r * (w : ℚ)) ^ 2 = (z : ℚ) ^ 2 := by
        have h1 : r * (w : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
        rw [h1]
        have hz : ((z ^ 2 : ℕ) : ℤ) = r.num ^ 2 := Int.natAbs_sq r.num
        have hzQ : ((z ^ 2 : ℕ) : ℚ) = (r.num : ℚ) ^ 2 := by exact_mod_cast hz
        push_cast at hzQ
        exact hzQ.symm
      have hsw_sq : (s * (w : ℚ)) ^ 2 = ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
        rw [mul_pow, ← hrs, sub_mul, ← mul_pow, hrw_sq]
        push_cast
        ring
      have htw_sq : (t * (w : ℚ)) ^ 2 = ((z ^ 2 + d * w ^ 2 : ℕ) : ℚ) := by
        rw [mul_pow, ← hrt, add_mul, ← mul_pow, hrw_sq]
        push_cast
        ring
      have hdw_le_z : d * w ^ 2 ≤ z ^ 2 := by
        have hnn : (0 : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) - ((d * w ^ 2 : ℕ) : ℚ) := by
          rw [← hsw_sq]; positivity
        have hleQ : ((d * w ^ 2 : ℕ) : ℚ) ≤ ((z ^ 2 : ℕ) : ℚ) := sub_nonneg.mp hnn
        exact_mod_cast hleQ
      have hsw_sq_nat : (s * (w : ℚ)) ^ 2 = ((z ^ 2 - d * w ^ 2 : ℕ) : ℚ) := by
        rw [hsw_sq, Nat.cast_sub hdw_le_z]
      let u : ℕ := (s * (w : ℚ)).num.natAbs
      let v : ℕ := (t * (w : ℚ)).num.natAbs
      have hu_eq : u ^ 2 = z ^ 2 - d * w ^ 2 :=
        rat_num_natAbs_sq_eq_of_sq_eq_nat hsw_sq_nat
      have hv_eq : v ^ 2 = z ^ 2 + d * w ^ 2 :=
        rat_num_natAbs_sq_eq_of_sq_eq_nat htw_sq
      exact hno u v w z hw_pos hzw_cop (by omega) hv_eq.symm

end ECToSquares

namespace CongruentNumber

/-- Fermat–Genocchi infinite descent: for `d` in any of the four classical families, there are no
coprime `u, v, w, z : ℕ` (`0 < w`) with `u² + d w² = z²` and `z² + d w² = v²`. -/
theorem no_congruent_squares {d : ℕ} (hd : IsFermatGenocchi d) :
    ∀ z u v w : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False :=
  FermatDescent.no_congruent_squares hd

/-- Elliptic-curve-to-congruent-squares bridge via the multiplication-by-two formula: if no
coprime `u, v, w, z : ℕ` (`0 < w`) satisfy `u² + d w² = z²` and `z² + d w² = v²`, then every
rational point on `congCurve d` has order dividing `2`. -/
theorem two_nsmul_eq_zero_of_no_congruent_squares (d : ℕ)
    (hno : ∀ u v w z : ℕ, 0 < w → z.Coprime w →
      u ^ 2 + d * w ^ 2 = z ^ 2 → z ^ 2 + d * w ^ 2 = v ^ 2 → False)
    (P : (congCurve d).toAffine.Point) :
    (2 : ℕ) • P = 0 :=
  ECToSquares.two_nsmul_eq_zero_of_no_congruent_squares d hno P

/-- For every `d` in any of the four classical Fermat–Genocchi families (`d = 1`, `d = 2`,
prime `d ≡ 3 (mod 8)`, or `d = 2p` with prime `p ≡ 5 (mod 8)`), every rational point
`P ∈ E_d(ℚ)` satisfies `2 • P = 0`. -/
theorem two_nsmul_eq_zero_of_fermat_genocchi {d : ℕ} (hd : IsFermatGenocchi d)
    (P : (congCurve d).toAffine.Point) :
    (2 : ℕ) • P = 0 :=
  two_nsmul_eq_zero_of_no_congruent_squares d
    (fun u v w z hw hcop hu hv => no_congruent_squares hd z u v w hw hcop hu hv) P

end CongruentNumber
