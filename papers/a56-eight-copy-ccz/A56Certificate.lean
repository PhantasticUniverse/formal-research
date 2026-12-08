import Mathlib

/-!
The integer certificate for the root of the A56 measurement-tree computation.
This file verifies the root deficits, the positivity criterion, and the order
rules used to propagate bounds through a tree. The physical-protocol reduction
and the exhaustive generation of the graph are in the companion proof and code.
-/

namespace A56

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  xr : ℤ
  xi : ℤ
  yr : ℤ
  yi : ℤ
  zr : ℤ
  zi : ℤ
  deriving DecidableEq

def sq (r i : ℝ) : ℝ := r ^ 2 + i ^ 2

def cross (r i ur ui vr vi : ℝ) : ℝ :=
  2 * (ur * (r * vr - i * vi) + ui * (r * vi + i * vr))

def pairForm (a b r i ur ui vr vi : ℝ) : ℝ :=
  a * sq ur ui + b * sq vr vi + cross r i ur ui vr vi

def quadratic (a b c xR xI yR yI zR zI ur ui vr vi wr wi : ℝ) : ℝ :=
  a * sq ur ui + pairForm b c zR zI vr vi wr wi +
    cross xR xI ur ui vr vi + cross yR yI ur ui wr wi

def det (a b c xR xI yR yI zR zI : ℝ) : ℝ :=
  a*b*c - a*sq zR zI - b*sq yR yI - c*sq xR xI +
    2*((xR*zR-xI*zI)*yR+(xR*zI+xI*zR)*yI)

theorem sq_nonnegative (r i : ℝ) : 0 ≤ sq r i := by
  unfold sq
  positivity

private theorem zero_of_sq_nonpositive {r i : ℝ} (h : sq r i ≤ 0) : r = 0 ∧ i = 0 := by
  unfold sq at h
  have hr : r ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg i]
  have hi : i ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg i]
  constructor
  · by_contra hn
    exact pow_ne_zero 2 hn hr
  · by_contra hn
    exact pow_ne_zero 2 hn hi

theorem pair_nonnegative (a b r i ur ui vr vi : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hm : 0 ≤ a * b - sq r i) :
    0 ≤ pairForm a b r i ur ui vr vi := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hh : sq r i ≤ 0 := by linarith
    obtain ⟨rfl, rfl⟩ := zero_of_sq_nonpositive hh
    simpa [pairForm, cross] using mul_nonneg hb (sq_nonnegative vr vi)
  · have hid : a * pairForm a b r i ur ui vr vi =
        sq (a*ur+r*vr-i*vi) (a*ui+r*vi+i*vr) + (a*b-sq r i) * sq vr vi := by
      unfold pairForm cross sq
      ring
    have hs : 0 ≤ a * pairForm a b r i ur ui vr vi := by
      rw [hid]
      exact add_nonneg (sq_nonnegative _ _) (mul_nonneg hm (sq_nonnegative _ _))
    exact (mul_nonneg_iff_of_pos_left hp).mp hs

theorem quadratic_nonnegative
    (a b c xR xI yR yI zR zI ur ui vr vi wr wi : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 ≤ a*b-sq xR xI) (hac : 0 ≤ a*c-sq yR yI)
    (hbc : 0 ≤ b*c-sq zR zI) (hdet : 0 ≤ det a b c xR xI yR yI zR zI) :
    0 ≤ quadratic a b c xR xI yR yI zR zI ur ui vr vi wr wi := by
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hx : sq xR xI ≤ 0 := by linarith
    have hy : sq yR yI ≤ 0 := by linarith
    obtain ⟨rfl, rfl⟩ := zero_of_sq_nonpositive hx
    obtain ⟨rfl, rfl⟩ := zero_of_sq_nonpositive hy
    simpa [quadratic, cross] using pair_nonnegative b c zR zI vr vi wr wi hb hc hbc
  · let bb := a*b-sq xR xI
    let cc := a*c-sq yR yI
    let rr := a*zR-(xR*yR+xI*yI)
    let ii := a*zI-(xR*yI-xI*yR)
    have hd : bb*cc-sq rr ii = a * det a b c xR xI yR yI zR zI := by
      dsimp [bb, cc, rr, ii, sq, det]
      ring
    have hp2 := pair_nonnegative bb cc rr ii vr vi wr wi hab hac
      (hd ▸ mul_nonneg hp.le hdet)
    have hid : a * quadratic a b c xR xI yR yI zR zI ur ui vr vi wr wi =
        sq (a*ur+xR*vr-xI*vi+yR*wr-yI*wi)
          (a*ui+xR*vi+xI*vr+yR*wi+yI*wr) + pairForm bb cc rr ii vr vi wr wi := by
      unfold quadratic pairForm cross
      dsimp [bb, cc, rr, ii, sq]
      ring
    have hs : 0 ≤ a * quadratic a b c xR xI yR yI zR zI ur ui vr vi wr wi := by
      rw [hid]
      exact add_nonneg (sq_nonnegative _ _) hp2
    exact (mul_nonneg_iff_of_pos_left hp).mp hs

def Form.minors (m : Form) : Prop :=
  let ⟨a, b, c, xR, xI, yR, yI, zR, zI⟩ := m
  let XX := xR^2 + xI^2
  let YY := yR^2 + yI^2
  let ZZ := zR^2 + zI^2
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    0 ≤ a*b-XX ∧ 0 ≤ a*c-YY ∧ 0 ≤ b*c-ZZ ∧
    0 ≤ a*b*c-a*ZZ-b*YY-c*XX+2*((xR*zR-xI*zI)*yR+(xR*zI+xI*zR)*yI)

instance (m : Form) : Decidable m.minors := by
  cases m
  unfold Form.minors
  infer_instance

def Form.eval (m : Form) (ur ui vr vi wr wi : ℝ) : ℝ :=
  quadratic m.a m.b m.c m.xr m.xi m.yr m.yi m.zr m.zi ur ui vr vi wr wi

theorem Form.minors_sound (m : Form) (h : m.minors) (ur ui vr vi wr wi : ℝ) :
    0 ≤ m.eval ur ui vr vi wr wi := by
  obtain ⟨a,b,c,xR,xI,yR,yI,zR,zI⟩ := m
  obtain ⟨ha,hb,hc,hab,hac,hbc,hd⟩ := h
  exact quadratic_nonnegative _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (by unfold sq; exact_mod_cast hab)
    (by unfold sq; exact_mod_cast hac)
    (by unfold sq; exact_mod_cast hbc)
    (by unfold det sq; exact_mod_cast hd)

def Form.sub (m n : Form) : Form :=
  ⟨m.a - n.a, m.b - n.b, m.c - n.c, m.xr - n.xr, m.xi - n.xi,
    m.yr - n.yr, m.yi - n.yi, m.zr - n.zr, m.zi - n.zi⟩

theorem Form.eval_sub (m n : Form) (ur ui vr vi wr wi : ℝ) :
    (m.sub n).eval ur ui vr vi wr wi =
      m.eval ur ui vr vi wr wi - n.eval ur ui vr vi wr wi := by
  simp only [Form.eval, Form.sub, Int.cast_sub]
  unfold quadratic pairForm cross
  ring

def bound : Form := ⟨24576, 24576, 24576, 0, 0, 0, 0, 0, 0⟩

theorem bound_eval (ur ui vr vi wr wi : ℝ) :
    bound.eval ur ui vr vi wr wi = 24576 * (sq ur ui + sq vr vi + sq wr wi) := by
  norm_num [bound, Form.eval, quadratic, pairForm, cross]
  ring

theorem orthonormal_scale : (24576 : ℚ) / (32 * 896) = 6 / 7 := by norm_num

/-- Pointwise order on the quadratic forms used to summarize subtrees. -/
def Below (small large : Form) : Prop :=
  ∀ ur ui vr vi wr wi, small.eval ur ui vr vi wr wi ≤ large.eval ur ui vr vi wr wi

theorem below_of_minors {small large : Form} (h : (large.sub small).minors) :
    Below small large := by
  intro ur ui vr vi wr wi
  have hp := Form.minors_sound _ h ur ui vr vi wr wi
  rw [Form.eval_sub] at hp
  exact sub_nonneg.mp hp

theorem below_trans {a b c : Form} (hab : Below a b) (hbc : Below b c) : Below a c :=
  fun ur ui vr vi wr wi => le_trans (hab ur ui vr vi wr wi) (hbc ur ui vr vi wr wi)

def Form.add (m n : Form) : Form :=
  ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.xr + n.xr, m.xi + n.xi,
    m.yr + n.yr, m.yi + n.yi, m.zr + n.zr, m.zi + n.zi⟩

theorem Form.eval_add (m n : Form) (ur ui vr vi wr wi : ℝ) :
    (m.add n).eval ur ui vr vi wr wi =
      m.eval ur ui vr vi wr wi + n.eval ur ui vr vi wr wi := by
  simp only [Form.eval, Form.add, Int.cast_add]
  unfold quadratic pairForm cross
  ring

theorem below_add {a b c d : Form} (hab : Below a b) (hcd : Below c d) :
    Below (a.add c) (b.add d) := by
  intro ur ui vr vi wr wi
  rw [Form.eval_add, Form.eval_add]
  exact add_le_add (hab ur ui vr vi wr wi) (hcd ur ui vr vi wr wi)

/-- An effect expression for a binary measurement tree after terminal refinement. -/
inductive Tree where
  | leaf (effect : Form)
  | fork (left right : Tree)

def Tree.effect : Tree → Form
  | .leaf m => m
  | .fork left right => left.effect.add right.effect

/-- An envelope is justified by the checked dominance operations at its nodes. -/
inductive Envelope : Tree → Form → Prop where
  | leaf {v m : Form} : (m.sub v).minors → Envelope (.leaf v) m
  | fork {l r : Tree} {x y m : Form} :
      Envelope l x → Envelope r y → (m.sub (x.add y)).minors → Envelope (.fork l r) m

theorem Envelope.sound {t : Tree} {m : Form} (h : Envelope t m) : Below t.effect m := by
  induction h with
  | leaf h => exact below_of_minors h
  | fork _ _ h hl hr => exact below_trans (below_add hl hr) (below_of_minors h)

-- BEGIN ROOT DEFICITS
def rootDeficits : List Form := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 4096, 4096, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 8192, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨4096, 0, 4096, 0, 0, 0, 0, 0, 0⟩,
  ⟨4096, 4096, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨4096, 8192, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 4096, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 8192, 4096, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 8192, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, -4096, 0, 0, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, -4096, 0, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 0, -4096, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 0, 0, -4096⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 0, 0, 4096⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 0, 4096, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 0, 4096, 0, 0⟩,
  ⟨8192, 8192, 16384, 0, 0, 4096, 0, 0, 0⟩,
  ⟨8192, 10240, 14336, 0, 0, 0, 0, -2048, 0⟩,
  ⟨8192, 10240, 14336, 0, 0, 0, 0, 0, -2048⟩,
  ⟨8192, 10240, 14336, 0, 0, 0, 0, 0, 2048⟩,
  ⟨8192, 10240, 14336, 0, 0, 0, 0, 2048, 0⟩,
  ⟨8192, 12288, 12288, 0, 0, 0, 0, -4096, 0⟩,
  ⟨8192, 12288, 12288, 0, 0, 0, 0, 0, -4096⟩,
  ⟨8192, 12288, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 12288, 12288, 0, 0, 0, 0, 0, 4096⟩,
  ⟨8192, 12288, 12288, 0, 0, 0, 0, 4096, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, -4096, 0, 0, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, -4096, 0, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 0, -4096, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 0, 0, -4096⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 0, 0, 4096⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 0, 4096, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 0, 4096, 0, 0⟩,
  ⟨8192, 12288, 16384, 0, 0, 4096, 0, 0, 0⟩,
  ⟨8192, 14336, 10240, 0, 0, 0, 0, -2048, 0⟩,
  ⟨8192, 14336, 10240, 0, 0, 0, 0, 0, -2048⟩,
  ⟨8192, 14336, 10240, 0, 0, 0, 0, 0, 2048⟩,
  ⟨8192, 14336, 10240, 0, 0, 0, 0, 2048, 0⟩,
  ⟨8192, 16384, 8192, -4096, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 8192, 0, -4096, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 8192, 0, 0, 0, 0, -4096, 0⟩,
  ⟨8192, 16384, 8192, 0, 0, 0, 0, 0, -4096⟩,
  ⟨8192, 16384, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 8192, 0, 0, 0, 0, 0, 4096⟩,
  ⟨8192, 16384, 8192, 0, 0, 0, 0, 4096, 0⟩,
  ⟨8192, 16384, 8192, 0, 4096, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 8192, 4096, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 12288, -4096, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 12288, 0, -4096, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 12288, 0, 0, 0, 0, -4096, 0⟩,
  ⟨8192, 16384, 12288, 0, 0, 0, 0, 0, -4096⟩,
  ⟨8192, 16384, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 12288, 0, 0, 0, 0, 0, 4096⟩,
  ⟨8192, 16384, 12288, 0, 0, 0, 0, 4096, 0⟩,
  ⟨8192, 16384, 12288, 0, 4096, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 12288, 4096, 0, 0, 0, 0, 0⟩,
  ⟨8192, 16384, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨10240, 8192, 14336, 0, 0, -2048, 0, 0, 0⟩,
  ⟨10240, 8192, 14336, 0, 0, 0, -2048, 0, 0⟩,
  ⟨10240, 8192, 14336, 0, 0, 0, 2048, 0, 0⟩,
  ⟨10240, 8192, 14336, 0, 0, 2048, 0, 0, 0⟩,
  ⟨10240, 14336, 8192, -2048, 0, 0, 0, 0, 0⟩,
  ⟨10240, 14336, 8192, 0, -2048, 0, 0, 0, 0⟩,
  ⟨10240, 14336, 8192, 0, 2048, 0, 0, 0, 0⟩,
  ⟨10240, 14336, 8192, 2048, 0, 0, 0, 0, 0⟩,
  ⟨12288, 8192, 12288, 0, 0, -4096, 0, 0, 0⟩,
  ⟨12288, 8192, 12288, 0, 0, 0, -4096, 0, 0⟩,
  ⟨12288, 8192, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 8192, 12288, 0, 0, 0, 4096, 0, 0⟩,
  ⟨12288, 8192, 12288, 0, 0, 4096, 0, 0, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, -4096, 0, 0, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, -4096, 0, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 0, -4096, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 0, 0, -4096⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 0, 0, 4096⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 0, 4096, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 0, 4096, 0, 0⟩,
  ⟨12288, 8192, 16384, 0, 0, 4096, 0, 0, 0⟩,
  ⟨12288, 12288, 8192, -4096, 0, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 8192, 0, -4096, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 8192, 0, 4096, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 8192, 4096, 0, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 12288, 20480, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 14336, 14336, 0, 0, 0, 0, -2048, 0⟩,
  ⟨12288, 14336, 14336, 0, 0, 0, 0, 0, -2048⟩,
  ⟨12288, 14336, 14336, 0, 0, 0, 0, 0, 2048⟩,
  ⟨12288, 14336, 14336, 0, 0, 0, 0, 2048, 0⟩,
  ⟨12288, 16384, 8192, -4096, 0, 0, 0, 0, 0⟩,
  ⟨12288, 16384, 8192, 0, -4096, 0, 0, 0, 0⟩,
  ⟨12288, 16384, 8192, 0, 0, 0, 0, -4096, 0⟩,
  ⟨12288, 16384, 8192, 0, 0, 0, 0, 0, -4096⟩,
  ⟨12288, 16384, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 16384, 8192, 0, 0, 0, 0, 0, 4096⟩,
  ⟨12288, 16384, 8192, 0, 0, 0, 0, 4096, 0⟩,
  ⟨12288, 16384, 8192, 0, 4096, 0, 0, 0, 0⟩,
  ⟨12288, 16384, 8192, 4096, 0, 0, 0, 0, 0⟩,
  ⟨12288, 16384, 20480, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 20480, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨12288, 20480, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨14336, 8192, 10240, 0, 0, -2048, 0, 0, 0⟩,
  ⟨14336, 8192, 10240, 0, 0, 0, -2048, 0, 0⟩,
  ⟨14336, 8192, 10240, 0, 0, 0, 2048, 0, 0⟩,
  ⟨14336, 8192, 10240, 0, 0, 2048, 0, 0, 0⟩,
  ⟨14336, 10240, 8192, -2048, 0, 0, 0, 0, 0⟩,
  ⟨14336, 10240, 8192, 0, -2048, 0, 0, 0, 0⟩,
  ⟨14336, 10240, 8192, 0, 2048, 0, 0, 0, 0⟩,
  ⟨14336, 10240, 8192, 2048, 0, 0, 0, 0, 0⟩,
  ⟨14336, 12288, 14336, 0, 0, -2048, 0, 0, 0⟩,
  ⟨14336, 12288, 14336, 0, 0, 0, -2048, 0, 0⟩,
  ⟨14336, 12288, 14336, 0, 0, 0, 2048, 0, 0⟩,
  ⟨14336, 12288, 14336, 0, 0, 2048, 0, 0, 0⟩,
  ⟨14336, 14336, 12288, -2048, 0, 0, 0, 0, 0⟩,
  ⟨14336, 14336, 12288, 0, -2048, 0, 0, 0, 0⟩,
  ⟨14336, 14336, 12288, 0, 2048, 0, 0, 0, 0⟩,
  ⟨14336, 14336, 12288, 2048, 0, 0, 0, 0, 0⟩,
  ⟨14336, 16384, 18432, 0, 0, -2048, 0, 0, 0⟩,
  ⟨14336, 16384, 18432, 0, 0, 0, -2048, 0, 0⟩,
  ⟨14336, 16384, 18432, 0, 0, 0, 2048, 0, 0⟩,
  ⟨14336, 16384, 18432, 0, 0, 2048, 0, 0, 0⟩,
  ⟨14336, 18432, 16384, -2048, 0, 0, 0, 0, 0⟩,
  ⟨14336, 18432, 16384, 0, -2048, 0, 0, 0, 0⟩,
  ⟨14336, 18432, 16384, 0, 2048, 0, 0, 0, 0⟩,
  ⟨14336, 18432, 16384, 2048, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, -4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, -4096, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 0, -4096, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 0, 0, -4096, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 0, 0, 4096, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 0, 4096, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 0, 4096, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 8192, 4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, -4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, -4096, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 0, -4096, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 0, 0, -4096, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 0, 0, 4096, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 0, 4096, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 0, 4096, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 12288, 4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 8192, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, -4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, -4096, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 0, -4096, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 0, 0, -4096, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 0, 0, 4096, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 0, 4096, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 0, 4096, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 8192, 4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 12288, 20480, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 14336, 18432, 0, 0, 0, 0, -2048, 0⟩,
  ⟨16384, 14336, 18432, 0, 0, 0, 0, 0, -2048⟩,
  ⟨16384, 14336, 18432, 0, 0, 0, 0, 0, 2048⟩,
  ⟨16384, 14336, 18432, 0, 0, 0, 0, 2048, 0⟩,
  ⟨16384, 16384, 8192, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, -4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, -4096, 0, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, -4096, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, -4096, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 0, -4096, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 0, 0, -4096⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 0, 0, 4096⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 0, 4096, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 0, 4096, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 0, 4096, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 0, 4096, 0, 0, 0, 0⟩,
  ⟨16384, 16384, 16384, 4096, 0, 0, 0, 0, 0⟩,
  ⟨16384, 18432, 14336, 0, 0, 0, 0, -2048, 0⟩,
  ⟨16384, 18432, 14336, 0, 0, 0, 0, 0, -2048⟩,
  ⟨16384, 18432, 14336, 0, 0, 0, 0, 0, 2048⟩,
  ⟨16384, 18432, 14336, 0, 0, 0, 0, 2048, 0⟩,
  ⟨16384, 20480, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨18432, 14336, 16384, -2048, 0, 0, 0, 0, 0⟩,
  ⟨18432, 14336, 16384, 0, -2048, 0, 0, 0, 0⟩,
  ⟨18432, 14336, 16384, 0, 2048, 0, 0, 0, 0⟩,
  ⟨18432, 14336, 16384, 2048, 0, 0, 0, 0, 0⟩,
  ⟨18432, 16384, 14336, 0, 0, -2048, 0, 0, 0⟩,
  ⟨18432, 16384, 14336, 0, 0, 0, -2048, 0, 0⟩,
  ⟨18432, 16384, 14336, 0, 0, 0, 2048, 0, 0⟩,
  ⟨18432, 16384, 14336, 0, 0, 2048, 0, 0, 0⟩,
  ⟨20480, 12288, 12288, 0, 0, 0, 0, 0, 0⟩,
  ⟨20480, 12288, 16384, 0, 0, 0, 0, 0, 0⟩,
  ⟨20480, 16384, 12288, 0, 0, 0, 0, 0, 0⟩
]
-- END ROOT DEFICITS

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem root_minor_certificate : rootDeficits.all (fun d => decide d.minors) = true := by
  decide

theorem root_action_bound (m : Form) (h : bound.sub m ∈ rootDeficits) : Below m bound := by
  apply below_of_minors
  exact of_decide_eq_true (List.all_eq_true.mp root_minor_certificate _ h)

theorem tree_root_bound {t : Tree} {m : Form} (h : Envelope t m)
    (hm : bound.sub m ∈ rootDeficits) : Below t.effect bound :=
  below_trans h.sound (root_action_bound m hm)

end A56
