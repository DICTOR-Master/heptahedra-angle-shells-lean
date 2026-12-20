module

public import Mathlib

@[expose] public section

/-!
# Exact arithmetic in `ℤ[φ]`

`(a, b) : ℤ × ℤ` stands for `a + b φ`, `φ = Real.goldenRatio` (the encoding of the DICTO Heptahedra library,
`DictoHeptahedra.ZPhi`). Sums and products are computed on pairs (`φ² = φ + 1`); `zpPos` decides positivity exactly through
the norm `a² + ab - b²`. `ev` is the evaluation in `ℝ`; it is injective (φ is irrational) and `zpPos x = true ↔ 0 < ev x`.

With Claude (Anthropic).
-/

namespace HeptaAngles

/-- `a + b φ`. -/
abbrev ZP := ℤ × ℤ

/-- A vector with entries in `ℤ[φ]`. -/
abbrev ZV := ZP × ZP × ZP

def zpAdd (x y : ZP) : ZP := (x.1 + y.1, x.2 + y.2)
def zpNeg (x : ZP) : ZP := (-x.1, -x.2)
def zpSub (x y : ZP) : ZP := (x.1 - y.1, x.2 - y.2)
def zpMul (x y : ZP) : ZP := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zpZsmul (k : ℤ) (x : ZP) : ZP := (k * x.1, k * x.2)

/-- The norm `(a + bφ)(a + b(1 - φ)) = a² + ab - b²`. -/
def zpNorm (x : ZP) : ℤ := x.1 * x.1 + x.1 * x.2 - x.2 * x.2

/-- The conjugate `a + b(1 - φ) = (a + b) - bφ`. -/
def zpConj (x : ZP) : ZP := (x.1 + x.2, -x.2)

/-- Exact positivity of `a + b φ`. -/
def zpPos (x : ZP) : Bool :=
  (decide (0 ≤ x.1) && decide (0 ≤ x.2) && decide (0 < x.1 + x.2)) ||
  (decide (0 < x.1) && decide (x.2 < 0) && decide (0 < zpNorm x)) ||
  (decide (x.1 < 0) && decide (0 < x.2) && decide (zpNorm x < 0))

/-- `x < y`, exactly. -/
def zpLt (x y : ZP) : Bool := zpPos (zpSub y x)

/-- `x ≤ y`, exactly. -/
def zpLe (x y : ZP) : Bool := decide (x = y) || zpLt x y

def zvZero : ZV := ((0, 0), (0, 0), (0, 0))
def zvAdd (u v : ZV) : ZV := (zpAdd u.1 v.1, zpAdd u.2.1 v.2.1, zpAdd u.2.2 v.2.2)
def zvSub (u v : ZV) : ZV := (zpSub u.1 v.1, zpSub u.2.1 v.2.1, zpSub u.2.2 v.2.2)
/-- `c u` for `c ∈ ℤ[φ]`. -/
def zvSmul (c : ZP) (u : ZV) : ZV := (zpMul c u.1, zpMul c u.2.1, zpMul c u.2.2)
/-- `k u` for an integer `k`. -/
def zvZsmul (k : ℤ) (u : ZV) : ZV := (zpZsmul k u.1, zpZsmul k u.2.1, zpZsmul k u.2.2)
def zvDot (u v : ZV) : ZP := zpAdd (zpAdd (zpMul u.1 v.1) (zpMul u.2.1 v.2.1)) (zpMul u.2.2 v.2.2)
def zvCross (u v : ZV) : ZV :=
  (zpSub (zpMul u.2.1 v.2.2) (zpMul u.2.2 v.2.1), zpSub (zpMul u.2.2 v.1) (zpMul u.1 v.2.2),
    zpSub (zpMul u.1 v.2.1) (zpMul u.2.1 v.1))

/-! ## Evaluation in `ℝ` -/

local notation "φ" => Real.goldenRatio

/-- The real number `a + b φ`. -/
noncomputable def ev (x : ZP) : ℝ := x.1 + x.2 * φ

@[simp] lemma ev_add (x y : ZP) : ev (zpAdd x y) = ev x + ev y := by
  simp only [ev, zpAdd]; push_cast; ring

@[simp] lemma ev_neg (x : ZP) : ev (zpNeg x) = - ev x := by
  simp only [ev, zpNeg]; push_cast; ring

@[simp] lemma ev_sub (x y : ZP) : ev (zpSub x y) = ev x - ev y := by
  simp only [ev, zpSub]; push_cast; ring

@[simp] lemma ev_mul (x y : ZP) : ev (zpMul x y) = ev x * ev y := by
  have h := Real.goldenRatio_sq
  simp only [ev, zpMul]; push_cast
  linear_combination (-((x.2 : ℝ) * y.2)) * h

@[simp] lemma ev_zsmul (k : ℤ) (x : ZP) : ev (zpZsmul k x) = k * ev x := by
  simp only [ev, zpZsmul]; push_cast; ring

@[simp] lemma ev_zero : ev (0, 0) = 0 := by simp [ev]

lemma ev_mul_conj (x : ZP) : ev x * ev (zpConj x) = zpNorm x := by
  have h := Real.goldenRatio_sq
  simp only [ev, zpConj, zpNorm]; push_cast
  linear_combination (-((x.2 : ℝ) * x.2)) * h

/-- `ev` is injective (φ is irrational). -/
lemma ev_injective : Function.Injective ev := by
  intro x y h
  have hirr := Real.goldenRatio_irrational
  simp only [ev] at h
  by_cases hb : x.2 = y.2
  · have : (x.1 : ℝ) = y.1 := by rw [hb] at h; linarith
    exact Prod.ext (by exact_mod_cast this) hb
  · exfalso
    have hb' : ((x.2 - y.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
    have hm : ((x.2 - y.2 : ℤ) : ℝ) * φ = ((y.1 - x.1 : ℤ) : ℝ) := by
      push_cast; linarith
    have : φ = ((y.1 - x.1 : ℤ) : ℝ) / ((x.2 - y.2 : ℤ) : ℝ) := by
      rw [eq_div_iff hb', mul_comm]; exact hm
    exact hirr ⟨((y.1 - x.1 : ℤ) : ℚ) / ((x.2 - y.2 : ℤ) : ℚ), by rw [this]; push_cast; ring⟩

lemma ev_eq_zero_iff (x : ZP) : ev x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h; exact ev_injective (by rw [h, ev_zero])
  · rintro rfl; exact ev_zero

lemma zpNorm_ne_zero {x : ZP} (hx : x ≠ (0, 0)) : zpNorm x ≠ 0 := by
  intro h
  have h1 := ev_mul_conj x
  rw [h] at h1; push_cast at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hx ((ev_eq_zero_iff x).mp h2)
  · have := (ev_eq_zero_iff _).mp h2
    simp only [zpConj, Prod.mk.injEq] at this
    exact hx (Prod.ext (by simp; omega) (by simp; omega))

lemma zpPos_eq (x : ZP) : zpPos x = true ↔ (0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2) ∨ (0 < x.1 ∧ x.2 < 0 ∧ 0 < zpNorm x) ∨
    (x.1 < 0 ∧ 0 < x.2 ∧ zpNorm x < 0) := by
  unfold zpPos; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

lemma ev_pos {x : ZP} (h : zpPos x = true) : 0 < ev x := by
  rw [zpPos_eq] at h
  obtain ⟨a, b⟩ := x
  simp only [zpNorm] at h
  have g1 := Real.one_lt_goldenRatio
  have g2 := Real.goldenRatio_sq
  simp only [ev]
  have key : ((a : ℝ) + b * φ) * ((a : ℝ) + b * (1 - φ)) = a * a + a * b - b * b := by
    linear_combination (-((b : ℝ) * b)) * g2
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have ha : (0 : ℝ) ≤ a := by exact_mod_cast h1
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast h2
    have hab : (0 : ℝ) < a + b := by exact_mod_cast h3
    nlinarith [mul_nonneg hb (sub_nonneg.mpr g1.le)]
  · have ha : (0 : ℝ) < a := by exact_mod_cast h1
    have hb : (b : ℝ) < 0 := by exact_mod_cast h2
    have hn : (0 : ℝ) < a * a + a * b - b * b := by exact_mod_cast h3
    have hq : 0 < (a : ℝ) + b * (1 - φ) := by nlinarith
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hq.le
    linarith
  · have ha : (a : ℝ) < 0 := by exact_mod_cast h1
    have hb : (0 : ℝ) < b := by exact_mod_cast h2
    have hn : (a : ℝ) * a + a * b - b * b < 0 := by exact_mod_cast h3
    have hq : (a : ℝ) + b * (1 - φ) < 0 := by nlinarith
    by_contra hc
    push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos hc hq.le
    linarith

lemma zpNorm_neg (x : ZP) : zpNorm (zpNeg x) = zpNorm x := by
  simp only [zpNorm, zpNeg]; ring

/-- Trichotomy of the exact sign. -/
lemma zpPos_trichotomy (x : ZP) : zpPos x = true ∨ x = (0, 0) ∨ zpPos (zpNeg x) = true := by
  by_cases h0 : x = (0, 0)
  · exact Or.inr (Or.inl h0)
  have hN := zpNorm_ne_zero h0
  have hN' : zpNorm (zpNeg x) = zpNorm x := zpNorm_neg x
  rw [zpPos_eq, zpPos_eq, hN']
  simp only [zpNeg]
  obtain ⟨a, b⟩ := x
  have hne : ¬ (a = 0 ∧ b = 0) := fun ⟨h1, h2⟩ => h0 (by rw [h1, h2])
  simp only [Prod.mk.injEq] at h0 ⊢
  generalize zpNorm (a, b) = N at hN ⊢
  omega

lemma zpPos_iff (x : ZP) : zpPos x = true ↔ 0 < ev x := by
  refine ⟨ev_pos, fun h => ?_⟩
  rcases zpPos_trichotomy x with h1 | h1 | h1
  · exact h1
  · rw [h1, ev_zero] at h; exact absurd h (lt_irrefl 0)
  · have := ev_pos h1; rw [ev_neg] at this; linarith

lemma zpLt_iff (x y : ZP) : zpLt x y = true ↔ ev x < ev y := by
  rw [zpLt, zpPos_iff, ev_sub]; constructor <;> intro h <;> linarith

lemma zpLe_iff (x y : ZP) : zpLe x y = true ↔ ev x ≤ ev y := by
  rw [zpLe, Bool.or_eq_true, decide_eq_true_eq, zpLt_iff]
  constructor
  · rintro (h | h)
    · rw [h]
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl (ev_injective h)

end HeptaAngles
