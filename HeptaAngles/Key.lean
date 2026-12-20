module

public import HeptaAngles.Arith

@[expose] public section

/-!
# Same direction, decided exactly, and a canonical key for it

`sameDir p q` (cross product zero and dot product positive, both computed exactly in `ℤ[φ]`) holds for nonzero `p`, `q`
exactly when `q` is a positive multiple of `p` as real vectors (`sameDir_iff_par`). `dirKey p` is the list
`[i, sign, ratios]`: `i` the first nonzero coordinate of `p`, its sign, and the other coordinates divided by it, as elements
of `ℚ(φ)` in lowest terms (`ℚ × ℚ`). For nonzero vectors, `dirKey p = dirKey q ↔ sameDir p q` (`dirKey_eq_iff`), so the
number of distinct keys is the number of distinct directions.

With Claude (Anthropic).
-/

namespace HeptaAngles

local notation "φ" => Real.goldenRatio

/-- Same direction: `p × q = 0` and `p · q > 0`, exactly. -/
def sameDir (p q : ZV) : Prop := zvCross p q = zvZero ∧ zpPos (zvDot p q) = true

instance (p q : ZV) : Decidable (sameDir p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- `q` is a positive multiple of `p`, as real vectors. -/
def Par (p q : ZV) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ev q.1 = t * ev p.1 ∧ ev q.2.1 = t * ev p.2.1 ∧ ev q.2.2 = t * ev p.2.2

lemma zv_eq_zero_iff (p : ZV) : p = zvZero ↔ ev p.1 = 0 ∧ ev p.2.1 = 0 ∧ ev p.2.2 = 0 := by
  rw [ev_eq_zero_iff, ev_eq_zero_iff, ev_eq_zero_iff]
  obtain ⟨a, b, c⟩ := p
  simp [zvZero]

/-- The real lemma behind `sameDir_iff_par`. -/
lemma par_real (x0 x1 x2 y0 y1 y2 : ℝ) (hx : ¬ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0)) :
    ((x1 * y2 - x2 * y1 = 0 ∧ x2 * y0 - x0 * y2 = 0 ∧ x0 * y1 - x1 * y0 = 0) ∧ 0 < x0 * y0 + x1 * y1 + x2 * y2) ↔
      ∃ t : ℝ, 0 < t ∧ y0 = t * x0 ∧ y1 = t * x1 ∧ y2 = t * x2 := by
  have hs : 0 < x0 * x0 + x1 * x1 + x2 * x2 := by
    by_contra h
    push Not at h
    have h0 : x0 = 0 := by nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg x2]
    have h1 : x1 = 0 := by nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg x2]
    have h2 : x2 = 0 := by nlinarith [mul_self_nonneg x0, mul_self_nonneg x1, mul_self_nonneg x2]
    exact hx ⟨h0, h1, h2⟩
  constructor
  · rintro ⟨⟨c1, c2, c3⟩, hd⟩
    -- find `t` from a nonzero coordinate
    have key : ∃ t : ℝ, y0 = t * x0 ∧ y1 = t * x1 ∧ y2 = t * x2 := by
      by_cases h0 : x0 = 0
      · by_cases h1 : x1 = 0
        · have h2 : x2 ≠ 0 := fun h2 => hx ⟨h0, h1, h2⟩
          refine ⟨y2 / x2, ?_, ?_, ?_⟩ <;> field_simp <;> linarith
        · refine ⟨y1 / x1, ?_, ?_, ?_⟩ <;> field_simp <;> linarith
      · refine ⟨y0 / x0, ?_, ?_, ?_⟩ <;> field_simp <;> linarith
    obtain ⟨t, e0, e1, e2⟩ := key
    refine ⟨t, ?_, e0, e1, e2⟩
    rw [e0, e1, e2] at hd
    have : 0 < t * (x0 * x0 + x1 * x1 + x2 * x2) := by linarith [hd]
    exact pos_of_mul_pos_left this hs.le
  · rintro ⟨t, ht, e0, e1, e2⟩
    subst e0 e1 e2
    refine ⟨⟨by ring, by ring, by ring⟩, ?_⟩
    nlinarith [mul_pos ht hs]

lemma sameDir_iff_par {p q : ZV} (hp : p ≠ zvZero) : sameDir p q ↔ Par p q := by
  have hp' : ¬ (ev p.1 = 0 ∧ ev p.2.1 = 0 ∧ ev p.2.2 = 0) := fun h => hp ((zv_eq_zero_iff p).mpr h)
  have := par_real _ _ _ (ev q.1) (ev q.2.1) (ev q.2.2) hp'
  unfold sameDir Par
  rw [zv_eq_zero_iff, zpPos_iff]
  simp only [zvCross, zvDot, ev_sub, ev_mul, ev_add]
  exact this

/-! ## The key -/

/-- `x / y ∈ ℚ(φ)`, exactly, as the pair `(r, s)` of `r + s φ`; `x (conj y) / N(y)`. -/
def ratio (x y : ZP) : ℚ × ℚ :=
  let z := zpMul x (zpConj y)
  (Rat.divInt z.1 (zpNorm y), Rat.divInt z.2 (zpNorm y))

/-- The real number `r + s φ`. -/
noncomputable def evQ (r : ℚ × ℚ) : ℝ := (r.1 : ℝ) + (r.2 : ℝ) * φ

lemma evQ_injective : Function.Injective evQ := by
  intro x y h
  have hirr := Real.goldenRatio_irrational
  simp only [evQ] at h
  by_cases hb : x.2 = y.2
  · have : (x.1 : ℝ) = y.1 := by rw [hb] at h; linarith
    exact Prod.ext (by exact_mod_cast this) hb
  · exfalso
    have hb' : ((x.2 - y.2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
    have hm : ((x.2 - y.2 : ℚ) : ℝ) * φ = ((y.1 - x.1 : ℚ) : ℝ) := by
      push_cast; linarith
    have : φ = ((y.1 - x.1 : ℚ) : ℝ) / ((x.2 - y.2 : ℚ) : ℝ) := by
      rw [eq_div_iff hb', mul_comm]; exact hm
    exact hirr ⟨(y.1 - x.1) / (x.2 - y.2), by rw [this]; push_cast; ring⟩

lemma evQ_ratio (x : ZP) {y : ZP} (hy : y ≠ (0, 0)) : evQ (ratio x y) = ev x / ev y := by
  have hN := zpNorm_ne_zero hy
  have hc := ev_mul_conj y
  have hyr : ev y ≠ 0 := fun h => hy ((ev_eq_zero_iff y).mp h)
  have hNr : ((zpNorm y : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hN
  have hcr : ev (zpConj y) ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; exact hNr hc.symm
  simp only [evQ, ratio, Rat.divInt_eq_div]
  push_cast
  have hz : ev (zpMul x (zpConj y)) = ((zpMul x (zpConj y)).1 : ℝ) + ((zpMul x (zpConj y)).2 : ℝ) * φ := rfl
  rw [ev_mul] at hz
  rw [show ((zpMul x (zpConj y)).1 : ℝ) / (zpNorm y : ℝ) + (zpMul x (zpConj y)).2 / (zpNorm y : ℝ) * φ
      = (((zpMul x (zpConj y)).1 : ℝ) + ((zpMul x (zpConj y)).2 : ℝ) * φ) / (zpNorm y : ℝ) by ring]
  rw [← hz, ← hc, mul_div_mul_right _ _ hcr]

lemma ratio_eq_iff (x x' : ZP) {y y' : ZP} (hy : y ≠ (0, 0)) (hy' : y' ≠ (0, 0)) :
    ratio x y = ratio x' y' ↔ ev x / ev y = ev x' / ev y' := by
  rw [← evQ_ratio x hy, ← evQ_ratio x' hy']
  exact ⟨fun h => by rw [h], fun h => evQ_injective h⟩

/-- An injective code of the integers in the naturals. -/
def zz : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

lemma zz_inj {a b : ℤ} (h : zz a = zz b) : a = b := by
  cases a <;> cases b <;> simp only [zz] at h <;> first | (congr 1; omega) | omega

/-- A rational as two naturals (code of the numerator, denominator), canonical. -/
def encR (r : ℚ) : List ℕ := [zz r.num, r.den]

/-- The sign bit of a nonzero pivot. -/
def sgnB (x : ZP) : ℕ := if zpPos x then 1 else 0

def keyCore (i s : ℕ) (r1 r2 : ℚ × ℚ) : List ℕ := i :: s :: (encR r1.1 ++ encR r1.2 ++ encR r2.1 ++ encR r2.2)

lemma keyCore_eq_iff (i s i' s' : ℕ) (r1 r2 r1' r2' : ℚ × ℚ) :
    keyCore i s r1 r2 = keyCore i' s' r1' r2' ↔ i = i' ∧ s = s' ∧ r1 = r1' ∧ r2 = r2' := by
  constructor
  · intro h
    simp only [keyCore, encR, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
    exact ⟨h1, h2, Prod.ext (Rat.ext (zz_inj h3) h4) (Rat.ext (zz_inj h5) h6),
      Prod.ext (Rat.ext (zz_inj h7) h8) (Rat.ext (zz_inj h9) h10)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The canonical key of the direction of `p` (meaningful for `p ≠ 0`). -/
def dirKey (p : ZV) : List ℕ :=
  if p.1 ≠ (0, 0) then keyCore 0 (sgnB p.1) (ratio p.2.1 p.1) (ratio p.2.2 p.1)
  else if p.2.1 ≠ (0, 0) then keyCore 1 (sgnB p.2.1) (ratio p.1 p.2.1) (ratio p.2.2 p.2.1)
  else keyCore 2 (sgnB p.2.2) (ratio p.1 p.2.2) (ratio p.2.1 p.2.2)

lemma dirKey_length (p : ZV) : (dirKey p).length = 10 := by
  unfold dirKey; split_ifs <;> simp [keyCore, encR]

lemma sgnB_eq_iff (x y : ZP) : sgnB x = sgnB y ↔ (0 < ev x ↔ 0 < ev y) := by
  rw [← zpPos_iff, ← zpPos_iff]
  unfold sgnB
  cases zpPos x <;> cases zpPos y <;> simp

/-- The pivot lemma in `ℝ`. -/
lemma pivot_real (x a b y c d : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((0 < x ↔ 0 < y) ∧ a / x = c / y ∧ b / x = d / y) ↔ ∃ t : ℝ, 0 < t ∧ y = t * x ∧ c = t * a ∧ d = t * b := by
  constructor
  · rintro ⟨hs, h1, h2⟩
    refine ⟨y / x, ?_, by field_simp, ?_, ?_⟩
    · rcases hx.lt_or_gt with h | h
      · have : y < 0 := by
          rcases hy.lt_or_gt with h' | h'
          · exact h'
          · exact absurd (hs.mpr h') (not_lt.mpr h.le)
        exact div_pos_of_neg_of_neg this h
      · exact div_pos (hs.mp h) h
    · field_simp at h1 ⊢; linear_combination -h1
    · field_simp at h2 ⊢; linear_combination -h2
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    refine ⟨⟨fun h => mul_pos ht h, fun h => pos_of_mul_pos_right h ht.le⟩, ?_, ?_⟩
    · have : t ≠ 0 := ht.ne'
      field_simp
    · have : t ≠ 0 := ht.ne'
      field_simp

lemma ne_zero_iff_ev (x : ZP) : x ≠ (0, 0) ↔ ev x ≠ 0 := by
  rw [Ne, Ne, ev_eq_zero_iff]

lemma dirKey_of0 {p : ZV} (h : p.1 ≠ (0, 0)) :
    dirKey p = keyCore 0 (sgnB p.1) (ratio p.2.1 p.1) (ratio p.2.2 p.1) := if_pos h

lemma dirKey_of1 {p : ZV} (h0 : p.1 = (0, 0)) (h1 : p.2.1 ≠ (0, 0)) :
    dirKey p = keyCore 1 (sgnB p.2.1) (ratio p.1 p.2.1) (ratio p.2.2 p.2.1) := by
  unfold dirKey; rw [if_neg (not_not.mpr h0), if_pos h1]

lemma dirKey_of2 {p : ZV} (h0 : p.1 = (0, 0)) (h1 : p.2.1 = (0, 0)) :
    dirKey p = keyCore 2 (sgnB p.2.2) (ratio p.1 p.2.2) (ratio p.2.1 p.2.2) := by
  unfold dirKey; rw [if_neg (not_not.mpr h0), if_neg (not_not.mpr h1)]

lemma zero_of_mul_eq {t x y : ℝ} (ht : 0 < t) (h : y = t * x) (hy : y = 0) : x = 0 := by
  rw [hy] at h; exact (mul_eq_zero.mp h.symm).resolve_left ht.ne'

lemma dirKey_iff_par {p q : ZV} (hp : p ≠ zvZero) (hq : q ≠ zvZero) : dirKey p = dirKey q ↔ Par p q := by
  have hp' := fun h => hp ((zv_eq_zero_iff p).mpr h)
  have hq' := fun h => hq ((zv_eq_zero_iff q).mpr h)
  obtain ⟨p0, p1, p2⟩ := p
  obtain ⟨q0, q1, q2⟩ := q
  simp only at hp' hq'
  unfold Par
  simp only
  have Z := fun (x : ZP) => (ev_eq_zero_iff x).mpr
  have NZ := fun (x : ZP) => (ne_zero_iff_ev x).mp
  by_cases a0 : p0 = (0, 0)
  · by_cases a1 : p1 = (0, 0)
    · have a2 : p2 ≠ (0, 0) := by rw [ne_zero_iff_ev]; intro h; exact hp' ⟨Z _ a0, Z _ a1, h⟩
      rw [dirKey_of2 a0 a1]
      by_cases b0 : q0 = (0, 0)
      · by_cases b1 : q1 = (0, 0)
        · have b2 : q2 ≠ (0, 0) := by rw [ne_zero_iff_ev]; intro h; exact hq' ⟨Z _ b0, Z _ b1, h⟩
          rw [dirKey_of2 b0 b1, keyCore_eq_iff, sgnB_eq_iff, ratio_eq_iff _ _ a2 b2, ratio_eq_iff _ _ a2 b2]
          simp only [true_and]
          rw [pivot_real _ _ _ _ _ _ (NZ _ a2) (NZ _ b2)]
          constructor
          · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, ht, h2, h3, h1⟩
          · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, ht, h3, h1, h2⟩
        · rw [dirKey_of1 b0 b1, keyCore_eq_iff]
          constructor
          · rintro ⟨h, -⟩; norm_num at h
          · rintro ⟨t, ht, -, h, -⟩
            exact (b1 ((ev_eq_zero_iff _).mp (by rw [h, Z _ a1, mul_zero]))).elim
      · rw [dirKey_of0 b0, keyCore_eq_iff]
        constructor
        · rintro ⟨h, -⟩; norm_num at h
        · rintro ⟨t, ht, h, -, -⟩
          exact (b0 ((ev_eq_zero_iff _).mp (by rw [h, Z _ a0, mul_zero]))).elim
    · rw [dirKey_of1 a0 a1]
      by_cases b0 : q0 = (0, 0)
      · by_cases b1 : q1 = (0, 0)
        · rw [dirKey_of2 b0 b1, keyCore_eq_iff]
          constructor
          · rintro ⟨h, -⟩; norm_num at h
          · rintro ⟨t, ht, -, h, -⟩
            exact (a1 ((ev_eq_zero_iff _).mp (zero_of_mul_eq ht h (Z _ b1)))).elim
        · rw [dirKey_of1 b0 b1, keyCore_eq_iff, sgnB_eq_iff, ratio_eq_iff _ _ a1 b1, ratio_eq_iff _ _ a1 b1]
          simp only [true_and]
          rw [pivot_real _ _ _ _ _ _ (NZ _ a1) (NZ _ b1)]
          constructor
          · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, ht, h2, h1, h3⟩
          · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨t, ht, h2, h1, h3⟩
      · rw [dirKey_of0 b0, keyCore_eq_iff]
        constructor
        · rintro ⟨h, -⟩; norm_num at h
        · rintro ⟨t, ht, h, -, -⟩
          exact (b0 ((ev_eq_zero_iff _).mp (by rw [h, Z _ a0, mul_zero]))).elim
  · rw [dirKey_of0 a0]
    by_cases b0 : q0 = (0, 0)
    · have hP : ¬ ∃ t : ℝ, 0 < t ∧ ev q0 = t * ev p0 ∧ ev q1 = t * ev p1 ∧ ev q2 = t * ev p2 := by
        rintro ⟨t, ht, h, -, -⟩
        exact a0 ((ev_eq_zero_iff _).mp (zero_of_mul_eq ht h (Z _ b0)))
      by_cases b1 : q1 = (0, 0)
      · rw [dirKey_of2 b0 b1, keyCore_eq_iff]
        exact ⟨fun ⟨h, _⟩ => by norm_num at h, fun h => absurd h hP⟩
      · rw [dirKey_of1 b0 b1, keyCore_eq_iff]
        exact ⟨fun ⟨h, _⟩ => by norm_num at h, fun h => absurd h hP⟩
    · rw [dirKey_of0 b0, keyCore_eq_iff, sgnB_eq_iff, ratio_eq_iff _ _ a0 b0, ratio_eq_iff _ _ a0 b0]
      simp only [true_and]
      exact pivot_real _ _ _ _ _ _ (NZ _ a0) (NZ _ b0)

/-- **Key correctness**: for nonzero vectors, equal keys exactly when same direction. -/
theorem dirKey_eq_iff {p q : ZV} (hp : p ≠ zvZero) (hq : q ≠ zvZero) : dirKey p = dirKey q ↔ sameDir p q := by
  rw [dirKey_iff_par hp hq, sameDir_iff_par hp]

end HeptaAngles
