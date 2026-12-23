module

public import HeptaFormula.NodeCond
public import HeptaAngles.Key

@[expose] public section

/-!
# Directions in a plane with a rotation of order 10, exactly

Plane vectors with coordinates in `ℤ[φ]` (`P2`); `PD v v'`: `v'` is a positive real multiple of `v`. The map
`rinv (x, y) = (φ x + y, -x)` is a rotation of order 10 in suitable coordinates (`rpow 5 = -1`). Sector 0 is
`x > 0, y ≥ 0`; every nonzero vector lies in exactly one of the sectors `rinv^(-k)` (sector 0), `k < 10`
(`sec_spec`). The key `(k, y/x)` of a vector names its direction (`key_eq_iff`); for a finite set closed under `rinv`,
the number of directions is 10 times the number of slopes `y/x` in sector 0 (`card_image_key`).

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula.Ico

local notation "φ" => Real.goldenRatio

abbrev P2 := ZP × ZP

def p2z : P2 := ((0, 0), (0, 0))

/-- `v'` is a positive real multiple of `v`. -/
def PD (v v' : P2) : Prop := ∃ t : ℝ, 0 < t ∧ ev v'.1 = t * ev v.1 ∧ ev v'.2 = t * ev v.2

lemma p2_eq_zero_iff (v : P2) : v = p2z ↔ ev v.1 = 0 ∧ ev v.2 = 0 := by
  constructor
  · rintro rfl; simp [p2z]
  · rintro ⟨h1, h2⟩; exact Prod.ext ((ev_eq_zero_iff _).mp h1) ((ev_eq_zero_iff _).mp h2)

lemma PD_refl (v : P2) : PD v v := ⟨1, one_pos, by ring, by ring⟩

lemma PD_symm {v v' : P2} (h : PD v v') : PD v' v := by
  obtain ⟨t, ht, h1, h2⟩ := h
  refine ⟨1 / t, by positivity, ?_, ?_⟩
  · rw [h1]; field_simp
  · rw [h2]; field_simp

lemma PD_trans {u v w : P2} (h : PD u v) (h' : PD v w) : PD u w := by
  obtain ⟨t, ht, h1, h2⟩ := h
  obtain ⟨s, hs, h1', h2'⟩ := h'
  exact ⟨s * t, mul_pos hs ht, by rw [h1', h1]; ring, by rw [h2', h2]; ring⟩

/-- Rotation of order 10: `(x, y) ↦ (φ x + y, -x)`. -/
def rinv (v : P2) : P2 := (zpAdd (zpMul (0, 1) v.1) v.2, zpNeg v.1)

lemma ev_phi : ev (0, 1) = φ := by simp [ev]

lemma ev_rinv1 (v : P2) : ev (rinv v).1 = φ * ev v.1 + ev v.2 := by simp [rinv, ev_phi]

lemma ev_rinv2 (v : P2) : ev (rinv v).2 = - ev v.1 := by simp [rinv]

def rpow (k : ℕ) (v : P2) : P2 := rinv^[k] v

lemma rpow_succ (k : ℕ) (v : P2) : rpow (k + 1) v = rinv (rpow k v) := Function.iterate_succ_apply' _ _ _

lemma rpow_add (j k : ℕ) (v : P2) : rpow (j + k) v = rpow j (rpow k v) := Function.iterate_add_apply _ _ _ _

lemma PD_rinv {v v' : P2} (h : PD v v') : PD (rinv v) (rinv v') := by
  obtain ⟨t, ht, h1, h2⟩ := h
  exact ⟨t, ht, by rw [ev_rinv1, ev_rinv1, h1, h2]; ring, by rw [ev_rinv2, ev_rinv2, h1]; ring⟩

lemma PD_rpow (k : ℕ) {v v' : P2} (h : PD v v') : PD (rpow k v) (rpow k v') := by
  induction k with
  | zero => exact h
  | succ k ih => rw [rpow_succ, rpow_succ]; exact PD_rinv ih

lemma gold : φ ^ 2 = φ + 1 := Real.goldenRatio_sq

/-- The coordinates of `rinv^d v`, `d ≤ 5`. -/
lemma ev_rpow_le5 (v : P2) :
    (ev (rpow 1 v).1 = φ * ev v.1 + ev v.2 ∧ ev (rpow 1 v).2 = - ev v.1) ∧
    (ev (rpow 2 v).1 = φ * ev v.1 + φ * ev v.2 ∧ ev (rpow 2 v).2 = - φ * ev v.1 - ev v.2) ∧
    (ev (rpow 3 v).1 = ev v.1 + φ * ev v.2 ∧ ev (rpow 3 v).2 = - φ * ev v.1 - φ * ev v.2) ∧
    (ev (rpow 4 v).1 = ev v.2 ∧ ev (rpow 4 v).2 = - ev v.1 - φ * ev v.2) ∧
    (ev (rpow 5 v).1 = - ev v.1 ∧ ev (rpow 5 v).2 = - ev v.2) := by
  have h1 : ev (rpow 1 v).1 = φ * ev v.1 + ev v.2 ∧ ev (rpow 1 v).2 = - ev v.1 := by
    rw [rpow_succ]; exact ⟨ev_rinv1 _, ev_rinv2 _⟩
  have h2 : ev (rpow 2 v).1 = φ * ev v.1 + φ * ev v.2 ∧ ev (rpow 2 v).2 = - φ * ev v.1 - ev v.2 := by
    rw [rpow_succ, ev_rinv1, ev_rinv2, h1.1, h1.2]
    exact ⟨by linear_combination ev v.1 * gold, by ring⟩
  have h3 : ev (rpow 3 v).1 = ev v.1 + φ * ev v.2 ∧ ev (rpow 3 v).2 = - φ * ev v.1 - φ * ev v.2 := by
    rw [rpow_succ, ev_rinv1, ev_rinv2, h2.1, h2.2]
    exact ⟨by linear_combination (ev v.1 + ev v.2) * gold, by ring⟩
  have h4 : ev (rpow 4 v).1 = ev v.2 ∧ ev (rpow 4 v).2 = - ev v.1 - φ * ev v.2 := by
    rw [rpow_succ, ev_rinv1, ev_rinv2, h3.1, h3.2]
    exact ⟨by linear_combination ev v.2 * gold, by ring⟩
  have h5 : ev (rpow 5 v).1 = - ev v.1 ∧ ev (rpow 5 v).2 = - ev v.2 := by
    rw [rpow_succ, ev_rinv1, ev_rinv2, h4.1, h4.2]
    exact ⟨by ring, by ring⟩
  exact ⟨h1, h2, h3, h4, h5⟩

lemma ev_rpow5 (k : ℕ) (v : P2) : ev (rpow (k + 5) v).1 = - ev (rpow k v).1 ∧
    ev (rpow (k + 5) v).2 = - ev (rpow k v).2 := by
  rw [add_comm, rpow_add]; exact (ev_rpow_le5 _).2.2.2.2

lemma rpow10 (v : P2) : rpow 10 v = v := by
  have h := ev_rpow5 5 v
  have h' := (ev_rpow_le5 v).2.2.2.2
  rw [h'.1, h'.2, neg_neg, neg_neg] at h
  exact Prod.ext (ev_injective h.1) (ev_injective h.2)

/-- Sector 0: `x > 0`, `y ≥ 0`. -/
def inS0 (v : P2) : Prop := 0 < ev v.1 ∧ 0 ≤ ev v.2

/-- Sector 0, exactly. -/
def inS0b (v : P2) : Bool := zpPos v.1 && (decide (v.2 = (0, 0)) || zpPos v.2)

lemma inS0b_iff (v : P2) : inS0b v = true ↔ inS0 v := by
  simp only [inS0b, inS0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, zpPos_iff]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, by rw [h2, ev_zero]⟩
    · exact ⟨h1, h2.le⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2.lt_or_eq with h | h
    · exact Or.inr h
    · exact Or.inl ((ev_eq_zero_iff _).mp h.symm)

lemma inS0_PD {v v' : P2} (h : PD v v') (hv : inS0 v) : inS0 v' := by
  obtain ⟨t, ht, h1, h2⟩ := h
  exact ⟨by rw [h1]; exact mul_pos ht hv.1, by rw [h2]; exact mul_nonneg ht.le hv.2⟩

lemma not_inS0_d (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 9) {w : P2} (hw : inS0 w) : ¬ inS0 (rpow d w) := by
  obtain ⟨hx, hy⟩ := hw
  obtain ⟨h1, h2, h3, h4, h5⟩ := ev_rpow_le5 w
  have hp := Real.goldenRatio_pos
  intro ⟨a, b⟩
  interval_cases d
  · rw [h1.2] at b; linarith
  · rw [h2.2] at b; nlinarith
  · rw [h3.2] at b; nlinarith
  · rw [h4.2] at b; nlinarith
  · rw [h5.1] at a; linarith
  · rw [(ev_rpow5 1 w).1, h1.1] at a; nlinarith
  · rw [(ev_rpow5 2 w).1, h2.1] at a; nlinarith
  · rw [(ev_rpow5 3 w).1, h3.1] at a; nlinarith
  · rw [(ev_rpow5 4 w).1, h4.1] at a; nlinarith

lemma sec_unique {v : P2} {j k : ℕ} (hj : j < 10) (hk : k < 10) (h1 : inS0 (rpow j v)) (h2 : inS0 (rpow k v)) :
    j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exfalso
    have := not_inS0_d (k - j) (by omega) (by omega) h1
    rw [← rpow_add, Nat.sub_add_cancel h.le] at this
    exact this h2
  · exact h
  · exfalso
    have := not_inS0_d (j - k) (by omega) (by omega) h2
    rw [← rpow_add, Nat.sub_add_cancel h.le] at this
    exact this h1

lemma cover {v : P2} (hv : v ≠ p2z) : ∃ k < 10, inS0 (rpow k v) := by
  by_contra hno
  push_neg at hno
  let y : ℕ → ℝ := fun k => ev (rpow k v).2
  have hx : ∀ k, ev (rpow k v).1 = - y (k + 1) := by
    intro k; show _ = - ev (rpow (k + 1) v).2; rw [rpow_succ, ev_rinv2, neg_neg]
  have h5 : ∀ k, y (k + 5) = - y k := fun k => (ev_rpow5 k v).2
  have step : ∀ k < 10, 0 ≤ y k → 0 ≤ y (k + 1) := by
    intro k hk h
    by_contra h'
    push_neg at h'
    exact hno k hk ⟨by rw [hx]; linarith, h⟩
  have y10 : y 10 = y 0 := by show ev (rpow 10 v).2 = ev (rpow 0 v).2; rw [rpow10]; rfl
  rcases le_or_gt 0 (y 0) with h0 | h0
  · have a1 := step 0 (by norm_num) h0
    have a2 := step 1 (by norm_num) a1
    have a3 := step 2 (by norm_num) a2
    have a4 := step 3 (by norm_num) a3
    have a5 := step 4 (by norm_num) a4
    have a6 := step 5 (by norm_num) a5
    have e0 := h5 0
    have e1 := h5 1
    have hy0 : y 0 = 0 := by linarith
    have hy1 : y 1 = 0 := by linarith
    apply hv
    rw [p2_eq_zero_iff]
    have e := hx 0
    have r0 : rpow 0 v = v := rfl
    rw [r0] at e
    exact ⟨by rw [e]; simpa using hy1, by simpa [y, r0] using hy0⟩
  · have e5 := h5 5
    have e0 := h5 0
    have b5 : 0 ≤ y 5 := by linarith
    have b6 := step 5 (by norm_num) b5
    have b7 := step 6 (by norm_num) b6
    have b8 := step 7 (by norm_num) b7
    have b9 := step 8 (by norm_num) b8
    have b10 := step 9 (by norm_num) b9
    rw [y10] at b10
    linarith

/-- The sector of `v`: the first `k < 10` with `rinv^k v` in sector 0. -/
def sec (v : P2) : ℕ := ((List.range 10).find? (fun k => inS0b (rpow k v))).getD 0

lemma sec_spec {v : P2} (hv : v ≠ p2z) : sec v < 10 ∧ inS0 (rpow (sec v) v) := by
  obtain ⟨k, hk, hs⟩ := cover hv
  have hex : ∃ k ∈ List.range 10, inS0b (rpow k v) = true :=
    ⟨k, List.mem_range.mpr hk, (inS0b_iff _).mpr hs⟩
  cases hf : (List.range 10).find? (fun k => inS0b (rpow k v)) with
  | none =>
    exfalso
    obtain ⟨k, hk, hs⟩ := hex
    exact absurd hs (by simpa using List.find?_eq_none.mp hf k hk)
  | some j =>
    have hj := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [sec, hf, Option.getD_some]
    exact ⟨List.mem_range.mp hj, (inS0b_iff _).mp hp⟩

lemma sec_eq {v : P2} (hv : v ≠ p2z) {k : ℕ} (hk : k < 10) (h : inS0 (rpow k v)) : sec v = k :=
  sec_unique (sec_spec hv).1 hk (sec_spec hv).2 h

/-- The key of a direction: the sector and the slope there. -/
def key (v : P2) : ℕ × ℚ × ℚ := (sec v, ratio (rpow (sec v) v).2 (rpow (sec v) v).1)

lemma ne_of_inS0 {w : P2} (h : inS0 w) : w.1 ≠ (0, 0) := by
  intro e; have := h.1; rw [e, ev_zero] at this; exact lt_irrefl _ this

lemma PD_of_ratio {w w' : P2} (h : inS0 w) (h' : inS0 w') (hr : ratio w.2 w.1 = ratio w'.2 w'.1) : PD w w' := by
  rw [ratio_eq_iff _ _ (ne_of_inS0 h) (ne_of_inS0 h')] at hr
  have h1 := h.1.ne'
  have h1' := h'.1.ne'
  refine ⟨ev w'.1 / ev w.1, div_pos h'.1 h.1, by field_simp, ?_⟩
  field_simp at hr ⊢
  linarith

lemma rpow_cancel (k : ℕ) (hk : k < 10) (v : P2) : rpow (10 - k) (rpow k v) = v := by
  rw [← rpow_add, Nat.sub_add_cancel hk.le, rpow10]

theorem key_eq_iff {v v' : P2} (hv : v ≠ p2z) (hv' : v' ≠ p2z) : key v = key v' ↔ PD v v' := by
  constructor
  · intro h
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨hs, hr⟩ := h
    have s1 := sec_spec hv
    have s2 := sec_spec hv'
    rw [← hs] at s2 hr
    have hp := PD_rpow (10 - sec v) (PD_of_ratio s1.2 s2.2 hr)
    rwa [rpow_cancel _ s1.1, rpow_cancel _ s1.1] at hp
  · intro h
    have s1 := sec_spec hv
    have hs : sec v' = sec v := sec_eq hv' s1.1 (inS0_PD (PD_rpow _ h) s1.2)
    simp only [key, hs]
    obtain ⟨t, ht, h1, h2⟩ := PD_rpow (sec v) h
    refine Prod.ext rfl ?_
    show ratio _ _ = ratio _ _
    have s2 : inS0 (rpow (sec v) v') := inS0_PD (PD_rpow _ h) s1.2
    rw [ratio_eq_iff _ _ (ne_of_inS0 s1.2) (ne_of_inS0 s2), h1, h2]
    have := ht.ne'
    field_simp

/-- The slopes in sector 0 of a set of plane vectors. -/
def slopes (D : Finset P2) : Finset (ℚ × ℚ) :=
  (D.filter (fun w => inS0b w = true)).image (fun w => ratio w.2 w.1)

theorem card_image_key (D : Finset P2) (h0 : ∀ v ∈ D, v ≠ p2z) (hcl : ∀ v ∈ D, rinv v ∈ D) :
    (D.image key).card = 10 * (slopes D).card := by
  have hcl' : ∀ k, ∀ v ∈ D, rpow k v ∈ D := by
    intro k; induction k with
    | zero => intro v hv; exact hv
    | succ k ih => intro v hv; rw [rpow_succ]; exact hcl _ (ih v hv)
  have himg : D.image key = (Finset.range 10) ×ˢ slopes D := by
    ext ⟨k, r⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, slopes, Finset.mem_filter, inS0b_iff]
    constructor
    · rintro ⟨v, hv, e⟩
      simp only [key, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have s := sec_spec (h0 v hv)
      exact ⟨s.1, rpow (sec v) v, ⟨hcl' _ v hv, s.2⟩, rfl⟩
    · rintro ⟨hk, w, ⟨hw, hs⟩, rfl⟩
      refine ⟨rpow (10 - k) w, hcl' _ w hw, ?_⟩
      have hv0 : rpow (10 - k) w ≠ p2z := h0 _ (hcl' _ w hw)
      have e : rpow k (rpow (10 - k) w) = w := by rw [← rpow_add, Nat.add_sub_cancel' hk.le, rpow10]
      have hsec : sec (rpow (10 - k) w) = k := sec_eq hv0 hk (by rw [e]; exact hs)
      simp only [key, hsec, e]
  rw [himg, Finset.card_product, Finset.card_range]

end HeptaFormula.Ico
