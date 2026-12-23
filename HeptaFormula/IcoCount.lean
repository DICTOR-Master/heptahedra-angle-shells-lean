module

public import HeptaFormula.IcoCones

@[expose] public section

/-!
# The icosahedron: the slopes in sector 0, for every whole shell `n ≥ 1`

The plane nodes `Du n` in sector 0 (`x > 0`, `y ≥ 0`) come from four of the 20 cones (the face cones 0 and 9 and the
middle cones 0 and 9; cones 8 add only the ray `u_0`, the others nothing). Their slopes `y/x` are, disjointly:
the slope 0; the rational slopes `Q/P` of the reduced pairs on a wall (`wallSec`, `6n + 1 - 2 [3 ∣ n]` of them);
`φ q/(p - q)` and `(q - p)/(φ p)` for the reduced pairs `(p, q)`, `p ≠ q`, with `presO n (p + q)`; and one slope for each
coefficient triple with all entries positive and first and last entries different (`(t2 + φ t3)/(t1 - t3)` and
`(t3 - t1)/(φ t1 + t2)`): `slopes_eq`, `card_slopes`.

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula.Ico

local notation "φ" => Real.goldenRatio

/-! ## Tools -/

lemma ratio_ev {x y x' y' : ZP} (hy : ev y ≠ 0) (hy' : ev y' ≠ 0) :
    ratio x y = ratio x' y' ↔ ev x * ev y' = ev x' * ev y := by
  rw [ratio_eq_iff _ _ (fun h => hy (by rw [h, ev_zero])) (fun h => hy' (by rw [h, ev_zero]))]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

lemma ratio_zp {x y x' y' : ZP} (hy : ev y ≠ 0) (hy' : ev y' ≠ 0) (h : ratio x y = ratio x' y') :
    zpMul x y' = zpMul x' y := by
  apply ev_injective
  rw [ev_mul, ev_mul]
  exact (ratio_ev hy hy').mp h

lemma coprime_eq {p q p' q' : ℕ} (hc : Nat.Coprime p q) (hc' : Nat.Coprime p' q') (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (h : p * q' = p' * q) : (p, q) = (p', q') := by
  have e := (red_eq_iff p q p' q' (by omega) (by omega)).mpr h
  have r1 := red_mul 1 p q one_pos hc
  have r2 := red_mul 1 p' q' one_pos hc'
  simp only [one_mul] at r1 r2
  rw [r1, r2] at e
  exact e

lemma wallPres_presO {n m : ℕ} (hn : 1 ≤ n) (h : wallPres n m) : presO n m := by
  unfold presO
  have hm2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  have odd_of : ∀ N, N % 2 = 1 → m ∣ N → m % 2 = 1 := by
    intro N hN hd
    rcases hm2 with e | e
    · exfalso
      obtain ⟨k, hk⟩ := hd
      have h2 := congrArg (· % 2) hk
      try simp only at h2
      rw [Nat.mul_mod, e, zero_mul, Nat.zero_mod] at h2
      omega
    · exact e
  rcases h with h | h | h | h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; have := odd_of _ (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; have := odd_of _ (by omega) h; omega

/-- Presence on a face cone, only if. -/
lemma presO_of_NC {n m1 g p q : ℕ} (hc : Nat.Coprime p q) (hg : 0 < g) (h : NC n m1 (g * p) (g * q)) :
    presO n (p + q) := by
  apply pres_only_if n g p q hc hg
  generalize g * p = A at h ⊢
  generalize g * q = B at h ⊢
  unfold NC odd1 at h
  omega

/-- Two coefficient triples `w s` and `w' s` with `w < w'` are never both nodes of the same whole shell. -/
lemma prop_aux {n w w' s1 s2 s3 : ℕ} (h1 : NC n (w * s1) (w * s2) (w * s3)) (h2 : NC n (w' * s1) (w' * s2) (w' * s3))
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hs3 : 1 ≤ s3) (hw : w < w') : False := by
  obtain ⟨d, rfl⟩ : ∃ d, w' = w + 1 + d := ⟨w' - w - 1, by omega⟩
  have l2 := NC_le h2
  have g1 : 2 * n ≤ w * s1 + w * s2 + w * s3 := by unfold NC odd1 at h1; omega
  have e : (w + 1 + d) * s1 + (w + 1 + d) * s2 + (w + 1 + d) * s3 =
      (w * s1 + w * s2 + w * s3) + (s1 + s2 + s3) + d * (s1 + s2 + s3) := by ring
  have hσ : s1 + s2 + s3 + d * (s1 + s2 + s3) ≤ 4 := by omega
  have hd : d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact h
    · exfalso; have : 1 * (s1 + s2 + s3) ≤ d * (s1 + s2 + s3) := Nat.mul_le_mul_right _ h; omega
  subst hd
  have q1 : s1 ≤ 2 := by omega
  have q2 : s2 ≤ 2 := by omega
  have q3 : s3 ≤ 2 := by omega
  simp only [add_zero] at h2
  unfold NC odd1 at h1 h2
  interval_cases s1 <;> interval_cases s2 <;> interval_cases s3 <;> omega

/-- Proportional coefficient triples with all entries positive are equal. -/
theorem prop_eq {n : ℕ} {t t' : ℕ × ℕ × ℕ} (ht : t ∈ posNC n) (ht' : t' ∈ posNC n) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h1 : v * t'.1 = u * t.1) (h2 : v * t'.2.1 = u * t.2.1) (h3 : v * t'.2.2 = u * t.2.2) : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  rw [mem_posNC_mk] at ht ht'
  simp only at h1 h2 h3
  obtain ⟨g, hg, hcop, hu0, hv0⟩ := red_spec u v (by omega)
  generalize (red (u, v)).1 = u0 at hcop hu0 hv0
  generalize (red (u, v)).2 = v0 at hcop hu0 hv0
  have k1 : v0 * a' = u0 * a := by
    have : g * (v0 * a') = g * (u0 * a) := by rw [← mul_assoc, ← mul_assoc, ← hv0, ← hu0]; exact h1
    exact Nat.eq_of_mul_eq_mul_left hg this
  have k2 : v0 * b' = u0 * b := by
    have : g * (v0 * b') = g * (u0 * b) := by rw [← mul_assoc, ← mul_assoc, ← hv0, ← hu0]; exact h2
    exact Nat.eq_of_mul_eq_mul_left hg this
  have k3 : v0 * c' = u0 * c := by
    have : g * (v0 * c') = g * (u0 * c) := by rw [← mul_assoc, ← mul_assoc, ← hv0, ← hu0]; exact h3
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hu0p : 0 < u0 := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hu0; omega)
  have hv0p : 0 < v0 := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hv0; omega)
  -- u0 divides the primed entries
  have dv : ∀ x x' : ℕ, v0 * x' = u0 * x → ∃ s, x' = u0 * s ∧ x = v0 * s := by
    intro x x' e
    have : u0 ∣ v0 * x' := ⟨x, e⟩
    obtain ⟨s, hs⟩ := hcop.dvd_of_dvd_mul_left this
    refine ⟨s, hs, ?_⟩
    rw [hs] at e
    have : u0 * (v0 * s) = u0 * x := by rw [← e]; ring
    exact (Nat.eq_of_mul_eq_mul_left hu0p this).symm
  obtain ⟨s1, rfl, rfl⟩ := dv a a' k1
  obtain ⟨s2, rfl, rfl⟩ := dv b b' k2
  obtain ⟨s3, rfl, rfl⟩ := dv c c' k3
  have l1 := NC_le ht.2.2.2
  have l2 := NC_le ht'.2.2.2
  have g1 : 2 * n ≤ v0 * s1 + v0 * s2 + v0 * s3 := by have := ht.2.2.2; unfold NC odd1 at this; omega
  have g2 : 2 * n ≤ u0 * s1 + u0 * s2 + u0 * s3 := by have := ht'.2.2.2; unfold NC odd1 at this; omega
  have hs1 : 1 ≤ s1 := Nat.pos_of_ne_zero (by rintro rfl; have := ht.1; rw [mul_zero] at this; omega)
  have hs2 : 1 ≤ s2 := Nat.pos_of_ne_zero (by rintro rfl; have := ht.2.1; rw [mul_zero] at this; omega)
  have hs3 : 1 ≤ s3 := Nat.pos_of_ne_zero (by rintro rfl; have := ht.2.2.1; rw [mul_zero] at this; omega)
  rcases Nat.lt_trichotomy u0 v0 with hl | he | hl
  · exact (prop_aux ht'.2.2.2 ht.2.2.2 hs1 hs2 hs3 (by omega)).elim
  · subst he
    have h1 : u0 = 1 := (Nat.coprime_self u0).mp hcop
    subst h1
    simp
  · exact (prop_aux ht.2.2.2 ht'.2.2.2 hs1 hs2 hs3 (by omega)).elim

/-! ## The families of slopes -/

def zK : ℚ × ℚ := ratio (0, 0) (1, 0)
def wK (pq : ℕ × ℕ) : ℚ × ℚ := ratio ((pq.2 : ℤ), 0) ((pq.1 : ℤ), 0)
def fK (pq : ℕ × ℕ) : ℚ × ℚ := ratio (0, (pq.2 : ℤ)) ((pq.1 : ℤ) - pq.2, 0)
def gK (pq : ℕ × ℕ) : ℚ × ℚ := ratio ((pq.2 : ℤ) - pq.1, 0) (0, (pq.1 : ℤ))
def mK (t : ℕ × ℕ × ℕ) : ℚ × ℚ := ratio ((t.2.1 : ℤ), (t.2.2 : ℤ)) ((t.1 : ℤ) - t.2.2, 0)
def nK (t : ℕ × ℕ × ℕ) : ℚ × ℚ := ratio ((t.2.2 : ℤ) - t.1, 0) ((t.2.1 : ℤ), (t.1 : ℤ))

def Ff (n : ℕ) : Finset (ℕ × ℕ) := (sector (2 * n + 3) (presO n)).filter (fun pq => pq.2 < pq.1)
def Gf (n : ℕ) : Finset (ℕ × ℕ) := (sector (2 * n + 3) (presO n)).filter (fun pq => pq.1 < pq.2)
def M0f (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (posNC n).filter (fun t => t.2.2 < t.1)
def M9f (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (posNC n).filter (fun t => t.1 < t.2.2)

/-- The slopes of sector 0. -/
def Slopes (n : ℕ) : Finset (ℚ × ℚ) :=
  {zK} ∪ (wallSec n).image wK ∪ (Ff n).image fK ∪ (Gf n).image gK ∪ (M0f n).image mK ∪ (M9f n).image nK

lemma hφ : 0 < φ := Real.goldenRatio_pos
lemma hφ1 : 1 < φ := Real.one_lt_goldenRatio

lemma ev_c (a b : ℤ) : ev (a, b) = a + b * φ := rfl

/-! ## The four cones that matter, and the rest -/

lemma comb_axis0 (m : ℕ × ℕ × ℕ) : ev (comb2 m (axisC 0)).1 = m.2.1 - m.2.2 ∧
    ev (comb2 m (axisC 0)).2 = m.2.2 * φ := by
  simp [comb2, axisC, u, uL, p2z, ev_c] <;> ring

lemma comb_axis9 (m : ℕ × ℕ × ℕ) : ev (comb2 m (axisC 9)).1 = m.2.1 * φ ∧
    ev (comb2 m (axisC 9)).2 = m.2.2 - m.2.1 := by
  simp [comb2, axisC, u, uL, p2z, ev_c]; ring

lemma comb_mid0 (m : ℕ × ℕ × ℕ) : ev (comb2 m (midC 0)).1 = m.1 - m.2.2 ∧
    ev (comb2 m (midC 0)).2 = m.2.1 + m.2.2 * φ := by
  simp [comb2, midC, u, uL, p2z, ev_c]; ring

lemma comb_mid9 (m : ℕ × ℕ × ℕ) : ev (comb2 m (midC 9)).1 = m.1 * φ + m.2.1 ∧
    ev (comb2 m (midC 9)).2 = m.2.2 - m.1 := by
  simp [comb2, midC, u, uL, p2z, ev_c]; ring

lemma ev_ne_of_pos {x : ZP} (h : 0 < ev x) : ev x ≠ 0 := h.ne'

/-- The cones other than 0, 8, 9 give nothing in sector 0; cones 8 give the slope 0. -/
lemma other_cones {n : ℕ} {c : C2} (hc : c ∈ conesU) {m : ℕ × ℕ × ℕ} (hS : inS0 (comb2 m c)) :
    c = axisC 0 ∨ c = axisC 9 ∨ c = midC 0 ∨ c = midC 9 ∨ ratio (comb2 m c).2 (comb2 m c).1 = zK := by
  obtain ⟨m1, m2, m3⟩ := m
  have a1 : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  have a2 : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  have a3 : (0 : ℝ) ≤ m3 := Nat.cast_nonneg _
  have p := hφ
  have b1 := mul_nonneg a1 p.le
  have b2 := mul_nonneg a2 p.le
  have b3 := mul_nonneg a3 p.le
  have c1 : (m1 : ℝ) ≤ m1 * φ := by nlinarith [hφ1]
  have c2 : (m2 : ℝ) ≤ m2 * φ := by nlinarith [hφ1]
  have c3 : (m3 : ℝ) ≤ m3 * φ := by nlinarith [hφ1]
  have d1 : (m1 : ℝ) * φ ≤ 2 * m1 := by nlinarith [Real.goldenRatio_lt_two]
  have d2 : (m2 : ℝ) * φ ≤ 2 * m2 := by nlinarith [Real.goldenRatio_lt_two]
  have d3 : (m3 : ℝ) * φ ≤ 2 * m3 := by nlinarith [Real.goldenRatio_lt_two]
  obtain ⟨hx, hy⟩ := hS
  rw [(ev_comb2 _ _).1] at hx
  rw [(ev_comb2 _ _).2] at hy
  -- slope 0 from a zero `y`
  have z0 : ∀ v : P2, inS0 v → ev v.2 = 0 → ratio v.2 v.1 = zK := by
    intro v hv h0
    rw [zK, ratio_ev (ev_ne_of_pos hv.1) (by rw [ev_c]; norm_num), h0]
    simp
  simp only [conesU, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · interval_cases i
    · left; rfl
    · simp [axisC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [axisC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · right; right; right; right
      apply z0 _ ⟨by rw [(ev_comb2 _ _).1]; exact hx, by rw [(ev_comb2 _ _).2]; exact hy⟩
      have hy' := hy
      simp [axisC, u, uL, p2z, ev_c] at hy'
      have h2 : m2 = 0 := by exact_mod_cast (show ((m2 : ℕ) : ℝ) = 0 by linarith)
      subst h2
      rw [(ev_comb2 _ _).2]
      simp [axisC, u, uL, p2z, ev_c]
    · right; left; rfl
  · interval_cases i
    · right; right; left; rfl
    · simp [midC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx; first | linarith | (push_cast [Nat.cast_lt] at hx; linarith) | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · simp [midC, u, uL, p2z, ev_c] at hx hy; first | linarith | (have := (Nat.cast_lt (α := ℝ)).mpr hx; linarith)
    · right; right; right; right
      apply z0 _ ⟨by rw [(ev_comb2 _ _).1]; exact hx, by rw [(ev_comb2 _ _).2]; exact hy⟩
      have hy' := hy
      simp [midC, u, uL, p2z, ev_c] at hy'
      have h1 : m1 = 0 := by exact_mod_cast (show ((m1 : ℕ) : ℝ) = 0 by linarith)
      have h2 : m2 = 0 := by exact_mod_cast (show ((m2 : ℕ) : ℝ) = 0 by linarith)
      subst h1 h2
      rw [(ev_comb2 _ _).2]
      simp [midC, u, uL, p2z, ev_c]
    · right; right; right; left; rfl

/-! ## Slopes of the cones, and their families -/

lemma red_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ g p q, 0 < g ∧ Nat.Coprime p q ∧ 1 ≤ p ∧ 1 ≤ q ∧ a = g * p ∧ b = g * q := by
  obtain ⟨g, hg, hc, h1, h2⟩ := red_spec a b (by omega)
  refine ⟨g, _, _, hg, hc, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, h1, h2⟩
  · intro e; rw [e, mul_zero] at h1; omega
  · intro e; rw [e, mul_zero] at h2; omega

lemma mem_Slopes {n : ℕ} {k : ℚ × ℚ} : k ∈ Slopes n ↔ k = zK ∨ (∃ pq ∈ wallSec n, wK pq = k) ∨
    (∃ pq ∈ Ff n, fK pq = k) ∨ (∃ pq ∈ Gf n, gK pq = k) ∨ (∃ t ∈ M0f n, mK t = k) ∨ (∃ t ∈ M9f n, nK t = k) := by
  simp only [Slopes, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, or_assoc]

lemma mem_wallSec {n p q : ℕ} (hn : 1 ≤ n) : (p, q) ∈ wallSec n ↔ 1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ wallPres n (p + q) :=
  mem_sector _ _ (wallPres_le hn) p q

lemma mem_Ff {n p q : ℕ} : (p, q) ∈ Ff n ↔ (1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ presO n (p + q)) ∧ q < p := by
  rw [Ff, Finset.mem_filter, mem_sector _ _ (presO_le n)]

lemma mem_Gf {n p q : ℕ} : (p, q) ∈ Gf n ↔ (1 ≤ p ∧ 1 ≤ q ∧ Nat.Coprime p q ∧ presO n (p + q)) ∧ p < q := by
  rw [Gf, Finset.mem_filter, mem_sector _ _ (presO_le n)]

lemma mem_M0f {n a b c : ℕ} : (a, b, c) ∈ M0f n ↔ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ NC n a b c) ∧ c < a := by
  rw [M0f, Finset.mem_filter, mem_posNC_mk]

lemma mem_M9f {n a b c : ℕ} : (a, b, c) ∈ M9f n ↔ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ NC n a b c) ∧ a < c := by
  rw [M9f, Finset.mem_filter, mem_posNC_mk]

lemma keq {w : P2} {x y : ZP} (hw : 0 < ev w.1) (hy : 0 < ev y) (h : ev w.2 * ev y = ev x * ev w.1) :
    ratio w.2 w.1 = ratio x y := (ratio_ev hw.ne' hy.ne').mpr h

lemma perm_wc {n a b c : ℕ} (h : (a, b, c) ∈ wcoef n) : (b, a, c) ∈ wcoef n ∧ (b, c, a) ∈ wcoef n :=
  ⟨wcoef_perm h _ (by simp [perms3]), wcoef_perm h _ (by simp [perms3])⟩

/-- Every slope of sector 0 is in one of the families. -/
theorem slope_mem {n : ℕ} (hn : 1 ≤ n) {c : C2} (hc : c ∈ conesU) {m : ℕ × ℕ × ℕ} (hm : m ∈ wcoef n)
    (hS : inS0 (comb2 m c)) : ratio (comb2 m c).2 (comb2 m c).1 ∈ Slopes n := by
  rw [mem_Slopes]
  rcases other_cones (n := n) hc hS with rfl | rfl | rfl | rfl | h
  rotate_right
  · left; exact h
  all_goals obtain ⟨m1, m2, m3⟩ := m
  all_goals have hx := hS.1
  all_goals have hy := hS.2
  all_goals have hNC := (wcoef_iff n m1 m2 m3).mp hm
  all_goals have p := hφ
  all_goals have a1 : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  all_goals have a2 : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  all_goals have a3 : (0 : ℝ) ≤ m3 := Nat.cast_nonneg _
  · -- face cone 0
    obtain ⟨ex, ey⟩ := comb_axis0 (m1, m2, m3)
    simp only at ex ey
    rw [ex] at hx
    rcases Nat.eq_zero_or_pos m3 with h3 | h3
    · left
      rw [zK]; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; norm_num)
      rw [ey, h3]; simp [ev_c]
    · right; right; left
      have h23 : m3 < m2 := by exact_mod_cast (show (m3 : ℝ) < m2 by linarith)
      obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m2) (b := m3) (by omega) h3
      have hlt : q' < p' := Nat.lt_of_mul_lt_mul_left h23
      refine ⟨(p', q'), mem_Ff.mpr ⟨⟨hp, hq, hcop, presO_of_NC hcop hg hNC⟩, hlt⟩, ?_⟩
      symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero, sub_pos]; exact_mod_cast hlt)
      rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · -- face cone 9
    obtain ⟨ex, ey⟩ := comb_axis9 (m1, m2, m3)
    simp only at ex ey
    rw [ex] at hx
    rw [ey] at hy
    have h2 : 1 ≤ m2 := by
      rcases Nat.eq_zero_or_pos m2 with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h23 : m2 ≤ m3 := by exact_mod_cast (show (m2 : ℝ) ≤ m3 by linarith)
    rcases Nat.eq_or_lt_of_le h23 with he | hlt
    · left
      rw [zK]; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; norm_num)
      rw [ey, he]; simp [ev_c]
    · right; right; right; left
      obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m2) (b := m3) h2 (by omega)
      have hlt' : p' < q' := Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(p', q'), mem_Gf.mpr ⟨⟨hp, hq, hcop, presO_of_NC hcop hg hNC⟩, hlt'⟩, ?_⟩
      symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_add]; positivity)
      rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · -- middle cone 0
    obtain ⟨ex, ey⟩ := comb_mid0 (m1, m2, m3)
    simp only at ex ey
    rw [ex] at hx
    have h13 : m3 < m1 := by exact_mod_cast (show (m3 : ℝ) < m1 by linarith)
    rcases Nat.eq_zero_or_pos m3 with h3 | h3 <;> rcases Nat.eq_zero_or_pos m2 with h2 | h2
    · left
      rw [zK]; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; norm_num)
      rw [ey, h3, h2]; simp [ev_c]
    · right; left
      subst h3
      obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m1) (b := m2) (by omega) h2
      refine ⟨(p', q'), (mem_wallSec hn).mpr ⟨hp, hq, hcop, wall_only_if hcop hg hNC⟩, ?_⟩
      symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero]; positivity)
      rw [ex, ey, ev_c, ev_c]; push_cast; ring
    · right; right; left
      subst h2
      have hNC' := (wcoef_iff n _ _ _).mp (perm_wc hm).1
      obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m1) (b := m3) (by omega) h3
      have hlt : q' < p' := Nat.lt_of_mul_lt_mul_left h13
      refine ⟨(p', q'), mem_Ff.mpr ⟨⟨hp, hq, hcop, presO_of_NC hcop hg hNC'⟩, hlt⟩, ?_⟩
      symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero, sub_pos]; exact_mod_cast hlt)
      rw [ex, ey, ev_c, ev_c]; push_cast; ring
    · right; right; right; right; left
      refine ⟨(m1, m2, m3), mem_M0f.mpr ⟨⟨by omega, h2, h3, hNC⟩, h13⟩, ?_⟩
      symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero, sub_pos]; exact_mod_cast h13)
      rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · -- middle cone 9
    obtain ⟨ex, ey⟩ := comb_mid9 (m1, m2, m3)
    simp only at ex ey
    rw [ex] at hx
    rw [ey] at hy
    have h13 : m1 ≤ m3 := by exact_mod_cast (show (m1 : ℝ) ≤ m3 by linarith)
    rcases Nat.eq_or_lt_of_le h13 with he | hlt
    · left
      rw [zK]; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; norm_num)
      rw [ey, he]; simp [ev_c]
    · rcases Nat.eq_zero_or_pos m1 with h1 | h1
      · right; left
        subst h1
        have h2 : 1 ≤ m2 := by
          rcases Nat.eq_zero_or_pos m2 with h | h
          · rw [h] at hx; simp at hx
          · exact h
        have hNC' := (wcoef_iff n _ _ _).mp (perm_wc hm).2
        obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m2) (b := m3) h2 hlt
        refine ⟨(p', q'), (mem_wallSec hn).mpr ⟨hp, hq, hcop, wall_only_if hcop hg hNC'⟩, ?_⟩
        symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero]; positivity)
        rw [ex, ey, ev_c, ev_c]; push_cast; ring
      · rcases Nat.eq_zero_or_pos m2 with h2 | h2
        · right; right; right; left
          subst h2
          have hNC' := (wcoef_iff n _ _ _).mp (perm_wc hm).1
          obtain ⟨g, p', q', hg, hcop, hp, hq, rfl, rfl⟩ := red_pos (a := m1) (b := m3) h1 (by omega)
          have hlt' : p' < q' := Nat.lt_of_mul_lt_mul_left hlt
          refine ⟨(p', q'), mem_Gf.mpr ⟨⟨hp, hq, hcop, presO_of_NC hcop hg hNC'⟩, hlt'⟩, ?_⟩
          symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; simp only [zero_add]; positivity)
          rw [ex, ey, ev_c, ev_c]; push_cast; ring
        · right; right; right; right; right
          refine ⟨(m1, m2, m3), mem_M9f.mpr ⟨⟨h1, h2, by omega, hNC⟩, hlt⟩, ?_⟩
          symm; apply keq (by rw [ex]; exact hx) (by rw [ev_c]; push_cast; positivity)
          rw [ex, ey, ev_c, ev_c]; push_cast; ring

lemma axis0_mem : axisC 0 ∈ conesU := List.mem_append_left _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)
lemma axis9_mem : axisC 9 ∈ conesU := List.mem_append_left _ (List.mem_map.mpr ⟨9, by simp, rfl⟩)
lemma mid0_mem : midC 0 ∈ conesU := List.mem_append_right _ (List.mem_map.mpr ⟨0, by simp, rfl⟩)
lemma mid9_mem : midC 9 ∈ conesU := List.mem_append_right _ (List.mem_map.mpr ⟨9, by simp, rfl⟩)

lemma realize {n : ℕ} {c : C2} (hc : c ∈ conesU) {m : ℕ × ℕ × ℕ} (hm : m ∈ wcoef n) {k : ℚ × ℚ}
    (hx : 0 < ev (comb2 m c).1) (hy : 0 ≤ ev (comb2 m c).2) (hk : ratio (comb2 m c).2 (comb2 m c).1 = k) :
    k ∈ slopes (Du n) := by
  unfold slopes
  refine Finset.mem_image.mpr ⟨comb2 m c, Finset.mem_filter.mpr ⟨mem_Du.mpr ⟨⟨c, hc, m, hm, rfl⟩, ?_⟩,
    (inS0b_iff _).mpr ⟨hx, hy⟩⟩, hk⟩
  intro e; rw [e] at hx; simp [p2z] at hx

/-- Every family slope is a slope of sector 0. -/
theorem mem_slope {n : ℕ} (hn : 1 ≤ n) {k : ℚ × ℚ} (hk : k ∈ Slopes n) : k ∈ slopes (Du n) := by
  have p := hφ
  rcases mem_Slopes.mp hk with rfl | ⟨⟨p', q'⟩, h, rfl⟩ | ⟨⟨p', q'⟩, h, rfl⟩ | ⟨⟨p', q'⟩, h, rfl⟩ |
    ⟨⟨a, b, c⟩, h, rfl⟩ | ⟨⟨a, b, c⟩, h, rfl⟩
  · have hm : (0, 2 * n, 0) ∈ wcoef n := (wcoef_iff _ _ _ _).mpr (by unfold NC; omega)
    obtain ⟨ex, ey⟩ := comb_axis0 (0, 2 * n, 0)
    simp only at ex ey
    have hx : 0 < ev (comb2 (0, 2 * n, 0) (axisC 0)).1 := by
      rw [ex]; push_cast; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine realize axis0_mem hm hx (by rw [ey]; simp) ?_
    rw [zK]; apply keq hx (by rw [ev_c]; norm_num)
    rw [ey]; simp [ev_c]
  · obtain ⟨hp, hq, hcop, hw⟩ := (mem_wallSec hn).mp h
    obtain ⟨g, hg, hNC⟩ := wall_if hn hp hq hw
    have hm := (wcoef_iff _ _ _ _).mpr hNC
    obtain ⟨ex, ey⟩ := comb_mid0 (g * p', g * q', 0)
    simp only at ex ey
    have hx : 0 < ev (comb2 (g * p', g * q', 0) (midC 0)).1 := by rw [ex]; push_cast; simp only [sub_zero]; positivity
    refine realize mid0_mem hm hx (by rw [ey]; positivity) ?_
    apply keq hx (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero]; positivity)
    rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · obtain ⟨⟨hp, hq, hcop, hpr⟩, hlt⟩ := mem_Ff.mp h
    obtain ⟨g, m1, hg, hO⟩ := pres_if n p' q' hp hq hpr
    have hm := wcoef_of_out hO
    obtain ⟨ex, ey⟩ := comb_axis0 (m1, g * p', g * q')
    simp only at ex ey
    have hlt' : (q' : ℝ) < p' := by exact_mod_cast hlt
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have hx : 0 < ev (comb2 (m1, g * p', g * q') (axisC 0)).1 := by
      rw [ex]; push_cast; nlinarith
    refine realize axis0_mem hm hx (by rw [ey]; positivity) ?_
    apply keq hx (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero, sub_pos]; exact hlt')
    rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · obtain ⟨⟨hp, hq, hcop, hpr⟩, hlt⟩ := mem_Gf.mp h
    obtain ⟨g, m1, hg, hO⟩ := pres_if n p' q' hp hq hpr
    have hm := wcoef_of_out hO
    obtain ⟨ex, ey⟩ := comb_axis9 (m1, g * p', g * q')
    simp only at ex ey
    have hlt' : (p' : ℝ) < q' := by exact_mod_cast hlt
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    have hp' : (1 : ℝ) ≤ p' := by exact_mod_cast hp
    have hx : 0 < ev (comb2 (m1, g * p', g * q') (axisC 9)).1 := by rw [ex]; push_cast; positivity
    refine realize axis9_mem hm hx (by rw [ey]; push_cast; nlinarith) ?_
    apply keq hx (by rw [ev_c]; push_cast; simp only [zero_add]; positivity)
    rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · obtain ⟨⟨ha, hb, hc, hNC⟩, hlt⟩ := mem_M0f.mp h
    have hm := (wcoef_iff _ _ _ _).mpr hNC
    obtain ⟨ex, ey⟩ := comb_mid0 (a, b, c)
    simp only at ex ey
    have hlt' : (c : ℝ) < a := by exact_mod_cast hlt
    have hx : 0 < ev (comb2 (a, b, c) (midC 0)).1 := by rw [ex]; linarith
    refine realize mid0_mem hm hx (by rw [ey]; positivity) ?_
    apply keq hx (by rw [ev_c]; push_cast; simp only [zero_mul, add_zero, sub_pos]; exact hlt')
    rw [ex, ey, ev_c, ev_c]; push_cast; ring
  · obtain ⟨⟨ha, hb, hc, hNC⟩, hlt⟩ := mem_M9f.mp h
    have hm := (wcoef_iff _ _ _ _).mpr hNC
    obtain ⟨ex, ey⟩ := comb_mid9 (a, b, c)
    simp only at ex ey
    have hlt' : (a : ℝ) < c := by exact_mod_cast hlt
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hx : 0 < ev (comb2 (a, b, c) (midC 9)).1 := by rw [ex]; positivity
    refine realize mid9_mem hm hx (by rw [ey]; linarith) ?_
    apply keq hx (by rw [ev_c]; push_cast; positivity)
    rw [ex, ey, ev_c, ev_c]; push_cast; ring

theorem slopes_eq {n : ℕ} (hn : 1 ≤ n) : slopes (Du n) = Slopes n := by
  ext k
  constructor
  · intro hk
    unfold slopes at hk
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hD, hS⟩ := Finset.mem_filter.mp hw
    obtain ⟨⟨c, hc, m, hm, rfl⟩, -⟩ := mem_Du.mp hD
    exact slope_mem hn hc hm ((inS0b_iff _).mp hS)
  · exact mem_slope hn

/-! ## Counting the families -/

lemma kne {x y x' y' : ZP} (hy : 0 < ev y) (hy' : 0 < ev y')
    (h : ¬ ((zpMul x y').1 = (zpMul x' y).1 ∧ (zpMul x y').2 = (zpMul x' y).2)) : ratio x y ≠ ratio x' y' := by
  intro e
  have := ratio_zp hy.ne' hy'.ne' e
  exact h ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma keq' {x y x' y' : ZP} (hy : 0 < ev y) (hy' : 0 < ev y') (e : ratio x y = ratio x' y') :
    (zpMul x y').1 = (zpMul x' y).1 ∧ (zpMul x y').2 = (zpMul x' y).2 := by
  have := ratio_zp hy.ne' hy'.ne' e
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

lemma dZ : 0 < ev ((1 : ℤ), (0 : ℤ)) := by rw [ev_c]; norm_num
lemma dW {p : ℕ} (hp : 1 ≤ p) : 0 < ev ((p : ℤ), (0 : ℤ)) := by
  rw [ev_c]; push_cast; have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith
lemma dF {p q : ℕ} (h : q < p) : 0 < ev ((p : ℤ) - q, (0 : ℤ)) := by
  rw [ev_c]; push_cast; have : (q : ℝ) < p := by exact_mod_cast h
  linarith
lemma dG {p : ℕ} (hp : 1 ≤ p) : 0 < ev ((0 : ℤ), (p : ℤ)) := by
  rw [ev_c]; push_cast; have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have := hφ; positivity
lemma dN {a b : ℕ} (hb : 1 ≤ b) : 0 < ev ((b : ℤ), (a : ℤ)) := by
  rw [ev_c]; have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have := hφ; push_cast; positivity

lemma card_FG {n : ℕ} (hn : 1 ≤ n) : (Ff n).card + (Gf n).card + 1 = (sector (2 * n + 3) (presO n)).card := by
  set S := sector (2 * n + 3) (presO n)
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun pq => pq.2 < pq.1)
  have h2 := Finset.card_filter_add_card_filter_not (s := S.filter (fun pq => ¬ pq.2 < pq.1)) (fun pq => pq.1 < pq.2)
  have e1 : (S.filter (fun pq => ¬ pq.2 < pq.1)).filter (fun pq => pq.1 < pq.2) = Gf n := by
    rw [Finset.filter_filter]; exact Finset.filter_congr (fun x _ => ⟨fun h => by omega, fun h => by omega⟩)
  have e2 : (S.filter (fun pq => ¬ pq.2 < pq.1)).filter (fun pq => ¬ pq.1 < pq.2) = {(1, 1)} := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, S, mem_sector _ _ (presO_le n)]
    constructor
    · rintro ⟨⟨⟨hp, hq, hc, -⟩, h3⟩, h4⟩
      have : p = q := by omega
      subst this
      exact ⟨(Nat.coprime_self p).mp hc, (Nat.coprime_self p).mp hc⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨⟨le_refl _, le_refl _, by norm_num, ?_⟩, by omega⟩, by omega⟩
      unfold presO; omega
  rw [e1, e2, Finset.card_singleton] at h2
  have : Ff n = S.filter (fun pq => pq.2 < pq.1) := rfl
  rw [this]; omega

lemma card_M {n : ℕ} : (M0f n).card + (M9f n).card + (mirNC n).card = (posNC n).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := posNC n) (fun t => t.2.2 < t.1)
  have h2 := Finset.card_filter_add_card_filter_not (s := (posNC n).filter (fun t => ¬ t.2.2 < t.1))
    (fun t => t.1 < t.2.2)
  have e1 : ((posNC n).filter (fun t => ¬ t.2.2 < t.1)).filter (fun t => t.1 < t.2.2) = M9f n := by
    rw [Finset.filter_filter]; exact Finset.filter_congr (fun x _ => ⟨fun h => by omega, fun h => by omega⟩)
  have e2 : ((posNC n).filter (fun t => ¬ t.2.2 < t.1)).filter (fun t => ¬ t.1 < t.2.2) = mirNC n := by
    rw [Finset.filter_filter]; exact Finset.filter_congr (fun x _ => ⟨fun h => by omega, fun h => by omega⟩)
  rw [e1, e2] at h2
  have : M0f n = (posNC n).filter (fun t => t.2.2 < t.1) := rfl
  rw [this]; omega

theorem card_Slopes {n : ℕ} (hn : 1 ≤ n) :
    (Slopes n).card = 1 + (wallSec n).card + (Ff n).card + (Gf n).card + (M0f n).card + (M9f n).card := by
  -- injectivity
  have iW : Set.InjOn wK (wallSec n) := by
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
    obtain ⟨hp, hq, hc, -⟩ := (mem_wallSec hn).mp h
    obtain ⟨hp', hq', hc', -⟩ := (mem_wallSec hn).mp h'
    obtain ⟨e1, -⟩ := keq' (dW hp) (dW hp') e
    simp only [zpMul] at e1
    apply coprime_eq hc hc' hp hp'
    exact_mod_cast (show ((p * q' : ℕ) : ℤ) = ((p' * q : ℕ) : ℤ) by push_cast; linarith)
  have iF : Set.InjOn fK (Ff n) := by
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
    obtain ⟨⟨hp, hq, hc, -⟩, hl⟩ := mem_Ff.mp h
    obtain ⟨⟨hp', hq', hc', -⟩, hl'⟩ := mem_Ff.mp h'
    obtain ⟨-, e2⟩ := keq' (dF hl) (dF hl') e
    simp only [zpMul] at e2
    apply coprime_eq hc hc' hp hp'
    exact_mod_cast (show ((p * q' : ℕ) : ℤ) = ((p' * q : ℕ) : ℤ) by push_cast; linarith)
  have iG : Set.InjOn gK (Gf n) := by
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' e
    obtain ⟨⟨hp, hq, hc, -⟩, hl⟩ := mem_Gf.mp h
    obtain ⟨⟨hp', hq', hc', -⟩, hl'⟩ := mem_Gf.mp h'
    obtain ⟨-, e2⟩ := keq' (dG hp) (dG hp') e
    simp only [zpMul] at e2
    apply coprime_eq hc hc' hp hp'
    exact_mod_cast (show ((p * q' : ℕ) : ℤ) = ((p' * q : ℕ) : ℤ) by push_cast; linarith)
  have iM : Set.InjOn mK (M0f n) := by
    rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' e
    have h0 := (Finset.mem_filter.mp h).1
    have h0' := (Finset.mem_filter.mp h').1
    obtain ⟨-, hl⟩ := mem_M0f.mp h
    obtain ⟨-, hl'⟩ := mem_M0f.mp h'
    obtain ⟨e1, e2⟩ := keq' (dF hl) (dF hl') e
    simp only [zpMul] at e1 e2
    have hu : 0 < a' - c' := by omega
    have hv : 0 < a - c := by omega
    apply prop_eq h0 h0' hu hv
    · exact_mod_cast (show (((a - c) * a' : ℕ) : ℤ) = (((a' - c') * a : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; linarith)
    · exact_mod_cast (show (((a - c) * b' : ℕ) : ℤ) = (((a' - c') * b : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; linarith)
    · exact_mod_cast (show (((a - c) * c' : ℕ) : ℤ) = (((a' - c') * c : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; linarith)
  have iN : Set.InjOn nK (M9f n) := by
    rintro ⟨a, b, c⟩ h ⟨a', b', c'⟩ h' e
    have h0 := (Finset.mem_filter.mp h).1
    have h0' := (Finset.mem_filter.mp h').1
    obtain ⟨⟨-, hb, -, -⟩, hl⟩ := mem_M9f.mp h
    obtain ⟨⟨-, hb', -, -⟩, hl'⟩ := mem_M9f.mp h'
    obtain ⟨e1, e2⟩ := keq' (dN (a := a) hb) (dN (a := a') hb') e
    simp only [zpMul] at e1 e2
    have hu : 0 < c' - a' := by omega
    have hv : 0 < c - a := by omega
    apply prop_eq h0 h0' hu hv
    · exact_mod_cast (show (((c - a) * a' : ℕ) : ℤ) = (((c' - a') * a : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; linarith)
    · exact_mod_cast (show (((c - a) * b' : ℕ) : ℤ) = (((c' - a') * b : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; linarith)
    · exact_mod_cast (show (((c - a) * c' : ℕ) : ℤ) = (((c' - a') * c : ℕ) : ℤ) by
        push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le]; nlinarith)
  -- facts for the disjointness
  have fW : ∀ pq ∈ wallSec n, (1 : ℤ) ≤ pq.1 ∧ (1 : ℤ) ≤ pq.2 := by
    rintro ⟨p, q⟩ h; obtain ⟨hp, hq, -⟩ := (mem_wallSec hn).mp h; exact ⟨by exact_mod_cast hp, by exact_mod_cast hq⟩
  have fF : ∀ pq ∈ Ff n, (1 : ℤ) ≤ pq.2 ∧ (pq.2 : ℤ) < pq.1 := by
    rintro ⟨p, q⟩ h; obtain ⟨⟨-, hq, -⟩, hl⟩ := mem_Ff.mp h; exact ⟨by exact_mod_cast hq, by exact_mod_cast hl⟩
  have fG : ∀ pq ∈ Gf n, (1 : ℤ) ≤ pq.1 ∧ (pq.1 : ℤ) < pq.2 := by
    rintro ⟨p, q⟩ h; obtain ⟨⟨hp, -⟩, hl⟩ := mem_Gf.mp h; exact ⟨by exact_mod_cast hp, by exact_mod_cast hl⟩
  have fM : ∀ t ∈ M0f n, (1 : ℤ) ≤ t.1 ∧ (1 : ℤ) ≤ t.2.1 ∧ (1 : ℤ) ≤ t.2.2 ∧ (t.2.2 : ℤ) < t.1 := by
    rintro ⟨a, b, c⟩ h; obtain ⟨⟨ha, hb, hc, -⟩, hl⟩ := mem_M0f.mp h
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc, by exact_mod_cast hl⟩
  have fN : ∀ t ∈ M9f n, (1 : ℤ) ≤ t.1 ∧ (1 : ℤ) ≤ t.2.1 ∧ (1 : ℤ) ≤ t.2.2 ∧ (t.1 : ℤ) < t.2.2 := by
    rintro ⟨a, b, c⟩ h; obtain ⟨⟨ha, hb, hc, -⟩, hl⟩ := mem_M9f.mp h
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hc, by exact_mod_cast hl⟩
  have pW : ∀ pq ∈ wallSec n, 0 < ev ((pq.1 : ℤ), (0 : ℤ)) := fun pq h => dW (by exact_mod_cast (fW pq h).1)
  have pF : ∀ pq ∈ Ff n, 0 < ev ((pq.1 : ℤ) - pq.2, (0 : ℤ)) := fun pq h => dF (by exact_mod_cast (fF pq h).2)
  have pG : ∀ pq ∈ Gf n, 0 < ev ((0 : ℤ), (pq.1 : ℤ)) := fun pq h => dG (by exact_mod_cast (fG pq h).1)
  have pM : ∀ t ∈ M0f n, 0 < ev ((t.1 : ℤ) - t.2.2, (0 : ℤ)) := fun t h => dF (by exact_mod_cast (fM t h).2.2.2)
  have pN : ∀ t ∈ M9f n, 0 < ev ((t.2.1 : ℤ), (t.1 : ℤ)) := fun t h => dN (by exact_mod_cast (fN t h).2.1)
  -- the families are disjoint
  have zW : ∀ b ∈ wallSec n, zK ≠ wK b := by
    intro b hb; obtain ⟨f1, f2⟩ := fW b hb; exact kne dZ (pW b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have zF : ∀ b ∈ Ff n, zK ≠ fK b := by
    intro b hb; obtain ⟨f1, f2⟩ := fF b hb; exact kne dZ (pF b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have zG : ∀ b ∈ Gf n, zK ≠ gK b := by
    intro b hb; obtain ⟨f1, f2⟩ := fG b hb; exact kne dZ (pG b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have zM : ∀ b ∈ M0f n, zK ≠ mK b := by
    intro b hb; obtain ⟨f1, f2, f3, f4⟩ := fM b hb; exact kne dZ (pM b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have zN : ∀ b ∈ M9f n, zK ≠ nK b := by
    intro b hb; obtain ⟨f1, f2, f3, f4⟩ := fN b hb; exact kne dZ (pN b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have wF : ∀ a ∈ wallSec n, ∀ b ∈ Ff n, wK a ≠ fK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fW a ha; obtain ⟨f1, f2⟩ := fF b hb; exact kne (pW a ha) (pF b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have wG : ∀ a ∈ wallSec n, ∀ b ∈ Gf n, wK a ≠ gK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fW a ha; obtain ⟨f1, f2⟩ := fG b hb; exact kne (pW a ha) (pG b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have wM : ∀ a ∈ wallSec n, ∀ b ∈ M0f n, wK a ≠ mK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fW a ha; obtain ⟨f1, f2, f3, f4⟩ := fM b hb
    exact kne (pW a ha) (pM b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have wN : ∀ a ∈ wallSec n, ∀ b ∈ M9f n, wK a ≠ nK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fW a ha; obtain ⟨f1, f2, f3, f4⟩ := fN b hb
    exact kne (pW a ha) (pN b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have fG' : ∀ a ∈ Ff n, ∀ b ∈ Gf n, fK a ≠ gK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fF a ha; obtain ⟨f1, f2⟩ := fG b hb; exact kne (pF a ha) (pG b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have fM' : ∀ a ∈ Ff n, ∀ b ∈ M0f n, fK a ≠ mK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fF a ha; obtain ⟨f1, f2, f3, f4⟩ := fM b hb
    exact kne (pF a ha) (pM b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have fN' : ∀ a ∈ Ff n, ∀ b ∈ M9f n, fK a ≠ nK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fF a ha; obtain ⟨f1, f2, f3, f4⟩ := fN b hb
    exact kne (pF a ha) (pN b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have gM : ∀ a ∈ Gf n, ∀ b ∈ M0f n, gK a ≠ mK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fG a ha; obtain ⟨f1, f2, f3, f4⟩ := fM b hb
    exact kne (pG a ha) (pM b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have gN : ∀ a ∈ Gf n, ∀ b ∈ M9f n, gK a ≠ nK b := by
    intro a ha b hb; obtain ⟨g1, g2⟩ := fG a ha; obtain ⟨f1, f2, f3, f4⟩ := fN b hb
    exact kne (pG a ha) (pN b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  have mN : ∀ a ∈ M0f n, ∀ b ∈ M9f n, mK a ≠ nK b := by
    intro a ha b hb; obtain ⟨g1, g2, g3, g4⟩ := fM a ha; obtain ⟨f1, f2, f3, f4⟩ := fN b hb
    exact kne (pM a ha) (pN b hb) (by simp only [zpMul]; rintro ⟨h1, h2⟩; nlinarith)
  unfold Slopes
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton,
    Finset.card_image_of_injOn iW, Finset.card_image_of_injOn iF, Finset.card_image_of_injOn iG,
    Finset.card_image_of_injOn iM, Finset.card_image_of_injOn iN]
  all_goals rw [Finset.disjoint_left]
  all_goals intro k hk hk'
  all_goals obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk'
  all_goals simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hk
  · exact zW b hb hk.symm
  · rcases hk with hk | ⟨a, ha, e⟩
    · exact zF b hb hk.symm
    · exact wF a ha b hb e
  · rcases hk with (hk | ⟨a, ha, e⟩) | ⟨a, ha, e⟩
    · exact zG b hb hk.symm
    · exact wG a ha b hb e
    · exact fG' a ha b hb e
  · rcases hk with ((hk | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨a, ha, e⟩
    · exact zM b hb hk.symm
    · exact wM a ha b hb e
    · exact fM' a ha b hb e
    · exact gM a ha b hb e
  · rcases hk with (((hk | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨a, ha, e⟩) | ⟨a, ha, e⟩
    · exact zN b hb hk.symm
    · exact wN a ha b hb e
    · exact fN' a ha b hb e
    · exact gN a ha b hb e
    · exact mN a ha b hb e

/-! ## The formula -/

lemma sum_presO_split {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ presO n m), Nat.totient m
      = 1 + phiSum 3 (n + 1) anyM + phiSum (n + 2) (2 * n + 3) isOdd := by
  rw [phiSum_eq, phiSum_eq]
  have hs : (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ presO n m) = {2} ∪
      ((Finset.range (n + 1 + 1)).filter (fun m => 3 ≤ m ∧ anyM m = true) ∪
        (Finset.range (2 * n + 3 + 1)).filter (fun m => n + 2 ≤ m ∧ isOdd m = true)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton, anyM, isOdd, beq_iff_eq,
      and_true]
    unfold presO; omega
  rw [hs, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, Nat.totient_two]
  · ring
  all_goals rw [Finset.disjoint_left]
  all_goals intro m h1 h2
  all_goals simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton, anyM, isOdd,
    beq_iff_eq, and_true] at h1 h2
  all_goals omega

/-- The icosahedron formula, for whole shells `n ≥ 1` (shell 0 has 50 angles). -/
def fIco (n : ℕ) : ℕ :=
  10 * (9 * n * n / 2 + 2 * n + 4 - (if n % 3 = 0 then 2 else 0) + phiSum 3 (n + 1) anyM +
    phiSum (n + 2) (2 * n + 3) isOdd)

/-- **The icosahedron, every whole shell `n ≥ 1`.** -/
theorem aw_ico {n : ℕ} (hn : 1 ≤ n) : aw HeptaAngles.icosahedron n = fIco n := by
  rw [aw_ico_slopes, slopes_eq hn, card_Slopes hn, card_wallSec hn]
  have hFG := card_FG hn
  rw [card_sector _ _ (presO_le n), sum_presO_split hn] at hFG
  have hM := card_M (n := n)
  have hP := two_card_posNC hn
  have hR := card_mirNC_eq hn
  have hsq : 9 * n * n = 9 * (n * n) := by ring
  have hpar : (n * n) % 2 = n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
  have hle : n ≤ n * n := Nat.le_mul_self n
  unfold fIco
  rw [hsq] at hP ⊢
  generalize n * n = N at hP hpar hle ⊢
  split_ifs <;> omega

end HeptaFormula.Ico
