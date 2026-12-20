module

public import HeptaAngles.Checks

@[expose] public section

/-!
# The gnomon split of an angle count (abstract part)

`angleCount A T` (`HeptaAngles.Shells`) is the number of distinct directions, in the plane perpendicular to the axis `O A`,
of the projections of the nodes of `T` off the axis. `dirs A T` is that set of directions (as keys), so
`angleCount A T = (dirs A T).card` (`angleCount_eq_dirs`).

* `dirs_split`: an index `r` on plane vectors that depends on the direction only splits the directions into the classes
  `r = i`, each direction counted once (`i < m`).
* `transport`: a symmetry `g` of the node set `T` that keeps the axis line (`Sym`, `Inv`) and carries a region `R` of the
  plane into a region `R'` gives `|dirs in R| ≤ |dirs in R'|`.
* `six_fold`: with plane coordinates `x = p · m0`, `y = p · m1` (`p ~ x e0 + y e1`, `e0`, `e1` at 60°) and a symmetry acting
  as the turn by 60° (`(x, y) ↦ (-y, x + y)`), the count is 6 × the count in the half-open sector `0 < x`, `0 ≤ y`.
* `mirror_fold`: with a symmetry swapping `x` and `y`, the count in that sector is
  `wall (y = 0) + 2 × cone (0 < y < x) + wall (x = y)`.

Every node direction is owned by exactly one of the 12 open cones or the 12 walls: the index is a function of the direction.

With Claude (Anthropic).
-/

namespace HeptaGnomon

open HeptaAngles

/-- The directions (keys) of the nodes of `T` off the axis. -/
def dirs (A : ZV) (T : Finset ZV) : Finset (List ℕ) :=
  (T.filter (fun X => proj A X ≠ zvZero)).image (fun X => dirKey (proj A X))

theorem angleCount_eq_dirs (A : ZV) (T : Finset ZV) : angleCount A T = (dirs A T).card := by
  unfold angleCount dirs
  apply classCount_eq_card_image
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  exact dirKey_eq_iff hx.2 hy.2

/-! ## Small exact facts -/

lemma zsmul_zero (s : ℤ) : zvZsmul s zvZero = zvZero := by
  simp [zvZsmul, zpZsmul, zvZero]

lemma zsmul_eq_zero {s : ℤ} (hs : s ≠ 0) {q : ZV} (h : zvZsmul s q = zvZero) : q = zvZero := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := q
  simp only [zvZsmul, zpZsmul, zvZero, Prod.mk.injEq, mul_eq_zero] at h ⊢
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  exact ⟨⟨h1.resolve_left hs, h2.resolve_left hs⟩, ⟨h3.resolve_left hs, h4.resolve_left hs⟩,
    h5.resolve_left hs, h6.resolve_left hs⟩

lemma sameDir_zsmul {q : ZV} (hq : q ≠ zvZero) {s : ℤ} (hs : 0 < s) : sameDir q (zvZsmul s q) := by
  rw [sameDir_iff_par hq]
  refine ⟨s, by exact_mod_cast hs, ?_, ?_, ?_⟩ <;> simp [zvZsmul]

lemma proj_zsmul (A : ZV) (s : ℤ) (Y : ZV) : proj A (zvZsmul s Y) = zvZsmul s (proj A Y) := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := A
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := Y
  simp only [proj, zvSub, zvSmul, zvDot, zvZsmul, zpSub, zpMul, zpAdd, zpZsmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- The projection is perpendicular to the axis. -/
lemma proj_dot (A X : ZV) : zvDot (proj A X) A = (0, 0) := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := A
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := X
  simp only [proj, zvSub, zvSmul, zvDot, zpSub, zpMul, zpAdd, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-! ## Splitting by an index of the direction -/

theorem dirs_split (A : ZV) (T : Finset ZV) (r : ZV → ℕ)
    (hr : ∀ p q, p ≠ zvZero → q ≠ zvZero → sameDir p q → r p = r q) (m : ℕ)
    (hm : ∀ X ∈ T, proj A X ≠ zvZero → r (proj A X) < m) :
    (dirs A T).card = ∑ i ∈ Finset.range m, (dirs A (T.filter (fun X => r (proj A X) = i))).card := by
  have e : dirs A T = (Finset.range m).biUnion (fun i => dirs A (T.filter (fun X => r (proj A X) = i))) := by
    ext k
    simp only [dirs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨X, ⟨hX, h0⟩, rfl⟩
      exact ⟨r (proj A X), hm X hX h0, X, ⟨⟨hX, rfl⟩, h0⟩, rfl⟩
    · rintro ⟨i, -, X, ⟨⟨hX, -⟩, h0⟩, rfl⟩
      exact ⟨X, ⟨hX, h0⟩, rfl⟩
  rw [e, Finset.card_biUnion]
  intro i _ j _ hij
  show Disjoint _ _
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [dirs, Finset.mem_image, Finset.mem_filter] at hk1 hk2
  obtain ⟨X, ⟨⟨-, hi⟩, h0⟩, rfl⟩ := hk1
  obtain ⟨Y, ⟨⟨-, hj⟩, h0'⟩, hk⟩ := hk2
  apply hij
  rw [← hi, ← hj]
  exact (hr _ _ h0' h0 ((dirKey_eq_iff h0' h0).mp hk)).symm

/-! ## Transport by a symmetry -/

/-- A symmetry keeping the axis line: it commutes with the projection, keeps "same direction", and has no kernel. -/
structure Sym (A : ZV) where
  G : ZV → ZV
  hproj : ∀ X, proj A (G X) = G (proj A X)
  hdir : ∀ p q, sameDir (G p) (G q) ↔ sameDir p q
  hz : ∀ p, G p = zvZero → p = zvZero

/-- `G` maps every node of `T` to a positive integer multiple of a node of `T`. -/
def Inv (T : Finset ZV) (G : ZV → ZV) : Prop := ∀ X ∈ T, ∃ Y ∈ T, ∃ s : ℤ, 0 < s ∧ G X = zvZsmul s Y

/-- A region of the plane that is a union of directions. -/
def DirInv (R : ZV → Prop) : Prop := ∀ p q, p ≠ zvZero → q ≠ zvZero → sameDir p q → (R p ↔ R q)

theorem transport {A : ZV} {T : Finset ZV} (g : Sym A) (hT : Inv T g.G) (R R' : ZV → Prop) [DecidablePred R]
    [DecidablePred R'] (hR' : DirInv R')
    (hmap : ∀ p, p ≠ zvZero → zvDot p A = (0, 0) → R p → R' (g.G p)) :
    (dirs A (T.filter (fun X => R (proj A X)))).card ≤ (dirs A (T.filter (fun X => R' (proj A X)))).card := by
  unfold dirs
  have e := card_image_congr ((T.filter (fun X => R (proj A X))).filter (fun X => proj A X ≠ zvZero))
    (fun X => dirKey (proj A X)) (fun X => dirKey (proj A (g.G X))) (by
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      have gx : g.G (proj A x) ≠ zvZero := fun h => hx.2 (g.hz _ h)
      have gy : g.G (proj A y) ≠ zvZero := fun h => hy.2 (g.hz _ h)
      rw [g.hproj, g.hproj, dirKey_eq_iff hx.2 hy.2, dirKey_eq_iff gx gy, g.hdir])
  rw [e]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_image, Finset.mem_filter] at hk ⊢
  obtain ⟨X, ⟨⟨hX, hR⟩, h0⟩, rfl⟩ := hk
  obtain ⟨Y, hY, s, hs, hG⟩ := hT X hX
  have e1 : g.G (proj A X) = zvZsmul s (proj A Y) := by rw [← g.hproj, hG, proj_zsmul]
  have hY0 : proj A Y ≠ zvZero := by
    intro h
    rw [h, zsmul_zero] at e1
    exact h0 (g.hz _ e1)
  have hsd := sameDir_zsmul hY0 hs
  have hs0 : zvZsmul s (proj A Y) ≠ zvZero := fun h => hY0 (zsmul_eq_zero hs.ne' h)
  refine ⟨Y, ⟨⟨hY, ?_⟩, hY0⟩, ?_⟩
  · have h1 := hmap _ h0 (proj_dot A X) hR
    rw [e1] at h1
    exact (hR' _ _ hY0 hs0 hsd).mpr h1
  · rw [g.hproj, e1]
    exact (dirKey_eq_iff hY0 hs0).mpr hsd

/-! ## Plane coordinates and the sector index -/

/-- The coordinate `p · m`, as a real number. -/
noncomputable def co (m p : ZV) : ℝ := ev (zvDot p m)

lemma co_par {p q : ZV} (h : Par p q) : ∃ t : ℝ, 0 < t ∧ ∀ m, co m q = t * co m p := by
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  refine ⟨t, ht, fun m => ?_⟩
  simp only [co, zvDot, ev_add, ev_mul, h1, h2, h3]
  ring

/-- A region given by a condition on the coordinates that is kept by positive scaling is a union of directions. -/
lemma dirInv_of_scale (m0 m1 : ZV) (P : ℝ → ℝ → Prop) (hP : ∀ t : ℝ, 0 < t → ∀ x y, P (t * x) (t * y) ↔ P x y) :
    DirInv (fun p => P (co m0 p) (co m1 p)) := by
  intro p q hp _ h
  obtain ⟨t, ht, hc⟩ := co_par ((sameDir_iff_par hp).mp h)
  show P (co m0 p) (co m1 p) ↔ P (co m0 q) (co m1 q)
  rw [hc m0, hc m1, hP t ht]

/-- The sector (of 60°) of the point `x e0 + y e1`: 0 for `0 < x`, `0 ≤ y`, then counter-clockwise. -/
noncomputable def sidx (x y : ℝ) : ℕ :=
  if 0 < x ∧ 0 ≤ y then 0 else if x ≤ 0 ∧ 0 < x + y then 1 else if 0 < y ∧ x + y ≤ 0 then 2
  else if x < 0 ∧ y ≤ 0 then 3 else if 0 ≤ x ∧ x + y < 0 then 4 else 5

lemma sidx_lt (x y : ℝ) : sidx x y < 6 := by
  unfold sidx; split_ifs <;> norm_num

lemma sidx_0 {x y : ℝ} (a : 0 < x) (b : 0 ≤ y) : sidx x y = 0 := by
  unfold sidx; rw [ite_eq_left ⟨a, b⟩]

lemma sidx_1 {x y : ℝ} (a : x ≤ 0) (b : 0 < x + y) : sidx x y = 1 := by
  unfold sidx
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_left ⟨a, b⟩]

lemma sidx_2 {x y : ℝ} (a : 0 < y) (b : x + y ≤ 0) : sidx x y = 2 := by
  unfold sidx
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_left ⟨a, b⟩]

lemma sidx_3 {x y : ℝ} (a : x < 0) (b : y ≤ 0) : sidx x y = 3 := by
  unfold sidx
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith),
    ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_left ⟨a, b⟩]

lemma sidx_4 {x y : ℝ} (a : 0 ≤ x) (b : x + y < 0) : sidx x y = 4 := by
  unfold sidx
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith),
    ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_left ⟨a, b⟩]

lemma sidx_5 {x y : ℝ} (a : y < 0) (b : 0 ≤ x + y) : sidx x y = 5 := by
  unfold sidx
  rw [ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith),
    ite_eq_right (by rintro ⟨h1, h2⟩; linarith), ite_eq_right (by rintro ⟨h1, h2⟩; linarith),
    ite_eq_right (by rintro ⟨h1, h2⟩; linarith)]

lemma sidx_eq_zero_iff (x y : ℝ) : sidx x y = 0 ↔ 0 < x ∧ 0 ≤ y := by
  constructor
  · intro h
    by_contra hc
    unfold sidx at h
    rw [ite_eq_right hc] at h
    split_ifs at h
  · rintro ⟨a, b⟩; exact sidx_0 a b

/-- Every point other than the origin lies in one of the six sectors. -/
lemma six_cases (x y : ℝ) (h : ¬ (x = 0 ∧ y = 0)) :
    (0 < x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ 0 < x + y) ∨ (0 < y ∧ x + y ≤ 0) ∨ (x < 0 ∧ y ≤ 0) ∨ (0 ≤ x ∧ x + y < 0) ∨
      (y < 0 ∧ 0 ≤ x + y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · by_cases hy : y ≤ 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))
    · by_cases hxy : 0 < x + y
      · exact Or.inr (Or.inl ⟨hx.le, hxy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨not_le.mp hy, not_lt.mp hxy⟩))
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx.ge, by linarith⟩))))
    · exact absurd ⟨hx, hy⟩ h
    · exact Or.inr (Or.inl ⟨hx.le, by linarith⟩)
  · by_cases hy : 0 ≤ y
    · exact Or.inl ⟨hx, hy⟩
    · by_cases hxy : x + y < 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx.le, hxy⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨not_le.mp hy, not_lt.mp hxy⟩))))

lemma sidx_scale {t : ℝ} (ht : 0 < t) (x y : ℝ) : sidx (t * x) (t * y) = sidx x y := by
  by_cases h : x = 0 ∧ y = 0
  · rw [h.1, h.2, mul_zero]
  · have e : t * x + t * y = t * (x + y) := by ring
    rcases six_cases x y h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [sidx_0 a b, sidx_0 (mul_pos ht a) (mul_nonneg ht.le b)]
    · rw [sidx_1 a b, sidx_1 (by nlinarith) (by rw [e]; exact mul_pos ht b)]
    · rw [sidx_2 a b, sidx_2 (mul_pos ht a) (by rw [e]; nlinarith)]
    · rw [sidx_3 a b, sidx_3 (by nlinarith) (by nlinarith)]
    · rw [sidx_4 a b, sidx_4 (mul_nonneg ht.le a) (by rw [e]; nlinarith)]
    · rw [sidx_5 a b, sidx_5 (by nlinarith) (by rw [e]; exact mul_nonneg ht.le b)]

/-- The turn by 60° moves each sector to the next. -/
lemma sidx_turn (x y : ℝ) (h : ¬ (x = 0 ∧ y = 0)) : sidx (-y) (x + y) = (sidx x y + 1) % 6 := by
  rcases six_cases x y h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [sidx_0 a b, sidx_1 (by linarith) (by linarith)]
  · rw [sidx_1 a b, sidx_2 (by linarith) (by linarith)]
  · rw [sidx_2 a b, sidx_3 (by linarith) (by linarith)]
  · rw [sidx_3 a b, sidx_4 (by linarith) (by linarith)]
  · rw [sidx_4 a b, sidx_5 (by linarith) (by linarith)]
  · rw [sidx_5 a b, sidx_0 (by linarith) (by linarith)]

/-! ## The six-fold step -/

theorem six_fold {A m0 m1 : ZV} {T : Finset ZV} (g : Sym A) (hT : Inv T g.G)
    (hframe : ∀ p, p ≠ zvZero → zvDot p A = (0, 0) → ¬ (co m0 p = 0 ∧ co m1 p = 0))
    (hrot : ∃ c : ℝ, 0 < c ∧ ∀ p, co m0 (g.G p) = c * (-(co m1 p)) ∧ co m1 (g.G p) = c * (co m0 p + co m1 p)) :
    (dirs A T).card = 6 * (dirs A (T.filter (fun X => sidx (co m0 (proj A X)) (co m1 (proj A X)) = 0))).card := by
  obtain ⟨c, hc, hrot⟩ := hrot
  have hinv : ∀ j : ℕ, DirInv (fun p => sidx (co m0 p) (co m1 p) = j) := fun j =>
    dirInv_of_scale m0 m1 (fun x y => sidx x y = j) (fun t ht x y => by rw [sidx_scale ht])
  have hr : ∀ p q, p ≠ zvZero → q ≠ zvZero → sameDir p q → sidx (co m0 p) (co m1 p) = sidx (co m0 q) (co m1 q) :=
    fun p q hp hq h => ((hinv _ p q hp hq h).mp rfl).symm
  rw [dirs_split A T (fun p => sidx (co m0 p) (co m1 p)) hr 6 (fun _ _ _ => sidx_lt _ _)]
  have step : ∀ j : ℕ,
      (dirs A (T.filter (fun X => sidx (co m0 (proj A X)) (co m1 (proj A X)) = j))).card ≤
      (dirs A (T.filter (fun X => sidx (co m0 (proj A X)) (co m1 (proj A X)) = (j + 1) % 6))).card := by
    intro j
    refine transport g hT (fun p => sidx (co m0 p) (co m1 p) = j) (fun p => sidx (co m0 p) (co m1 p) = (j + 1) % 6)
      (hinv _) ?_
    intro p hp hA hj
    show sidx (co m0 (g.G p)) (co m1 (g.G p)) = (j + 1) % 6
    rw [(hrot p).1, (hrot p).2, sidx_scale hc, sidx_turn _ _ (hframe p hp hA), hj]
  have s0 := step 0
  have s1 := step 1
  have s2 := step 2
  have s3 := step 3
  have s4 := step 4
  have s5 := step 5
  norm_num at s0 s1 s2 s3 s4 s5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

/-! ## The mirror step -/

/-- Inside sector 0: 0 on the wall `y = 0`, 1 in the cone `y < x`, 2 on the wall `y = x`, 3 in the cone `x < y`. -/
noncomputable def tidx (x y : ℝ) : ℕ := if y = 0 then 0 else if y < x then 1 else if y = x then 2 else 3

lemma tidx_lt (x y : ℝ) : tidx x y < 4 := by
  unfold tidx; split_ifs <;> norm_num

lemma reg0 (x y : ℝ) : (sidx x y = 0 ∧ tidx x y = 0) ↔ (y = 0 ∧ 0 < x) := by
  rw [sidx_eq_zero_iff]; unfold tidx
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    by_cases h1 : y = 0
    · exact ⟨h1, a⟩
    · rw [ite_eq_right h1] at h; split_ifs at h
  · rintro ⟨a, b⟩; exact ⟨⟨b, a.ge⟩, by rw [ite_eq_left a]⟩

lemma reg1 (x y : ℝ) : (sidx x y = 0 ∧ tidx x y = 1) ↔ (0 < y ∧ y < x) := by
  rw [sidx_eq_zero_iff]; unfold tidx
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    by_cases h1 : y = 0
    · rw [ite_eq_left h1] at h; exact absurd h (by norm_num)
    · rw [ite_eq_right h1] at h
      by_cases h2 : y < x
      · exact ⟨lt_of_le_of_ne b (Ne.symm h1), h2⟩
      · rw [ite_eq_right h2] at h; split_ifs at h <;> omega
  · rintro ⟨a, b⟩; exact ⟨⟨by linarith, a.le⟩, by rw [ite_eq_right a.ne', ite_eq_left b]⟩

lemma reg2 (x y : ℝ) : (sidx x y = 0 ∧ tidx x y = 2) ↔ (y = x ∧ 0 < x) := by
  rw [sidx_eq_zero_iff]; unfold tidx
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    by_cases h1 : y = 0
    · rw [ite_eq_left h1] at h; exact absurd h (by norm_num)
    · rw [ite_eq_right h1] at h
      by_cases h2 : y < x
      · rw [ite_eq_left h2] at h; exact absurd h (by norm_num)
      · rw [ite_eq_right h2] at h
        by_cases h3 : y = x
        · exact ⟨h3, a⟩
        · rw [ite_eq_right h3] at h; exact absurd h (by norm_num)
  · rintro ⟨a, b⟩
    exact ⟨⟨b, by linarith⟩, by rw [ite_eq_right (by linarith [a] : ¬ y = 0), ite_eq_right (by linarith), ite_eq_left a]⟩

lemma reg3 (x y : ℝ) : (sidx x y = 0 ∧ tidx x y = 3) ↔ (0 < x ∧ x < y) := by
  rw [sidx_eq_zero_iff]; unfold tidx
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    by_cases h1 : y = 0
    · rw [ite_eq_left h1] at h; exact absurd h (by norm_num)
    · rw [ite_eq_right h1] at h
      by_cases h2 : y < x
      · rw [ite_eq_left h2] at h; exact absurd h (by norm_num)
      · rw [ite_eq_right h2] at h
        by_cases h3 : y = x
        · rw [ite_eq_left h3] at h; exact absurd h (by norm_num)
        · exact ⟨a, lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨a, by linarith⟩, by rw [ite_eq_right (by linarith : ¬ y = 0), ite_eq_right (by linarith), ite_eq_right (by linarith [b] : ¬ y = x)]⟩

lemma tidx_scale {t : ℝ} (ht : 0 < t) (x y : ℝ) : tidx (t * x) (t * y) = tidx x y := by
  unfold tidx
  have e1 : t * y = 0 ↔ y = 0 := by simp [ht.ne']
  have e2 : t * y < t * x ↔ y < x := ⟨fun h => lt_of_mul_lt_mul_left h ht.le, fun h => mul_lt_mul_of_pos_left h ht⟩
  have e3 : t * y = t * x ↔ y = x := by simp [ht.ne']
  simp only [e1, e2, e3]

theorem mirror_fold {A m0 m1 : ZV} {T : Finset ZV} (g : Sym A) (hT : Inv T g.G)
    (hswap : ∃ c : ℝ, 0 < c ∧ ∀ p, co m0 (g.G p) = c * co m1 p ∧ co m1 (g.G p) = c * co m0 p) :
    (dirs A (T.filter (fun X => sidx (co m0 (proj A X)) (co m1 (proj A X)) = 0))).card =
      (dirs A (T.filter (fun X => co m1 (proj A X) = 0 ∧ 0 < co m0 (proj A X)))).card +
      2 * (dirs A (T.filter (fun X => 0 < co m1 (proj A X) ∧ co m1 (proj A X) < co m0 (proj A X)))).card +
      (dirs A (T.filter (fun X => co m1 (proj A X) = co m0 (proj A X) ∧ 0 < co m0 (proj A X)))).card := by
  obtain ⟨c, hc, hswap⟩ := hswap
  have hr : ∀ p q, p ≠ zvZero → q ≠ zvZero → sameDir p q → tidx (co m0 p) (co m1 p) = tidx (co m0 q) (co m1 q) :=
    fun p q hp hq h => (((dirInv_of_scale m0 m1 (fun x y => tidx x y = tidx (co m0 p) (co m1 p))
      (fun t ht x y => by rw [tidx_scale ht])) p q hp hq h).mp rfl).symm
  rw [dirs_split A _ (fun p => tidx (co m0 p) (co m1 p)) hr 4 (fun _ _ _ => tidx_lt _ _)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.filter_filter, reg0, reg1, reg2, reg3]
  have hU : DirInv (fun p => 0 < co m1 p ∧ co m1 p < co m0 p) :=
    dirInv_of_scale m0 m1 (fun x y => 0 < y ∧ y < x) (fun t ht x y =>
      ⟨fun h => ⟨(mul_pos_iff_of_pos_left ht).mp h.1, lt_of_mul_lt_mul_left h.2 ht.le⟩,
       fun h => ⟨mul_pos ht h.1, mul_lt_mul_of_pos_left h.2 ht⟩⟩)
  have hU' : DirInv (fun p => 0 < co m0 p ∧ co m0 p < co m1 p) :=
    dirInv_of_scale m0 m1 (fun x y => 0 < x ∧ x < y) (fun t ht x y =>
      ⟨fun h => ⟨(mul_pos_iff_of_pos_left ht).mp h.1, lt_of_mul_lt_mul_left h.2 ht.le⟩,
       fun h => ⟨mul_pos ht h.1, mul_lt_mul_of_pos_left h.2 ht⟩⟩)
  have le1 := transport g hT (fun p => 0 < co m1 p ∧ co m1 p < co m0 p) (fun p => 0 < co m0 p ∧ co m0 p < co m1 p) hU'
    (fun p _ _ h => by
      show 0 < co m0 (g.G p) ∧ co m0 (g.G p) < co m1 (g.G p)
      rw [(hswap p).1, (hswap p).2]; exact ⟨mul_pos hc h.1, mul_lt_mul_of_pos_left h.2 hc⟩)
  have le2 := transport g hT (fun p => 0 < co m0 p ∧ co m0 p < co m1 p) (fun p => 0 < co m1 p ∧ co m1 p < co m0 p) hU
    (fun p _ _ h => by
      show 0 < co m1 (g.G p) ∧ co m1 (g.G p) < co m0 (g.G p)
      rw [(hswap p).1, (hswap p).2]; exact ⟨mul_pos hc h.1, mul_lt_mul_of_pos_left h.2 hc⟩)
  omega

end HeptaGnomon
