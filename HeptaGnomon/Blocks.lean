module

public import HeptaGnomon.Frame

@[expose] public section

/-!
# The dodecahedron regions, checked tetrahedron by tetrahedron

`HeptaGnomon.Frame` reduces the dodecahedron term of a shell to three counts: the distinct directions in one cone and
on one wall of each kind (`region_of_check`: one kernel check over the nodes of all sixty tetrahedra).

Here the same counts are checked from fewer nodes. A region is a list of sign conditions on coordinates `p · m`
(`reg`). Every node of a tetrahedron `T` is a combination of the three corners of `T` with natural coefficients, so if
the three corners lie on the wrong side of one condition, no nonzero node of `T` lies in the region (`dead_sound`),
and `T` is left out (`skip`). The keys are taken tetrahedron by tetrahedron over the others (`liveKeys`), and
`liveKeys` is the key list of `region_of_check` (`liveKeys_eq`). For the cone 10 of the 60 tetrahedra remain, for the
walls 14 and 22. `cone_of_live`, `wall0_of_live`, `wall1_of_live` give the three counts from one kernel check each.

With Claude (Anthropic).
-/

namespace HeptaGnomon

open HeptaAngles

/-! ## Regions by sign conditions -/

/-- A sign condition on the coordinate `p · m`: kind 0 positive, kind 1 negative, any other kind zero. -/
def holds (a : ZV × ℕ) (p : ZV) : Bool :=
  match a.2 with
  | 0 => zpPos (zvDot p a.1)
  | 1 => zpPos (zpNeg (zvDot p a.1))
  | _ => decide (zvDot p a.1 = (0, 0))

/-- The region of the vectors that meet every condition of the list. -/
def reg (L : List (ZV × ℕ)) (p : ZV) : Bool := L.all (fun a => holds a p)

/-- The nodes of shell `n` of one tetrahedron. -/
def tnodes (O : List (ℕ × ℕ × ℕ)) (n : ℕ) (T : Tet) : List ZV := (comps n).flatMap (fun k => O.map (node T k))

lemma gnodes_eq (body : List Tet) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : gnodes body O n = body.flatMap (tnodes O n) := rfl

lemma mem_tnodes {O : List (ℕ × ℕ × ℕ)} {n : ℕ} {T : Tet} {p : ZV} (h : p ∈ tnodes O n T) :
    ∃ m1 m2 m3 : ℕ, p = lin T m1 m2 m3 := by
  simp only [tnodes, List.mem_flatMap, List.mem_map] at h
  obtain ⟨k, -, o, -, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

lemma lin_zero (T : Tet) : lin T 0 0 0 = zvZero := by
  simp [lin, zvZsmul, zpZsmul, zvAdd, zpAdd, zvZero]

/-- A condition no nonzero node of the tetrahedron `T` can meet: the three corners of `T` lie on the wrong side. -/
def dead (a : ZV × ℕ) (T : Tet) : Bool :=
  match a.2 with
  | 0 => !zpPos (zvDot T.1 a.1) && !zpPos (zvDot T.2.1 a.1) && !zpPos (zvDot T.2.2 a.1)
  | 1 => !zpPos (zpNeg (zvDot T.1 a.1)) && !zpPos (zpNeg (zvDot T.2.1 a.1)) && !zpPos (zpNeg (zvDot T.2.2 a.1))
  | _ => (zpPos (zvDot T.1 a.1) && zpPos (zvDot T.2.1 a.1) && zpPos (zvDot T.2.2 a.1)) ||
      (zpPos (zpNeg (zvDot T.1 a.1)) && zpPos (zpNeg (zvDot T.2.1 a.1)) && zpPos (zpNeg (zvDot T.2.2 a.1)))

/-- The tetrahedron `T` has no nonzero node in the region. -/
def skip (L : List (ZV × ℕ)) (T : Tet) : Bool := L.any (fun a => dead a T)

lemma dead_sound {a : ZV × ℕ} {T : Tet} (h : dead a T = true) (m1 m2 m3 : ℕ) (h0 : lin T m1 m2 m3 ≠ zvZero) :
    holds a (lin T m1 m2 m3) = false := by
  obtain ⟨m, i⟩ := a
  have e := ev_dot_lin T m1 m2 m3 m
  have c1 : (0 : ℝ) ≤ m1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ m2 := Nat.cast_nonneg _
  have c3 : (0 : ℝ) ≤ m3 := Nat.cast_nonneg _
  rw [Bool.eq_false_iff]
  intro hh
  match i, h, hh with
  | 0, h, hh =>
    simp only [dead, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, zpPos_iff, not_lt] at h
    simp only [holds, zpPos_iff] at hh
    nlinarith [mul_nonneg c1 (neg_nonneg.mpr h.1.1), mul_nonneg c2 (neg_nonneg.mpr h.1.2), mul_nonneg c3 (neg_nonneg.mpr h.2)]
  | 1, h, hh =>
    simp only [dead, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, zpPos_iff, ev_neg, not_lt] at h
    simp only [holds, zpPos_iff, ev_neg] at hh
    have g1 : 0 ≤ ev (zvDot T.1 m) := by linarith [h.1.1]
    have g2 : 0 ≤ ev (zvDot T.2.1 m) := by linarith [h.1.2]
    have g3 : 0 ≤ ev (zvDot T.2.2 m) := by linarith [h.2]
    nlinarith [mul_nonneg c1 g1, mul_nonneg c2 g2, mul_nonneg c3 g3]
  | (k + 2), h, hh =>
    simp only [dead, Bool.or_eq_true, Bool.and_eq_true, zpPos_iff, ev_neg] at h
    simp only [holds, decide_eq_true_eq] at hh
    rw [hh, ev_zero] at e
    have key : m1 = 0 ∧ m2 = 0 ∧ m3 = 0 := by
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · have t1 := mul_nonneg c1 h1.le
        have t2 := mul_nonneg c2 h2.le
        have t3 := mul_nonneg c3 h3.le
        have z1 : (m1 : ℝ) * ev (zvDot T.1 m) = 0 := by linarith
        have z2 : (m2 : ℝ) * ev (zvDot T.2.1 m) = 0 := by linarith
        have z3 : (m3 : ℝ) * ev (zvDot T.2.2 m) = 0 := by linarith
        refine ⟨?_, ?_, ?_⟩
        · exact_mod_cast (mul_eq_zero.mp z1).resolve_right h1.ne'
        · exact_mod_cast (mul_eq_zero.mp z2).resolve_right h2.ne'
        · exact_mod_cast (mul_eq_zero.mp z3).resolve_right h3.ne'
      · have t1 := mul_nonneg c1 (by linarith : (0 : ℝ) ≤ -ev (zvDot T.1 m))
        have t2 := mul_nonneg c2 (by linarith : (0 : ℝ) ≤ -ev (zvDot T.2.1 m))
        have t3 := mul_nonneg c3 (by linarith : (0 : ℝ) ≤ -ev (zvDot T.2.2 m))
        have z1 : (m1 : ℝ) * ev (zvDot T.1 m) = 0 := by linarith
        have z2 : (m2 : ℝ) * ev (zvDot T.2.1 m) = 0 := by linarith
        have z3 : (m3 : ℝ) * ev (zvDot T.2.2 m) = 0 := by linarith
        refine ⟨?_, ?_, ?_⟩
        · exact_mod_cast (mul_eq_zero.mp z1).resolve_right (fun q => by linarith)
        · exact_mod_cast (mul_eq_zero.mp z2).resolve_right (fun q => by linarith)
        · exact_mod_cast (mul_eq_zero.mp z3).resolve_right (fun q => by linarith)
    obtain ⟨rfl, rfl, rfl⟩ := key
    exact h0 (lin_zero T)

/-- The keys of the projected nodes in the region, taken tetrahedron by tetrahedron; tetrahedra with no node in the
region are left out. -/
def liveKeys (L : List (ZV × ℕ)) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : List (List ℕ) :=
  ((dodBody.map (projTet dodA)).filter (fun T => !skip L T)).flatMap (fun T => keysP ((tnodes O n T).filter (reg L)))

lemma flatMap_filter_nil {α β : Type} (q : α → Bool) (f : α → List β) :
    ∀ l : List α, (∀ a ∈ l, q a = false → f a = []) → (l.filter q).flatMap f = l.flatMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := flatMap_filter_nil q f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hq : q a = true
    · simp [hq, ih]
    · simp only [Bool.not_eq_true] at hq
      simp [hq, ih, h a (List.mem_cons_self) hq]

lemma liveKeys_eq (L : List (ZV × ℕ)) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    liveKeys L O n = keysP ((gnodes (dodBody.map (projTet dodA)) O n).filter (reg L)) := by
  unfold liveKeys
  rw [flatMap_filter_nil]
  · simp only [gnodes_eq, keysP, List.filter_flatMap, List.filterMap_flatMap]
  · intro T _ hT
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hT
    simp only [keysP, List.filterMap_eq_nil_iff, List.mem_filter]
    rintro p ⟨hp, hr⟩
    by_cases h0 : p = zvZero
    · simp [h0]
    · exfalso
      obtain ⟨m1, m2, m3, rfl⟩ := mem_tnodes hp
      simp only [skip, List.any_eq_true] at hT
      obtain ⟨a, ha, hd⟩ := hT
      have := dead_sound hd m1 m2 m3 h0
      simp only [reg, List.all_eq_true] at hr
      rw [hr a ha] at this
      exact Bool.noConfusion this

/-- The count of a region from a kernel check on the keys of its live tetrahedra. -/
theorem region_of_live (L : List (ZV × ℕ)) (O : List (ℕ × ℕ × ℕ)) (n k : ℕ)
    (h : countCheck (liveKeys L O n) k = true) : regionCount (reg L) O n = k :=
  region_of_check (reg L) O n k (by rw [← liveKeys_eq]; exact h)

/-! ## The cone and the walls as regions -/

lemma zvDot_sub (p a b : ZV) : zvDot p (zvSub a b) = zpSub (zvDot p a) (zvDot p b) := by
  simp only [zvDot, zvSub, zpSub, zpAdd, zpMul]; ext <;> simp <;> ring

/-- `gm0 - gm1`. -/
def gmd : ZV := ((0, 0), (0, 6), (0, 0))
lemma gmd_eq : gmd = zvSub gm0 gm1 := by decide

lemma inCone_eq : inCone = reg [(gm1, 0), (gmd, 0)] := by
  funext p; simp only [inCone, reg, List.all_cons, List.all_nil, Bool.and_true, holds, zpLt, gmd_eq, zvDot_sub]
lemma inWall0_eq : inWall0 = reg [(gm1, 2), (gm0, 0)] := by
  funext p; simp only [inWall0, reg, List.all_cons, List.all_nil, Bool.and_true, holds]
lemma inWall1_eq : inWall1 = reg [(gmd, 2), (gm0, 0)] := by
  funext p; simp only [inWall1, reg, List.all_cons, List.all_nil, Bool.and_true, holds, gmd_eq, zvDot_sub]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h; rw [h]; simp [zpSub]
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [zpSub] at h1 h2
    exact Prod.ext (by omega) (by omega)

/-- One cone, from a kernel check on its live tetrahedra. -/
theorem cone_of_live (O : List (ℕ × ℕ × ℕ)) (n k : ℕ)
    (h : countCheck (liveKeys [(gm1, 0), (gmd, 0)] O n) k = true) : coneCount O n = k := by
  unfold coneCount; rw [inCone_eq]; exact region_of_live _ _ _ _ h

/-- One wall of the first kind, from a kernel check on its live tetrahedra. -/
theorem wall0_of_live (O : List (ℕ × ℕ × ℕ)) (n k : ℕ)
    (h : countCheck (liveKeys [(gm1, 2), (gm0, 0)] O n) k = true) : wall0Count O n = k := by
  unfold wall0Count; rw [inWall0_eq]; exact region_of_live _ _ _ _ h

/-- One wall of the second kind, from a kernel check on its live tetrahedra. -/
theorem wall1_of_live (O : List (ℕ × ℕ × ℕ)) (n k : ℕ)
    (h : countCheck (liveKeys [(gmd, 2), (gm0, 0)] O n) k = true) : wall1Count O n = k := by
  unfold wall1Count; rw [inWall1_eq]; exact region_of_live _ _ _ _ h

end HeptaGnomon
