module

public import HeptaGnomon.Split

@[expose] public section

/-!
# The gnomon of the dodecahedron angle count

The axis `O A` of the dodecahedron term is a 3-fold axis, `A = (φ, 0, 1/φ)`. Twelve symmetries of the dodecahedron keep the
axis line; on the plane perpendicular to the axis they act as the twelve symmetries of a regular hexagon. Two of them
generate the rest:

* `rotG = I - [A]× - A Aᵀ`: minus twice the turn by 120° about the axis; in the plane, twice a turn by 60°;
* `refS`: the mirror `y ↦ -y`, which keeps `A`.

The frame: `e0 = (1, φ, -1 - φ)` and `e1 = (1, -φ, -1 - φ)` are perpendicular to `A`, at 60°, of one length, and
`m0 = 2 e0 - e1`, `m1 = 2 e1 - e0`, so that `p = x e0 + y e1` has `p · m0`, `p · m1` proportional to `x`, `y`.
`rotG` acts as `(x, y) ↦ 2 (-y, x + y)` (`rot_m0`, `rot_m1`), `refS` as `(x, y) ↦ (y, x)` (`ref_m0`, `ref_m1`).

The circle of directions is thereby cut into 12 open **cones** of 30°, 6 **walls** of the first kind (the rays at
`0°, 60°, …`: `y = 0 < x` and its images) and 6 walls of the second kind (the rays at `30°, 90°, …`: `x = y > 0` and its
images); the nodes on the axis (the **centre**) have no direction and are left out, as in `angleCount`. Each direction lies
in exactly one of the 24 parts, so nothing is counted twice, and

`angleCount A T = 12 × (directions in one cone) + 6 × (directions on one wall of the first kind)
  + 6 × (directions on one wall of the second kind)` (`gnomon_split`)

for the node set of every shell `n` (both readings): the body pieces are mapped to body pieces by `rotG` and `refS`
(`body_rot`, `body_ref`, by the kernel), hence the nodes to nodes (`inv_gnodes`, every `n`).

With Claude (Anthropic).
-/

namespace HeptaGnomon

open HeptaAngles

set_option synthInstance.maxHeartbeats 400000

/-- The axis of the dodecahedron term, `(φ, 0, 1/φ)`. -/
def dodA : ZV := ((0, 1), (0, 0), (-1, 1))

lemma dodA_eq : dodecahedron.axis = dodA := rfl

def gm0 : ZV := ((1, 0), (0, 3), (-1, -1))
def gm1 : ZV := ((1, 0), (0, -3), (-1, -1))

/-- A matrix (three rows) applied to a vector. -/
def app (M : ZV × ZV × ZV) (v : ZV) : ZV := (zvDot M.1 v, zvDot M.2.1 v, zvDot M.2.2 v)

/-- `I - [A]× - A Aᵀ`. -/
def rotG : ZV × ZV × ZV :=
  (((0, -1), (-1, 1), (-1, 0)), ((1, -1), (1, 0), (0, 1)), ((-1, 0), (0, -1), (-1, 1)))

/-- The mirror `y ↦ -y`. -/
def refS : ZV × ZV × ZV :=
  (((1, 0), (0, 0), (0, 0)), ((0, 0), (-1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)))

/-! ## The two symmetries -/

lemma zpPos_zsmul {d : ℤ} (hd : 0 < d) (z : ZP) : zpPos (zpZsmul d z) = true ↔ zpPos z = true := by
  rw [zpPos_iff, zpPos_iff, ev_zsmul]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact mul_pos_iff_of_pos_left this

/-- A symmetry from exact identities: cross products and dot products are kept up to a factor. -/
def mkSym (A : ZV) (G : ZV → ZV) (hproj : ∀ X, proj A (G X) = G (proj A X)) (hz : ∀ p, G p = zvZero → p = zvZero)
    (h0 : G zvZero = zvZero) (e : ℤ) (he : e ≠ 0) (hc : ∀ p q, zvCross (G p) (G q) = zvZsmul e (G (zvCross p q)))
    (d : ℤ) (hd : 0 < d) (hdot : ∀ p q, zvDot (G p) (G q) = zpZsmul d (zvDot p q)) : Sym A where
  G := G
  hproj := hproj
  hz := hz
  hdir := by
    intro p q
    unfold sameDir
    rw [hc, hdot, zpPos_zsmul hd]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hz _ (zsmul_eq_zero he h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h0, zsmul_zero], h2⟩

/-- The turn: `rotG`. -/
def symRot : Sym dodA :=
  mkSym dodA (app rotG)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
      simp only [proj, app, rotG, dodA, zvDot, zvSub, zvSmul, zpAdd, zpMul, zpSub, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ h
      simp only [app, rotG, zvDot, zpAdd, zpMul, zvZero, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega)
    (by decide)
    (-2) (by norm_num)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      simp only [app, rotG, zvCross, zvDot, zvZsmul, zpZsmul, zpAdd, zpMul, zpSub, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩)
    4 (by norm_num)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      simp only [app, rotG, zvDot, zpZsmul, zpAdd, zpMul, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩)

/-- The mirror: `refS`. -/
def symRef : Sym dodA :=
  mkSym dodA (app refS)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
      simp only [proj, app, refS, dodA, zvDot, zvSub, zvSmul, zpAdd, zpMul, zpSub, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ h
      simp only [app, refS, zvDot, zpAdd, zpMul, zvZero, Prod.mk.injEq] at h ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega)
    (by decide)
    (-1) (by norm_num)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      simp only [app, refS, zvCross, zvDot, zvZsmul, zpZsmul, zpAdd, zpMul, zpSub, Prod.mk.injEq]
      refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩)
    1 (by norm_num)
    (by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      simp only [app, refS, zvDot, zpZsmul, zpAdd, zpMul, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩)

/-! ## The frame -/

/-- The turn reverses the axis (twice), the mirror keeps it, and the frame is perpendicular to it. -/
theorem frame_facts : app rotG dodA = zvZsmul (-2) dodA ∧ app refS dodA = dodA ∧ zvDot gm0 dodA = (0, 0) ∧
    zvDot gm1 dodA = (0, 0) := by
  decide +kernel

/-- A vector perpendicular to the axis with both coordinates zero is zero. -/
lemma frame_ok (p : ZV) (hp : p ≠ zvZero) (hA : zvDot p dodA = (0, 0)) : ¬ (co gm0 p = 0 ∧ co gm1 p = 0) := by
  rintro ⟨h0, h1⟩
  rw [co, ev_eq_zero_iff] at h0 h1
  apply hp
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := p
  simp only [dodA, gm0, gm1, zvDot, zpAdd, zpMul, zvZero, Prod.mk.injEq] at hA h0 h1 ⊢
  obtain ⟨h2, h3⟩ := hA
  obtain ⟨h4, h5⟩ := h0
  obtain ⟨h6, h7⟩ := h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma rot_m0 (p : ZV) : zvDot (app rotG p) gm0 = zpZsmul (-2) (zvDot p gm1) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := p
  simp only [app, rotG, gm0, gm1, zvDot, zpZsmul, zpAdd, zpMul, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

lemma rot_m1 (p : ZV) : zvDot (app rotG p) gm1 = zpZsmul 2 (zpAdd (zvDot p gm0) (zvDot p gm1)) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := p
  simp only [app, rotG, gm0, gm1, zvDot, zpZsmul, zpAdd, zpMul, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

lemma ref_m0 (p : ZV) : zvDot (app refS p) gm0 = zvDot p gm1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := p
  simp only [app, refS, gm0, gm1, zvDot, zpAdd, zpMul, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

lemma ref_m1 (p : ZV) : zvDot (app refS p) gm1 = zvDot p gm0 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := p
  simp only [app, refS, gm0, gm1, zvDot, zpAdd, zpMul, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

lemma rot_co : ∃ c : ℝ, 0 < c ∧ ∀ p, co gm0 (symRot.G p) = c * (-(co gm1 p)) ∧
    co gm1 (symRot.G p) = c * (co gm0 p + co gm1 p) := by
  refine ⟨2, by norm_num, fun p => ⟨?_, ?_⟩⟩
  · show ev (zvDot (app rotG p) gm0) = _
    rw [rot_m0, ev_zsmul, co]; push_cast; ring
  · show ev (zvDot (app rotG p) gm1) = _
    rw [rot_m1, ev_zsmul, ev_add, co, co]; push_cast; ring

lemma ref_co : ∃ c : ℝ, 0 < c ∧ ∀ p, co gm0 (symRef.G p) = c * co gm1 p ∧ co gm1 (symRef.G p) = c * co gm0 p := by
  refine ⟨1, by norm_num, fun p => ⟨?_, ?_⟩⟩
  · show ev (zvDot (app refS p) gm0) = _
    rw [ref_m0, co, one_mul]
  · show ev (zvDot (app refS p) gm1) = _
    rw [ref_m1, co, one_mul]

/-! ## The nodes of a shell are kept by the two symmetries -/

/-- The nodes of shell `n` with the corner offsets `O` (`nodes`: `offs`; `outerNodes`: `offsOut`). -/
def gnodes (body : List Tet) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : List ZV :=
  body.flatMap (fun T => (comps n).flatMap (fun k => O.map (node T k)))

lemma gnodes_offs (body : List Tet) (n : ℕ) : nodes body n = gnodes body offs n := rfl
lemma gnodes_offsOut (body : List Tet) (n : ℕ) : outerNodes body n = gnodes body offsOut n := rfl

lemma mem_gnodes (body : List Tet) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) (X : ZV) :
    X ∈ gnodes body O n ↔ ∃ T ∈ body, ∃ k ∈ comps n, ∃ o ∈ O, node T k o = X := by
  simp [gnodes, List.mem_flatMap]

def mapT (M : ZV × ZV × ZV) (T : Tet) : Tet := (app M T.1, app M T.2.1, app M T.2.2)
def smulT (s : ℤ) (T : Tet) : Tet := (zvZsmul s T.1, zvZsmul s T.2.1, zvZsmul s T.2.2)
def swapT (T : Tet) : Tet := (T.1, T.2.2, T.2.1)

/-- `M` maps every body piece to `s ×` a body piece, up to the order of its two edge corners. -/
def bodyOK (M : ZV × ZV × ZV) (s : ℤ) : Bool :=
  dodBody.all (fun T => dodBody.any (fun T' => decide (mapT M T = smulT s T') || decide (mapT M T = smulT s (swapT T'))))

theorem body_rot : bodyOK rotG 2 = true := by decide +kernel
theorem body_ref : bodyOK refS 1 = true := by decide +kernel

lemma app_lin (M : ZV × ZV × ZV) (T : Tet) (m1 m2 m3 : ℕ) : app M (lin T m1 m2 m3) = lin (mapT M T) m1 m2 m3 := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩, ⟨⟨g1, g2⟩, ⟨h1, h2⟩, ⟨i1, i2⟩⟩⟩ := T
  obtain ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩⟩, ⟨⟨s1, s2⟩, ⟨t1, t2⟩, ⟨u1, u2⟩⟩, ⟨⟨v1, v2⟩, ⟨w1, w2⟩, ⟨x1, x2⟩⟩⟩ := M
  simp only [app, mapT, lin, zvDot, zvAdd, zvZsmul, zpMul, zpAdd, zpZsmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma lin_smulT (s : ℤ) (T : Tet) (m1 m2 m3 : ℕ) : lin (smulT s T) m1 m2 m3 = zvZsmul s (lin T m1 m2 m3) := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩, ⟨⟨g1, g2⟩, ⟨h1, h2⟩, ⟨i1, i2⟩⟩⟩ := T
  simp only [smulT, lin, zvAdd, zvZsmul, zpAdd, zpZsmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma lin_swapT (T : Tet) (m1 m2 m3 : ℕ) : lin (swapT T) m1 m2 m3 = lin T m1 m3 m2 := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩, ⟨⟨g1, g2⟩, ⟨h1, h2⟩, ⟨i1, i2⟩⟩⟩ := T
  simp only [swapT, lin, zvAdd, zvZsmul, zpAdd, zpZsmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- The offsets are kept when the two edge corners change places. -/
def SwapOK (O : List (ℕ × ℕ × ℕ)) : Prop := ∀ o ∈ O, (o.1, o.2.2, o.2.1) ∈ O

lemma swapOK_offs : SwapOK offs := by unfold SwapOK; decide
lemma swapOK_offsOut : SwapOK offsOut := by unfold SwapOK; decide

theorem inv_gnodes (M : ZV × ZV × ZV) (s : ℤ) (hs : 0 < s) (hb : bodyOK M s = true) (O : List (ℕ × ℕ × ℕ))
    (hO : SwapOK O) (n : ℕ) : Inv (gnodes dodBody O n).toFinset (app M) := by
  intro X hX
  rw [List.mem_toFinset, mem_gnodes] at hX
  obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := hX
  simp only [bodyOK, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨T', hT', h⟩ := hb T hT
  rcases h with h | h
  · refine ⟨node T' k o, ?_, s, hs, ?_⟩
    · rw [List.mem_toFinset, mem_gnodes]; exact ⟨T', hT', k, hk, o, ho, rfl⟩
    · simp only [node]; rw [app_lin, h, lin_smulT]
  · refine ⟨node T' (k.1, k.2.2, k.2.1) (o.1, o.2.2, o.2.1), ?_, s, hs, ?_⟩
    · rw [List.mem_toFinset, mem_gnodes]
      refine ⟨T', hT', _, ?_, _, hO o ho, rfl⟩
      rw [mem_comps] at hk ⊢
      simp only; omega
    · simp only [node]; rw [app_lin, h, lin_smulT, lin_swapT]

/-! ## Cones and walls, exactly -/

/-- The cone `0 < y < x`. -/
def inCone (p : ZV) : Bool := zpPos (zvDot p gm1) && zpLt (zvDot p gm1) (zvDot p gm0)
/-- The wall of the first kind, `y = 0 < x`. -/
def inWall0 (p : ZV) : Bool := decide (zvDot p gm1 = (0, 0)) && zpPos (zvDot p gm0)
/-- The wall of the second kind, `x = y > 0`. -/
def inWall1 (p : ZV) : Bool := decide (zvDot p gm1 = zvDot p gm0) && zpPos (zvDot p gm0)

lemma inCone_iff (p : ZV) : inCone p = true ↔ (0 < co gm1 p ∧ co gm1 p < co gm0 p) := by
  simp only [inCone, Bool.and_eq_true, zpPos_iff, zpLt_iff, co]

lemma inWall0_iff (p : ZV) : inWall0 p = true ↔ (co gm1 p = 0 ∧ 0 < co gm0 p) := by
  simp only [inWall0, Bool.and_eq_true, decide_eq_true_eq, zpPos_iff, co, ev_eq_zero_iff]

lemma inWall1_iff (p : ZV) : inWall1 p = true ↔ (co gm1 p = co gm0 p ∧ 0 < co gm0 p) := by
  simp only [inWall1, Bool.and_eq_true, decide_eq_true_eq, zpPos_iff, co, ev_injective.eq_iff]

/-- The number of distinct angles of the nodes of shell `n` (offsets `O`) whose direction lies in the region `b`. -/
def regionCount (b : ZV → Bool) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ :=
  angleCount dodA ((gnodes dodBody O n).filter (fun X => b (proj dodA X))).toFinset

/-- One cone. -/
def coneCount (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ := regionCount inCone O n
/-- One wall of the first kind. -/
def wall0Count (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ := regionCount inWall0 O n
/-- One wall of the second kind. -/
def wall1Count (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : ℕ := regionCount inWall1 O n

/-- **The gnomon split**: for every shell `n`, the angle count of the whole shell is
`12 × one cone + 6 × one wall of the first kind + 6 × one wall of the second kind`. -/
theorem gnomon_split (O : List (ℕ × ℕ × ℕ)) (hO : SwapOK O) (n : ℕ) :
    angleCount dodA (gnodes dodBody O n).toFinset = 12 * coneCount O n + 6 * wall0Count O n + 6 * wall1Count O n := by
  have h6 := six_fold (m0 := gm0) (m1 := gm1) symRot (inv_gnodes rotG 2 (by norm_num) body_rot O hO n) frame_ok rot_co
  have h2 := mirror_fold (m0 := gm0) (m1 := gm1) symRef (inv_gnodes refS 1 (by norm_num) body_ref O hO n) ref_co
  rw [angleCount_eq_dirs, h6, h2]
  unfold coneCount wall0Count wall1Count regionCount
  rw [angleCount_eq_dirs, angleCount_eq_dirs, angleCount_eq_dirs, List.toFinset_filter, List.toFinset_filter,
    List.toFinset_filter]
  simp only [inCone_iff, inWall0_iff, inWall1_iff]
  ring

/-! ## The readings, and the kernel check of a region -/

/-- Reading R1 of the dodecahedron term, every shell. -/
theorem dod_R1_gnomon (n : ℕ) :
    a1 dodecahedron n = 12 * coneCount offs n + 6 * wall0Count offs n + 6 * wall1Count offs n :=
  gnomon_split offs swapOK_offs n

/-- Reading R2 of the dodecahedron term, every shell `n ≥ 1`. -/
theorem dod_R2_gnomon {n : ℕ} (hn : 1 ≤ n) :
    a2 dodecahedron n = 12 * coneCount offsOut n + 6 * wall0Count offsOut n + 6 * wall1Count offsOut n := by
  rw [R2_rule_dod hn]
  exact gnomon_split offsOut swapOK_offsOut n

lemma map_proj_gnodes (A : ZV) (body : List Tet) (O : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    (gnodes body O n).map (proj A) = gnodes (body.map (projTet A)) O n := by
  simp only [gnodes, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1; funext T; congr 1; funext k; congr 1; funext o
  simp only [Function.comp, node, proj_lin]

/-- The region count from a kernel check on the projected nodes. -/
theorem region_of_check (b : ZV → Bool) (O : List (ℕ × ℕ × ℕ)) (n k : ℕ)
    (h : countCheck (keysP ((gnodes (dodBody.map (projTet dodA)) O n).filter b)) k = true) : regionCount b O n = k := by
  unfold regionCount
  apply angleCount_of_check
  have e : (fun X => b (proj dodA X)) = b ∘ proj dodA := rfl
  rw [keysOf, e, ← List.filter_map, map_proj_gnodes]
  exact h

end HeptaGnomon
