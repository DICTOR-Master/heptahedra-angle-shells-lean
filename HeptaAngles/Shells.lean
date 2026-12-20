module

public import HeptaAngles.Key
public import HeptaAngles.Count

@[expose] public section

/-!
# The DICTO Heptahedra shells and the angle count

**Body** (paper #126): one cut piece per tetrahedron `T = (O, T1, T2, T3)`, `O` the centre of the solid. For the
icosahedron, octahedron and tetrahedron, `T1 T2 T3` is a face (three corners pairwise at edge length: `triBody`); for the cube
and dodecahedron, `T1` is the face centre and `T2 T3` an edge of that face (`polyBody`; a face is the set of corners on the
plane `x · c = h` of a face normal `c`, and every corner is scaled by the number `k` of corners of the face, so that the face
centre `(1/k) Σ` becomes the integer point `Σ`; a common scale changes no direction).

**Nodes**: a cut piece has the 10 corners `O` and `(2/3)Tx + (1/3)Ty` (`x = 1, 2, 3`; `y ∈ {0, 1, 2, 3}`, `y ≠ x`,
`T0 = O`). Shell `n` = the pieces moved by `t = (2/3)(a T1 + b T2 + c T3)`, `a + b + c = n`. Its nodes are the corners of its
pieces; with the common factor 3 they are `(2a + o1) T1 + (2b + o2) T2 + (2c + o3) T3`, `o` in `offs` (`nodes`).

**Angles**: the axis is the line through `O` and the corner `A`. `proj A X = (A·A) X - (X·A) A` is the projection of `X`
on the plane perpendicular to the axis (times `A·A > 0`). Nodes with `proj A X = 0` lie on the axis and are left out. Two
nodes have the same angle round the axis when their projections have the same direction (`sameDir`: cross product zero, dot
product positive, exactly). `angleCount A S` = the number of distinct angles in `S` (the number of classes).

Readings: `a1 s n` = all nodes of shell `n` (R1); `a2 s n` = the nodes of shell `n` that are not nodes of any earlier shell
(R2).

With Claude (Anthropic).
-/

namespace HeptaAngles

/-! ## Angles -/

/-- The projection of `X` on the plane perpendicular to `A`, times `A · A`. -/
def proj (A X : ZV) : ZV := zvSub (zvSmul (zvDot A A) X) (zvSmul (zvDot X A) A)

/-- The number of distinct angles round the axis `O A` of the nodes in `S` not on the axis. -/
def angleCount (A : ZV) (S : Finset ZV) : ℕ :=
  classCount (S.filter (fun X => proj A X ≠ zvZero)) (fun X Y => sameDir (proj A X) (proj A Y))

/-- The keys of the nonzero vectors of a list. -/
def keysP (P : List ZV) : List (List ℕ) :=
  P.filterMap (fun p => if p = zvZero then none else some (dirKey p))

/-- The keys of the nodes of a list, off the axis. -/
def keysOf (A : ZV) (L : List ZV) : List (List ℕ) := keysP (L.map (proj A))

theorem angleCount_eq_keys (A : ZV) (L : List ZV) : angleCount A L.toFinset = (keysOf A L).toFinset.card := by
  unfold angleCount
  rw [classCount_eq_card_image _ _ (fun X => dirKey (proj A X))]
  · congr 1
    ext x
    simp only [keysOf, keysP, List.filterMap_map, Finset.mem_image, Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, Function.comp]
    constructor
    · rintro ⟨X, ⟨hX, h0⟩, rfl⟩; exact ⟨X, hX, by simp [h0]⟩
    · rintro ⟨X, hX, h⟩
      by_cases h0 : proj A X = zvZero
      · simp [h0] at h
      · simp only [h0, if_false, Option.some.injEq] at h; exact ⟨X, ⟨hX, h0⟩, h⟩
  · intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact dirKey_eq_iff hx.2 hy.2

lemma keysP_length (P : List ZV) : ∀ l ∈ keysP P, l.length = 10 := by
  intro l hl
  simp only [keysP, List.mem_filterMap] at hl
  obtain ⟨p, -, hp⟩ := hl
  split at hp
  · simp at hp
  · simp only [Option.some.injEq] at hp; rw [← hp]; exact dirKey_length p

theorem angleCount_of_check (A : ZV) (L : List ZV) (k : ℕ) (h : countCheck (keysOf A L) k = true) :
    angleCount A L.toFinset = k := by
  rw [angleCount_eq_keys]; exact card_of_countCheck _ _ (keysP_length _) h

/-! ## Body pieces by rule -/

/-- A tetrahedron `(T1, T2, T3)` with apex `O`. -/
abbrev Tet := ZV × ZV × ZV

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

def triples {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: l => (pairs l).map (fun p => (a, p.1, p.2)) ++ triples l

def dist2 (u v : ZV) : ZP := zvDot (zvSub u v) (zvSub u v)

/-- Triangle faces: three corners pairwise at squared edge length `e2`. -/
def triBody (V : List ZV) (e2 : ZP) : List Tet :=
  (triples V).filter (fun t => dist2 t.1 t.2.1 = e2 ∧ dist2 t.1 t.2.2 = e2 ∧ dist2 t.2.1 t.2.2 = e2)

/-- Polygon faces: for each face normal `c`, the face `F` = corners with `x · c = h`; pieces `(Σ F, k p, k q)` for the
edges `p q` of `F` (squared length `e2`), `k = |F|`. -/
def polyBody (V : List ZV) (e2 : ZP) (normals : List ZV) (h : ZP) : List Tet :=
  normals.flatMap (fun c =>
    let F := V.filter (fun v => zvDot v c = h)
    let k : ℤ := F.length
    let S := F.foldr zvAdd zvZero
    ((pairs F).filter (fun pq => dist2 pq.1 pq.2 = e2)).map (fun pq => (S, zvZsmul k pq.1, zvZsmul k pq.2)))

/-! ## Shells and nodes -/

/-- `(a, b, c)` with `a + b + c = n`. -/
def comps (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n + 1)).flatMap (fun a => (List.range (n + 1 - a)).map (fun b => (a, b, n - a - b)))

/-- The corner offsets: `3 × corner = o1 T1 + o2 T2 + o3 T3`; `(0,0,0)` is the centre corner `O`, then
`2 Tx + Ty` for `x = 1, 2, 3`, `y ∈ {0, 1, 2, 3} \ {x}`. -/
def offsOut : List (ℕ × ℕ × ℕ) :=
  [(2, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2), (0, 0, 2)]

def offs : List (ℕ × ℕ × ℕ) := (0, 0, 0) :: offsOut

def lin (T : Tet) (m1 m2 m3 : ℕ) : ZV :=
  zvAdd (zvAdd (zvZsmul m1 T.1) (zvZsmul m2 T.2.1)) (zvZsmul m3 T.2.2)

/-- 3 × the corner `o` of the piece of `T` moved by `(2/3)(a T1 + b T2 + c T3)`. -/
def node (T : Tet) (k o : ℕ × ℕ × ℕ) : ZV := lin T (2 * k.1 + o.1) (2 * k.2.1 + o.2.1) (2 * k.2.2 + o.2.2)

/-- The nodes of shell `n` (3 × the corners of its pieces). -/
def nodes (body : List Tet) (n : ℕ) : List ZV :=
  body.flatMap (fun T => (comps n).flatMap (fun k => offs.map (node T k)))

/-- The nodes of all shells before `n`. -/
def older (body : List Tet) (n : ℕ) : List ZV := (List.range n).flatMap (nodes body)

/-- The corners of the shell-`n` pieces other than their centre corners. -/
def outerNodes (body : List Tet) (n : ℕ) : List ZV :=
  body.flatMap (fun T => (comps n).flatMap (fun k => offsOut.map (node T k)))

structure Solid where
  body : List Tet
  axis : ZV
  /-- face normals and the value of `corner · normal` on the face (for the R2 certificate) -/
  normals : List ZV
  unit : ZP

/-- Reading R1: the number of distinct angles of all nodes of shell `n`. -/
def a1 (s : Solid) (n : ℕ) : ℕ := angleCount s.axis (nodes s.body n).toFinset

/-- Reading R2: the number of distinct angles of the nodes of shell `n` that are no node of an earlier shell. -/
def a2 (s : Solid) (n : ℕ) : ℕ := angleCount s.axis ((nodes s.body n).toFinset \ (older s.body n).toFinset)

/-! ## R2 = the outer corners -/

lemma mem_comps (n : ℕ) (k : ℕ × ℕ × ℕ) : k ∈ comps n ↔ k.1 + k.2.1 + k.2.2 = n := by
  obtain ⟨a, b, c⟩ := k
  simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, rfl, rfl, rfl⟩; omega
  · intro h; exact ⟨a, by omega, b, by omega, rfl, rfl, by omega⟩

lemma mem_nodes (body : List Tet) (n : ℕ) (X : ZV) :
    X ∈ nodes body n ↔ ∃ T ∈ body, ∃ k ∈ comps n, ∃ o ∈ offs, node T k o = X := by
  simp [nodes, List.mem_flatMap]

lemma mem_outerNodes (body : List Tet) (n : ℕ) (X : ZV) :
    X ∈ outerNodes body n ↔ ∃ T ∈ body, ∃ k ∈ comps n, ∃ o ∈ offsOut, node T k o = X := by
  simp [outerNodes, List.mem_flatMap]

lemma mem_older (body : List Tet) (n : ℕ) (X : ZV) : X ∈ older body n ↔ ∃ m < n, X ∈ nodes body m := by
  simp [older, List.mem_flatMap]

/-- A centre corner of shell `n ≥ 1` is a corner of shell `n - 1`. -/
lemma centre_mem_older (body : List Tet) {n : ℕ} (hn : 1 ≤ n) {T : Tet} (hT : T ∈ body) {k : ℕ × ℕ × ℕ}
    (hk : k ∈ comps n) : node T k (0, 0, 0) ∈ older body n := by
  rw [mem_older]
  refine ⟨n - 1, by omega, ?_⟩
  rw [mem_nodes]
  rw [mem_comps] at hk
  obtain ⟨a, b, c⟩ := k
  simp only at hk
  refine ⟨T, hT, ?_⟩
  by_cases ha : 1 ≤ a
  · refine ⟨(a - 1, b, c), by rw [mem_comps]; simp only; omega, (2, 0, 0), by simp [offs, offsOut], ?_⟩
    simp only [node]; congr 1; omega
  by_cases hb : 1 ≤ b
  · refine ⟨(a, b - 1, c), by rw [mem_comps]; simp only; omega, (0, 2, 0), by simp [offs, offsOut], ?_⟩
    simp only [node]; congr 1; omega
  · refine ⟨(a, b, c - 1), by rw [mem_comps]; simp only; omega, (0, 0, 2), by simp [offs, offsOut], ?_⟩
    simp only [node]; congr 1; omega

/-- The face certificate (once per solid): `unit > 0`; every corner `T_i` of every body tetrahedron has `T_i · c ≤ unit`
for every face normal `c`, with equality for all three corners for some `c` (the face of `T`). -/
def faceOK (s : Solid) : Bool :=
  zpPos s.unit && s.body.all (fun T =>
    s.normals.all (fun c => zpLe (zvDot T.1 c) s.unit && zpLe (zvDot T.2.1 c) s.unit && zpLe (zvDot T.2.2 c) s.unit)
    && s.normals.any (fun c => decide (zvDot T.1 c = s.unit) && decide (zvDot T.2.1 c = s.unit)
      && decide (zvDot T.2.2 c = s.unit)))

lemma ev_dot_lin (T : Tet) (m1 m2 m3 : ℕ) (c : ZV) :
    ev (zvDot (lin T m1 m2 m3) c) = m1 * ev (zvDot T.1 c) + m2 * ev (zvDot T.2.1 c) + m3 * ev (zvDot T.2.2 c) := by
  simp only [lin, zvDot, zvAdd, zvZsmul, ev_add, ev_mul, ev_zsmul]
  push_cast; ring

lemma offs_sum {o : ℕ × ℕ × ℕ} (ho : o ∈ offs) : o.1 + o.2.1 + o.2.2 ≤ 3 := by
  simp only [offs, offsOut, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma offsOut_sum {o : ℕ × ℕ × ℕ} (ho : o ∈ offsOut) : 2 ≤ o.1 + o.2.1 + o.2.2 := by
  simp only [offsOut, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- No outer corner of shell `n` is a node of an earlier shell (every `n`): on the face plane of its own piece it reaches
level `2n + 2`, while every node of a shell `m < n` stays at level at most `2m + 3 ≤ 2n + 1` on every face plane. -/
lemma outer_not_older (s : Solid) (h : faceOK s = true) (n : ℕ) (X : ZV) (hX : X ∈ outerNodes s.body n) :
    X ∉ older s.body n := by
  intro hY
  simp only [faceOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hu, hb⟩ := h
  have hu' := ev_pos hu
  obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := (mem_outerNodes _ _ _).mp hX
  obtain ⟨m, hm, hY⟩ := (mem_older _ _ _).mp hY
  obtain ⟨T', hT', k', hk', o', ho', hXY⟩ := (mem_nodes _ _ _).mp hY
  obtain ⟨c, hc, ⟨e1, e2⟩, e3⟩ := (hb T hT).2
  have hle := (hb T' hT').1 c hc
  simp only [Bool.and_eq_true, zpLe_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3⟩ := hle
  rw [mem_comps] at hk hk'
  have s1 := offsOut_sum ho
  have s2 := offs_sum ho'
  have hx := ev_dot_lin T (2 * k.1 + o.1) (2 * k.2.1 + o.2.1) (2 * k.2.2 + o.2.2) c
  have hy := ev_dot_lin T' (2 * k'.1 + o'.1) (2 * k'.2.1 + o'.2.1) (2 * k'.2.2 + o'.2.2) c
  unfold node at hXY
  rw [hXY] at hy
  unfold node at hx
  rw [hx, e1, e2, e3] at hy
  set M1 : ℝ := ((2 * k'.1 + o'.1 : ℕ) : ℝ)
  set M2 : ℝ := ((2 * k'.2.1 + o'.2.1 : ℕ) : ℝ)
  set M3 : ℝ := ((2 * k'.2.2 + o'.2.2 : ℕ) : ℝ)
  have h1 := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ M1)
  have h2 := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ M2)
  have h3 := mul_le_mul_of_nonneg_left l3 (by positivity : (0 : ℝ) ≤ M3)
  have hlev : (2 * k'.1 + o'.1) + (2 * k'.2.1 + o'.2.1) + (2 * k'.2.2 + o'.2.2) + 1 ≤
      (2 * k.1 + o.1) + (2 * k.2.1 + o.2.1) + (2 * k.2.2 + o.2.2) := by omega
  have hlev' : M1 + M2 + M3 + 1 ≤ ((2 * k.1 + o.1 : ℕ) : ℝ) + ((2 * k.2.1 + o.2.1 : ℕ) : ℝ) +
      ((2 * k.2.2 + o.2.2 : ℕ) : ℝ) := by
    simp only [M1, M2, M3]; exact_mod_cast hlev
  nlinarith

theorem a2_eq (s : Solid) (h : faceOK s = true) {n : ℕ} (hn : 1 ≤ n) :
    a2 s n = angleCount s.axis (outerNodes s.body n).toFinset := by
  unfold a2
  congr 1
  ext X
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := (mem_nodes _ _ _).mp h1
    rw [mem_outerNodes]
    refine ⟨T, hT, k, hk, o, ?_, rfl⟩
    rw [offs, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact absurd (centre_mem_older s.body hn hT hk) h2
    · exact ho
  · intro hX
    refine ⟨?_, outer_not_older s h n X hX⟩
    obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := (mem_outerNodes _ _ _).mp hX
    exact (mem_nodes _ _ _).mpr ⟨T, hT, k, hk, o, List.mem_cons_of_mem _ ho, rfl⟩

theorem a2_zero (s : Solid) : a2 s 0 = a1 s 0 := by
  simp [a2, a1, older]

/-! ## Projected generation (the same lists, computed with fewer operations) -/

def projTet (A : ZV) (T : Tet) : Tet := (proj A T.1, proj A T.2.1, proj A T.2.2)

lemma proj_lin (A : ZV) (T : Tet) (m1 m2 m3 : ℕ) : proj A (lin T m1 m2 m3) = lin (projTet A T) m1 m2 m3 := by
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩, ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩, ⟨⟨g1, g2⟩, ⟨h1, h2⟩, ⟨i1, i2⟩⟩⟩ := T
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, ⟨z1, z2⟩⟩ := A
  simp only [proj, projTet, lin, zvSub, zvSmul, zvDot, zvAdd, zvZsmul, zpSub, zpMul, zpAdd, zpZsmul, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

lemma map_proj_nodes (A : ZV) (body : List Tet) (n : ℕ) :
    (nodes body n).map (proj A) = nodes (body.map (projTet A)) n := by
  simp only [nodes, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1; funext T; congr 1; funext k; congr 1; funext o
  simp only [Function.comp, node, proj_lin]

lemma map_proj_outer (A : ZV) (body : List Tet) (n : ℕ) :
    (outerNodes body n).map (proj A) = outerNodes (body.map (projTet A)) n := by
  simp only [outerNodes, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1; funext T; congr 1; funext k; congr 1; funext o
  simp only [Function.comp, node, proj_lin]

theorem a1_of_check (s : Solid) (n k : ℕ)
    (h : countCheck (keysP (nodes (s.body.map (projTet s.axis)) n)) k = true) : a1 s n = k := by
  apply angleCount_of_check
  rw [keysOf, map_proj_nodes]; exact h

theorem a2_of_check (s : Solid) (hf : faceOK s = true) {n : ℕ} (k : ℕ) (hn : 1 ≤ n)
    (h : countCheck (keysP (outerNodes (s.body.map (projTet s.axis)) n)) k = true) : a2 s n = k := by
  rw [a2_eq s hf hn]
  apply angleCount_of_check
  rw [keysOf, map_proj_outer]; exact h

end HeptaAngles
