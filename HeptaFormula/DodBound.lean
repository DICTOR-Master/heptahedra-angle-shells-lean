module

public import HeptaFormula.IcoCount

@[expose] public section

/-!
# The dodecahedron: an upper bound for every whole shell

Every node of whole shell `n` not on the axis points the same way round the axis as one of the vectors of `R n`
(`cover`): the 12 cones that hold the axis corner `A` or `-A` give one vector for each reduced pair present in an open
sector (`12 Ψ(n)`) and the 6 directions of the three mirror planes through the axis; the other 48 cones give their 18 corner
rays less the 6 in the mirror planes, their 66 walls (54, 6 less the edge midpoint in a mirror plane, and 6 inside a
mirror plane) with the reduced pairs of `wallSec`, and the triples with all entries positive, less the mirror triples in
the 12 cones halved by a mirror plane. Hence `a(n) ≤ |R n| ≤ F(n) = 12 Ψ(n) + 216 n² + 258 n + 129 + 3 (-1)ⁿ - 120 [3 ∣ n]`
(`aw_dod_le`). The finite facts on the 60 projected cones are checked by the kernel (`cert_all`, `cert_mid`, `cert_half`).

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula.Dod

open HeptaFormula.Ico (red_pos presO_of_NC mem_wallSec)

instance decEqTetD : DecidableEq Tet :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq ZV)
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq ZV) (inferInstance : DecidableEq ZV))

/-! ## The projected cones -/

def dA : ZV := HeptaAngles.dodecahedron.axis

def pbData : List (List ℕ) :=
  [[18, 12, 16, 16, 18, 22, 21, 11, 31, 16, 16, 21, 16, 11, 1, 31, 21, 26],
  [18, 12, 16, 16, 18, 22, 21, 11, 31, 16, 16, 21, 16, 16, 16, 16, 16, 16],
  [18, 12, 16, 16, 18, 22, 21, 11, 1, 16, 16, 21, 16, 16, 16, 16, 16, 16],
  [18, 12, 16, 16, 18, 22, 21, 11, 1, 16, 16, 21, 16, 11, 31, 1, 21, 26],
  [18, 12, 16, 16, 18, 22, 16, 11, 1, 31, 21, 26, 16, 11, 31, 1, 21, 26],
  [15, 18, 22, 19, 15, 13, 21, 11, 31, 16, 16, 21, 1, 26, 16, 31, 21, 11],
  [15, 18, 22, 19, 15, 13, 21, 11, 31, 16, 16, 21, 16, 16, 16, 16, 16, 16],
  [15, 18, 22, 19, 15, 13, 31, 11, 31, 16, 6, 11, 1, 26, 16, 31, 21, 11],
  [15, 18, 22, 19, 15, 13, 31, 11, 31, 16, 6, 11, 6, 26, 16, 16, 16, 6],
  [15, 18, 22, 19, 15, 13, 16, 16, 16, 16, 16, 16, 6, 26, 16, 16, 16, 6],
  [14, 15, 19, 25, 19, 20, 21, 11, 31, 16, 16, 21, 16, 11, 1, 31, 21, 26],
  [14, 15, 19, 25, 19, 20, 21, 11, 31, 16, 16, 21, 1, 26, 16, 31, 21, 11],
  [14, 15, 19, 25, 19, 20, 1, 21, 31, 16, 26, 21, 16, 11, 1, 31, 21, 26],
  [14, 15, 19, 25, 19, 20, 1, 21, 31, 16, 26, 21, 31, 6, 16, 31, 11, 21],
  [14, 15, 19, 25, 19, 20, 1, 26, 16, 31, 21, 11, 31, 6, 16, 31, 11, 21],
  [20, 18, 16, 16, 10, 8, 31, 11, 31, 16, 6, 11, 16, 21, 1, 31, 11, 6],
  [20, 18, 16, 16, 10, 8, 31, 11, 31, 16, 6, 11, 6, 26, 16, 16, 16, 6],
  [20, 18, 16, 16, 10, 8, 31, 11, 1, 16, 6, 11, 6, 26, 16, 16, 16, 6],
  [20, 18, 16, 16, 10, 8, 31, 11, 1, 16, 6, 11, 16, 21, 31, 1, 11, 6],
  [20, 18, 16, 16, 10, 8, 16, 21, 1, 31, 11, 6, 16, 21, 31, 1, 11, 6],
  [17, 14, 22, 19, 17, 19, 1, 21, 31, 16, 26, 21, 26, 6, 16, 16, 16, 26],
  [17, 14, 22, 19, 17, 19, 1, 21, 31, 16, 26, 21, 31, 6, 16, 31, 11, 21],
  [17, 14, 22, 19, 17, 19, 11, 21, 31, 16, 16, 11, 31, 6, 16, 31, 11, 21],
  [17, 14, 22, 19, 17, 19, 11, 21, 31, 16, 16, 11, 16, 16, 16, 16, 16, 16],
  [17, 14, 22, 19, 17, 19, 26, 6, 16, 16, 16, 26, 16, 16, 16, 16, 16, 16],
  [14, 15, 13, 7, 19, 20, 21, 11, 1, 16, 16, 21, 1, 26, 16, 1, 21, 11],
  [14, 15, 13, 7, 19, 20, 21, 11, 1, 16, 16, 21, 16, 11, 31, 1, 21, 26],
  [14, 15, 13, 7, 19, 20, 1, 21, 1, 16, 26, 21, 16, 11, 31, 1, 21, 26],
  [14, 15, 13, 7, 19, 20, 1, 21, 1, 16, 26, 21, 31, 6, 16, 1, 11, 21],
  [14, 15, 13, 7, 19, 20, 1, 26, 16, 1, 21, 11, 31, 6, 16, 1, 11, 21],
  [12, 14, 16, 16, 22, 24, 1, 21, 31, 16, 26, 21, 16, 11, 1, 31, 21, 26],
  [12, 14, 16, 16, 22, 24, 1, 21, 31, 16, 26, 21, 26, 6, 16, 16, 16, 26],
  [12, 14, 16, 16, 22, 24, 1, 21, 1, 16, 26, 21, 26, 6, 16, 16, 16, 26],
  [12, 14, 16, 16, 22, 24, 1, 21, 1, 16, 26, 21, 16, 11, 31, 1, 21, 26],
  [12, 14, 16, 16, 22, 24, 16, 11, 1, 31, 21, 26, 16, 11, 31, 1, 21, 26],
  [15, 18, 10, 13, 15, 13, 21, 11, 1, 16, 16, 21, 16, 16, 16, 16, 16, 16],
  [15, 18, 10, 13, 15, 13, 21, 11, 1, 16, 16, 21, 1, 26, 16, 1, 21, 11],
  [15, 18, 10, 13, 15, 13, 31, 11, 1, 16, 6, 11, 1, 26, 16, 1, 21, 11],
  [15, 18, 10, 13, 15, 13, 31, 11, 1, 16, 6, 11, 6, 26, 16, 16, 16, 6],
  [15, 18, 10, 13, 15, 13, 16, 16, 16, 16, 16, 16, 6, 26, 16, 16, 16, 6],
  [18, 17, 19, 25, 13, 12, 31, 11, 31, 16, 6, 11, 1, 26, 16, 31, 21, 11],
  [18, 17, 19, 25, 13, 12, 31, 11, 31, 16, 6, 11, 16, 21, 1, 31, 11, 6],
  [18, 17, 19, 25, 13, 12, 11, 21, 31, 16, 16, 11, 16, 21, 1, 31, 11, 6],
  [18, 17, 19, 25, 13, 12, 11, 21, 31, 16, 16, 11, 31, 6, 16, 31, 11, 21],
  [18, 17, 19, 25, 13, 12, 1, 26, 16, 31, 21, 11, 31, 6, 16, 31, 11, 21],
  [14, 20, 16, 16, 14, 10, 11, 21, 31, 16, 16, 11, 16, 21, 1, 31, 11, 6],
  [14, 20, 16, 16, 14, 10, 11, 21, 31, 16, 16, 11, 16, 16, 16, 16, 16, 16],
  [14, 20, 16, 16, 14, 10, 11, 21, 1, 16, 16, 11, 16, 21, 31, 1, 11, 6],
  [14, 20, 16, 16, 14, 10, 11, 21, 1, 16, 16, 11, 16, 16, 16, 16, 16, 16],
  [14, 20, 16, 16, 14, 10, 16, 21, 1, 31, 11, 6, 16, 21, 31, 1, 11, 6],
  [17, 14, 10, 13, 17, 19, 1, 21, 1, 16, 26, 21, 26, 6, 16, 16, 16, 26],
  [17, 14, 10, 13, 17, 19, 1, 21, 1, 16, 26, 21, 31, 6, 16, 1, 11, 21],
  [17, 14, 10, 13, 17, 19, 11, 21, 1, 16, 16, 11, 31, 6, 16, 1, 11, 21],
  [17, 14, 10, 13, 17, 19, 11, 21, 1, 16, 16, 11, 16, 16, 16, 16, 16, 16],
  [17, 14, 10, 13, 17, 19, 26, 6, 16, 16, 16, 26, 16, 16, 16, 16, 16, 16],
  [18, 17, 13, 7, 13, 12, 31, 11, 1, 16, 6, 11, 1, 26, 16, 1, 21, 11],
  [18, 17, 13, 7, 13, 12, 31, 11, 1, 16, 6, 11, 16, 21, 31, 1, 11, 6],
  [18, 17, 13, 7, 13, 12, 11, 21, 1, 16, 16, 11, 16, 21, 31, 1, 11, 6],
  [18, 17, 13, 7, 13, 12, 11, 21, 1, 16, 16, 11, 31, 6, 16, 1, 11, 21],
  [18, 17, 13, 7, 13, 12, 1, 26, 16, 1, 21, 11, 31, 6, 16, 1, 11, 21]]

def axisIdx : List (ℕ × ℕ × ℕ) := [(1, 0, 1), (2, 0, 1), (6, 0, 1), (9, 0, 2), (23, 0, 1), (24, 0, 1), (35, 0, 1), (39, 0, 2), (46, 0, 1), (48, 0, 1), (53, 0, 1), (54, 0, 1)]

def bdIdx : List (ℕ × ℕ) := [(1, 0), (1, 1), (2, 1), (6, 0), (9, 2), (35, 0)]

def edgeIdx : List (ℕ × ℕ) := [(0, 2), (3, 2), (5, 2), (7, 1), (12, 1), (13, 2), (15, 2), (17, 1), (18, 2), (25, 2), (27, 1), (28, 2)]

def regIdx : List (ℕ × ℕ × ℕ) := [(0, 0, 2), (0, 1, 2), (3, 0, 2), (3, 1, 2), (5, 0, 2), (5, 1, 2), (7, 0, 1), (8, 1, 2), (10, 0, 2), (11, 0, 2), (12, 0, 1), (12, 1, 2), (13, 0, 2), (14, 1, 2), (15, 0, 1), (15, 0, 2), (15, 1, 2), (17, 0, 1), (17, 1, 2), (18, 0, 2), (18, 1, 2), (20, 0, 1), (20, 1, 2), (21, 0, 2), (22, 1, 2), (25, 0, 2), (25, 1, 2), (26, 0, 2), (27, 0, 1), (27, 1, 2), (28, 0, 2), (29, 1, 2), (30, 0, 1), (30, 0, 2), (32, 0, 1), (32, 1, 2), (33, 0, 2), (36, 0, 2), (37, 0, 1), (40, 0, 1), (40, 0, 2), (41, 0, 2), (42, 1, 2), (43, 0, 2), (45, 0, 2), (47, 0, 2), (47, 1, 2), (50, 0, 1), (51, 0, 2), (52, 1, 2), (55, 0, 1), (55, 0, 2), (56, 0, 2), (58, 0, 2)]

def midIdx : List (ℕ × ℕ × ℕ) := [(4, 1, 2), (7, 1, 2), (13, 1, 2), (19, 1, 2), (28, 1, 2), (37, 1, 2)]

def fullIdx : List ℕ := [0, 3, 5, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 22, 25, 26, 27, 29, 30, 31, 32, 33, 36, 38, 41, 42, 43, 44, 45, 47, 50, 52, 56, 57, 58, 59]

def halfIdx : List (ℕ × ℕ × ℕ × ℕ) := [(4, 0, 1, 2), (7, 0, 1, 2), (13, 0, 1, 2), (19, 0, 1, 2), (21, 0, 1, 2), (28, 0, 1, 2), (34, 0, 1, 2), (37, 0, 1, 2), (40, 0, 1, 2), (49, 0, 1, 2), (51, 0, 1, 2), (55, 0, 1, 2)]

def dz (r : List ℕ) (k : ℕ) : ℤ := (r.getD k 0 : ℤ) - 16

def rowT (r : List ℕ) : Tet :=
  (((dz r 0, dz r 1), (dz r 2, dz r 3), (dz r 4, dz r 5)), ((dz r 6, dz r 7), (dz r 8, dz r 9), (dz r 10, dz r 11)),
    ((dz r 12, dz r 13), (dz r 14, dz r 15), (dz r 16, dz r 17)))

/-- The 60 cones projected along the axis. -/
def PB : List Tet := pbData.map rowT

lemma PB_eq : HeptaAngles.dodBody.map (projTet dA) = PB := by decide +kernel

def zT : Tet := (zvZero, zvZero, zvZero)
def cor (i j : ℕ) : ZV := if j = 0 then (PB.getD i zT).1 else if j = 1 then (PB.getD i zT).2.1 else (PB.getD i zT).2.2

def axisG : List (ZV × ZV) := axisIdx.map (fun x => (cor x.1 x.2.1, cor x.1 x.2.2))
def bdG : List ZV := bdIdx.map (fun x => cor x.1 x.2)
def edgeG : List ZV := edgeIdx.map (fun x => cor x.1 x.2)
def regG : List (ZV × ZV) := regIdx.map (fun x => (cor x.1 x.2.1, cor x.1 x.2.2))
def midG : List (ZV × ZV) := midIdx.map (fun x => (cor x.1 x.2.1, cor x.1 x.2.2))
def fullG : List Tet := fullIdx.map (fun i => PB.getD i zT)
def halfG : List Tet := halfIdx.map (fun x => (cor x.1 x.2.2.1, cor x.1 x.2.1, cor x.1 x.2.2.2))

def inZ (U : ZV) (L : List ZV) : Bool := L.any (fun y => decide (y = U))
def inP (U V : ZV) (L : List (ZV × ZV)) : Bool := L.any (fun y => decide (y = (U, V)))
def inT (T : Tet) (L : List Tet) : Bool := L.any (fun y => decide (y = T))
def sdB (U b : ZV) : Bool := decide (sameDir U b)

lemma inZ_iff {U : ZV} {L : List ZV} (h : inZ U L = true) : U ∈ L := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h; rw [← of_decide_eq_true e]; exact hy
lemma inP_iff {U V : ZV} {L : List (ZV × ZV)} (h : inP U V L = true) : (U, V) ∈ L := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h; rw [← of_decide_eq_true e]; exact hy
lemma inT_iff {T : Tet} {L : List Tet} (h : inT T L = true) : T ∈ L := by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h; rw [← of_decide_eq_true e]; exact hy

/-- A corner ray: on the axis, a corner ray kept, or in a mirror plane. -/
def c1 (U : ZV) : Bool := decide (U = zvZero) || inZ U edgeG || bdG.any (sdB U)

/-- A wall. -/
def c2 (U V : ZV) : Bool :=
  (decide (U = zvZero) && c1 V) || (decide (V = zvZero) && c1 U) || inP U V regG || inP V U regG || inP U V midG ||
    inP V U midG || inP U V axisG || inP V U axisG || bdG.any (fun b => sdB U b && sdB V b)

/-- The inside of a cone. -/
def c3 (T : Tet) : Bool :=
  (decide (T.1 = zvZero) && (inP T.2.1 T.2.2 axisG || inP T.2.2 T.2.1 axisG)) ||
    (decide (T.2.1 = zvZero) && (inP T.1 T.2.2 axisG || inP T.2.2 T.1 axisG)) ||
    (decide (T.2.2 = zvZero) && (inP T.1 T.2.1 axisG || inP T.2.1 T.1 axisG)) ||
    (perms3 T).any (fun T' => inT T' fullG || inT T' halfG)

def certT (T : Tet) : Bool :=
  c1 T.1 && c1 T.2.1 && c1 T.2.2 && c2 T.1 T.2.1 && c2 T.1 T.2.2 && c2 T.2.1 T.2.2 && c3 T

lemma cert_all : PB.all certT = true := by decide +kernel
lemma cert_mid : midG.all (fun g => bdG.any (sdB (zvAdd g.1 g.2))) = true := by decide +kernel
lemma cert_half : halfG.all (fun T => bdG.any (fun b => sdB (zvAdd T.1 T.2.2) b && sdB T.2.1 b)) = true := by
  decide +kernel
lemma lens : axisG.length = 12 ∧ bdG.length = 6 ∧ edgeG.length = 12 ∧ regG.length = 54 ∧ midG.length = 6 ∧
    fullG.length = 36 ∧ halfG.length = 12 := by decide

/-! ## Same direction -/

lemma sd_ne {U b : ZV} (h : sameDir U b) : U ≠ zvZero ∧ b ≠ zvZero := by
  have h2 := (zpPos_iff _).mp h.2
  constructor <;> rintro rfl <;> simp [zvDot, zvZero, ev_add, ev_mul] at h2

lemma par_of_sd {U b : ZV} (h : sameDir U b) : Par U b := (sameDir_iff_par (sd_ne h).1).mp h

lemma sd_symm {U V : ZV} (h : sameDir U V) : sameDir V U := by
  obtain ⟨t, ht, e1, e2, e3⟩ := par_of_sd h
  rw [sameDir_iff_par (sd_ne h).2]
  exact ⟨1 / t, by positivity, by rw [e1]; field_simp, by rw [e2]; field_simp, by rw [e3]; field_simp⟩

lemma sd_trans {U V W : ZV} (h : sameDir U V) (h' : sameDir V W) : sameDir U W := by
  obtain ⟨t, ht, e1, e2, e3⟩ := par_of_sd h
  obtain ⟨s, hs, f1, f2, f3⟩ := par_of_sd h'
  rw [sameDir_iff_par (sd_ne h).1]
  exact ⟨s * t, by positivity, by rw [f1, e1]; ring, by rw [f2, e2]; ring, by rw [f3, e3]; ring⟩

lemma ev_zvZsmul (k : ℤ) (U : ZV) : ev (zvZsmul k U).1 = k * ev U.1 ∧ ev (zvZsmul k U).2.1 = k * ev U.2.1 ∧
    ev (zvZsmul k U).2.2 = k * ev U.2.2 := by simp [zvZsmul]

lemma ev_zvAdd (U V : ZV) : ev (zvAdd U V).1 = ev U.1 + ev V.1 ∧ ev (zvAdd U V).2.1 = ev U.2.1 + ev V.2.1 ∧
    ev (zvAdd U V).2.2 = ev U.2.2 + ev V.2.2 := by simp [zvAdd]

lemma sd_smul {k : ℕ} (hk : 0 < k) {Y : ZV} (h0 : zvZsmul k Y ≠ zvZero) : sameDir (zvZsmul k Y) Y := by
  rw [sameDir_iff_par h0]
  obtain ⟨e1, e2, e3⟩ := ev_zvZsmul k Y
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_, ?_, ?_⟩ <;> simp only [e1, e2, e3] <;> push_cast <;> field_simp

lemma sd_refl {Y : ZV} (h0 : Y ≠ zvZero) : sameDir Y Y := by
  rw [sameDir_iff_par h0]; exact ⟨1, one_pos, by ring, by ring, by ring⟩

lemma sd_smul_left {k : ℕ} (hk : 0 < k) {U b : ZV} (h : sameDir U b) : sameDir (zvZsmul k U) b := by
  obtain ⟨t, ht, e1, e2, e3⟩ := par_of_sd h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨g1, g2, g3⟩ := ev_zvZsmul k U
  have hU := (zv_eq_zero_iff U).not.mp (sd_ne h).1
  have h0 : zvZsmul k U ≠ zvZero := by
    rw [Ne, zv_eq_zero_iff, g1, g2, g3]
    push_cast
    intro ⟨a, b, c⟩
    exact hU ⟨(mul_eq_zero.mp a).resolve_left hk'.ne', (mul_eq_zero.mp b).resolve_left hk'.ne',
      (mul_eq_zero.mp c).resolve_left hk'.ne'⟩
  rw [sameDir_iff_par h0]
  refine ⟨t / k, by positivity, ?_, ?_, ?_⟩
  · rw [e1, g1]; push_cast; field_simp
  · rw [e2, g2]; push_cast; field_simp
  · rw [e3, g3]; push_cast; field_simp

lemma sd_add {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {U V b : ZV} (h1 : sameDir U b) (h2 : sameDir V b) :
    sameDir (zvAdd (zvZsmul a U) (zvZsmul c V)) b := by
  obtain ⟨s, hs, e1, e2, e3⟩ := par_of_sd h1
  obtain ⟨t, ht, f1, f2, f3⟩ := par_of_sd h2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hb := (zv_eq_zero_iff b).not.mp (sd_ne h1).2
  obtain ⟨g1, g2, g3⟩ := ev_zvAdd (zvZsmul a U) (zvZsmul c V)
  obtain ⟨u1, u2, u3⟩ := ev_zvZsmul a U
  obtain ⟨v1, v2, v3⟩ := ev_zvZsmul c V
  set K : ℝ := a / s + c / t
  have hK : 0 < K := by positivity
  have w1 : ev (zvAdd (zvZsmul a U) (zvZsmul c V)).1 = K * ev b.1 := by
    have uu : ev U.1 = ev b.1 / s := by rw [e1]; field_simp
    have vv : ev V.1 = ev b.1 / t := by rw [f1]; field_simp
    rw [g1, u1, v1, uu, vv]; push_cast; simp only [K]; field_simp
  have w2 : ev (zvAdd (zvZsmul a U) (zvZsmul c V)).2.1 = K * ev b.2.1 := by
    have uu : ev U.2.1 = ev b.2.1 / s := by rw [e2]; field_simp
    have vv : ev V.2.1 = ev b.2.1 / t := by rw [f2]; field_simp
    rw [g2, u2, v2, uu, vv]; push_cast; simp only [K]; field_simp
  have w3 : ev (zvAdd (zvZsmul a U) (zvZsmul c V)).2.2 = K * ev b.2.2 := by
    have uu : ev U.2.2 = ev b.2.2 / s := by rw [e3]; field_simp
    have vv : ev V.2.2 = ev b.2.2 / t := by rw [f3]; field_simp
    rw [g3, u3, v3, uu, vv]; push_cast; simp only [K]; field_simp
  have h0 : zvAdd (zvZsmul a U) (zvZsmul c V) ≠ zvZero := by
    rw [Ne, zv_eq_zero_iff, w1, w2, w3]
    intro ⟨x, y, z⟩
    exact hb ⟨(mul_eq_zero.mp x).resolve_left hK.ne', (mul_eq_zero.mp y).resolve_left hK.ne',
      (mul_eq_zero.mp z).resolve_left hK.ne'⟩
  rw [sameDir_iff_par h0]
  exact ⟨1 / K, by positivity, by rw [w1]; field_simp, by rw [w2]; field_simp, by rw [w3]; field_simp⟩

/-- Fewer classes than covering vectors. -/
theorem classCount_le (S : Finset ZV) (f : ZV → ZV) (R : Finset ZV) (h : ∀ x ∈ S, ∃ y ∈ R, sameDir (f x) y) :
    classCount S (fun x y => sameDir (f x) (f y)) ≤ R.card := by
  unfold classCount
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := R) (f := fun y => S.filter (fun z => sameDir (f z) y)))
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨y, hy, hxy⟩ := h x hx
  refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hz, h'⟩; exact ⟨hz, sd_trans hxy (sd_symm h')⟩
  · rintro ⟨hz, h'⟩; exact ⟨hz, sd_trans (sd_symm h') hxy⟩

/-! ## The covering vectors -/

def comb (g : ZV × ZV) (pq : ℕ × ℕ) : ZV := zvAdd (zvZsmul pq.1 g.1) (zvZsmul pq.2 g.2)

def Rax (n : ℕ) : Finset ZV := axisG.toFinset.biUnion (fun g => (sector (2 * n + 3) (presO n)).image (comb g))
def Rreg (n : ℕ) : Finset ZV := regG.toFinset.biUnion (fun g => (wallSec n).image (comb g))
def Rmid (n : ℕ) : Finset ZV := midG.toFinset.biUnion (fun g => ((wallSec n).erase (1, 1)).image (comb g))
def Rfull (n : ℕ) : Finset ZV := fullG.toFinset.biUnion (fun T => (posNC n).image (lin3n T))
def Rhalf (n : ℕ) : Finset ZV := halfG.toFinset.biUnion (fun T => (posNC n \ mirNC n).image (lin3n T))

def R (n : ℕ) : Finset ZV := Rax n ∪ bdG.toFinset ∪ edgeG.toFinset ∪ Rreg n ∪ Rmid n ∪ Rfull n ∪ Rhalf n

set_option maxRecDepth 4000 in
lemma mR_ax {n : ℕ} {y : ZV} (h : y ∈ Rax n) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (h))))))
set_option maxRecDepth 4000 in
lemma mR_bd {n : ℕ} {y : ZV} (h : y ∈ bdG) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h))))))
set_option maxRecDepth 4000 in
lemma mR_edge {n : ℕ} {y : ZV} (h : y ∈ edgeG) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr h)))))
set_option maxRecDepth 4000 in
lemma mR_reg {n : ℕ} {y : ZV} (h : y ∈ Rreg n) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
set_option maxRecDepth 4000 in
lemma mR_mid {n : ℕ} {y : ZV} (h : y ∈ Rmid n) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
set_option maxRecDepth 4000 in
lemma mR_full {n : ℕ} {y : ZV} (h : y ∈ Rfull n) : y ∈ R n := by
  unfold R; exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
set_option maxRecDepth 4000 in
lemma mR_half {n : ℕ} {y : ZV} (h : y ∈ Rhalf n) : y ∈ R n := by
  unfold R; exact Finset.mem_union_right _ h

lemma mem_bU {β γ : Type} [DecidableEq β] [DecidableEq γ] {L : List γ} {g : γ} (hg : g ∈ L) {f : γ → Finset β} {y : β}
    (hy : y ∈ f g) : y ∈ L.toFinset.biUnion f :=
  Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, hy⟩

set_option maxRecDepth 4000 in
lemma mem_ax {n : ℕ} {g : ZV × ZV} (hg : g ∈ axisG) {pq : ℕ × ℕ} (h : pq ∈ sector (2 * n + 3) (presO n)) :
    comb g pq ∈ R n := mR_ax (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_image_of_mem _ h⟩)
set_option maxRecDepth 4000 in
lemma mem_reg {n : ℕ} {g : ZV × ZV} (hg : g ∈ regG) {pq : ℕ × ℕ} (h : pq ∈ wallSec n) :
    comb g pq ∈ R n := mR_reg (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_image_of_mem _ h⟩)
set_option maxRecDepth 4000 in
lemma mem_mid {n : ℕ} {g : ZV × ZV} (hg : g ∈ midG) {pq : ℕ × ℕ} (h : pq ∈ (wallSec n).erase (1, 1)) :
    comb g pq ∈ R n := mR_mid (Finset.mem_biUnion.mpr ⟨g, List.mem_toFinset.mpr hg, Finset.mem_image_of_mem _ h⟩)
set_option maxRecDepth 4000 in
lemma mem_full {n : ℕ} {T : Tet} (hT : T ∈ fullG) {t : ℕ × ℕ × ℕ} (h : t ∈ posNC n) :
    lin3n T t ∈ R n := mR_full (Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hT, Finset.mem_image_of_mem _ h⟩)
set_option maxRecDepth 4000 in
lemma mem_half {n : ℕ} {T : Tet} (hT : T ∈ halfG) {t : ℕ × ℕ × ℕ} (h : t ∈ posNC n \ mirNC n) :
    lin3n T t ∈ R n := mR_half (Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hT, Finset.mem_image_of_mem _ h⟩)

/-! ## Covering, case by case -/

lemma zsmul_zero (k : ℤ) : zvZsmul k zvZero = zvZero := by simp [zvZsmul, zvZero, zpZsmul]

lemma zv_ext {X Y : ZV} (h1 : ev X.1 = ev Y.1) (h2 : ev X.2.1 = ev Y.2.1) (h3 : ev X.2.2 = ev Y.2.2) : X = Y :=
  Prod.ext (ev_injective h1) (Prod.ext (ev_injective h2) (ev_injective h3))

lemma lin_ev (T : Tet) (m : ℕ × ℕ × ℕ) :
    ev (lin3n T m).1 = m.1 * ev T.1.1 + m.2.1 * ev T.2.1.1 + m.2.2 * ev T.2.2.1 ∧
    ev (lin3n T m).2.1 = m.1 * ev T.1.2.1 + m.2.1 * ev T.2.1.2.1 + m.2.2 * ev T.2.2.2.1 ∧
    ev (lin3n T m).2.2 = m.1 * ev T.1.2.2 + m.2.1 * ev T.2.1.2.2 + m.2.2 * ev T.2.2.2.2 := by
  simp [lin3n, lin, zvAdd, zvZsmul]

lemma comb_ev (g : ZV × ZV) (pq : ℕ × ℕ) :
    ev (comb g pq).1 = pq.1 * ev g.1.1 + pq.2 * ev g.2.1 ∧ ev (comb g pq).2.1 = pq.1 * ev g.1.2.1 + pq.2 * ev g.2.2.1 ∧
    ev (comb g pq).2.2 = pq.1 * ev g.1.2.2 + pq.2 * ev g.2.2.2 := by
  simp [comb, zvAdd, zvZsmul]

lemma cover1 {n : ℕ} {U : ZV} (hc : c1 U = true) {k : ℕ} (hk : 0 < k) (h0 : zvZsmul k U ≠ zvZero) :
    ∃ y ∈ R n, sameDir (zvZsmul k U) y := by
  simp only [c1, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (hz | he) | hb
  · subst hz; exact absurd (zsmul_zero _) h0
  · exact ⟨U, mR_edge (inZ_iff he), sd_smul hk h0⟩
  · obtain ⟨b, hb, e⟩ := List.any_eq_true.mp hb
    exact ⟨b, mR_bd hb, sd_smul_left hk (of_decide_eq_true e)⟩

macro "zvring" : tactic => `(tactic| (
  simp only [lin3n, lin, zvAdd, zvZsmul, zpAdd, zpZsmul, comb, zvZero, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> ring))

lemma lin_perm {T T' : Tet} (h : T' ∈ perms3 T) (m : ℕ × ℕ × ℕ) : ∃ m' ∈ perms3 m, lin3n T' m' = lin3n T m := by
  obtain ⟨U, V, W⟩ := T
  obtain ⟨a, b, c⟩ := m
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(a, b, c), by simp [perms3], rfl⟩
  · exact ⟨(a, c, b), by simp [perms3], by zvring⟩
  · exact ⟨(b, a, c), by simp [perms3], by zvring⟩
  · exact ⟨(b, c, a), by simp [perms3], by zvring⟩
  · exact ⟨(c, a, b), by simp [perms3], by zvring⟩
  · exact ⟨(c, b, a), by simp [perms3], by zvring⟩

lemma perm_pos {a b c : ℕ} {m : ℕ × ℕ × ℕ} (h : m ∈ perms3 (a, b, c)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    1 ≤ m.1 ∧ 1 ≤ m.2.1 ∧ 1 ≤ m.2.2 := by
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩

lemma cover2 {n : ℕ} (hn : 1 ≤ n) {U V : ZV} (hc : c2 U V = true) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : (a, b, 0) ∈ wcoef n) (h0 : zvAdd (zvZsmul a U) (zvZsmul b V) ≠ zvZero) :
    ∃ y ∈ R n, sameDir (zvAdd (zvZsmul a U) (zvZsmul b V)) y := by
  have hNC := (wcoef_iff n a b 0).mp hm
  have hNC0 : NC n 0 a b := (wcoef_iff n 0 a b).mp (wcoef_perm hm _ (by simp [perms3]))
  simp only [c2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((((((((⟨hz, h1⟩ | ⟨hz, h1⟩) | h) | h) | h) | h) | h) | h) | h)
  · subst hz
    have e : zvAdd (zvZsmul a zvZero) (zvZsmul b V) = zvZsmul b V := by zvring
    rw [e] at h0 ⊢; exact cover1 h1 hb h0
  · subst hz
    have e : zvAdd (zvZsmul a U) (zvZsmul b zvZero) = zvZsmul a U := by zvring
    rw [e] at h0 ⊢; exact cover1 h1 ha h0
  all_goals obtain ⟨g, p, q, hg, hcop, hp, hq, rfl, rfl⟩ := red_pos ha hb
  all_goals have eUV : zvAdd (zvZsmul ((g * p : ℕ) : ℤ) U) (zvZsmul ((g * q : ℕ) : ℤ) V) =
      zvZsmul g (comb (U, V) (p, q)) := by zvring
  all_goals have eVU : zvAdd (zvZsmul ((g * p : ℕ) : ℤ) U) (zvZsmul ((g * q : ℕ) : ℤ) V) =
      zvZsmul g (comb (V, U) (q, p)) := by zvring
  all_goals have hW : (p, q) ∈ wallSec n := (mem_wallSec hn).mpr ⟨hp, hq, hcop, wall_only_if hcop hg hNC⟩
  all_goals have hW' : (q, p) ∈ wallSec n :=
    (mem_wallSec hn).mpr ⟨hq, hp, hcop.symm, by rw [add_comm]; exact wall_only_if hcop hg hNC⟩
  · rw [eUV] at h0 ⊢
    exact ⟨_, mem_reg (inP_iff h) hW, sd_smul hg h0⟩
  · rw [eVU] at h0 ⊢
    exact ⟨_, mem_reg (inP_iff h) hW', sd_smul hg h0⟩
  · by_cases hpq : (p, q) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hpq
      obtain ⟨b, hb, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert_mid _ (inP_iff h))
      have e2 : zvAdd (zvZsmul ((g * 1 : ℕ) : ℤ) U) (zvZsmul ((g * 1 : ℕ) : ℤ) V) = zvZsmul g (zvAdd U V) := by zvring
      rw [e2]; exact ⟨b, mR_bd hb, sd_smul_left hg (of_decide_eq_true e)⟩
    · rw [eUV] at h0 ⊢
      exact ⟨_, mem_mid (inP_iff h) (Finset.mem_erase.mpr ⟨hpq, hW⟩), sd_smul hg h0⟩
  · by_cases hpq : (q, p) = (1, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hpq
      obtain ⟨b, hb, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert_mid _ (inP_iff h))
      have e2 : zvAdd (zvZsmul ((g * 1 : ℕ) : ℤ) U) (zvZsmul ((g * 1 : ℕ) : ℤ) V) = zvZsmul g (zvAdd V U) := by zvring
      rw [e2]; exact ⟨b, mR_bd hb, sd_smul_left hg (of_decide_eq_true e)⟩
    · rw [eVU] at h0 ⊢
      exact ⟨_, mem_mid (inP_iff h) (Finset.mem_erase.mpr ⟨hpq, hW'⟩), sd_smul hg h0⟩
  · have hS : (p, q) ∈ sector (2 * n + 3) (presO n) :=
      (mem_sector _ _ (presO_le n) p q).mpr ⟨hp, hq, hcop, presO_of_NC hcop hg hNC0⟩
    rw [eUV] at h0 ⊢
    exact ⟨_, mem_ax (inP_iff h) hS, sd_smul hg h0⟩
  · have hS : (q, p) ∈ sector (2 * n + 3) (presO n) :=
      (mem_sector _ _ (presO_le n) q p).mpr ⟨hq, hp, hcop.symm, by rw [add_comm]; exact presO_of_NC hcop hg hNC0⟩
    rw [eVU] at h0 ⊢
    exact ⟨_, mem_ax (inP_iff h) hS, sd_smul hg h0⟩
  · obtain ⟨b, hb, e⟩ := List.any_eq_true.mp h
    simp only [sdB, Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨b, mR_bd hb, sd_add (Nat.mul_pos hg hp) (Nat.mul_pos hg hq) e.1 e.2⟩

/-- A node inside an axis cone: the coefficient `k` of the axis corner is free. -/
lemma cover_ax {n : ℕ} {U V : ZV} (hax : (inP U V axisG || inP V U axisG) = true) {k b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hNC : NC n k b c) {X : ZV} (hX : X = zvAdd (zvZsmul b U) (zvZsmul c V)) (h0 : X ≠ zvZero) :
    ∃ y ∈ R n, sameDir X y := by
  subst hX
  obtain ⟨g, p, q, hg, hcop, hp, hq, rfl, rfl⟩ := red_pos hb hc
  have hpr := presO_of_NC hcop hg hNC
  simp only [Bool.or_eq_true] at hax
  rcases hax with h | h
  · have e : zvAdd (zvZsmul ((g * p : ℕ) : ℤ) U) (zvZsmul ((g * q : ℕ) : ℤ) V) = zvZsmul g (comb (U, V) (p, q)) := by
      zvring
    have hS : (p, q) ∈ sector (2 * n + 3) (presO n) := (mem_sector _ _ (presO_le n) p q).mpr ⟨hp, hq, hcop, hpr⟩
    rw [e] at h0 ⊢
    exact ⟨_, mem_ax (inP_iff h) hS, sd_smul hg h0⟩
  · have e : zvAdd (zvZsmul ((g * p : ℕ) : ℤ) U) (zvZsmul ((g * q : ℕ) : ℤ) V) = zvZsmul g (comb (V, U) (q, p)) := by
      zvring
    have hS : (q, p) ∈ sector (2 * n + 3) (presO n) :=
      (mem_sector _ _ (presO_le n) q p).mpr ⟨hq, hp, hcop.symm, by rw [add_comm]; exact hpr⟩
    rw [e] at h0 ⊢
    exact ⟨_, mem_ax (inP_iff h) hS, sd_smul hg h0⟩

lemma cover3 {n : ℕ} {T : Tet} (hc3 : c3 T = true) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : (a, b, c) ∈ wcoef n) (h0 : lin3n T (a, b, c) ≠ zvZero) : ∃ y ∈ R n, sameDir (lin3n T (a, b, c)) y := by
  obtain ⟨T1, T2, T3⟩ := T
  simp only [c3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc3
  rcases hc3 with ((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨hz, h⟩) | h
  · subst hz
    exact cover_ax (by simpa using h) hb hc ((wcoef_iff n a b c).mp hm) (by zvring) h0
  · subst hz
    exact cover_ax (by simpa using h) ha hc ((wcoef_iff n b a c).mp (wcoef_perm hm _ (by simp [perms3]))) (by zvring) h0
  · subst hz
    exact cover_ax (by simpa using h) ha hb ((wcoef_iff n c a b).mp (wcoef_perm hm _ (by simp [perms3]))) (by zvring) h0
  · obtain ⟨T', hT', hin⟩ := List.any_eq_true.mp h
    obtain ⟨m', hm', e⟩ := lin_perm hT' (a, b, c)
    obtain ⟨p1, p2, p3⟩ := perm_pos hm' ha hb hc
    have hw := wcoef_perm hm m' hm'
    obtain ⟨x, y, z⟩ := m'
    have hpos : (x, y, z) ∈ posNC n := mem_posNC_mk.mpr ⟨p1, p2, p3, (wcoef_iff n x y z).mp hw⟩
    rw [← e] at h0 ⊢
    simp only [Bool.or_eq_true] at hin
    rcases hin with hf | hh
    · exact ⟨_, mem_full (inT_iff hf) hpos, sd_refl h0⟩
    · by_cases hmir : (x, y, z) ∈ mirNC n
      · have hxz : x = z := (Finset.mem_filter.mp hmir).2
        subst hxz
        obtain ⟨b', hb', e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert_half _ (inT_iff hh))
        simp only [sdB, Bool.and_eq_true, decide_eq_true_eq] at e'
        have e2 : lin3n T' (x, y, x) = zvAdd (zvZsmul x (zvAdd T'.1 T'.2.2)) (zvZsmul y T'.2.1) := by zvring
        rw [e2]
        exact ⟨b', mR_bd hb', sd_add p1 p2 e'.1 e'.2⟩
      · exact ⟨_, mem_half (inT_iff hh) (Finset.mem_sdiff.mpr ⟨hpos, hmir⟩),
          sd_refl h0⟩

theorem cover_T {n : ℕ} (hn : 1 ≤ n) {T : Tet} (hc : certT T = true) {m : ℕ × ℕ × ℕ} (hm : m ∈ wcoef n)
    (h0 : lin3n T m ≠ zvZero) : ∃ y ∈ R n, sameDir (lin3n T m) y := by
  simp only [certT, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hc
  obtain ⟨a, b, c⟩ := m
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb <;>
    rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact absurd (by zvring) h0
  · have e : lin3n T (0, 0, c) = zvZsmul c T.2.2 := by zvring
    rw [e] at h0 ⊢; exact cover1 h3 hc h0
  · have e : lin3n T (0, b, 0) = zvZsmul b T.2.1 := by zvring
    rw [e] at h0 ⊢; exact cover1 h2 hb h0
  · have e : lin3n T (0, b, c) = zvAdd (zvZsmul b T.2.1) (zvZsmul c T.2.2) := by zvring
    rw [e] at h0 ⊢; exact cover2 hn h23 hb hc (wcoef_perm hm _ (by simp [perms3])) h0
  · have e : lin3n T (a, 0, 0) = zvZsmul a T.1 := by zvring
    rw [e] at h0 ⊢; exact cover1 h1 ha h0
  · have e : lin3n T (a, 0, c) = zvAdd (zvZsmul a T.1) (zvZsmul c T.2.2) := by zvring
    rw [e] at h0 ⊢; exact cover2 hn h13 ha hc (wcoef_perm hm _ (by simp [perms3])) h0
  · have e : lin3n T (a, b, 0) = zvAdd (zvZsmul a T.1) (zvZsmul b T.2.1) := by zvring
    rw [e] at h0 ⊢; exact cover2 hn h12 ha hb hm h0
  · exact cover3 h123 ha hb hc hm h0

/-! ## Every node is covered -/

theorem cover {n : ℕ} (hn : 1 ≤ n) :
    ∀ X ∈ (wnodes HeptaAngles.dodBody n).toFinset.filter (fun X => proj dA X ≠ zvZero), ∃ y ∈ R n, sameDir (proj dA X) y := by
  intro X hX
  obtain ⟨hX1, hX0⟩ := Finset.mem_filter.mp hX
  obtain ⟨T, hT, m, hm, rfl⟩ := (mem_wnodes _ _ _).mp (List.mem_toFinset.mp hX1)
  have e : proj dA (lin3n T m) = lin3n (projTet dA T) m := proj_lin dA T m.1 m.2.1 m.2.2
  rw [e] at hX0 ⊢
  have hP : projTet dA T ∈ PB := PB_eq ▸ List.mem_map_of_mem hT
  exact cover_T hn (List.all_eq_true.mp cert_all _ hP) hm hX0

/-! ## Counting the covering vectors -/

lemma card_bU {β γ : Type} [DecidableEq β] [DecidableEq γ] (L : List γ) (f : γ → Finset β) (K : ℕ)
    (h : ∀ g, (f g).card ≤ K) : (L.toFinset.biUnion f).card ≤ L.length * K :=
  calc (L.toFinset.biUnion f).card ≤ ∑ g ∈ L.toFinset, (f g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ L.toFinset, K := Finset.sum_le_sum (fun g _ => h g)
    _ = L.toFinset.card * K := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L.length * K := Nat.mul_le_mul_right K (List.toFinset_card_le L)

theorem card_R {n : ℕ} (hn : 1 ≤ n) : (R n).card ≤ 12 * (sector (2 * n + 3) (presO n)).card + 18 +
    54 * (wallSec n).card + 6 * ((wallSec n).card - 1) + 36 * (posNC n).card + 12 * ((posNC n).card - (mirNC n).card) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lens
  have bAx : (Rax n).card ≤ 12 * (sector (2 * n + 3) (presO n)).card := by
    rw [← l1]; exact card_bU _ _ _ (fun g => Finset.card_image_le)
  have bBd : bdG.toFinset.card ≤ 6 := l2 ▸ List.toFinset_card_le _
  have bEd : edgeG.toFinset.card ≤ 12 := l3 ▸ List.toFinset_card_le _
  have bReg : (Rreg n).card ≤ 54 * (wallSec n).card := by
    rw [← l4]; exact card_bU _ _ _ (fun g => Finset.card_image_le)
  have h11 : (1, 1) ∈ wallSec n := (mem_wallSec hn).mpr ⟨le_refl _, le_refl _, by norm_num, by unfold wallPres; omega⟩
  have bMid : (Rmid n).card ≤ 6 * ((wallSec n).card - 1) := by
    rw [← l5, ← Finset.card_erase_of_mem h11]; exact card_bU _ _ _ (fun g => Finset.card_image_le)
  have bFull : (Rfull n).card ≤ 36 * (posNC n).card := by
    rw [← l6]; exact card_bU _ _ _ (fun g => Finset.card_image_le)
  have bHalf : (Rhalf n).card ≤ 12 * ((posNC n).card - (mirNC n).card) := by
    have hs : mirNC n ⊆ posNC n := Finset.filter_subset _ _
    rw [← l7, ← Finset.card_sdiff_of_subset hs]
    exact card_bU _ _ _ (fun g => Finset.card_image_le)
  have u1 := Finset.card_union_le (Rax n ∪ bdG.toFinset ∪ edgeG.toFinset ∪ Rreg n ∪ Rmid n ∪ Rfull n) (Rhalf n)
  have u2 := Finset.card_union_le (Rax n ∪ bdG.toFinset ∪ edgeG.toFinset ∪ Rreg n ∪ Rmid n) (Rfull n)
  have u3 := Finset.card_union_le (Rax n ∪ bdG.toFinset ∪ edgeG.toFinset ∪ Rreg n) (Rmid n)
  have u4 := Finset.card_union_le (Rax n ∪ bdG.toFinset ∪ edgeG.toFinset) (Rreg n)
  have u5 := Finset.card_union_le (Rax n ∪ bdG.toFinset) edgeG.toFinset
  have u6 := Finset.card_union_le (Rax n) bdG.toFinset
  unfold R
  omega

lemma card_sector_psi (n : ℕ) : (sector (2 * n + 3) (presO n)).card = psi n := by
  rw [card_sector _ _ (presO_le n), psi, phiSum_eq, phiSum_eq, ← Finset.sum_union]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, anyM, isOdd, beq_iff_eq, and_true]
    unfold presO; omega
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, anyM, isOdd, beq_iff_eq, and_true] at h1 h2
    omega

/-- The bound, for whole shells `n ≥ 1`: `12 Ψ(n) + 216 n² + 258 n + 129 + 3 (-1)ⁿ - 120 [3 ∣ n]`. -/
def fDb (n : ℕ) : ℕ :=
  12 * psi n + 216 * n * n + 258 * n + (if n % 2 = 0 then 132 else 126) - (if n % 3 = 0 then 120 else 0)

/-- **The dodecahedron, every whole shell `n ≥ 1`: at most `fDb n` angles.** -/
theorem aw_dod_le {n : ℕ} (hn : 1 ≤ n) : aw HeptaAngles.dodecahedron n ≤ fDb n := by
  unfold aw angleCount
  refine (classCount_le _ (proj dA) (R n) (cover hn)).trans ((card_R hn).trans ?_)
  rw [card_sector_psi, card_wallSec hn, card_mirNC_eq hn]
  have hP := two_card_posNC hn
  have hMP : (mirNC n).card ≤ (posNC n).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [card_mirNC_eq hn] at hMP
  have hsq : 9 * n * n = 9 * (n * n) := by ring
  have hsq2 : 216 * n * n = 216 * (n * n) := by ring
  have hpar : (n * n) % 2 = n % 2 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
  unfold fDb
  rw [hsq] at hP
  rw [hsq2]
  generalize n * n = N at hP hpar ⊢
  split_ifs <;> omega

end HeptaFormula.Dod
