module
public import Mathlib
@[expose] public section
/-!
# Angles round the axis, shell by shell: the heptahedra builds of the tetrahedron, cube, octahedron and icosahedron (statements)

Statement surface: definitions and theorem statements only, every proof `sorry`; the proofs are in `Solution.lean`.
Source: DICTO, *The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space*, paper #126,
Version 4 (DICTO DOI: 10.5281/zenodo.24830778; all versions: 10.5281/zenodo.24698637): the pieces, the shells and the turned
window fillers (Theorems 7-8). The angle counts are new in this entry.

**The pieces** (paper #126). Join the centre `O` of a Platonic solid to its faces: one tetrahedron `O, T1, T2, T3` per
triangle face (`T1, T2, T3` its corners), and for the cube one tetrahedron per edge of each face
(`T1` the face centre, `T2, T3` the ends of the edge). Each tetrahedron is cut at `T1, T2, T3` by a third; the cut piece
has ten corners: `O` and `(2/3) Tx + (1/3) Ty` (`pieceCorners`). The cut piece is half of a parallelepiped cut through
its centre, a space-filling type found by Goldberg (Geom. Dedicata 7 (1978) 175-184); for the regular tetrahedron its
tiling is that of Conway and Torquato (PNAS 103 (2006) 10612-10617).

**The shells.** Shell `n` of the build is the set of copies of the body pieces moved by `(2/3) (a T1 + b T2 + c T3)`,
`a + b + c = n` (`a, b, c` whole numbers, `T1, T2, T3` the corners of the piece's own tetrahedron); shell 0 is the body.
Its windows are filled by the same pieces, turned: the point reflection of the piece in the centre `(1/3) (T1 + T2 + T3)`
of its parallelepiped, moved by `(2/3) (a T1 + b T2 + c T3)` with `a + b + c = n - 1` (`windowNodes`; #126 Theorem 7(b):
the window pieces that come in with shell `n`). The **whole shell** `n` is shell `n` together with these window pieces
(#126 Theorem 8, skin `n`); whole shell 0 is the body. The nodes of whole shell `n` are all the corners of its pieces
(`wholeShellNodes`).

**The count.** The axis is the line from `O` through a corner `A` of the solid: `(φ, 0, 1)` for the icosahedron,
`(1, 1, 1)` for the cube and the tetrahedron, `(1, 0, 0)` for the octahedron. The angle
of a node round the axis is the ray of its projection on the plane through `O` perpendicular to the axis (`perp`,
`ray`); nodes on the axis have no angle and are left out. `angleCount s n` is the number of distinct angles of the
nodes of whole shell `n` (`Set.ncard`, which is 0 for an infinite set: every value stated below is positive).

**Statements.** `icosahedron_terms`: the terms of whole shells 0 to 12. `octahedron_formula`, `tetrahedron_formula`,
`cube_formula`, `icosahedron_formula`: the term of every whole shell as a sum of Euler's totient (for the icosahedron
with a quadratic part).
`icosahedron_nearest_corners`, `icosahedron_reference`, `icosahedron_opening`: the five corners of the icosahedron
next to `A` lie at 0°, 72°, 144°, 216°, 288° round the axis, counter-clockwise seen from `A`, with 0° at the reference
node (a node of shell 0, the body). `face_planes`: the stated face centres of the cube are the feet of the face planes.
`half_shell_law` (DICTO's observation) and `body_pieces`: the numbers of outward and inward pieces of every whole shell.

With Claude (Anthropic).
-/

namespace HeptaShells
open Matrix
local notation "φ" => Real.goldenRatio
/-- A point of space; `O = 0` is the centre of every solid. -/
abbrev P3 := Fin 3 → ℝ
/-- `s = ±1`. -/
def pm (s : ℝ) : Prop := s = 1 ∨ s = -1
/-- The corners of the tetrahedron. -/
def tetCorners : Set P3 := {![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]}
/-- The corners of the octahedron. -/
def octCorners : Set P3 := {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]}
/-- The corners of the cube, `(±1, ±1, ±1)`. -/
def cubeCorners : Set P3 := {v | ∃ a b c : ℝ, pm a ∧ pm b ∧ pm c ∧ v = ![a, b, c]}
/-- The corners of the icosahedron: `(0, ±1, ±φ)` and its cyclic shifts. -/
def icoCorners : Set P3 :=
  {v | ∃ s t : ℝ, pm s ∧ pm t ∧ (v = ![0, s, t * φ] ∨ v = ![s, t * φ, 0] ∨ v = ![t * φ, 0, s])}
/-- The face centres of the cube. -/
def cubeCentres : Set P3 := octCorners
/-- A tetrahedron `O, T1, T2, T3` with its corner `O` at the centre: the triple `(T1, T2, T3)`. -/
abbrev Tet := P3 × P3 × P3
/-- The squared distance. -/
def dist2 (u v : P3) : ℝ := (u - v) ⬝ᵥ (u - v)
/-- The body tetrahedra of a solid with triangle faces: `T1, T2, T3` are three corners pairwise at edge length
(squared edge length `e2`), the corners of a face. -/
def triBody (V : Set P3) (e2 : ℝ) : Set Tet :=
  {T | T.1 ∈ V ∧ T.2.1 ∈ V ∧ T.2.2 ∈ V ∧ dist2 T.1 T.2.1 = e2 ∧ dist2 T.1 T.2.2 = e2 ∧ dist2 T.2.1 T.2.2 = e2}
/-- The body tetrahedra of a solid with square faces: `T1` is a face centre (`C`), and `T2, T3` are two
corners on that face (a corner `v` lies on the face of centre `c` when `v · c = c · c`) at edge length. -/
def polyBody (V C : Set P3) (e2 : ℝ) : Set Tet :=
  {T | T.1 ∈ C ∧ T.2.1 ∈ V ∧ T.2.2 ∈ V ∧ T.2.1 ⬝ᵥ T.1 = T.1 ⬝ᵥ T.1 ∧ T.2.2 ⬝ᵥ T.1 = T.1 ⬝ᵥ T.1 ∧ dist2 T.2.1 T.2.2 = e2}
/-- `T0 = O`, `T1`, `T2`, `T3`. -/
def vert (T : Tet) : Fin 4 → P3 := ![0, T.1, T.2.1, T.2.2]
/-- The ten corners of the cut piece of `T` (the tetrahedron with its corners `T1, T2, T3` cut off at a third):
`O` and `(2/3) Tx + (1/3) Ty` for `x = 1, 2, 3` and `y ≠ x` in `0, 1, 2, 3`. -/
def pieceCorners (T : Tet) : Set P3 :=
  {X | X = 0 ∨ ∃ x y : Fin 4, x ≠ 0 ∧ y ≠ x ∧ X = (2 / 3 : ℝ) • vert T x + (1 / 3 : ℝ) • vert T y}
/-- The nodes of shell `n`: the corners of the pieces of shell `n`, which are the body pieces moved by
`(2/3) (a T1 + b T2 + c T3)` with `a + b + c = n`. -/
def shellNodes (B : Set Tet) (n : ℕ) : Set P3 :=
  {X | ∃ T ∈ B, ∃ a b c : ℕ, a + b + c = n ∧ ∃ Y ∈ pieceCorners T,
    X = Y + (2 / 3 : ℝ) • ((a : ℝ) • T.1 + (b : ℝ) • T.2.1 + (c : ℝ) • T.2.2)}
/-- The corners of the turned window pieces that come in with shell `n` (#126 Theorem 7(b)): the point reflection of
the piece of `T` in the centre `(1/3) (T1 + T2 + T3)` of its parallelepiped (a corner `Y` goes to
`(2/3) (T1 + T2 + T3) - Y`), moved by `(2/3) (a T1 + b T2 + c T3)` with `a + b + c = n - 1`; none for `n = 0`. -/
def windowNodes (B : Set Tet) (n : ℕ) : Set P3 :=
  {X | ∃ T ∈ B, ∃ a b c : ℕ, a + b + c + 1 = n ∧ ∃ Y ∈ pieceCorners T,
    X = (2 / 3 : ℝ) • (T.1 + T.2.1 + T.2.2) - Y + (2 / 3 : ℝ) • ((a : ℝ) • T.1 + (b : ℝ) • T.2.1 + (c : ℝ) • T.2.2)}
/-- The nodes of whole shell `n` (#126 Theorem 8: shell `n` together with the window pieces that come in with it): all
the corners of its pieces. Whole shell 0 is the body. -/
def wholeShellNodes (B : Set Tet) (n : ℕ) : Set P3 := shellNodes B n ∪ windowNodes B n
/-- The projection of `X` on the plane through `O` perpendicular to the axis `O A`. -/
noncomputable def perp (A X : P3) : P3 := X - ((X ⬝ᵥ A) / (A ⬝ᵥ A)) • A
/-- The ray from `O` through `v`: the positive multiples of `v`. -/
def ray (v : P3) : Set P3 := {w | ∃ t : ℝ, 0 < t ∧ w = t • v}
/-- The number of distinct angles round the axis `O A` of the points of `S` not on the axis: the number of distinct
rays of their projections. -/
noncomputable def rayCount (A : P3) (S : Set P3) : ℕ := Set.ncard {r : Set P3 | ∃ X ∈ S, perp A X ≠ 0 ∧ r = ray (perp A X)}
/-- A solid: its body tetrahedra and the corner `A` of its axis `O A`. -/
structure Solid where
  body : Set Tet
  axis : P3
/-- The icosahedron (edge 2); axis through the corner `(φ, 0, 1)`. -/
noncomputable def icosahedron : Solid := ⟨triBody icoCorners 4, ![φ, 0, 1]⟩
/-- The cube (edge 2); axis through the corner `(1, 1, 1)`. -/
def cube : Solid := ⟨polyBody cubeCorners cubeCentres 4, ![1, 1, 1]⟩
/-- The tetrahedron (squared edge 8); axis through the corner `(1, 1, 1)`. -/
def tetrahedron : Solid := ⟨triBody tetCorners 8, ![1, 1, 1]⟩
/-- The octahedron (squared edge 2); axis through the corner `(1, 0, 0)`. -/
def octahedron : Solid := ⟨triBody octCorners 2, ![1, 0, 0]⟩
/-- The term: the number of distinct angles round the axis of the nodes of whole shell `n` (all corners of its pieces,
the turned window pieces included; nodes on the axis left out). -/
noncomputable def angleCount (s : Solid) (n : ℕ) : ℕ := rayCount s.axis (wholeShellNodes s.body n)
/-- The octahedron formula. -/
def octahedronFormula (n : ℕ) : ℕ :=
  4 * (1 + (∑ m ∈ (Finset.Icc 2 (n + 1)).filter Even, m.totient) + ∑ m ∈ (Finset.Icc 3 (2 * n + 3)).filter Odd, m.totient)
/-- The tetrahedron formula. -/
def tetrahedronFormula (n : ℕ) : ℕ :=
  3 * (1 + (∑ m ∈ Finset.Icc 2 (n + 1), m.totient) + (∑ m ∈ (Finset.Icc (n + 2) (2 * n + 3)).filter Odd, m.totient)
    + ∑ m ∈ (Finset.Icc (n + 2) (2 * n)).filter (fun m => Even m ∧ (m % 6 = 2 * n % 6 ∨ m % 6 = (2 * n + 4) % 6)),
      m.totient)
/-- The icosahedron formula: 50 for whole shell 0; for `n ≥ 1`,
`10 (⌊9n²/2⌋ + 2n + 4 - 2 [3 ∣ n] + Σ_{m=3}^{n+1} φ(m) + Σ_{odd m ∈ [n+2, 2n+3]} φ(m))`. -/
def icosahedronFormula (n : ℕ) : ℕ :=
  if n = 0 then 50 else
    10 * (9 * n ^ 2 / 2 + 2 * n + 4 - (if 3 ∣ n then 2 else 0) + (∑ m ∈ Finset.Icc 3 (n + 1), m.totient)
      + ∑ m ∈ (Finset.Icc (n + 2) (2 * n + 3)).filter Odd, m.totient)
/-- The number of `1 ≤ r ≤ m / 4` prime to `m`. -/
def quarter (m : ℕ) : ℕ := ((Finset.Icc 1 (m / 4)).filter (fun r => Nat.Coprime r m)).card
/-- The cube formula. -/
def cubeFormula (n : ℕ) : ℕ :=
  6 * (1 + (∑ m ∈ Finset.Icc 2 (2 * n + 3), m.totient) + 2 * ∑ m ∈ (Finset.Icc (2 * n + 5) (4 * n + 5)).filter Odd, quarter m)
/-- The five corners of the icosahedron next to the axis corner `A = (φ, 0, 1)`. -/
noncomputable def icoBeam : Fin 5 → P3 := ![![0, 1, φ], ![0, -1, φ], ![1, -φ, 0], ![φ, 0, -1], ![1, φ, 0]]
/-- The projection of the corner `icoBeam k` on the plane perpendicular to the axis. -/
noncomputable def icoP (k : Fin 5) : P3 := perp icosahedron.axis (icoBeam k)
/-- The reference node of the icosahedron: `(2/3) A + (1/3) icoBeam 0`. -/
noncomputable def icoRef : P3 := (2 / 3 : ℝ) • icosahedron.axis + (1 / 3 : ℝ) • icoBeam 0
/-- The moves of the outward pieces of whole shell `n` that come from one body piece: the piece moved by
`(2/3) (a T1 + b T2 + c T3)`, `a + b + c = n` (`shellNodes`). -/
def outwardMoves (n : ℕ) : Set (ℕ × ℕ × ℕ) := {k | k.1 + k.2.1 + k.2.2 = n}
/-- The moves of the inward pieces of whole shell `n` that come from one body piece: the turned window piece moved by
`(2/3) (a T1 + b T2 + c T3)`, `a + b + c = n - 1` (`windowNodes`); none for `n = 0`. -/
def inwardMoves (n : ℕ) : Set (ℕ × ℕ × ℕ) := {k | k.1 + k.2.1 + k.2.2 + 1 = n}
/-- The body pieces of a solid, one for each body tetrahedron, named by its corners `T1, T2, T3` in any order. -/
def bodyPieces (s : Solid) : Set (Set P3) := {F | ∃ T ∈ s.body, F = {T.1, T.2.1, T.2.2}}
-- END DEFINITIONS
theorem icosahedron_terms : (List.range 13).map (angleCount icosahedron) =
    [50, 160, 380, 680, 1140, 1700, 2280, 3100, 3980, 4900, 6020, 7220, 8440] := by
  sorry
theorem octahedron_formula (n : ℕ) : angleCount octahedron n = octahedronFormula n := by
  sorry
theorem tetrahedron_formula (n : ℕ) : angleCount tetrahedron n = tetrahedronFormula n := by
  sorry
theorem cube_formula (n : ℕ) : angleCount cube n = cubeFormula n := by
  sorry
theorem face_planes : ∀ c ∈ cubeCentres, ∀ v ∈ cubeCorners, v ⬝ᵥ c ≤ c ⬝ᵥ c := by
  sorry
theorem icosahedron_nearest_corners :
    (∀ k, icoBeam k ∈ icoCorners ∧ icoBeam k ⬝ᵥ icosahedron.axis = φ ∧
      (2 / 3 : ℝ) • icoBeam k ∈ shellNodes icosahedron.body 0) ∧
    (∀ v ∈ icoCorners, v ⬝ᵥ v = icosahedron.axis ⬝ᵥ icosahedron.axis) ∧
    (∀ v ∈ icoCorners, v ≠ icosahedron.axis → (∀ k, v ≠ icoBeam k) → v ⬝ᵥ icosahedron.axis < φ) := by
  sorry
theorem icosahedron_reference :
    icoRef ∈ shellNodes icosahedron.body 0 ∧ perp icosahedron.axis icoRef ≠ 0 ∧
    (∀ X ∈ shellNodes icosahedron.body 0, perp icosahedron.axis X ≠ 0 →
      perp icosahedron.axis icoRef ⬝ᵥ perp icosahedron.axis icoRef ≤ perp icosahedron.axis X ⬝ᵥ perp icosahedron.axis X ∧
      (perp icosahedron.axis X ⬝ᵥ perp icosahedron.axis X = perp icosahedron.axis icoRef ⬝ᵥ perp icosahedron.axis icoRef →
        X ⬝ᵥ icosahedron.axis ≤ icoRef ⬝ᵥ icosahedron.axis)) ∧
    ray (perp icosahedron.axis icoRef) = ray (icoP 0) := by
  sorry
theorem icosahedron_opening (k : Fin 5) :
    0 < icoP 0 ⬝ᵥ icoP 0 ∧ icoP k ⬝ᵥ icoP k = icoP 0 ⬝ᵥ icoP 0 ∧
    icoP 0 ⬝ᵥ icoP k = (icoP 0 ⬝ᵥ icoP 0) * Real.cos (2 * Real.pi * (k.val : ℝ) / 5) ∧
    (k = 1 ∨ k = 2 → 0 < (icoP 0 ⨯₃ icoP k) ⬝ᵥ icosahedron.axis) ∧
    (k = 3 ∨ k = 4 → (icoP 0 ⨯₃ icoP k) ⬝ᵥ icosahedron.axis < 0) := by
  sorry
/-- DICTO's half-shell law: per body piece, whole shell `n` has `(n + 1)(n + 2)/2` outward pieces and `n(n + 1)/2`
inward pieces; the inward pieces of whole shell `n + 1` are counted as the outward pieces of whole shell `n`; outward to
inward is `(n + 2) : n`; together `(n + 1)²`. -/
theorem half_shell_law (n : ℕ) :
    (outwardMoves n).ncard = (n + 1) * (n + 2) / 2 ∧ (inwardMoves n).ncard = n * (n + 1) / 2 ∧
    inwardMoves (n + 1) = outwardMoves n ∧ n * (outwardMoves n).ncard = (n + 2) * (inwardMoves n).ncard ∧
    (outwardMoves n).ncard + (inwardMoves n).ncard = (n + 1) ^ 2 := by
  sorry
/-- The body pieces: 20 for the icosahedron, 24 for the cube, 4 for the tetrahedron, 8 for the octahedron. With `half_shell_law`, whole shell `n` of a solid with `P` body pieces has `P (n + 1)(n + 2)/2` outward and
`P n(n + 1)/2` inward pieces. -/
theorem body_pieces : (bodyPieces icosahedron).ncard = 20 ∧ (bodyPieces cube).ncard = 24 ∧ (bodyPieces tetrahedron).ncard = 4 ∧ (bodyPieces octahedron).ncard = 8 := by
  sorry
/-- The icosahedron formula holds for every whole shell. -/
theorem icosahedron_formula (n : ℕ) : angleCount icosahedron n = icosahedronFormula n := by
  sorry

end HeptaShells
