module
public import Mathlib
@[expose] public section
/-!
# Angles round the axis, shell by shell: the heptahedra builds of the five Platonic solids (statements)

Statement surface: definitions and theorem statements only, every proof `sorry`; the proofs are in `Solution.lean`.
Source: DICTO, *The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space*, paper #126,
Version 4 (DICTO DOI: 10.5281/zenodo.24830778; all versions: 10.5281/zenodo.24698637): the pieces, the shells and the turned
window fillers (Theorems 7-8). The angle counts are new in this entry.

**The pieces** (paper #126). Join the centre `O` of a Platonic solid to its faces: one tetrahedron `O, T1, T2, T3` per
triangle face (`T1, T2, T3` its corners), and for the cube and the dodecahedron one tetrahedron per edge of each face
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

**The count.** The axis is the line from `O` through a corner `A` of the solid: `(φ, 0, 1/φ)` for the dodecahedron,
`(φ, 0, 1)` for the icosahedron, `(1, 1, 1)` for the cube and the tetrahedron, `(1, 0, 0)` for the octahedron. The angle
of a node round the axis is the ray of its projection on the plane through `O` perpendicular to the axis (`perp`,
`ray`); nodes on the axis have no angle and are left out. `angleCount s n` is the number of distinct angles of the
nodes of whole shell `n` (`Set.ncard`, which is 0 for an infinite set: every value stated below is positive).

**Statements.** `dodecahedron_terms` (whole shells 0 to 13) and `icosahedron_terms` (whole shells 0 to 12): the terms.
`octahedron_formula`, `tetrahedron_formula`, `cube_formula`: the term of every whole shell as a sum of Euler's totient.
`icosahedron_nearest_corners`, `icosahedron_reference`, `icosahedron_opening`: the five corners of the icosahedron
next to `A` lie at 0°, 72°, 144°, 216°, 288° round the axis, counter-clockwise seen from `A`, with 0° at the reference
node (a node of shell 0, the body). `face_planes`: the stated face centres of the cube and the dodecahedron are the feet
of the face planes.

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
/-- The corners of the dodecahedron: `(±1, ±1, ±1)`, and `(0, ±1/φ, ±φ)` and its cyclic shifts. -/
def dodCorners : Set P3 :=
  cubeCorners ∪ {v | ∃ s t : ℝ, pm s ∧ pm t ∧ (v = ![0, s / φ, t * φ] ∨ v = ![s / φ, t * φ, 0] ∨ v = ![t * φ, 0, s / φ])}
/-- The face centres of the cube. -/
def cubeCentres : Set P3 := octCorners
/-- The face centres of the dodecahedron: `(φ/√5) (±1, 0, ±φ)` and its cyclic shifts. -/
def dodCentres : Set P3 :=
  {v | ∃ s t : ℝ, pm s ∧ pm t ∧ (v = (φ / √5) • ![s, 0, t * φ] ∨ v = (φ / √5) • ![t * φ, s, 0] ∨ v = (φ / √5) • ![0, t * φ, s])}
/-- A tetrahedron `O, T1, T2, T3` with its corner `O` at the centre: the triple `(T1, T2, T3)`. -/
abbrev Tet := P3 × P3 × P3
/-- The squared distance. -/
def dist2 (u v : P3) : ℝ := (u - v) ⬝ᵥ (u - v)
/-- The body tetrahedra of a solid with triangle faces: `T1, T2, T3` are three corners pairwise at edge length
(squared edge length `e2`), the corners of a face. -/
def triBody (V : Set P3) (e2 : ℝ) : Set Tet :=
  {T | T.1 ∈ V ∧ T.2.1 ∈ V ∧ T.2.2 ∈ V ∧ dist2 T.1 T.2.1 = e2 ∧ dist2 T.1 T.2.2 = e2 ∧ dist2 T.2.1 T.2.2 = e2}
/-- The body tetrahedra of a solid with square or pentagon faces: `T1` is a face centre (`C`), and `T2, T3` are two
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
/-- The dodecahedron (edge `2/φ`); axis through the corner `(φ, 0, 1/φ)`. -/
noncomputable def dodecahedron : Solid := ⟨polyBody dodCorners dodCentres ((2 / φ) ^ 2), ![φ, 0, 1 / φ]⟩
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
/-- The dodecahedron bound: 162 for whole shell 0; for `n ≥ 1`,
`12 Ψ(n) + 216 n² + 258 n + 129 + 3 (-1)ⁿ - 120 [3 ∣ n]`, `Ψ(n) = Σ_{m=2}^{n+1} φ(m) + Σ_{odd m ∈ [n+2, 2n+3]} φ(m)`. -/
def dodecahedronBound (n : ℕ) : ℤ :=
  if n = 0 then 162 else
    12 * (((∑ m ∈ Finset.Icc 2 (n + 1), m.totient) + ∑ m ∈ (Finset.Icc (n + 2) (2 * n + 3)).filter Odd, m.totient : ℕ) : ℤ)
      + 216 * n ^ 2 + 258 * n + 129 + 3 * (-1) ^ n - 120 * (if 3 ∣ n then 1 else 0)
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
/-- `x.1 + x.2 φ`. -/
noncomputable def zφ (x : ℤ × ℤ) : ℝ := x.1 + x.2 * φ
/-- The 60 body tetrahedra `(T1, T2, T3)` of the dodecahedron (`T1` the centre of a face, `T2 T3` an edge of that face):
a row lists 5 times the coordinates of `T1`, `T2`, `T3`, each coordinate `a + b φ` as `a + 8, b + 8`. -/
def dodTable : List (List ℕ) := [
  [10, 9, 8, 8, 9, 11, 13, 8, 13, 8, 13, 8, 8, 8, 3, 13, 8, 13],
  [10, 9, 8, 8, 9, 11, 13, 8, 13, 8, 13, 8, 8, 13, 8, 8, 3, 13],
  [10, 9, 8, 8, 9, 11, 13, 8, 3, 8, 13, 8, 8, 13, 8, 8, 3, 13],
  [10, 9, 8, 8, 9, 11, 13, 8, 3, 8, 13, 8, 8, 8, 13, 3, 8, 13],
  [10, 9, 8, 8, 9, 11, 8, 8, 3, 13, 8, 13, 8, 8, 13, 3, 8, 13],
  [9, 11, 10, 9, 8, 8, 13, 8, 13, 8, 13, 8, 3, 13, 8, 13, 8, 8],
  [9, 11, 10, 9, 8, 8, 13, 8, 13, 8, 13, 8, 8, 13, 8, 8, 3, 13],
  [9, 11, 10, 9, 8, 8, 13, 8, 13, 8, 3, 8, 3, 13, 8, 13, 8, 8],
  [9, 11, 10, 9, 8, 8, 13, 8, 13, 8, 3, 8, 8, 13, 8, 8, 13, 3],
  [9, 11, 10, 9, 8, 8, 8, 13, 8, 8, 3, 13, 8, 13, 8, 8, 13, 3],
  [8, 8, 9, 11, 10, 9, 13, 8, 13, 8, 13, 8, 8, 8, 3, 13, 8, 13],
  [8, 8, 9, 11, 10, 9, 13, 8, 13, 8, 13, 8, 3, 13, 8, 13, 8, 8],
  [8, 8, 9, 11, 10, 9, 3, 8, 13, 8, 13, 8, 8, 8, 3, 13, 8, 13],
  [8, 8, 9, 11, 10, 9, 3, 8, 13, 8, 13, 8, 13, 3, 8, 13, 8, 8],
  [8, 8, 9, 11, 10, 9, 3, 13, 8, 13, 8, 8, 13, 3, 8, 13, 8, 8],
  [10, 9, 8, 8, 7, 5, 13, 8, 13, 8, 3, 8, 8, 8, 3, 13, 8, 3],
  [10, 9, 8, 8, 7, 5, 13, 8, 13, 8, 3, 8, 8, 13, 8, 8, 13, 3],
  [10, 9, 8, 8, 7, 5, 13, 8, 3, 8, 3, 8, 8, 13, 8, 8, 13, 3],
  [10, 9, 8, 8, 7, 5, 13, 8, 3, 8, 3, 8, 8, 8, 13, 3, 8, 3],
  [10, 9, 8, 8, 7, 5, 8, 8, 3, 13, 8, 3, 8, 8, 13, 3, 8, 3],
  [7, 5, 10, 9, 8, 8, 3, 8, 13, 8, 13, 8, 8, 3, 8, 8, 3, 13],
  [7, 5, 10, 9, 8, 8, 3, 8, 13, 8, 13, 8, 13, 3, 8, 13, 8, 8],
  [7, 5, 10, 9, 8, 8, 3, 8, 13, 8, 3, 8, 13, 3, 8, 13, 8, 8],
  [7, 5, 10, 9, 8, 8, 3, 8, 13, 8, 3, 8, 8, 3, 8, 8, 13, 3],
  [7, 5, 10, 9, 8, 8, 8, 3, 8, 8, 3, 13, 8, 3, 8, 8, 13, 3],
  [8, 8, 7, 5, 10, 9, 13, 8, 3, 8, 13, 8, 3, 13, 8, 3, 8, 8],
  [8, 8, 7, 5, 10, 9, 13, 8, 3, 8, 13, 8, 8, 8, 13, 3, 8, 13],
  [8, 8, 7, 5, 10, 9, 3, 8, 3, 8, 13, 8, 8, 8, 13, 3, 8, 13],
  [8, 8, 7, 5, 10, 9, 3, 8, 3, 8, 13, 8, 13, 3, 8, 3, 8, 8],
  [8, 8, 7, 5, 10, 9, 3, 13, 8, 3, 8, 8, 13, 3, 8, 3, 8, 8],
  [6, 7, 8, 8, 9, 11, 3, 8, 13, 8, 13, 8, 8, 8, 3, 13, 8, 13],
  [6, 7, 8, 8, 9, 11, 3, 8, 13, 8, 13, 8, 8, 3, 8, 8, 3, 13],
  [6, 7, 8, 8, 9, 11, 3, 8, 3, 8, 13, 8, 8, 3, 8, 8, 3, 13],
  [6, 7, 8, 8, 9, 11, 3, 8, 3, 8, 13, 8, 8, 8, 13, 3, 8, 13],
  [6, 7, 8, 8, 9, 11, 8, 8, 3, 13, 8, 13, 8, 8, 13, 3, 8, 13],
  [9, 11, 6, 7, 8, 8, 13, 8, 3, 8, 13, 8, 8, 13, 8, 8, 3, 13],
  [9, 11, 6, 7, 8, 8, 13, 8, 3, 8, 13, 8, 3, 13, 8, 3, 8, 8],
  [9, 11, 6, 7, 8, 8, 13, 8, 3, 8, 3, 8, 3, 13, 8, 3, 8, 8],
  [9, 11, 6, 7, 8, 8, 13, 8, 3, 8, 3, 8, 8, 13, 8, 8, 13, 3],
  [9, 11, 6, 7, 8, 8, 8, 13, 8, 8, 3, 13, 8, 13, 8, 8, 13, 3],
  [8, 8, 9, 11, 6, 7, 13, 8, 13, 8, 3, 8, 3, 13, 8, 13, 8, 8],
  [8, 8, 9, 11, 6, 7, 13, 8, 13, 8, 3, 8, 8, 8, 3, 13, 8, 3],
  [8, 8, 9, 11, 6, 7, 3, 8, 13, 8, 3, 8, 8, 8, 3, 13, 8, 3],
  [8, 8, 9, 11, 6, 7, 3, 8, 13, 8, 3, 8, 13, 3, 8, 13, 8, 8],
  [8, 8, 9, 11, 6, 7, 3, 13, 8, 13, 8, 8, 13, 3, 8, 13, 8, 8],
  [6, 7, 8, 8, 7, 5, 3, 8, 13, 8, 3, 8, 8, 8, 3, 13, 8, 3],
  [6, 7, 8, 8, 7, 5, 3, 8, 13, 8, 3, 8, 8, 3, 8, 8, 13, 3],
  [6, 7, 8, 8, 7, 5, 3, 8, 3, 8, 3, 8, 8, 8, 13, 3, 8, 3],
  [6, 7, 8, 8, 7, 5, 3, 8, 3, 8, 3, 8, 8, 3, 8, 8, 13, 3],
  [6, 7, 8, 8, 7, 5, 8, 8, 3, 13, 8, 3, 8, 8, 13, 3, 8, 3],
  [7, 5, 6, 7, 8, 8, 3, 8, 3, 8, 13, 8, 8, 3, 8, 8, 3, 13],
  [7, 5, 6, 7, 8, 8, 3, 8, 3, 8, 13, 8, 13, 3, 8, 3, 8, 8],
  [7, 5, 6, 7, 8, 8, 3, 8, 3, 8, 3, 8, 13, 3, 8, 3, 8, 8],
  [7, 5, 6, 7, 8, 8, 3, 8, 3, 8, 3, 8, 8, 3, 8, 8, 13, 3],
  [7, 5, 6, 7, 8, 8, 8, 3, 8, 8, 3, 13, 8, 3, 8, 8, 13, 3],
  [8, 8, 7, 5, 6, 7, 13, 8, 3, 8, 3, 8, 3, 13, 8, 3, 8, 8],
  [8, 8, 7, 5, 6, 7, 13, 8, 3, 8, 3, 8, 8, 8, 13, 3, 8, 3],
  [8, 8, 7, 5, 6, 7, 3, 8, 3, 8, 3, 8, 8, 8, 13, 3, 8, 3],
  [8, 8, 7, 5, 6, 7, 3, 8, 3, 8, 3, 8, 13, 3, 8, 3, 8, 8],
  [8, 8, 7, 5, 6, 7, 3, 13, 8, 3, 8, 8, 13, 3, 8, 3, 8, 8]]
/-- Corner `k` (0, 1, 2) of a row of `dodTable`. -/
noncomputable def ptRow (r : List ℕ) (k : ℕ) : P3 :=
  (1 / 5 : ℝ) • ![zφ ((r.getD (6 * k) 0 : ℤ) - 8, (r.getD (6 * k + 1) 0 : ℤ) - 8),
    zφ ((r.getD (6 * k + 2) 0 : ℤ) - 8, (r.getD (6 * k + 3) 0 : ℤ) - 8),
    zφ ((r.getD (6 * k + 4) 0 : ℤ) - 8, (r.getD (6 * k + 5) 0 : ℤ) - 8)]
/-- The cone of body tetrahedron `i` of the dodecahedron: its corners `T1, T2, T3`. -/
noncomputable def dodCone (i : Fin 60) : Fin 3 → P3 :=
  ![ptRow (dodTable.getD i []) 0, ptRow (dodTable.getD i []) 1, ptRow (dodTable.getD i []) 2]
/-- `φ ·` (cone `j`) lies in the rational span of cone `i` and the line `ℚ(φ) A` of the axis: for every corner `G` of
cone `j`, a nonzero whole multiple of `φ G` is a whole combination of the corners of cone `i`, `A` and `φ A`. -/
def GoldenIncl (A : P3) (Gi Gj : Fin 3 → P3) : Prop :=
  ∀ k : Fin 3, ∃ (m : ℤ) (c : Fin 3 → ℤ) (a b : ℤ), m ≠ 0 ∧
    (m : ℝ) • (φ • Gj k) = ∑ l, (c l : ℝ) • Gi l + (a : ℝ) • A + (b : ℝ) • (φ • A)
/-- Cone `i` lies in the rational span of `φ ·` (cone `j`) and the line of the axis. -/
def GoldenInclRev (A : P3) (Gi Gj : Fin 3 → P3) : Prop :=
  ∀ k : Fin 3, ∃ (m : ℤ) (c : Fin 3 → ℤ) (a b : ℤ), m ≠ 0 ∧
    (m : ℝ) • Gi k = ∑ l, (c l : ℝ) • (φ • Gj l) + (a : ℝ) • A + (b : ℝ) • (φ • A)
/-- Cone `j` lies in the rational span of cone `i` and the line of the axis. -/
def RationalIncl (A : P3) (Gi Gj : Fin 3 → P3) : Prop :=
  ∀ k : Fin 3, ∃ (m : ℤ) (c : Fin 3 → ℤ) (a b : ℤ), m ≠ 0 ∧
    (m : ℝ) • Gj k = ∑ l, (c l : ℝ) • Gi l + (a : ℝ) • A + (b : ℝ) • (φ • A)
/-- 48 ordered pairs `(i, j)` of cones of the dodecahedron, neither holding the axis corner, with `V_i = φ V_j` (`V` the
rational span of a cone modulo the axis line: the lattice of its projection along the axis). -/
def goldenPairs : List (Fin 60 × Fin 60) := [
  (16, 4), (17, 4), (31, 4), (32, 4), (25, 7), (26, 7), (42, 7), (43, 7), (10, 13), (10, 21), (10, 37), (10, 55),
  (11, 13), (11, 21), (11, 37), (11, 55), (57, 13), (58, 13), (16, 19), (16, 34), (16, 49), (17, 19), (17, 34), (17, 49),
  (31, 19), (32, 19), (57, 21), (58, 21), (25, 28), (25, 40), (25, 51), (26, 28), (26, 40), (26, 51), (42, 28), (43, 28),
  (31, 34), (31, 49), (32, 34), (32, 49), (57, 37), (58, 37), (42, 40), (43, 40), (42, 51), (43, 51), (57, 55), (58, 55)]
/-- 48 pairs `(i, j)` of such cones with `V_i = V_j`. -/
def rationalPairs : List (Fin 60 × Fin 60) := [
  (0, 47), (3, 45), (4, 19), (4, 34), (4, 49), (5, 52), (7, 28), (7, 40), (7, 51), (8, 50), (10, 11), (10, 57),
  (10, 58), (11, 57), (11, 58), (12, 56), (13, 21), (13, 37), (13, 55), (14, 59), (15, 33), (16, 17), (16, 31), (16, 32),
  (17, 31), (17, 32), (18, 30), (19, 34), (19, 49), (20, 38), (21, 37), (21, 55), (22, 36), (25, 26), (25, 42), (25, 43),
  (26, 42), (26, 43), (27, 41), (28, 40), (28, 51), (29, 44), (31, 32), (34, 49), (37, 55), (40, 51), (42, 43), (57, 58)]
-- END DEFINITIONS
theorem dodecahedron_terms : (List.range 14).map (angleCount dodecahedron) =
    [162, 648, 1596, 2844, 4788, 7176, 9624, 12936, 16692, 20652, 25284, 30456, 35580, 41892] := by
  sorry
theorem icosahedron_terms : (List.range 13).map (angleCount icosahedron) =
    [50, 160, 380, 680, 1140, 1700, 2280, 3100, 3980, 4900, 6020, 7220, 8440] := by
  sorry
theorem octahedron_formula (n : ℕ) : angleCount octahedron n = octahedronFormula n := by
  sorry
theorem tetrahedron_formula (n : ℕ) : angleCount tetrahedron n = tetrahedronFormula n := by
  sorry
theorem cube_formula (n : ℕ) : angleCount cube n = cubeFormula n := by
  sorry
theorem face_planes : (∀ c ∈ dodCentres, ∀ v ∈ dodCorners, v ⬝ᵥ c ≤ c ⬝ᵥ c) ∧
    (∀ c ∈ cubeCentres, ∀ v ∈ cubeCorners, v ⬝ᵥ c ≤ c ⬝ᵥ c) := by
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
/-- The body pieces: 60 for the dodecahedron, 20 for the icosahedron, 24 for the cube, 4 for the tetrahedron, 8 for the
octahedron. With `half_shell_law`, whole shell `n` of a solid with `P` body pieces has `P (n + 1)(n + 2)/2` outward and
`P n(n + 1)/2` inward pieces. -/
theorem body_pieces : (bodyPieces dodecahedron).ncard = 60 ∧ (bodyPieces icosahedron).ncard = 20 ∧
    (bodyPieces cube).ncard = 24 ∧ (bodyPieces tetrahedron).ncard = 4 ∧ (bodyPieces octahedron).ncard = 8 := by
  sorry
/-- The golden cone pairs of the dodecahedron: the rows of `dodTable` are body tetrahedra; for the 48 pairs of
`goldenPairs`, `V_i = φ V_j`; for the 48 pairs of `rationalPairs`, `V_i = V_j`; the 96 pairs are distinct. -/
theorem dodecahedron_golden_pairs :
    (∀ i : Fin 60, (dodCone i 0, dodCone i 1, dodCone i 2) ∈ dodecahedron.body) ∧
    (∀ p ∈ goldenPairs, GoldenIncl dodecahedron.axis (dodCone p.1) (dodCone p.2) ∧
      GoldenInclRev dodecahedron.axis (dodCone p.1) (dodCone p.2)) ∧
    (∀ p ∈ rationalPairs, RationalIncl dodecahedron.axis (dodCone p.1) (dodCone p.2) ∧
      RationalIncl dodecahedron.axis (dodCone p.2) (dodCone p.1)) ∧
    goldenPairs.length = 48 ∧ rationalPairs.length = 48 ∧ (goldenPairs ++ rationalPairs).Nodup := by
  sorry
/-- The icosahedron formula holds for every whole shell. -/
theorem icosahedron_formula (n : ℕ) : angleCount icosahedron n = icosahedronFormula n := by
  sorry

/-- The dodecahedron bound holds for every whole shell. -/
theorem dodecahedron_bound (n : ℕ) : (angleCount dodecahedron n : ℤ) ≤ dodecahedronBound n := by
  sorry

end HeptaShells
