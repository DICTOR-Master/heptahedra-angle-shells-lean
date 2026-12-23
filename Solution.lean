module

public import Mathlib
public import HeptaAngles.Opening
public import HeptaAngles.Checks
public import HeptaFormula.Whole
public import HeptaFormula.NodeCond
public import HeptaFormula.IcoCount
public import HeptaFormula.DodBound
public import HeptaGnomon.WTerms.I0
public import HeptaGnomon.WTerms.I1
public import HeptaGnomon.WTerms.I2
public import HeptaGnomon.WTerms.I3
public import HeptaGnomon.WTerms.I4
public import HeptaGnomon.WTerms.I5
public import HeptaGnomon.WTerms.I6
public import HeptaGnomon.WTerms.I7
public import HeptaGnomon.WTerms.I8
public import HeptaGnomon.WTerms.I9
public import HeptaGnomon.WTerms.I10
public import HeptaGnomon.WTerms.I11
public import HeptaGnomon.WTerms.I12
public import HeptaGnomon.WTerms.D0
public import HeptaGnomon.WTerms.D1
public import HeptaGnomon.WTerms.D2
public import HeptaGnomon.WTerms.D3
public import HeptaGnomon.WTerms.D4
public import HeptaGnomon.WTerms.D5
public import HeptaGnomon.WTerms.D6
public import HeptaGnomon.WTerms.D7
public import HeptaGnomon.WTerms.D8
public import HeptaGnomon.WTerms.D9
public import HeptaGnomon.WTerms.D10
public import HeptaGnomon.WTerms.D11
public import HeptaGnomon.WTerms.D12
public import HeptaGnomon.WTerms.D13

@[expose] public section

/-!
# Angles round the axis, shell by shell: the heptahedra builds of the five Platonic solids (proofs)

The definitions and statements of `Challenge.lean`, word for word, with proofs. Source: DICTO, *The DICTO Heptahedra:
Every Tetrahedron Cut at Three Corners by a Third Fills Space*, paper #126, Version 4 (DICTO DOI: 10.5281/zenodo.24830778; all
versions: 10.5281/zenodo.24698637): the pieces, the shells and the turned window fillers (Theorems 7-8). The angle
counts are new in this entry.

The library (`HeptaAngles`, `HeptaFormula`, `HeptaGnomon`) proves the counts for an exact model with coordinates in
`ℤ[φ]`. The section `Bridge` below shows that the real definitions of this file are that model: the real corner sets
are the images of the exact lists (`mem_ico`, `mem_dod`, ...; the map `ℤ[φ] → ℝ` is injective), the real bodies are the
exact bodies up to the order of `T1, T2, T3` and a common scale (`tri_rel`, `poly_rel`), the real nodes of shell `n` are
the exact nodes divided by a positive number (`nodes_bridge`; for whole shells, with the turned window pieces,
`wnodes_bridge`), and two projections span the same ray exactly when the
library's exact direction keys agree (`count_bridge`, from `HeptaAngles.dirKey_iff_par`).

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
/-! ## The bridge: the definitions above are the real images of the exact `ℤ[φ]` model of the library `HeptaAngles` -/
namespace Bridge
open HeptaAngles hiding Tet dist2 triBody polyBody Solid dodecahedron icosahedron cube tetrahedron octahedron angleCount icoRef
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

/-- The real point of an exact vector. -/
noncomputable def evV (u : ZV) : P3 := ![ev u.1, ev u.2.1, ev u.2.2]

lemma div_phi (x : ℝ) : x / φ = x * (φ - 1) := by
  rw [div_eq_iff Real.goldenRatio_ne_zero]; linear_combination (-x) * Real.goldenRatio_sq

lemma one_div_phi : 1 / φ = φ - 1 := by rw [div_phi, one_mul]

lemma sqrt5_eq : √5 = 2 * φ - 1 := by
  rw [show φ = (1 + √5) / 2 from rfl]; ring

lemma two_phi_ne : 2 * φ - 1 ≠ 0 := by
  have := Real.one_lt_goldenRatio; intro h; linarith

lemma gam_pos : 0 < φ / √5 := div_pos Real.goldenRatio_pos (Real.sqrt_pos.mpr (by norm_num))

lemma gam : φ / √5 * ev (2, 1) = ev (1, 1) := by
  rw [sqrt5_eq]; simp only [ev]; push_cast
  rw [div_mul_eq_mul_div, div_eq_iff two_phi_ne]; linear_combination (-1) * Real.goldenRatio_sq

lemma five_gam : (5 : ℝ) * (φ / √5) = ev (2, 1) := by
  rw [sqrt5_eq]; simp only [ev]; push_cast
  rw [mul_div_assoc', div_eq_iff two_phi_ne]; linear_combination (-2) * Real.goldenRatio_sq

lemma vec_eq {a b c : ℝ} {u : ZV} (h1 : a = ev u.1) (h2 : b = ev u.2.1) (h3 : c = ev u.2.2) : ![a, b, c] = evV u := by
  subst h1 h2 h3; rfl

/-- Closes scalar goals `x = ev u` for explicit `u`. -/
macro "evs" : tactic =>
  `(tactic| (simp [ev, zI, sgnP, gPhi, gInv, zpZsmul, div_phi] <;> try ring))

lemma dot3 (u v : P3) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := vec3_dotProduct u v

lemma evV_dot (u v : ZV) : evV u ⬝ᵥ evV v = ev (zvDot u v) := by
  simp [evV, zvDot]; ring

lemma evV_zero : evV zvZero = 0 := by
  ext i; fin_cases i <;> simp [evV, zvZero, ev]

lemma evV_injective : Function.Injective evV := by
  intro u v h
  have h0 : ev u.1 = ev v.1 := by simpa [evV] using congrFun h 0
  have h1 : ev u.2.1 = ev v.2.1 := by simpa [evV] using congrFun h 1
  have h2 : ev u.2.2 = ev v.2.2 := by simpa [evV] using congrFun h 2
  exact Prod.ext (ev_injective h0) (Prod.ext (ev_injective h1) (ev_injective h2))

lemma evV_sub (u v : ZV) : evV (zvSub u v) = evV u - evV v := by
  ext i; fin_cases i <;> simp [evV, zvSub]

lemma evV_smul (c : ZP) (u : ZV) : evV (zvSmul c u) = ev c • evV u := by
  ext i; fin_cases i <;> simp [evV, zvSmul]

lemma evV_nsmul (k : ℕ) (u : ZV) : evV (zvZsmul (k : ℤ) u) = (k : ℝ) • evV u := by
  ext i; fin_cases i <;> simp [evV, zvZsmul]

lemma evV_cross (u v : ZV) : evV u ⨯₃ evV v = evV (zvCross u v) := by
  rw [cross_apply]; exact vec_eq (by simp [evV, zvCross]) (by simp [evV, zvCross]) (by simp [evV, zvCross])

lemma evV_lin (T : HeptaAngles.Tet) (m1 m2 m3 : ℕ) :
    evV (lin T m1 m2 m3) = (m1 : ℝ) • evV T.1 + (m2 : ℝ) • evV T.2.1 + (m3 : ℝ) • evV T.2.2 := by
  ext i; fin_cases i <;> simp [evV, lin, zvAdd, zvZsmul]

lemma evV_proj (A u : ZV) : evV (proj A u) = ev (zvDot A A) • evV u - ev (zvDot u A) • evV A := by
  ext i; fin_cases i <;> simp [evV, proj, zvSub, zvSmul]

lemma dist2_ev (u v : ZV) : dist2 (evV u) (evV v) = ev (HeptaAngles.dist2 u v) := by
  unfold dist2 HeptaAngles.dist2; rw [← evV_sub, evV_dot]

lemma dotAA_pos {A : ZV} (hA : A ≠ zvZero) : 0 < ev (zvDot A A) := by
  simp only [zvDot, ev_add, ev_mul]
  by_contra h
  push Not at h
  apply hA
  rw [zv_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [mul_self_nonneg (ev A.1), mul_self_nonneg (ev A.2.1), mul_self_nonneg (ev A.2.2)]

/-! ### Nodes -/

/-- `(1/3) (m1 T1 + m2 T2 + m3 T3)`. -/
noncomputable def rnode (T : Tet) (m1 m2 m3 : ℕ) : P3 :=
  (1 / 3 : ℝ) • ((m1 : ℝ) • T.1 + (m2 : ℝ) • T.2.1 + (m3 : ℝ) • T.2.2)

lemma pieceCorners_iff (T : Tet) (Y : P3) : Y ∈ pieceCorners T ↔ ∃ o ∈ offs, Y = rnode T o.1 o.2.1 o.2.2 := by
  constructor
  · rintro (rfl | ⟨x, y, hx, hy, rfl⟩)
    · exact ⟨(0, 0, 0), by decide, by ext i; simp [rnode]⟩
    · fin_cases x <;> fin_cases y <;>
        first
        | exact absurd rfl hx
        | exact absurd rfl hy
        | (refine ⟨(2, 0, 0), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(2, 1, 0), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(2, 0, 1), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(0, 2, 0), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(1, 2, 0), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(0, 2, 1), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(0, 0, 2), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(1, 0, 2), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
        | (refine ⟨(0, 1, 2), by decide, ?_⟩; ext i; simp [rnode, vert]; ring1)
  · rintro ⟨o, ho, rfl⟩
    simp only [offs, offsOut, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by ext i; simp [rnode])
    · exact Or.inr ⟨1, 0, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨1, 2, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨1, 3, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨2, 1, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨2, 0, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨2, 3, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨3, 1, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨3, 2, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩
    · exact Or.inr ⟨3, 0, by decide, by decide, by ext i; simp [rnode, vert]; ring⟩

/-- The nodes of shell `n` of one tetrahedron. -/
def NodeSet (T : Tet) (n : ℕ) : Set P3 :=
  {X | ∃ a b c : ℕ, a + b + c = n ∧ ∃ o ∈ offs, X = rnode T (2 * a + o.1) (2 * b + o.2.1) (2 * c + o.2.2)}

lemma shellNodes_eq (B : Set Tet) (n : ℕ) : shellNodes B n = {X | ∃ T ∈ B, X ∈ NodeSet T n} := by
  ext X
  constructor
  · rintro ⟨T, hT, a, b, c, h, Y, hY, rfl⟩
    obtain ⟨o, ho, rfl⟩ := (pieceCorners_iff T Y).mp hY
    exact ⟨T, hT, a, b, c, h, o, ho, by ext i; simp [rnode]; ring⟩
  · rintro ⟨T, hT, a, b, c, h, o, ho, rfl⟩
    exact ⟨T, hT, a, b, c, h, rnode T o.1 o.2.1 o.2.2, (pieceCorners_iff T _).mpr ⟨o, ho, rfl⟩,
      by ext i; simp [rnode]; ring⟩

def s12 (T : Tet) : Tet := (T.2.1, T.1, T.2.2)
def s23 (T : Tet) : Tet := (T.1, T.2.2, T.2.1)

lemma offs_12 : ∀ o ∈ offs, (o.2.1, o.1, o.2.2) ∈ offs := by decide
lemma offs_23 : ∀ o ∈ offs, (o.1, o.2.2, o.2.1) ∈ offs := by decide

lemma sub12 (T : Tet) (n : ℕ) : NodeSet (s12 T) n ⊆ NodeSet T n := by
  rintro X ⟨a, b, c, h, o, ho, rfl⟩
  exact ⟨b, a, c, by omega, (o.2.1, o.1, o.2.2), offs_12 o ho, by ext i; simp [rnode, s12]; ring⟩

lemma sub23 (T : Tet) (n : ℕ) : NodeSet (s23 T) n ⊆ NodeSet T n := by
  rintro X ⟨a, b, c, h, o, ho, rfl⟩
  exact ⟨a, c, b, by omega, (o.1, o.2.2, o.2.1), offs_23 o ho, by ext i; simp [rnode, s23]; ring⟩

lemma eq12 (T : Tet) (n : ℕ) : NodeSet (s12 T) n = NodeSet T n :=
  Set.Subset.antisymm (sub12 T n) (sub12 (s12 T) n)

lemma eq23 (T : Tet) (n : ℕ) : NodeSet (s23 T) n = NodeSet T n :=
  Set.Subset.antisymm (sub23 T n) (sub23 (s23 T) n)

/-- The six orders of an exact tetrahedron. -/
def perms6 (T : HeptaAngles.Tet) : List HeptaAngles.Tet :=
  [(T.1, T.2.1, T.2.2), (T.1, T.2.2, T.2.1), (T.2.1, T.1, T.2.2), (T.2.1, T.2.2, T.1), (T.2.2, T.1, T.2.1),
    (T.2.2, T.2.1, T.1)]

noncomputable def evT (T : HeptaAngles.Tet) : Tet := (evV T.1, evV T.2.1, evV T.2.2)

def scT (c : ℝ) (T : Tet) : Tet := (c • T.1, c • T.2.1, c • T.2.2)

lemma NodeSet_perm {T T' : HeptaAngles.Tet} (h : T' ∈ perms6 T) (n : ℕ) : NodeSet (evT T') n = NodeSet (evT T) n := by
  obtain ⟨a, b, c⟩ := T
  simp only [perms6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact eq23 (evT (a, b, c)) n
  · exact eq12 (evT (a, b, c)) n
  · exact (eq23 (s12 (evT (a, b, c))) n).trans (eq12 (evT (a, b, c)) n)
  · exact (eq12 (s23 (evT (a, b, c))) n).trans (eq23 (evT (a, b, c)) n)
  · exact (eq12 (s23 (s12 (evT (a, b, c)))) n).trans ((eq23 (s12 (evT (a, b, c))) n).trans (eq12 (evT (a, b, c)) n))

lemma NodeSet_scT (c : ℝ) (T : Tet) (n : ℕ) (X : P3) : X ∈ NodeSet (scT c T) n ↔ ∃ Y ∈ NodeSet T n, X = c • Y := by
  constructor
  · rintro ⟨a, b, c', h, o, ho, rfl⟩
    exact ⟨_, ⟨a, b, c', h, o, ho, rfl⟩, by ext i; simp [rnode, scT]; ring⟩
  · rintro ⟨Y, ⟨a, b, c', h, o, ho, rfl⟩, rfl⟩
    exact ⟨a, b, c', h, o, ho, by ext i; simp [rnode, scT]; ring⟩

lemma mem_NodeSet_ev (T : HeptaAngles.Tet) (n : ℕ) (X : P3) :
    X ∈ NodeSet (evT T) n ↔ ∃ k ∈ comps n, ∃ o ∈ offs, X = (1 / 3 : ℝ) • evV (node T k o) := by
  constructor
  · rintro ⟨a, b, c, h, o, ho, rfl⟩
    refine ⟨(a, b, c), (mem_comps n _).mpr h, o, ho, ?_⟩
    rw [node, evV_lin]; rfl
  · rintro ⟨⟨a, b, c⟩, hk, o, ho, rfl⟩
    refine ⟨a, b, c, (mem_comps n _).mp hk, o, ho, ?_⟩
    rw [node, evV_lin]; rfl

/-- The real body is the exact body (scaled by `k`, in some order of `T1, T2, T3`). -/
def BodyRel (RB : Set Tet) (BL : List HeptaAngles.Tet) (k : ℝ) : Prop :=
  (∀ T ∈ RB, ∃ T' ∈ BL, ∃ T'' ∈ perms6 T', scT k T = evT T'') ∧ (∀ T' ∈ BL, scT (1 / k) (evT T') ∈ RB)

lemma inv_smul_smul' {k : ℝ} (hk : k ≠ 0) (x : P3) : (1 / k : ℝ) • (k • x) = x := by
  rw [smul_smul, one_div, inv_mul_cancel₀ hk, one_smul]

theorem nodes_bridge {RB : Set Tet} {BL : List HeptaAngles.Tet} {k : ℝ} (hk : 0 < k) (h : BodyRel RB BL k) (n : ℕ) :
    shellNodes RB n = {X | ∃ u ∈ nodes BL n, X = (1 / (3 * k)) • evV u} := by
  ext X
  rw [shellNodes_eq]
  constructor
  · rintro ⟨T, hT, hX⟩
    obtain ⟨T', hT', T'', hp, e⟩ := h.1 T hT
    have h1 : k • X ∈ NodeSet (scT k T) n := (NodeSet_scT k T n _).mpr ⟨X, hX, rfl⟩
    rw [e, NodeSet_perm hp] at h1
    obtain ⟨kk, hkk, o, ho, e2⟩ := (mem_NodeSet_ev T' n _).mp h1
    refine ⟨node T' kk o, (mem_nodes BL n _).mpr ⟨T', hT', kk, hkk, o, ho, rfl⟩, ?_⟩
    rw [← inv_smul_smul' hk.ne' X, e2, smul_smul]
    congr 1; field_simp
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨T', hT', kk, hkk, o, ho, rfl⟩ := (mem_nodes BL n _).mp hu
    refine ⟨scT (1 / k) (evT T'), h.2 T' hT', ?_⟩
    rw [NodeSet_scT]
    refine ⟨(1 / 3 : ℝ) • evV (node T' kk o), (mem_NodeSet_ev T' n _).mpr ⟨kk, hkk, o, ho, rfl⟩, ?_⟩
    rw [smul_smul]
    congr 1; field_simp


/-! ### Whole shells: the turned window pieces -/

/-- The nodes of whole shell `n` of one tetrahedron. -/
def WSet (T : Tet) (n : ℕ) : Set P3 := {X | ∃ m ∈ wcoef n, X = rnode T m.1 m.2.1 m.2.2}

/-- A corner of the turned piece, moved: `(2/3)(T1 + T2 + T3) - Y + (2/3)(a T1 + b T2 + c T3)`, `Y` the corner `o` of
the piece. -/
lemma win_eq (T : Tet) (a b c : ℕ) {o : ℕ × ℕ × ℕ} (ho : o ∈ offs) :
    (2 / 3 : ℝ) • (T.1 + T.2.1 + T.2.2) - rnode T o.1 o.2.1 o.2.2 +
      (2 / 3 : ℝ) • ((a : ℝ) • T.1 + (b : ℝ) • T.2.1 + (c : ℝ) • T.2.2) =
    rnode T (2 * a + (2 - o.1)) (2 * b + (2 - o.2.1)) (2 * c + (2 - o.2.2)) := by
  simp only [offs, offsOut, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext i; simp [rnode]; ring)

lemma mem_woffs {w : ℕ × ℕ × ℕ} (h : w ∈ woffs) : ∃ o ∈ offs, w = (2 - o.1, 2 - o.2.1, 2 - o.2.2) := by
  rw [woffs_eq, List.mem_map] at h
  obtain ⟨o, ho, rfl⟩ := h
  exact ⟨o, ho, rfl⟩

lemma wholeShellNodes_eq (B : Set Tet) (n : ℕ) : wholeShellNodes B n = {X | ∃ T ∈ B, X ∈ WSet T n} := by
  ext X
  constructor
  · rintro (h | ⟨T, hT, a, b, c, h, Y, hY, rfl⟩)
    · rw [shellNodes_eq] at h
      obtain ⟨T, hT, a, b, c, h, o, ho, rfl⟩ := h
      exact ⟨T, hT, _, (mem_wcoef n _).mpr (Or.inl ⟨(a, b, c), (mem_comps n _).mpr h, o, ho, rfl⟩), rfl⟩
    · obtain ⟨o, ho, rfl⟩ := (pieceCorners_iff T Y).mp hY
      refine ⟨T, hT, _, (mem_wcoef n _).mpr (Or.inr ⟨a + b + c, by omega, (a, b, c), (mem_comps _ _).mpr rfl,
        (2 - o.1, 2 - o.2.1, 2 - o.2.2), by rw [woffs_eq]; exact List.mem_map_of_mem ho, rfl⟩), ?_⟩
      exact win_eq T a b c ho
  · rintro ⟨T, hT, m, hm, rfl⟩
    rcases (mem_wcoef n m).mp hm with ⟨k, hk, o, ho, rfl⟩ | ⟨n', rfl, k, hk, w, hw, rfl⟩
    · left
      rw [shellNodes_eq]
      exact ⟨T, hT, k.1, k.2.1, k.2.2, (mem_comps n _).mp hk, o, ho, rfl⟩
    · right
      obtain ⟨o, ho, rfl⟩ := mem_woffs hw
      refine ⟨T, hT, k.1, k.2.1, k.2.2, by rw [mem_comps] at hk; omega, rnode T o.1 o.2.1 o.2.2,
        (pieceCorners_iff T _).mpr ⟨o, ho, rfl⟩, ?_⟩
      exact (win_eq T k.1 k.2.1 k.2.2 ho).symm

lemma wsub12 (T : Tet) (n : ℕ) : WSet (s12 T) n ⊆ WSet T n := by
  rintro X ⟨m, hm, rfl⟩
  exact ⟨_, wcoef_swap12 hm, by ext i; simp [rnode, s12]; ring⟩

lemma wsub23 (T : Tet) (n : ℕ) : WSet (s23 T) n ⊆ WSet T n := by
  rintro X ⟨m, hm, rfl⟩
  exact ⟨_, wcoef_swap23 hm, by ext i; simp [rnode, s23]; ring⟩

lemma weq12 (T : Tet) (n : ℕ) : WSet (s12 T) n = WSet T n :=
  Set.Subset.antisymm (wsub12 T n) (wsub12 (s12 T) n)

lemma weq23 (T : Tet) (n : ℕ) : WSet (s23 T) n = WSet T n :=
  Set.Subset.antisymm (wsub23 T n) (wsub23 (s23 T) n)

lemma WSet_perm {T T' : HeptaAngles.Tet} (h : T' ∈ perms6 T) (n : ℕ) : WSet (evT T') n = WSet (evT T) n := by
  obtain ⟨a, b, c⟩ := T
  simp only [perms6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact weq23 (evT (a, b, c)) n
  · exact weq12 (evT (a, b, c)) n
  · exact (weq23 (s12 (evT (a, b, c))) n).trans (weq12 (evT (a, b, c)) n)
  · exact (weq12 (s23 (evT (a, b, c))) n).trans (weq23 (evT (a, b, c)) n)
  · exact (weq12 (s23 (s12 (evT (a, b, c)))) n).trans ((weq23 (s12 (evT (a, b, c))) n).trans (weq12 (evT (a, b, c)) n))

lemma WSet_scT (c : ℝ) (T : Tet) (n : ℕ) (X : P3) : X ∈ WSet (scT c T) n ↔ ∃ Y ∈ WSet T n, X = c • Y := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, by ext i; simp [rnode, scT]; ring⟩
  · rintro ⟨Y, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, by ext i; simp [rnode, scT]; ring⟩

lemma mem_WSet_ev (T : HeptaAngles.Tet) (n : ℕ) (X : P3) :
    X ∈ WSet (evT T) n ↔ ∃ m ∈ wcoef n, X = (1 / 3 : ℝ) • evV (lin3n T m) := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, by rw [lin3n, evV_lin]; rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, by rw [lin3n, evV_lin]; rfl⟩

theorem wnodes_bridge {RB : Set Tet} {BL : List HeptaAngles.Tet} {k : ℝ} (hk : 0 < k) (h : BodyRel RB BL k) (n : ℕ) :
    wholeShellNodes RB n = {X | ∃ u ∈ wnodes BL n, X = (1 / (3 * k)) • evV u} := by
  ext X
  rw [wholeShellNodes_eq]
  constructor
  · rintro ⟨T, hT, hX⟩
    obtain ⟨T', hT', T'', hp, e⟩ := h.1 T hT
    have h1 : k • X ∈ WSet (scT k T) n := (WSet_scT k T n _).mpr ⟨X, hX, rfl⟩
    rw [e, WSet_perm hp] at h1
    obtain ⟨m, hm, e2⟩ := (mem_WSet_ev T' n _).mp h1
    refine ⟨lin3n T' m, (mem_wnodes BL n _).mpr ⟨T', hT', m, hm, rfl⟩, ?_⟩
    rw [← inv_smul_smul' hk.ne' X, e2, smul_smul]
    congr 1; field_simp
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨T', hT', m, hm, rfl⟩ := (mem_wnodes BL n _).mp hu
    refine ⟨scT (1 / k) (evT T'), h.2 T' hT', ?_⟩
    rw [WSet_scT]
    refine ⟨(1 / 3 : ℝ) • evV (lin3n T' m), (mem_WSet_ev T' n _).mpr ⟨m, hm, rfl⟩, ?_⟩
    rw [smul_smul]
    congr 1; field_simp

/-! ### Rays and the count -/

lemma ray_smul {c : ℝ} (hc : 0 < c) (v : P3) : ray (c • v) = ray v := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t * c, mul_pos ht hc, by rw [smul_smul]⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t / c, div_pos ht hc, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

lemma ray_eq_iff (p q : ZV) : ray (evV p) = ray (evV q) ↔ Par p q := by
  constructor
  · intro h
    have hq : evV q ∈ ray (evV q) := ⟨1, one_pos, by rw [one_smul]⟩
    rw [← h] at hq
    obtain ⟨t, ht, e⟩ := hq
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · simpa [evV] using congrFun e 0
    · simpa [evV] using congrFun e 1
    · simpa [evV] using congrFun e 2
  · rintro ⟨t, ht, e0, e1, e2⟩
    have e : evV q = t • evV p := by
      ext i; fin_cases i <;> simp [evV, e0, e1, e2]
    rw [e, ray_smul ht]

lemma perp_ev {A : ZV} (hA : A ≠ zvZero) (u : ZV) (c : ℝ) :
    perp (evV A) (c • evV u) = (c / ev (zvDot A A)) • evV (proj A u) := by
  have hd := (dotAA_pos hA).ne'
  unfold perp
  rw [smul_dotProduct, evV_dot, evV_dot, evV_proj, smul_eq_mul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem count_bridge (A : ZV) (hA : A ≠ zvZero) (L : List ZV) (c : ℝ) (hc : 0 < c) :
    rayCount (evV A) {X | ∃ u ∈ L, X = c • evV u} = HeptaAngles.angleCount A L.toFinset := by
  classical
  have hd := dotAA_pos hA
  have hcd : 0 < c / ev (zvDot A A) := div_pos hc hd
  have hset : {r : Set P3 | ∃ X ∈ {X | ∃ u ∈ L, X = c • evV u}, perp (evV A) X ≠ 0 ∧ r = ray (perp (evV A) X)} =
      ↑((L.toFinset.filter (fun X => proj A X ≠ zvZero)).image (fun u => ray (evV (proj A u)))) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, List.mem_toFinset, Set.mem_image]
    constructor
    · rintro ⟨X, ⟨u, hu, rfl⟩, hne, rfl⟩
      rw [perp_ev hA] at hne ⊢
      refine ⟨u, ⟨hu, ?_⟩, (ray_smul hcd _).symm⟩
      intro h0; apply hne; rw [h0, evV_zero, smul_zero]
    · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
      refine ⟨c • evV u, ⟨u, hu, rfl⟩, ?_, ?_⟩
      · rw [perp_ev hA]
        intro h0
        rcases smul_eq_zero.mp h0 with h1 | h1
        · exact hcd.ne' h1
        · exact hne (evV_injective (h1.trans evV_zero.symm))
      · rw [perp_ev hA, ray_smul hcd]
  unfold rayCount HeptaAngles.angleCount
  rw [hset, Set.ncard_coe_finset, classCount_eq_card_image _ _ (fun X => dirKey (proj A X))]
  · apply card_image_congr
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [ray_eq_iff, dirKey_iff_par hx.2 hy.2]
  · intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact dirKey_eq_iff hx.2 hy.2

/-! ### The corners -/

lemma pm_int {s : ℝ} (h : pm s) : ∃ z ∈ ([1, -1] : List ℤ), s = (z : ℝ) := by
  rcases h with rfl | rfl
  · exact ⟨1, by decide, by simp⟩
  · exact ⟨-1, by decide, by simp⟩

lemma int_pm {z : ℤ} (h : z ∈ ([1, -1] : List ℤ)) : pm (z : ℝ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

lemma mem_tet (v : P3) : v ∈ tetCorners ↔ ∃ u ∈ tetVerts, v = evV u := by
  simp [tetCorners, tetVerts, zI, evV, ev]

lemma mem_oct (v : P3) : v ∈ octCorners ↔ ∃ u ∈ octVerts, v = evV u := by
  simp [octCorners, octVerts, zI, evV, ev]

lemma cube_fact : ∀ a ∈ ([1, -1] : List ℤ), ∀ b ∈ ([1, -1] : List ℤ), ∀ c ∈ ([1, -1] : List ℤ),
    ((zI a, zI b, zI c) : ZV) ∈ cubeVerts := by decide

lemma mem_cube (v : P3) : v ∈ cubeCorners ↔ ∃ u ∈ cubeVerts, v = evV u := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    obtain ⟨ai, hai, rfl⟩ := pm_int ha
    obtain ⟨bi, hbi, rfl⟩ := pm_int hb
    obtain ⟨ci, hci, rfl⟩ := pm_int hc
    exact ⟨_, cube_fact ai hai bi hbi ci hci, vec_eq (by evs) (by evs) (by evs)⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [cubeVerts, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hu
    exact ⟨a, b, c, int_pm ha, int_pm hb, int_pm hc, (vec_eq (by evs) (by evs) (by evs)).symm⟩

lemma ico_fact : ∀ s ∈ ([1, -1] : List ℤ), ∀ t ∈ ([1, -1] : List ℤ),
    (((0, 0), zI s, sgnP t gPhi) : ZV) ∈ icoVerts ∧ ((zI s, sgnP t gPhi, (0, 0)) : ZV) ∈ icoVerts ∧
    ((sgnP t gPhi, (0, 0), zI s) : ZV) ∈ icoVerts := by decide

lemma mem_ico (v : P3) : v ∈ icoCorners ↔ ∃ u ∈ icoVerts, v = evV u := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨si, hsi, rfl⟩ := pm_int hs
    obtain ⟨ti, hti, rfl⟩ := pm_int ht
    obtain ⟨m1, m2, m3⟩ := ico_fact si hsi ti hti
    rcases h with rfl | rfl | rfl
    · exact ⟨_, m1, vec_eq (by evs) (by evs) (by evs)⟩
    · exact ⟨_, m2, vec_eq (by evs) (by evs) (by evs)⟩
    · exact ⟨_, m3, vec_eq (by evs) (by evs) (by evs)⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [icoVerts, List.mem_flatMap] at hu
    obtain ⟨s, hs, t, ht, hu⟩ := hu
    refine ⟨s, t, int_pm hs, int_pm ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl (vec_eq (by evs) (by evs) (by evs)).symm
    · exact Or.inr (Or.inl (vec_eq (by evs) (by evs) (by evs)).symm)
    · exact Or.inr (Or.inr (vec_eq (by evs) (by evs) (by evs)).symm)

lemma dod_fact : ∀ s ∈ ([1, -1] : List ℤ), ∀ t ∈ ([1, -1] : List ℤ),
    (((0, 0), sgnP s gInv, sgnP t gPhi) : ZV) ∈ dodVerts ∧ ((sgnP s gInv, sgnP t gPhi, (0, 0)) : ZV) ∈ dodVerts ∧
    ((sgnP t gPhi, (0, 0), sgnP s gInv) : ZV) ∈ dodVerts := by decide

lemma mem_dod (v : P3) : v ∈ dodCorners ↔ ∃ u ∈ dodVerts, v = evV u := by
  constructor
  · rintro (h | ⟨s, t, hs, ht, h⟩)
    · obtain ⟨u, hu, rfl⟩ := (mem_cube v).mp h
      exact ⟨u, List.mem_append_left _ hu, rfl⟩
    · obtain ⟨si, hsi, rfl⟩ := pm_int hs
      obtain ⟨ti, hti, rfl⟩ := pm_int ht
      obtain ⟨m1, m2, m3⟩ := dod_fact si hsi ti hti
      rcases h with rfl | rfl | rfl
      · exact ⟨_, m1, vec_eq (by evs) (by evs) (by evs)⟩
      · exact ⟨_, m2, vec_eq (by evs) (by evs) (by evs)⟩
      · exact ⟨_, m3, vec_eq (by evs) (by evs) (by evs)⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [dodVerts, List.mem_append, List.mem_flatMap] at hu
    rcases hu with hu | ⟨s, hs, t, ht, hu⟩
    · exact Or.inl ((mem_cube _).mpr ⟨u, hu, rfl⟩)
    · refine Or.inr ⟨s, t, int_pm hs, int_pm ht, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (vec_eq (by evs) (by evs) (by evs)).symm
      · exact Or.inr (Or.inl (vec_eq (by evs) (by evs) (by evs)).symm)
      · exact Or.inr (Or.inr (vec_eq (by evs) (by evs) (by evs)).symm)

lemma nor_fact : ∀ s ∈ ([1, -1] : List ℤ), ∀ t ∈ ([1, -1] : List ℤ),
    ((zI s, (0, 0), sgnP t gPhi) : ZV) ∈ dodNormals ∧ ((sgnP t gPhi, zI s, (0, 0)) : ZV) ∈ dodNormals ∧
    (((0, 0), sgnP t gPhi, zI s) : ZV) ∈ dodNormals := by decide

lemma mem_dodCentres (v : P3) : v ∈ dodCentres ↔ ∃ N ∈ dodNormals, v = (φ / √5) • evV N := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨si, hsi, rfl⟩ := pm_int hs
    obtain ⟨ti, hti, rfl⟩ := pm_int ht
    obtain ⟨m1, m2, m3⟩ := nor_fact si hsi ti hti
    rcases h with rfl | rfl | rfl
    · exact ⟨_, m1, congrArg _ (vec_eq (by evs) (by evs) (by evs))⟩
    · exact ⟨_, m2, congrArg _ (vec_eq (by evs) (by evs) (by evs))⟩
    · exact ⟨_, m3, congrArg _ (vec_eq (by evs) (by evs) (by evs))⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [dodNormals, List.mem_flatMap] at hu
    obtain ⟨s, hs, t, ht, hu⟩ := hu
    refine ⟨s, t, int_pm hs, int_pm ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact Or.inl (congrArg _ (vec_eq (by evs) (by evs) (by evs)).symm)
    · exact Or.inr (Or.inl (congrArg _ (vec_eq (by evs) (by evs) (by evs)).symm))
    · exact Or.inr (Or.inr (congrArg _ (vec_eq (by evs) (by evs) (by evs)).symm))

lemma mem_cubeCentres (v : P3) : v ∈ cubeCentres ↔ ∃ N ∈ octVerts, v = (1 : ℝ) • evV N := by
  simp only [one_smul]; exact mem_oct v

/-! ### The bodies -/

theorem tri_rel {RV : Set P3} {VL : List ZV} {BL : List HeptaAngles.Tet} {e2 : ℝ} {e2z : ZP}
    (hV : ∀ v, v ∈ RV ↔ ∃ u ∈ VL, v = evV u) (he : e2 = ev e2z)
    (hA : ∀ a ∈ VL, ∀ b ∈ VL, ∀ c ∈ VL, HeptaAngles.dist2 a b = e2z → HeptaAngles.dist2 a c = e2z →
      HeptaAngles.dist2 b c = e2z → ∃ T' ∈ BL, (a, b, c) ∈ perms6 T')
    (hB : ∀ T' ∈ BL, T'.1 ∈ VL ∧ T'.2.1 ∈ VL ∧ T'.2.2 ∈ VL ∧ HeptaAngles.dist2 T'.1 T'.2.1 = e2z ∧
      HeptaAngles.dist2 T'.1 T'.2.2 = e2z ∧ HeptaAngles.dist2 T'.2.1 T'.2.2 = e2z) :
    BodyRel (triBody RV e2) BL 1 := by
  constructor
  · intro T hT
    obtain ⟨h1, h2, h3, d12, d13, d23⟩ := hT
    obtain ⟨a, ha, ea⟩ := (hV _).mp h1
    obtain ⟨b, hb, eb⟩ := (hV _).mp h2
    obtain ⟨c, hc, ec⟩ := (hV _).mp h3
    rw [ea, eb, dist2_ev, he] at d12
    rw [ea, ec, dist2_ev, he] at d13
    rw [eb, ec, dist2_ev, he] at d23
    obtain ⟨T', hT', hp⟩ := hA a ha b hb c hc (ev_injective d12) (ev_injective d13) (ev_injective d23)
    refine ⟨T', hT', (a, b, c), hp, ?_⟩
    show ((1 : ℝ) • T.1, (1 : ℝ) • T.2.1, (1 : ℝ) • T.2.2) = (evV a, evV b, evV c)
    rw [one_smul, one_smul, one_smul, ea, eb, ec]
  · intro T' hT'
    obtain ⟨m1, m2, m3, e12, e13, e23⟩ := hB T' hT'
    have e : scT (1 / 1) (evT T') = evT T' := by
      show ((1 / 1 : ℝ) • evV T'.1, (1 / 1 : ℝ) • evV T'.2.1, (1 / 1 : ℝ) • evV T'.2.2) = _
      rw [div_one, one_smul, one_smul, one_smul]; rfl
    rw [e]
    refine ⟨(hV _).mpr ⟨_, m1, rfl⟩, (hV _).mpr ⟨_, m2, rfl⟩, (hV _).mpr ⟨_, m3, rfl⟩, ?_, ?_, ?_⟩
    · show dist2 (evV T'.1) (evV T'.2.1) = e2; rw [dist2_ev, e12, he]
    · show dist2 (evV T'.1) (evV T'.2.2) = e2; rw [dist2_ev, e13, he]
    · show dist2 (evV T'.2.1) (evV T'.2.2) = e2; rw [dist2_ev, e23, he]

theorem poly_rel {RV RC : Set P3} {VL NL : List ZV} {BL : List HeptaAngles.Tet} {e2 γ : ℝ} {e2z level : ZP} {k : ℕ}
    {cen : ZV → ZV} (hV : ∀ v, v ∈ RV ↔ ∃ u ∈ VL, v = evV u) (hC : ∀ c, c ∈ RC ↔ ∃ N ∈ NL, c = γ • evV N)
    (he : e2 = ev e2z) (hk : (k : ℝ) ≠ 0) (hcen : ∀ N ∈ NL, (k : ℝ) • (γ • evV N) = evV (cen N))
    (hlev : ∀ N ∈ NL, ∀ u : ZV, evV u ⬝ᵥ (γ • evV N) = (γ • evV N) ⬝ᵥ (γ • evV N) ↔ zvDot u N = level)
    (hA : ∀ N ∈ NL, ∀ p ∈ VL, ∀ q ∈ VL, zvDot p N = level → zvDot q N = level → HeptaAngles.dist2 p q = e2z →
      (cen N, zvZsmul (k : ℤ) p, zvZsmul (k : ℤ) q) ∈ BL ∨ (cen N, zvZsmul (k : ℤ) q, zvZsmul (k : ℤ) p) ∈ BL)
    (hB : ∀ T' ∈ BL, ∃ N ∈ NL, ∃ p ∈ VL, ∃ q ∈ VL, T' = (cen N, zvZsmul (k : ℤ) p, zvZsmul (k : ℤ) q) ∧
      zvDot p N = level ∧ zvDot q N = level ∧ HeptaAngles.dist2 p q = e2z) :
    BodyRel (polyBody RV RC e2) BL k := by
  constructor
  · intro T hT
    obtain ⟨h1, h2, h3, f2, f3, d⟩ := hT
    obtain ⟨N, hN, eN⟩ := (hC _).mp h1
    obtain ⟨p, hp, ep⟩ := (hV _).mp h2
    obtain ⟨q, hq, eq⟩ := (hV _).mp h3
    rw [ep, eN] at f2
    rw [eq, eN] at f3
    rw [ep, eq, dist2_ev, he] at d
    have key : scT k T = evT (cen N, zvZsmul (k : ℤ) p, zvZsmul (k : ℤ) q) := by
      show ((k : ℝ) • T.1, (k : ℝ) • T.2.1, (k : ℝ) • T.2.2) =
        (evV (cen N), evV (zvZsmul (k : ℤ) p), evV (zvZsmul (k : ℤ) q))
      rw [eN, ep, eq, hcen N hN, evV_nsmul, evV_nsmul]
    rcases hA N hN p hp q hq ((hlev N hN p).mp f2) ((hlev N hN q).mp f3) (ev_injective d) with h | h
    · exact ⟨_, h, _, by simp [perms6], key⟩
    · exact ⟨_, h, _, by simp [perms6], key⟩
  · intro T' hT'
    obtain ⟨N, hN, p, hp, q, hq, rfl, f2, f3, d⟩ := hB T' hT'
    have e : scT (1 / (k : ℝ)) (evT (cen N, zvZsmul (k : ℤ) p, zvZsmul (k : ℤ) q)) = (γ • evV N, evV p, evV q) := by
      show ((1 / (k : ℝ)) • evV (cen N), (1 / (k : ℝ)) • evV (zvZsmul (k : ℤ) p),
        (1 / (k : ℝ)) • evV (zvZsmul (k : ℤ) q)) = _
      rw [← hcen N hN, evV_nsmul, evV_nsmul, inv_smul_smul' hk, inv_smul_smul' hk, inv_smul_smul' hk]
    rw [e]
    refine ⟨(hC _).mpr ⟨N, hN, rfl⟩, (hV _).mpr ⟨p, hp, rfl⟩, (hV _).mpr ⟨q, hq, rfl⟩, (hlev N hN p).mpr f2,
      (hlev N hN q).mpr f3, ?_⟩
    show dist2 (evV p) (evV q) = e2
    rw [dist2_ev, d, he]

/-! ### The five solids -/

lemma ico_A : ∀ a ∈ icoVerts, ∀ b ∈ icoVerts, ∀ c ∈ icoVerts, HeptaAngles.dist2 a b = (4, 0) →
    HeptaAngles.dist2 a c = (4, 0) → HeptaAngles.dist2 b c = (4, 0) → ∃ T' ∈ icoBody, (a, b, c) ∈ perms6 T' := by
  decide +kernel
lemma ico_B : ∀ T' ∈ icoBody, T'.1 ∈ icoVerts ∧ T'.2.1 ∈ icoVerts ∧ T'.2.2 ∈ icoVerts ∧
    HeptaAngles.dist2 T'.1 T'.2.1 = (4, 0) ∧ HeptaAngles.dist2 T'.1 T'.2.2 = (4, 0) ∧
    HeptaAngles.dist2 T'.2.1 T'.2.2 = (4, 0) := by
  decide +kernel
theorem ico_rel : BodyRel icosahedron.body HeptaAngles.icosahedron.body 1 :=
  tri_rel mem_ico (by simp [ev]) ico_A ico_B

lemma oct_A : ∀ a ∈ octVerts, ∀ b ∈ octVerts, ∀ c ∈ octVerts, HeptaAngles.dist2 a b = (2, 0) →
    HeptaAngles.dist2 a c = (2, 0) → HeptaAngles.dist2 b c = (2, 0) → ∃ T' ∈ octBody, (a, b, c) ∈ perms6 T' := by
  decide +kernel
lemma oct_B : ∀ T' ∈ octBody, T'.1 ∈ octVerts ∧ T'.2.1 ∈ octVerts ∧ T'.2.2 ∈ octVerts ∧
    HeptaAngles.dist2 T'.1 T'.2.1 = (2, 0) ∧ HeptaAngles.dist2 T'.1 T'.2.2 = (2, 0) ∧
    HeptaAngles.dist2 T'.2.1 T'.2.2 = (2, 0) := by
  decide +kernel
theorem oct_rel : BodyRel octahedron.body HeptaAngles.octahedron.body 1 :=
  tri_rel mem_oct (by simp [ev]) oct_A oct_B

lemma tet_A : ∀ a ∈ tetVerts, ∀ b ∈ tetVerts, ∀ c ∈ tetVerts, HeptaAngles.dist2 a b = (8, 0) →
    HeptaAngles.dist2 a c = (8, 0) → HeptaAngles.dist2 b c = (8, 0) → ∃ T' ∈ tetBody, (a, b, c) ∈ perms6 T' := by
  decide +kernel
lemma tet_B : ∀ T' ∈ tetBody, T'.1 ∈ tetVerts ∧ T'.2.1 ∈ tetVerts ∧ T'.2.2 ∈ tetVerts ∧
    HeptaAngles.dist2 T'.1 T'.2.1 = (8, 0) ∧ HeptaAngles.dist2 T'.1 T'.2.2 = (8, 0) ∧
    HeptaAngles.dist2 T'.2.1 T'.2.2 = (8, 0) := by
  decide +kernel
theorem tet_rel : BodyRel tetrahedron.body HeptaAngles.tetrahedron.body 1 :=
  tri_rel mem_tet (by simp [ev]) tet_A tet_B

/-- `4 ×` the face centre of the cube with normal `N`. -/
def cubeCen (N : ZV) : ZV := zvZsmul ((4 : ℕ) : ℤ) N

lemma cube_NN : ∀ N ∈ octVerts, zvDot N N = (1, 0) := by decide +kernel
lemma cube_A : ∀ N ∈ octVerts, ∀ p ∈ cubeVerts, ∀ q ∈ cubeVerts, zvDot p N = (1, 0) → zvDot q N = (1, 0) →
    HeptaAngles.dist2 p q = (4, 0) →
    (cubeCen N, zvZsmul ((4 : ℕ) : ℤ) p, zvZsmul ((4 : ℕ) : ℤ) q) ∈ cubeBody ∨
    (cubeCen N, zvZsmul ((4 : ℕ) : ℤ) q, zvZsmul ((4 : ℕ) : ℤ) p) ∈ cubeBody := by
  decide +kernel
lemma cube_B : ∀ T' ∈ cubeBody, ∃ N ∈ octVerts, ∃ p ∈ cubeVerts, ∃ q ∈ cubeVerts,
    T' = (cubeCen N, zvZsmul ((4 : ℕ) : ℤ) p, zvZsmul ((4 : ℕ) : ℤ) q) ∧ zvDot p N = (1, 0) ∧ zvDot q N = (1, 0) ∧
    HeptaAngles.dist2 p q = (4, 0) := by
  decide +kernel
theorem cube_rel : BodyRel cube.body HeptaAngles.cube.body ((4 : ℕ) : ℝ) := by
  refine poly_rel (γ := 1) (level := (1, 0)) (cen := cubeCen) mem_cube mem_cubeCentres (by simp [ev]) (by norm_num)
    ?_ ?_ cube_A cube_B
  · intro N _
    rw [one_smul]; exact (evV_nsmul 4 N).symm
  · intro N hN u
    simp only [one_smul, evV_dot]
    rw [cube_NN N hN]
    exact ⟨fun h => ev_injective h, fun h => by rw [h]⟩

/-- `5 ×` the face centre of the dodecahedron with normal `N`. -/
def dodCen (N : ZV) : ZV := zvSmul (2, 1) N

lemma dod_NN : ∀ N ∈ dodNormals, zvDot N N = (2, 1) := by decide +kernel
lemma dod_A : ∀ N ∈ dodNormals, ∀ p ∈ dodVerts, ∀ q ∈ dodVerts, zvDot p N = (1, 1) → zvDot q N = (1, 1) →
    HeptaAngles.dist2 p q = (8, -4) →
    (dodCen N, zvZsmul ((5 : ℕ) : ℤ) p, zvZsmul ((5 : ℕ) : ℤ) q) ∈ dodBody ∨
    (dodCen N, zvZsmul ((5 : ℕ) : ℤ) q, zvZsmul ((5 : ℕ) : ℤ) p) ∈ dodBody := by
  decide +kernel
lemma dod_B : ∀ T' ∈ dodBody, ∃ N ∈ dodNormals, ∃ p ∈ dodVerts, ∃ q ∈ dodVerts,
    T' = (dodCen N, zvZsmul ((5 : ℕ) : ℤ) p, zvZsmul ((5 : ℕ) : ℤ) q) ∧ zvDot p N = (1, 1) ∧ zvDot q N = (1, 1) ∧
    HeptaAngles.dist2 p q = (8, -4) := by
  decide +kernel
lemma dod_e2 : (2 / φ) ^ 2 = ev (8, -4) := by
  rw [div_phi]; simp only [ev]; push_cast; linear_combination 4 * Real.goldenRatio_sq
theorem dod_rel : BodyRel dodecahedron.body HeptaAngles.dodecahedron.body ((5 : ℕ) : ℝ) := by
  refine poly_rel (γ := φ / √5) (level := (1, 1)) (cen := dodCen) mem_dod mem_dodCentres dod_e2 (by norm_num)
    ?_ ?_ dod_A dod_B
  · intro N _
    rw [dodCen, evV_smul, smul_smul]; congr 1; push_cast; exact five_gam
  · intro N hN u
    simp only [dotProduct_smul, smul_dotProduct, evV_dot, smul_eq_mul]
    rw [dod_NN N hN]
    constructor
    · intro h
      have h2 := mul_left_cancel₀ gam_pos.ne' h
      rw [gam] at h2
      exact ev_injective h2
    · intro h; rw [h, gam]

theorem real_ico (n : ℕ) : angleCount icosahedron n = aw HeptaAngles.icosahedron n := by
  have hax : icosahedron.axis = evV HeptaAngles.icosahedron.axis :=
    show (![φ, 0, 1] : P3) = evV (gPhi, (0, 0), zI 1) from vec_eq (by evs) (by evs) (by evs)
  unfold angleCount
  rw [hax, wnodes_bridge one_pos ico_rel n]
  exact count_bridge _ (by decide) _ _ (by norm_num)

theorem real_oct (n : ℕ) : angleCount octahedron n = aw HeptaAngles.octahedron n := by
  have hax : octahedron.axis = evV HeptaAngles.octahedron.axis :=
    show (![1, 0, 0] : P3) = evV (zI 1, (0, 0), (0, 0)) from vec_eq (by evs) (by evs) (by evs)
  unfold angleCount
  rw [hax, wnodes_bridge one_pos oct_rel n]
  exact count_bridge _ (by decide) _ _ (by norm_num)

theorem real_tet (n : ℕ) : angleCount tetrahedron n = aw HeptaAngles.tetrahedron n := by
  have hax : tetrahedron.axis = evV HeptaAngles.tetrahedron.axis :=
    show (![1, 1, 1] : P3) = evV (zI 1, zI 1, zI 1) from vec_eq (by evs) (by evs) (by evs)
  unfold angleCount
  rw [hax, wnodes_bridge one_pos tet_rel n]
  exact count_bridge _ (by decide) _ _ (by norm_num)

theorem real_cube (n : ℕ) : angleCount cube n = aw HeptaAngles.cube n := by
  have hax : cube.axis = evV HeptaAngles.cube.axis :=
    show (![1, 1, 1] : P3) = evV (zI 1, zI 1, zI 1) from vec_eq (by evs) (by evs) (by evs)
  unfold angleCount
  rw [hax, wnodes_bridge (by norm_num) cube_rel n]
  exact count_bridge _ (by decide) _ _ (by norm_num)

theorem real_dod (n : ℕ) : angleCount dodecahedron n = aw HeptaAngles.dodecahedron n := by
  have hax : dodecahedron.axis = evV HeptaAngles.dodecahedron.axis :=
    show (![φ, 0, 1 / φ] : P3) = evV (gPhi, (0, 0), gInv) from
      vec_eq (by evs) (by evs) (by rw [one_div_phi]; simp [ev, gInv]; ring)
  unfold angleCount
  rw [hax, wnodes_bridge (by norm_num) dod_rel n]
  exact count_bridge _ (by decide) _ _ (by norm_num)

/-! ### The formulas -/

lemma listSum_eq (f : ℕ → ℕ) (lo hi : ℕ) (c : ℕ → Bool) (p : ℕ → Prop) [DecidablePred p] (h : ∀ m, c m = true ↔ p m) :
    (((List.range (hi + 1)).filter (fun m => decide (lo ≤ m) && c m)).map f).sum =
      ∑ m ∈ (Finset.Icc lo hi).filter p, f m := by
  rw [← List.sum_toFinset f (List.nodup_range.filter _)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Icc, h]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩

lemma even_iff (m : ℕ) : HeptaFormula.isEven m = true ↔ Even m := by simp [HeptaFormula.isEven, Nat.even_iff]
lemma odd_iff (m : ℕ) : HeptaFormula.isOdd m = true ↔ Odd m := by simp [HeptaFormula.isOdd, Nat.odd_iff]

lemma phiSum_any (lo hi : ℕ) : HeptaFormula.phiSum lo hi HeptaFormula.anyM = ∑ m ∈ Finset.Icc lo hi, m.totient := by
  unfold HeptaFormula.phiSum
  rw [listSum_eq Nat.totient lo hi _ (fun _ => True) (by simp [HeptaFormula.anyM])]
  simp

lemma quarter_eq (m : ℕ) : HeptaFormula.quarter m = quarter m := by
  unfold HeptaFormula.quarter quarter
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h3⟩

theorem fO_eq (n : ℕ) : HeptaFormula.fO n = octahedronFormula n := by
  unfold HeptaFormula.fO octahedronFormula HeptaFormula.phiSum
  rw [listSum_eq Nat.totient 2 (n + 1) _ Even even_iff, listSum_eq Nat.totient 3 (2 * n + 3) _ Odd odd_iff]

theorem fTW_eq (n : ℕ) : HeptaFormula.fTW n = tetrahedronFormula n := by
  unfold HeptaFormula.fTW tetrahedronFormula HeptaFormula.psi
  rw [phiSum_any]
  unfold HeptaFormula.phiSum
  rw [listSum_eq Nat.totient (n + 2) (2 * n + 3) _ Odd odd_iff,
    listSum_eq Nat.totient (n + 2) (2 * n) _ (fun m => Even m ∧ (m % 6 = 2 * n % 6 ∨ m % 6 = (2 * n + 4) % 6))
      (fun m => by simp [HeptaFormula.isEven, Nat.even_iff])]
  ring

theorem fC_eq (n : ℕ) : HeptaFormula.fC n = cubeFormula n := by
  unfold HeptaFormula.fC cubeFormula
  rw [phiSum_any]
  have h := listSum_eq HeptaFormula.quarter (2 * n + 5) (4 * n + 5) _ Odd odd_iff
  rw [show 4 * n + 5 + 1 = 4 * n + 6 from rfl] at h
  rw [h]
  congr 3
  exact Finset.sum_congr rfl (fun m _ => quarter_eq m)

/-! ### The opening of the icosahedron -/

lemma beam_fact : ∀ k : Fin 5, bm k ∈ icoVerts ∧ bm k ∈ icoBeams ∧ zvDot (bm k) icoA = (0, 1) ∧
    zvZsmul ((2 : ℕ) : ℤ) (bm k) ∈ nodes icoBody 0 := by
  decide +kernel

lemma beams_idx : ∀ u ∈ icoBeams, ∃ k : Fin 5, u = bm k := by decide +kernel

lemma beam_ev (k : Fin 5) : icoBeam k = evV (bm k) := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [icoBeam, evV, ev, bm, icoBeams]

lemma axis_ev : icosahedron.axis = evV icoA :=
  show (![φ, 0, 1] : P3) = evV (gPhi, (0, 0), zI 1) from vec_eq (by evs) (by evs) (by evs)

lemma icoA_ne : icoA ≠ zvZero := by decide

lemma icoP_ev (k : Fin 5) : icoP k = (1 / ev (zvDot icoA icoA)) • evV (pk k) := by
  unfold icoP
  rw [axis_ev, beam_ev, ← one_smul ℝ (evV (bm k)), perp_ev icoA_ne]; rfl

lemma nodes0 : shellNodes icosahedron.body 0 = {X | ∃ u ∈ nodes icoBody 0, X = (1 / (3 * (1 : ℝ))) • evV u} :=
  nodes_bridge one_pos ico_rel 0

lemma icoRef_ev : icoRef = (1 / (3 * (1 : ℝ))) • evV HeptaAngles.icoRef := by
  unfold icoRef HeptaAngles.icoRef
  rw [axis_ev, beam_ev]
  ext i
  fin_cases i <;> simp [evV, zvAdd, zvZsmul] <;> ring

end Bridge

theorem dodecahedron_terms : (List.range 14).map (angleCount dodecahedron) =
    [162, 648, 1596, 2844, 4788, 7176, 9624, 12936, 16692, 20652, 25284, 30456, 35580, 41892] := by
  have e : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [e]
  simp only [List.map_cons, List.map_nil, Bridge.real_dod]
  rw [HeptaGnomon.whole_dod_0, HeptaGnomon.whole_dod_1, HeptaGnomon.whole_dod_2, HeptaGnomon.whole_dod_3,
    HeptaGnomon.whole_dod_4, HeptaGnomon.whole_dod_5, HeptaGnomon.whole_dod_6, HeptaGnomon.whole_dod_7,
    HeptaGnomon.whole_dod_8, HeptaGnomon.whole_dod_9, HeptaGnomon.whole_dod_10, HeptaGnomon.whole_dod_11,
    HeptaGnomon.whole_dod_12, HeptaGnomon.whole_dod_13]
theorem icosahedron_terms : (List.range 13).map (angleCount icosahedron) =
    [50, 160, 380, 680, 1140, 1700, 2280, 3100, 3980, 4900, 6020, 7220, 8440] := by
  have e : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [e]
  simp only [List.map_cons, List.map_nil, Bridge.real_ico]
  rw [HeptaGnomon.whole_ico_0, HeptaGnomon.whole_ico_1, HeptaGnomon.whole_ico_2, HeptaGnomon.whole_ico_3,
    HeptaGnomon.whole_ico_4, HeptaGnomon.whole_ico_5, HeptaGnomon.whole_ico_6, HeptaGnomon.whole_ico_7,
    HeptaGnomon.whole_ico_8, HeptaGnomon.whole_ico_9, HeptaGnomon.whole_ico_10, HeptaGnomon.whole_ico_11,
    HeptaGnomon.whole_ico_12]
theorem octahedron_formula (n : ℕ) : angleCount octahedron n = octahedronFormula n := by
  rw [Bridge.real_oct, HeptaFormula.octahedron_whole, Bridge.fO_eq]
theorem tetrahedron_formula (n : ℕ) : angleCount tetrahedron n = tetrahedronFormula n := by
  rw [Bridge.real_tet, HeptaFormula.tetrahedron_whole, Bridge.fTW_eq]
theorem cube_formula (n : ℕ) : angleCount cube n = cubeFormula n := by
  rw [Bridge.real_cube, HeptaFormula.cube_whole, Bridge.fC_eq]
theorem face_planes : (∀ c ∈ dodCentres, ∀ v ∈ dodCorners, v ⬝ᵥ c ≤ c ⬝ᵥ c) ∧
    (∀ c ∈ cubeCentres, ∀ v ∈ cubeCorners, v ⬝ᵥ c ≤ c ⬝ᵥ c) := by
  constructor
  · intro c hc v hv
    obtain ⟨N, hN, rfl⟩ := (Bridge.mem_dodCentres c).mp hc
    obtain ⟨u, hu, rfl⟩ := (Bridge.mem_dod v).mp hv
    simp only [dotProduct_smul, smul_dotProduct, Bridge.evV_dot, smul_eq_mul]
    rw [Bridge.dod_NN N hN, Bridge.gam]
    exact mul_le_mul_of_nonneg_left ((HeptaAngles.zpLe_iff _ _).mp (HeptaAngles.faces_bound.1 N hN u hu))
      Bridge.gam_pos.le
  · intro c hc v hv
    obtain ⟨N, hN, rfl⟩ := (Bridge.mem_oct c).mp hc
    obtain ⟨u, hu, rfl⟩ := (Bridge.mem_cube v).mp hv
    rw [Bridge.evV_dot, Bridge.evV_dot, Bridge.cube_NN N hN]
    exact (HeptaAngles.zpLe_iff _ _).mp (HeptaAngles.faces_bound.2 N hN u hu)
theorem icosahedron_nearest_corners :
    (∀ k, icoBeam k ∈ icoCorners ∧ icoBeam k ⬝ᵥ icosahedron.axis = φ ∧
      (2 / 3 : ℝ) • icoBeam k ∈ shellNodes icosahedron.body 0) ∧
    (∀ v ∈ icoCorners, v ⬝ᵥ v = icosahedron.axis ⬝ᵥ icosahedron.axis) ∧
    (∀ v ∈ icoCorners, v ≠ icosahedron.axis → (∀ k, v ≠ icoBeam k) → v ⬝ᵥ icosahedron.axis < φ) := by
  refine ⟨fun k => ?_, fun v hv => ?_, fun v hv hA hb => ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := Bridge.beam_fact k
    refine ⟨(Bridge.mem_ico _).mpr ⟨_, h1, Bridge.beam_ev k⟩, ?_, ?_⟩
    · rw [Bridge.axis_ev, Bridge.beam_ev, Bridge.evV_dot, h3]; simp [HeptaAngles.ev]
    · rw [Bridge.nodes0]
      refine ⟨_, h4, ?_⟩
      rw [Bridge.evV_nsmul, Bridge.beam_ev, smul_smul]; congr 1; norm_num
  · obtain ⟨u, hu, rfl⟩ := (Bridge.mem_ico v).mp hv
    rw [Bridge.axis_ev, Bridge.evV_dot, Bridge.evV_dot, HeptaAngles.corners_equal_length.2 u hu]
  · obtain ⟨u, hu, rfl⟩ := (Bridge.mem_ico v).mp hv
    have hne : u ≠ HeptaAngles.icoA := fun h => hA (by rw [h, Bridge.axis_ev])
    have hnb : u ∉ HeptaAngles.icoBeams := by
      intro h
      obtain ⟨k, rfl⟩ := Bridge.beams_idx u h
      exact hb k (Bridge.beam_ev k).symm
    have h := (HeptaAngles.zpLt_iff _ _).mp ((HeptaAngles.beams_nearest u hu hne).2 hnb)
    rw [Bridge.axis_ev, Bridge.evV_dot]
    simpa [HeptaAngles.ev] using h
theorem icosahedron_reference :
    icoRef ∈ shellNodes icosahedron.body 0 ∧ perp icosahedron.axis icoRef ≠ 0 ∧
    (∀ X ∈ shellNodes icosahedron.body 0, perp icosahedron.axis X ≠ 0 →
      perp icosahedron.axis icoRef ⬝ᵥ perp icosahedron.axis icoRef ≤ perp icosahedron.axis X ⬝ᵥ perp icosahedron.axis X ∧
      (perp icosahedron.axis X ⬝ᵥ perp icosahedron.axis X = perp icosahedron.axis icoRef ⬝ᵥ perp icosahedron.axis icoRef →
        X ⬝ᵥ icosahedron.axis ≤ icoRef ⬝ᵥ icosahedron.axis)) ∧
    ray (perp icosahedron.axis icoRef) = ray (icoP 0) := by
  obtain ⟨r1, r2, r3⟩ := HeptaAngles.ref_nearest
  have hd := Bridge.dotAA_pos Bridge.icoA_ne
  have hc : (0 : ℝ) < 1 / (3 * (1 : ℝ)) / HeptaAngles.ev (HeptaAngles.zvDot HeptaAngles.icoA HeptaAngles.icoA) :=
    div_pos (by norm_num) hd
  have hperp : ∀ u : HeptaAngles.ZV, perp icosahedron.axis ((1 / (3 * (1 : ℝ))) • Bridge.evV u) =
      (1 / (3 * (1 : ℝ)) / HeptaAngles.ev (HeptaAngles.zvDot HeptaAngles.icoA HeptaAngles.icoA)) •
        Bridge.evV (HeptaAngles.proj HeptaAngles.icoA u) := fun u => by
    rw [Bridge.axis_ev, Bridge.perp_ev Bridge.icoA_ne]
  have hzero : ∀ u : HeptaAngles.ZV, perp icosahedron.axis ((1 / (3 * (1 : ℝ))) • Bridge.evV u) ≠ 0 →
      HeptaAngles.proj HeptaAngles.icoA u ≠ HeptaAngles.zvZero := fun u h h0 => by
    apply h; rw [hperp, h0, Bridge.evV_zero, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Bridge.nodes0]; exact ⟨_, r1, Bridge.icoRef_ev⟩
  · rw [Bridge.icoRef_ev, hperp]
    intro h0
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact hc.ne' h1
    · exact r2 (Bridge.evV_injective (h1.trans Bridge.evV_zero.symm))
  · intro X hX hne
    rw [Bridge.nodes0] at hX
    obtain ⟨u, hu, rfl⟩ := hX
    obtain ⟨q1, q2⟩ := r3 u hu (hzero u hne)
    rw [Bridge.icoRef_ev, hperp, hperp]
    simp only [dotProduct_smul, smul_dotProduct, Bridge.evV_dot, smul_eq_mul]
    refine ⟨?_, fun h => ?_⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((HeptaAngles.zpLe_iff _ _).mp q1) hc.le) hc.le
    · have h2 := HeptaAngles.ev_injective (mul_left_cancel₀ hc.ne' (mul_left_cancel₀ hc.ne' h))
      rw [Bridge.axis_ev]
      simp only [Bridge.evV_dot]
      exact mul_le_mul_of_nonneg_left ((HeptaAngles.zpLe_iff _ _).mp (q2 h2)) (by norm_num)
  · have hb0 : HeptaAngles.proj HeptaAngles.icoA (HeptaAngles.bm 0) ≠ HeptaAngles.zvZero := by decide +kernel
    have hpar := (HeptaAngles.sameDir_iff_par hb0).mp HeptaAngles.ref_at_b0
    rw [Bridge.icoRef_ev, hperp, Bridge.icoP_ev, Bridge.ray_smul hc, Bridge.ray_smul (div_pos one_pos hd)]
    exact ((Bridge.ray_eq_iff _ _).mpr hpar).symm
theorem icosahedron_opening (k : Fin 5) :
    0 < icoP 0 ⬝ᵥ icoP 0 ∧ icoP k ⬝ᵥ icoP k = icoP 0 ⬝ᵥ icoP 0 ∧
    icoP 0 ⬝ᵥ icoP k = (icoP 0 ⬝ᵥ icoP 0) * Real.cos (2 * Real.pi * (k.val : ℝ) / 5) ∧
    (k = 1 ∨ k = 2 → 0 < (icoP 0 ⨯₃ icoP k) ⬝ᵥ icosahedron.axis) ∧
    (k = 3 ∨ k = 4 → (icoP 0 ⨯₃ icoP k) ⬝ᵥ icosahedron.axis < 0) := by
  have hd := Bridge.dotAA_pos Bridge.icoA_ne
  have hc : (0 : ℝ) < 1 / HeptaAngles.ev (HeptaAngles.zvDot HeptaAngles.icoA HeptaAngles.icoA) := div_pos one_pos hd
  have hcc := mul_pos hc hc
  obtain ⟨o1, o2, o3, o4⟩ := HeptaAngles.opening_angles k.val k.isLt
  have o0 := HeptaAngles.ev_pos HeptaAngles.opening_exact.2.2.1
  have hk0 : HeptaAngles.pk ((0 : Fin 5) : ℕ) = HeptaAngles.pk 0 := rfl
  rw [Bridge.icoP_ev, Bridge.icoP_ev, hk0, Bridge.axis_ev]
  simp only [dotProduct_smul, smul_dotProduct, Bridge.evV_dot, smul_eq_mul, LinearMap.map_smul,
    LinearMap.smul_apply, Bridge.evV_cross]
  refine ⟨by positivity, by rw [o1], by rw [o2]; ring, fun h => ?_, fun h => ?_⟩
  · have h' : k.val = 1 ∨ k.val = 2 := h.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
    exact mul_pos hc (mul_pos hc (o3 h'))
  · have h' : k.val = 3 ∨ k.val = 4 := h.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc (o4 h'))

namespace Bridge
open HeptaAngles hiding Tet dist2 triBody polyBody Solid dodecahedron icosahedron cube tetrahedron octahedron angleCount icoRef

lemma outwardMoves_eq (n : ℕ) : outwardMoves n = ↑(HeptaFormula.CP n) := by
  ext k
  rw [Finset.mem_coe, HeptaFormula.mem_CP]
  rfl

lemma ncard_outward (n : ℕ) : (outwardMoves n).ncard = (n + 1) * (n + 2) / 2 := by
  rw [outwardMoves_eq, Set.ncard_coe_finset, HeptaFormula.card_CP]

lemma inwardMoves_succ (n : ℕ) : inwardMoves (n + 1) = outwardMoves n := by
  ext k
  simp only [inwardMoves, outwardMoves, Set.mem_setOf_eq]
  omega

lemma ncard_inward (n : ℕ) : (inwardMoves n).ncard = n * (n + 1) / 2 := by
  rcases n with _ | n
  · have : inwardMoves 0 = ∅ := by
      ext k
      simp only [inwardMoves, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [this, Set.ncard_empty]
  · rw [inwardMoves_succ, ncard_outward]

instance decEqTet : DecidableEq HeptaAngles.Tet :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq ZV)
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq ZV) (inferInstance : DecidableEq ZV))

/-- The three corners of a tetrahedron. -/
def tri (T : Tet) : Set P3 := {T.1, T.2.1, T.2.2}

lemma tri_perm {T T' : HeptaAngles.Tet} (h : T' ∈ perms6 T) (c : ℝ) :
    tri (scT c (evT T')) = tri (scT c (evT T)) := by
  simp only [perms6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ext x; simp only [tri, scT, evT, Set.mem_insert_iff, Set.mem_singleton_iff]; try tauto)

lemma smul_evV_inj {c : ℝ} (hc : c ≠ 0) {x y : ZV} (h : c • evV x = c • evV y) : x = y :=
  evV_injective (smul_right_injective P3 hc h)

lemma pieces_card {RB : Set Tet} {BL : List HeptaAngles.Tet} {k : ℝ} (hk : 0 < k) (h : BodyRel RB BL k)
    (hnd : BL.Nodup) (hinj : ∀ T ∈ BL, ∀ U ∈ BL, T.1 ∈ [U.1, U.2.1, U.2.2] → T.2.1 ∈ [U.1, U.2.1, U.2.2] →
      T.2.2 ∈ [U.1, U.2.1, U.2.2] → T = U) :
    {F : Set P3 | ∃ T ∈ RB, F = {T.1, T.2.1, T.2.2}}.ncard = BL.length := by
  have hc : (1 / k : ℝ) ≠ 0 := by positivity
  have hset : {F : Set P3 | ∃ T ∈ RB, F = {T.1, T.2.1, T.2.2}} =
      (fun T' => tri (scT (1 / k) (evT T'))) '' (↑BL.toFinset : Set HeptaAngles.Tet) := by
    ext F
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨T', hT', T'', hp, he⟩ := h.1 T hT
      refine ⟨T', hT', ?_⟩
      rw [← tri_perm hp, ← he]
      simp only [tri, scT, smul_smul, one_div, inv_mul_cancel₀ hk.ne', one_smul]
    · rintro ⟨T', hT', rfl⟩
      exact ⟨_, h.2 T' hT', rfl⟩
  rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]
  intro T hT U hU he
  simp only [Finset.mem_coe, List.mem_toFinset] at hT hU
  simp only [tri, scT, evT] at he
  have mem : ∀ x : ZV, (1 / k : ℝ) • evV x ∈ ({(1 / k : ℝ) • evV U.1, (1 / k : ℝ) • evV U.2.1,
      (1 / k : ℝ) • evV U.2.2} : Set P3) → x ∈ [U.1, U.2.1, U.2.2] := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with hx | hx | hx
    · exact Or.inl (smul_evV_inj hc hx)
    · exact Or.inr (Or.inl (smul_evV_inj hc hx))
    · exact Or.inr (Or.inr (smul_evV_inj hc hx))
  have m1 : (1 / k : ℝ) • evV T.1 ∈ ({(1 / k : ℝ) • evV T.1, (1 / k : ℝ) • evV T.2.1, (1 / k : ℝ) • evV T.2.2} :
    Set P3) := Set.mem_insert _ _
  have m2 : (1 / k : ℝ) • evV T.2.1 ∈ ({(1 / k : ℝ) • evV T.1, (1 / k : ℝ) • evV T.2.1, (1 / k : ℝ) • evV T.2.2} :
    Set P3) := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have m3 : (1 / k : ℝ) • evV T.2.2 ∈ ({(1 / k : ℝ) • evV T.1, (1 / k : ℝ) • evV T.2.1, (1 / k : ℝ) • evV T.2.2} :
    Set P3) := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [he] at m1 m2 m3
  exact hinj T hT U hU (mem _ m1) (mem _ m2) (mem _ m3)

/-- One body tetrahedron in the list for each body piece. -/
def piecesOK (BL : List HeptaAngles.Tet) : Bool :=
  decide BL.Nodup && BL.all (fun T => BL.all (fun U => !(T.1 ∈ [U.1, U.2.1, U.2.2] && T.2.1 ∈ [U.1, U.2.1, U.2.2] &&
    T.2.2 ∈ [U.1, U.2.1, U.2.2]) || decide (T = U)))

lemma pieces_card' {RB : Set Tet} {BL : List HeptaAngles.Tet} {k : ℝ} (hk : 0 < k) (h : BodyRel RB BL k)
    (hok : piecesOK BL = true) : {F : Set P3 | ∃ T ∈ RB, F = {T.1, T.2.1, T.2.2}}.ncard = BL.length := by
  simp only [piecesOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at hok
  refine pieces_card hk h hok.1 (fun T hT U hU h1 h2 h3 => ?_)
  rcases hok.2 T hT U hU with ((h | h) | h) | h
  · exact absurd h1 (by simpa using h)
  · exact absurd h2 (by simpa using h)
  · exact absurd h3 (by simpa using h)
  · exact h

end Bridge

/-- DICTO's half-shell law: per body piece, whole shell `n` has `(n + 1)(n + 2)/2` outward pieces and `n(n + 1)/2`
inward pieces; the inward pieces of whole shell `n + 1` are counted as the outward pieces of whole shell `n`; outward to
inward is `(n + 2) : n`; together `(n + 1)²`. -/
theorem half_shell_law (n : ℕ) :
    (outwardMoves n).ncard = (n + 1) * (n + 2) / 2 ∧ (inwardMoves n).ncard = n * (n + 1) / 2 ∧
    inwardMoves (n + 1) = outwardMoves n ∧ n * (outwardMoves n).ncard = (n + 2) * (inwardMoves n).ncard ∧
    (outwardMoves n).ncard + (inwardMoves n).ncard = (n + 1) ^ 2 := by
  rw [Bridge.ncard_outward, Bridge.ncard_inward]
  refine ⟨rfl, rfl, Bridge.inwardMoves_succ n, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Nat.even_mul_succ_self n
    obtain ⟨b, hb⟩ := Nat.even_mul_succ_self (n + 1)
    rw [show (n + 1) * (n + 2) = (n + 1) * (n + 1 + 1) by ring, hb, ha]
    have : b = a + n + 1 := by nlinarith
    subst this
    rw [show a + n + 1 + (a + n + 1) = 2 * (a + n + 1) by ring, show a + a = 2 * a by ring,
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    nlinarith
  · obtain ⟨a, ha⟩ := Nat.even_mul_succ_self n
    have e : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [e, ha, show a + a + 2 * (n + 1) = 2 * (a + n + 1) by ring, show a + a = 2 * a by ring,
      Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    nlinarith
/-- The body pieces: 60 for the dodecahedron, 20 for the icosahedron, 24 for the cube, 4 for the tetrahedron, 8 for the
octahedron. With `half_shell_law`, whole shell `n` of a solid with `P` body pieces has `P (n + 1)(n + 2)/2` outward and
`P n(n + 1)/2` inward pieces. -/
theorem body_pieces : (bodyPieces dodecahedron).ncard = 60 ∧ (bodyPieces icosahedron).ncard = 20 ∧
    (bodyPieces cube).ncard = 24 ∧ (bodyPieces tetrahedron).ncard = 4 ∧ (bodyPieces octahedron).ncard = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Bridge.pieces_card' (by norm_num) Bridge.dod_rel (by decide +kernel)).trans (by decide +kernel)
  · exact (Bridge.pieces_card' one_pos Bridge.ico_rel (by decide +kernel)).trans (by decide +kernel)
  · exact (Bridge.pieces_card' (by norm_num) Bridge.cube_rel (by decide +kernel)).trans (by decide +kernel)
  · exact (Bridge.pieces_card' one_pos Bridge.tet_rel (by decide +kernel)).trans (by decide +kernel)
  · exact (Bridge.pieces_card' one_pos Bridge.oct_rel (by decide +kernel)).trans (by decide +kernel)

namespace Bridge
open HeptaAngles hiding Tet dist2 triBody polyBody Solid dodecahedron icosahedron cube tetrahedron octahedron angleCount icoRef

lemma evV_add (u v : ZV) : evV (zvAdd u v) = evV u + evV v := by
  ext i; fin_cases i <;> simp [evV, zvAdd, zpAdd, ev] <;> ring

lemma evV_zsmul (k : ℤ) (u : ZV) : evV (zvZsmul k u) = (k : ℝ) • evV u := by
  ext i; fin_cases i <;> simp [evV, zvZsmul, zpZsmul, ev] <;> ring

/-- A witness `(m, c1, c2, c3, a, b)`. -/
abbrev Wit := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- `m x = c1 C1 + c2 C2 + c3 C3 + 5a A + 5b φA`, `m ≠ 0`, exactly. -/
def eqOK (A x C1 C2 C3 : ZV) (w : Wit) : Bool :=
  decide (w.1 ≠ 0) && decide (zvZsmul w.1 x = zvAdd (zvAdd (zvAdd (zvAdd (zvZsmul w.2.1 C1) (zvZsmul w.2.2.1 C2))
    (zvZsmul w.2.2.2.1 C3)) (zvZsmul (5 * w.2.2.2.2.1) A)) (zvZsmul (5 * w.2.2.2.2.2) (zvSmul gPhi A)))

lemma ev_gPhi : ev gPhi = φ := by simp [ev, gPhi]

lemma eqOK_real {A x C1 C2 C3 : ZV} {w : Wit} (h : eqOK A x C1 C2 C3 w = true) :
    ∃ (m : ℤ) (c : Fin 3 → ℤ) (a b : ℤ), m ≠ 0 ∧ (m : ℝ) • ((1 / 5 : ℝ) • evV x) =
      ∑ l, (c l : ℝ) • (![(1 / 5 : ℝ) • evV C1, (1 / 5 : ℝ) • evV C2, (1 / 5 : ℝ) • evV C3] l) + (a : ℝ) • evV A +
        (b : ℝ) • (φ • evV A) := by
  simp only [eqOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, he⟩ := h
  refine ⟨w.1, ![w.2.1, w.2.2.1, w.2.2.2.1], w.2.2.2.2.1, w.2.2.2.2.2, hm, ?_⟩
  have e := congrArg evV he
  simp only [evV_add, evV_zsmul, evV_smul, ev_gPhi] at e
  rw [Fin.sum_univ_three, smul_comm (w.1 : ℝ) (1 / 5 : ℝ), e]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  module

/-- The checks of one pair, one for each corner `k`. -/
def chk3 (A : ZV) (xs : List ZV) (C1 C2 C3 : ZV) (W : ℕ → Wit) : Bool :=
  (List.range 3).all (fun k => eqOK A (xs.getD k zvZero) C1 C2 C3 (W k))

lemma chk3_real {A : ZV} {X1 X2 X3 C1 C2 C3 : ZV} {W : ℕ → Wit} (h : chk3 A [X1, X2, X3] C1 C2 C3 W = true) :
    ∀ k : Fin 3, ∃ (m : ℤ) (c : Fin 3 → ℤ) (a b : ℤ), m ≠ 0 ∧
      (m : ℝ) • (![(1 / 5 : ℝ) • evV X1, (1 / 5 : ℝ) • evV X2, (1 / 5 : ℝ) • evV X3] k) =
      ∑ l, (c l : ℝ) • (![(1 / 5 : ℝ) • evV C1, (1 / 5 : ℝ) • evV C2, (1 / 5 : ℝ) • evV C3] l) + (a : ℝ) • evV A +
        (b : ℝ) • (φ • evV A) := by
  simp only [chk3, List.all_eq_true, List.mem_range] at h
  intro k
  fin_cases k
  · exact eqOK_real (h 0 (by norm_num))
  · exact eqOK_real (h 1 (by norm_num))
  · exact eqOK_real (h 2 (by norm_num))

def phiT (T : HeptaAngles.Tet) : List ZV := [zvSmul gPhi T.1, zvSmul gPhi T.2.1, zvSmul gPhi T.2.2]
def lT (T : HeptaAngles.Tet) : List ZV := [T.1, T.2.1, T.2.2]

def dodA : ZV := (gPhi, (0, 0), gInv)

def rowV (r : List ℕ) (k : ℕ) : ZV :=
  (((r.getD (6 * k) 0 : ℤ) - 8, (r.getD (6 * k + 1) 0 : ℤ) - 8), ((r.getD (6 * k + 2) 0 : ℤ) - 8,
    (r.getD (6 * k + 3) 0 : ℤ) - 8), ((r.getD (6 * k + 4) 0 : ℤ) - 8, (r.getD (6 * k + 5) 0 : ℤ) - 8))
def rowT (r : List ℕ) : HeptaAngles.Tet := (rowV r 0, rowV r 1, rowV r 2)
/-- Body tetrahedron `i`. -/
def tetAt (i : ℕ) : HeptaAngles.Tet := rowT (dodTable.getD i [])
/-- The witness `k` of a row starting at `off` (entries stored as value + 100). -/
def dw (r : List ℕ) (i : ℕ) : ℤ := (r.getD i 0 : ℤ) - 100
def witAt (r : List ℕ) (off k : ℕ) : Wit :=
  (dw r (off + 6 * k), dw r (off + 6 * k + 1), dw r (off + 6 * k + 2), dw r (off + 6 * k + 3), dw r (off + 6 * k + 4),
    dw r (off + 6 * k + 5))

def goldenW : List (List ℕ) := [
  [16, 4, 105, 95, 100, 100, 101, 103, 115, 50, 115, 110, 95, 105, 105, 100, 95, 95, 100, 105, 105, 95, 100, 100, 101, 103, 105, 50, 115, 110, 115, 115, 105, 150, 85, 85, 85, 90],
  [17, 4, 105, 95, 100, 100, 101, 103, 105, 100, 95, 95, 100, 105, 115, 50, 115, 110, 95, 105, 105, 95, 100, 100, 101, 103, 105, 50, 110, 115, 115, 115, 105, 150, 85, 85, 85, 90],
  [31, 4, 105, 105, 100, 100, 101, 103, 105, 100, 105, 105, 100, 105, 115, 150, 85, 90, 95, 105, 105, 105, 100, 100, 99, 97, 105, 150, 90, 85, 85, 85, 105, 50, 115, 115, 115, 110],
  [32, 4, 105, 105, 100, 100, 101, 103, 115, 150, 85, 90, 95, 105, 105, 100, 105, 105, 100, 105, 105, 105, 100, 100, 99, 97, 105, 150, 85, 90, 85, 85, 105, 50, 115, 115, 115, 110],
  [25, 7, 105, 95, 100, 100, 101, 103, 115, 50, 110, 115, 95, 105, 105, 100, 95, 95, 100, 105, 105, 95, 100, 100, 101, 103, 105, 150, 85, 85, 85, 90, 105, 50, 115, 110, 115, 115],
  [26, 7, 105, 95, 100, 100, 101, 103, 105, 100, 95, 95, 100, 105, 115, 50, 110, 115, 95, 105, 105, 95, 100, 100, 101, 103, 105, 150, 85, 85, 85, 90, 105, 50, 110, 115, 115, 115],
  [42, 7, 105, 105, 100, 100, 101, 103, 105, 100, 105, 105, 100, 105, 115, 150, 90, 85, 95, 105, 105, 105, 100, 100, 99, 97, 105, 50, 115, 115, 115, 110, 105, 150, 90, 85, 85, 85],
  [43, 7, 105, 105, 100, 100, 101, 103, 115, 150, 90, 85, 95, 105, 105, 100, 105, 105, 100, 105, 105, 105, 100, 100, 99, 97, 105, 50, 115, 115, 115, 110, 105, 150, 85, 90, 85, 85],
  [10, 13, 115, 120, 105, 100, 105, 95, 105, 100, 105, 105, 100, 95, 115, 150, 90, 85, 105, 95, 110, 95, 105, 105, 100, 105, 105, 125, 90, 90, 95, 95, 105, 75, 115, 110, 105, 110],
  [10, 21, 105, 105, 100, 100, 99, 97, 105, 100, 105, 105, 100, 95, 115, 150, 90, 85, 105, 95, 105, 105, 100, 100, 101, 103, 105, 50, 115, 115, 85, 90, 105, 150, 90, 85, 115, 115],
  [10, 37, 105, 95, 100, 100, 101, 103, 105, 100, 95, 95, 100, 105, 115, 50, 110, 115, 95, 105, 105, 95, 100, 100, 101, 103, 105, 150, 85, 85, 85, 90, 105, 50, 110, 115, 115, 115],
  [10, 55, 115, 80, 95, 100, 95, 105, 105, 100, 95, 95, 100, 105, 115, 50, 110, 115, 95, 105, 110, 105, 95, 95, 100, 105, 105, 75, 110, 110, 95, 95, 105, 125, 85, 90, 105, 110],
  [11, 13, 115, 120, 105, 100, 105, 95, 115, 150, 90, 85, 105, 95, 105, 100, 105, 105, 100, 95, 110, 95, 105, 105, 100, 105, 105, 125, 90, 90, 95, 95, 105, 75, 110, 115, 105, 110],
  [11, 21, 105, 105, 100, 100, 99, 97, 115, 150, 90, 85, 105, 95, 105, 100, 105, 105, 100, 95, 105, 105, 100, 100, 101, 103, 105, 50, 115, 115, 85, 90, 105, 150, 85, 90, 115, 115],
  [11, 37, 105, 95, 100, 100, 101, 103, 115, 50, 110, 115, 95, 105, 105, 100, 95, 95, 100, 105, 105, 95, 100, 100, 101, 103, 105, 150, 85, 85, 85, 90, 105, 50, 115, 110, 115, 115],
  [11, 55, 115, 80, 95, 100, 95, 105, 115, 50, 110, 115, 95, 105, 105, 100, 95, 95, 100, 105, 110, 105, 95, 95, 100, 105, 105, 75, 110, 110, 95, 95, 105, 125, 90, 85, 105, 110],
  [57, 13, 115, 80, 95, 100, 105, 95, 105, 100, 95, 95, 100, 95, 115, 50, 110, 115, 105, 95, 110, 105, 95, 95, 100, 95, 105, 75, 110, 110, 105, 105, 105, 125, 85, 90, 95, 90],
  [58, 13, 115, 80, 95, 100, 105, 95, 115, 50, 110, 115, 105, 95, 105, 100, 95, 95, 100, 95, 110, 105, 95, 95, 100, 95, 105, 75, 110, 110, 105, 105, 105, 125, 90, 85, 95, 90],
  [16, 19, 115, 120, 100, 105, 105, 95, 105, 100, 105, 105, 100, 95, 115, 150, 85, 90, 105, 95, 110, 95, 105, 105, 100, 105, 105, 75, 115, 110, 105, 110, 105, 125, 90, 90, 95, 95],
  [16, 34, 115, 80, 100, 95, 95, 105, 115, 50, 115, 110, 95, 105, 105, 100, 95, 95, 100, 105, 110, 105, 95, 95, 100, 105, 105, 125, 90, 85, 105, 110, 105, 75, 110, 110, 95, 95],
  [16, 49, 105, 105, 100, 100, 99, 97, 105, 100, 105, 105, 100, 95, 115, 150, 85, 90, 105, 95, 105, 105, 100, 100, 101, 103, 105, 150, 90, 85, 115, 115, 105, 50, 115, 115, 85, 90],
  [17, 19, 115, 120, 100, 105, 105, 95, 115, 150, 85, 90, 105, 95, 105, 100, 105, 105, 100, 95, 110, 95, 105, 105, 100, 105, 105, 75, 110, 115, 105, 110, 105, 125, 90, 90, 95, 95],
  [17, 34, 115, 80, 100, 95, 95, 105, 105, 100, 95, 95, 100, 105, 115, 50, 115, 110, 95, 105, 110, 105, 95, 95, 100, 105, 105, 125, 85, 90, 105, 110, 105, 75, 110, 110, 95, 95],
  [17, 49, 105, 105, 100, 100, 99, 97, 115, 150, 85, 90, 105, 95, 105, 100, 105, 105, 100, 95, 105, 105, 100, 100, 101, 103, 105, 150, 85, 90, 115, 115, 105, 50, 115, 115, 85, 90],
  [31, 19, 115, 80, 100, 95, 105, 95, 115, 50, 115, 110, 105, 95, 105, 100, 95, 95, 100, 95, 110, 105, 95, 95, 100, 95, 105, 125, 90, 85, 95, 90, 105, 75, 110, 110, 105, 105],
  [32, 19, 115, 80, 100, 95, 105, 95, 105, 100, 95, 95, 100, 95, 115, 50, 115, 110, 105, 95, 110, 105, 95, 95, 100, 95, 105, 125, 85, 90, 95, 90, 105, 75, 110, 110, 105, 105],
  [57, 21, 105, 95, 100, 100, 99, 97, 105, 100, 95, 95, 100, 95, 115, 50, 110, 115, 105, 95, 105, 95, 100, 100, 99, 97, 105, 150, 85, 85, 115, 110, 105, 50, 110, 115, 85, 85],
  [58, 21, 105, 95, 100, 100, 99, 97, 115, 50, 110, 115, 105, 95, 105, 100, 95, 95, 100, 95, 105, 95, 100, 100, 99, 97, 105, 150, 85, 85, 115, 110, 105, 50, 115, 110, 85, 85],
  [25, 28, 115, 120, 105, 100, 105, 95, 115, 150, 90, 85, 105, 95, 105, 100, 105, 105, 100, 95, 110, 95, 105, 105, 100, 105, 105, 125, 90, 90, 95, 95, 105, 75, 110, 115, 105, 110],
  [25, 40, 115, 80, 95, 100, 95, 105, 115, 50, 110, 115, 95, 105, 105, 100, 95, 95, 100, 105, 110, 105, 95, 95, 100, 105, 105, 75, 110, 110, 95, 95, 105, 125, 90, 85, 105, 110],
  [25, 51, 105, 105, 100, 100, 99, 97, 115, 150, 90, 85, 105, 95, 105, 100, 105, 105, 100, 95, 105, 105, 100, 100, 101, 103, 105, 50, 115, 115, 85, 90, 105, 150, 85, 90, 115, 115],
  [26, 28, 115, 120, 105, 100, 105, 95, 105, 100, 105, 105, 100, 95, 115, 150, 90, 85, 105, 95, 110, 95, 105, 105, 100, 105, 105, 125, 90, 90, 95, 95, 105, 75, 115, 110, 105, 110],
  [26, 40, 115, 80, 95, 100, 95, 105, 105, 100, 95, 95, 100, 105, 115, 50, 110, 115, 95, 105, 110, 105, 95, 95, 100, 105, 105, 75, 110, 110, 95, 95, 105, 125, 85, 90, 105, 110],
  [26, 51, 105, 105, 100, 100, 99, 97, 105, 100, 105, 105, 100, 95, 115, 150, 90, 85, 105, 95, 105, 105, 100, 100, 101, 103, 105, 50, 115, 115, 85, 90, 105, 150, 90, 85, 115, 115],
  [42, 28, 115, 80, 95, 100, 105, 95, 105, 100, 95, 95, 100, 95, 115, 50, 110, 115, 105, 95, 110, 105, 95, 95, 100, 95, 105, 75, 110, 110, 105, 105, 105, 125, 85, 90, 95, 90],
  [43, 28, 115, 80, 95, 100, 105, 95, 115, 50, 110, 115, 105, 95, 105, 100, 95, 95, 100, 95, 110, 105, 95, 95, 100, 95, 105, 75, 110, 110, 105, 105, 105, 125, 90, 85, 95, 90],
  [31, 34, 115, 120, 100, 105, 95, 105, 105, 100, 105, 105, 100, 105, 115, 150, 85, 90, 95, 105, 110, 95, 105, 105, 100, 95, 105, 75, 115, 110, 95, 90, 105, 125, 90, 90, 105, 105],
  [31, 49, 105, 95, 100, 100, 99, 97, 115, 50, 115, 110, 105, 95, 105, 100, 95, 95, 100, 95, 105, 95, 100, 100, 99, 97, 105, 50, 115, 110, 85, 85, 105, 150, 85, 85, 115, 110],
  [32, 34, 115, 120, 100, 105, 95, 105, 115, 150, 85, 90, 95, 105, 105, 100, 105, 105, 100, 105, 110, 95, 105, 105, 100, 95, 105, 75, 110, 115, 95, 90, 105, 125, 90, 90, 105, 105],
  [32, 49, 105, 95, 100, 100, 99, 97, 105, 100, 95, 95, 100, 95, 115, 50, 115, 110, 105, 95, 105, 95, 100, 100, 99, 97, 105, 50, 110, 115, 85, 85, 105, 150, 85, 85, 115, 110],
  [57, 37, 105, 105, 100, 100, 101, 103, 105, 100, 105, 105, 100, 105, 115, 150, 90, 85, 95, 105, 105, 105, 100, 100, 99, 97, 105, 50, 115, 115, 115, 110, 105, 150, 90, 85, 85, 85],
  [58, 37, 105, 105, 100, 100, 101, 103, 115, 150, 90, 85, 95, 105, 105, 100, 105, 105, 100, 105, 105, 105, 100, 100, 99, 97, 105, 50, 115, 115, 115, 110, 105, 150, 85, 90, 85, 85],
  [42, 40, 115, 120, 105, 100, 95, 105, 105, 100, 105, 105, 100, 105, 115, 150, 90, 85, 95, 105, 110, 95, 105, 105, 100, 95, 105, 125, 90, 90, 105, 105, 105, 75, 115, 110, 95, 90],
  [43, 40, 115, 120, 105, 100, 95, 105, 115, 150, 90, 85, 95, 105, 105, 100, 105, 105, 100, 105, 110, 95, 105, 105, 100, 95, 105, 125, 90, 90, 105, 105, 105, 75, 110, 115, 95, 90],
  [42, 51, 105, 95, 100, 100, 99, 97, 105, 100, 95, 95, 100, 95, 115, 50, 110, 115, 105, 95, 105, 95, 100, 100, 99, 97, 105, 150, 85, 85, 115, 110, 105, 50, 110, 115, 85, 85],
  [43, 51, 105, 95, 100, 100, 99, 97, 115, 50, 110, 115, 105, 95, 105, 100, 95, 95, 100, 95, 105, 95, 100, 100, 99, 97, 105, 150, 85, 85, 115, 110, 105, 50, 115, 110, 85, 85],
  [57, 55, 115, 120, 105, 100, 95, 105, 105, 100, 105, 105, 100, 105, 115, 150, 90, 85, 95, 105, 110, 95, 105, 105, 100, 95, 105, 125, 90, 90, 105, 105, 105, 75, 115, 110, 95, 90],
  [58, 55, 115, 120, 105, 100, 95, 105, 115, 150, 90, 85, 95, 105, 105, 100, 105, 105, 100, 105, 110, 95, 105, 105, 100, 95, 105, 125, 90, 90, 105, 105, 105, 75, 110, 115, 95, 90]]

def rationalW : List (List ℕ) := [
  [0, 47, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [3, 45, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [4, 19, 105, 110, 95, 95, 101, 98, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 110, 105, 95, 95, 99, 102, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [4, 34, 105, 90, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 110, 95, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [4, 49, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [5, 52, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [7, 28, 105, 110, 95, 95, 101, 98, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 110, 105, 95, 95, 99, 102, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [7, 40, 105, 90, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 110, 95, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [7, 51, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [8, 50, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [10, 11, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 105, 110, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 105, 110],
  [10, 57, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [10, 58, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 95, 90, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 105, 110],
  [11, 57, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 95, 90, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 105, 110],
  [11, 58, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [12, 56, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [13, 21, 110, 95, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 105, 90, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [13, 37, 110, 105, 95, 95, 99, 102, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 110, 95, 95, 101, 98, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [13, 55, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [14, 59, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [15, 33, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [16, 17, 105, 105, 100, 100, 100, 100, 115, 150, 85, 75, 105, 110, 105, 100, 100, 105, 100, 100, 105, 105, 100, 100, 100, 100, 115, 150, 85, 75, 105, 110, 105, 100, 100, 105, 100, 100],
  [16, 31, 105, 95, 100, 100, 100, 100, 115, 50, 115, 125, 95, 90, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 115, 50, 115, 125, 105, 110, 105, 100, 100, 95, 100, 100],
  [16, 32, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [17, 31, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [17, 32, 105, 95, 100, 100, 100, 100, 115, 50, 115, 125, 95, 90, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 115, 50, 115, 125, 105, 110, 105, 100, 100, 95, 100, 100],
  [18, 30, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [19, 34, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [19, 49, 110, 95, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 105, 90, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [20, 38, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [21, 37, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [21, 55, 105, 110, 95, 95, 99, 102, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 110, 105, 95, 95, 101, 98, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [22, 36, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [25, 26, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 105, 110, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 105, 110],
  [25, 42, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 95, 90, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 105, 110],
  [25, 43, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [26, 42, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [26, 43, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 95, 90, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 115, 50, 125, 115, 105, 110],
  [27, 41, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [28, 40, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [28, 51, 110, 95, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 105, 90, 105, 105, 101, 98, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [29, 44, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 105, 95, 100, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [31, 32, 105, 105, 100, 100, 100, 100, 115, 150, 85, 75, 95, 90, 105, 100, 100, 105, 100, 100, 105, 105, 100, 100, 100, 100, 115, 150, 85, 75, 95, 90, 105, 100, 100, 105, 100, 100],
  [34, 49, 110, 105, 95, 95, 101, 98, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100, 105, 110, 95, 95, 99, 102, 105, 100, 100, 95, 100, 100, 105, 100, 95, 100, 100, 100],
  [37, 55, 105, 90, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100, 110, 95, 105, 105, 99, 102, 105, 100, 105, 100, 100, 100, 105, 100, 100, 105, 100, 100],
  [40, 51, 110, 105, 95, 95, 101, 98, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100, 105, 110, 95, 95, 99, 102, 105, 100, 95, 100, 100, 100, 105, 100, 100, 95, 100, 100],
  [42, 43, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 95, 90, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 95, 90],
  [57, 58, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 95, 90, 105, 105, 100, 100, 100, 100, 105, 100, 105, 100, 100, 100, 115, 150, 75, 85, 95, 90]]

def goldenOK : Bool := goldenW.all (fun r =>
  chk3 dodA (phiT (tetAt (r.getD 1 0))) (tetAt (r.getD 0 0)).1 (tetAt (r.getD 0 0)).2.1 (tetAt (r.getD 0 0)).2.2
      (witAt r 2) &&
    chk3 dodA (lT (tetAt (r.getD 0 0))) (zvSmul gPhi (tetAt (r.getD 1 0)).1) (zvSmul gPhi (tetAt (r.getD 1 0)).2.1)
      (zvSmul gPhi (tetAt (r.getD 1 0)).2.2) (witAt r 20))

def rationalOK : Bool := rationalW.all (fun r =>
  chk3 dodA (lT (tetAt (r.getD 1 0))) (tetAt (r.getD 0 0)).1 (tetAt (r.getD 0 0)).2.1 (tetAt (r.getD 0 0)).2.2
      (witAt r 2) &&
    chk3 dodA (lT (tetAt (r.getD 0 0))) (tetAt (r.getD 1 0)).1 (tetAt (r.getD 1 0)).2.1 (tetAt (r.getD 1 0)).2.2
      (witAt r 20))

lemma dodTable_eq : dodTable.map rowT = HeptaAngles.dodBody := by decide +kernel

lemma dod_axis : dodecahedron.axis = evV dodA :=
  show (![φ, 0, 1 / φ] : P3) = evV (gPhi, (0, 0), gInv) from
    vec_eq (by evs) (by evs) (by rw [one_div_phi]; simp [ev, gInv]; ring)

lemma dodCone_eq (i : Fin 60) : dodCone i = ![(1 / 5 : ℝ) • evV (tetAt i).1, (1 / 5 : ℝ) • evV (tetAt i).2.1,
    (1 / 5 : ℝ) • evV (tetAt i).2.2] := by
  funext k; fin_cases k <;> rfl

lemma phi_vec (X1 X2 X3 : ZV) (k : Fin 3) :
    φ • (![(1 / 5 : ℝ) • evV X1, (1 / 5 : ℝ) • evV X2, (1 / 5 : ℝ) • evV X3] k) =
    ![(1 / 5 : ℝ) • evV (zvSmul gPhi X1), (1 / 5 : ℝ) • evV (zvSmul gPhi X2), (1 / 5 : ℝ) • evV (zvSmul gPhi X3)] k := by
  fin_cases k <;> simp [evV_smul, ev_gPhi] <;> exact smul_comm _ _ _

lemma mem_W {L : List (List ℕ)} {P : List (Fin 60 × Fin 60)}
    (hP : P.map (fun p => (p.1.val, p.2.val)) = L.map (fun r => (r.getD 0 0, r.getD 1 0)))
    {p : Fin 60 × Fin 60} (hp : p ∈ P) : ∃ r ∈ L, r.getD 0 0 = p.1.val ∧ r.getD 1 0 = p.2.val := by
  have : (p.1.val, p.2.val) ∈ L.map (fun r => (r.getD 0 0, r.getD 1 0)) := hP ▸ List.mem_map_of_mem hp
  obtain ⟨r, hr, h⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at h
  exact ⟨r, hr, h.1, h.2⟩

lemma tetAt_mem (i : Fin 60) : tetAt i ∈ HeptaAngles.dodBody := by
  have hl : dodTable.length = 60 := by decide +kernel
  have hi : (i : ℕ) < dodTable.length := by omega
  rw [← dodTable_eq, tetAt, List.getD_eq_getElem _ _ hi]
  exact List.mem_map_of_mem (List.getElem_mem hi)

end Bridge

/-- The golden cone pairs of the dodecahedron: the rows of `dodTable` are body tetrahedra; for the 48 pairs of
`goldenPairs`, `V_i = φ V_j`; for the 48 pairs of `rationalPairs`, `V_i = V_j`; the 96 pairs are distinct. -/
theorem dodecahedron_golden_pairs :
    (∀ i : Fin 60, (dodCone i 0, dodCone i 1, dodCone i 2) ∈ dodecahedron.body) ∧
    (∀ p ∈ goldenPairs, GoldenIncl dodecahedron.axis (dodCone p.1) (dodCone p.2) ∧
      GoldenInclRev dodecahedron.axis (dodCone p.1) (dodCone p.2)) ∧
    (∀ p ∈ rationalPairs, RationalIncl dodecahedron.axis (dodCone p.1) (dodCone p.2) ∧
      RationalIncl dodecahedron.axis (dodCone p.2) (dodCone p.1)) ∧
    goldenPairs.length = 48 ∧ rationalPairs.length = 48 ∧ (goldenPairs ++ rationalPairs).Nodup := by
  have gok : Bridge.goldenOK = true := by decide +kernel
  have rok : Bridge.rationalOK = true := by decide +kernel
  have gP : goldenPairs.map (fun p => (p.1.val, p.2.val)) =
      Bridge.goldenW.map (fun r => (r.getD 0 0, r.getD 1 0)) := by decide +kernel
  have rP : rationalPairs.map (fun p => (p.1.val, p.2.val)) =
      Bridge.rationalW.map (fun r => (r.getD 0 0, r.getD 1 0)) := by decide +kernel
  refine ⟨fun i => ?_, fun p hp => ?_, fun p hp => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have hm := Bridge.dod_rel.2 _ (Bridge.tetAt_mem i)
    rw [Bridge.dodCone_eq]
    convert hm using 1
    simp only [Bridge.scT, Bridge.evT]
    norm_num
  · obtain ⟨e, he, h0, h1⟩ := Bridge.mem_W gP hp
    have h := List.all_eq_true.mp gok e he
    simp only [Bool.and_eq_true, h0, h1] at h
    rw [Bridge.dod_axis, Bridge.dodCone_eq, Bridge.dodCone_eq]
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [Bridge.phi_vec]; exact Bridge.chk3_real h.1 k
    · obtain ⟨m, c, a, b, hm, h2⟩ := Bridge.chk3_real h.2 k
      refine ⟨m, c, a, b, hm, ?_⟩
      rw [h2]
      simp only [Bridge.phi_vec]
  · obtain ⟨e, he, h0, h1⟩ := Bridge.mem_W rP hp
    have h := List.all_eq_true.mp rok e he
    simp only [Bool.and_eq_true, h0, h1] at h
    rw [Bridge.dod_axis, Bridge.dodCone_eq, Bridge.dodCone_eq]
    exact ⟨Bridge.chk3_real h.1, Bridge.chk3_real h.2⟩
/-- The icosahedron formula holds for every whole shell. -/
theorem icosahedron_formula (n : ℕ) : angleCount icosahedron n = icosahedronFormula n := by
  rw [Bridge.real_ico]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [HeptaGnomon.whole_ico_0]; rfl
  · rw [HeptaFormula.Ico.aw_ico hn]
    unfold HeptaFormula.Ico.fIco icosahedronFormula
    rw [if_neg (show n ≠ 0 by omega), Bridge.phiSum_any]
    unfold HeptaFormula.phiSum
    rw [Bridge.listSum_eq Nat.totient (n + 2) (2 * n + 3) _ Odd Bridge.odd_iff]
    have h1 : 9 * n * n = 9 * n ^ 2 := by ring
    have h2 : (n % 3 = 0) = (3 ∣ n) := propext Nat.dvd_iff_mod_eq_zero.symm
    simp only [h1, h2]

/-- The dodecahedron bound holds for every whole shell. -/
theorem dodecahedron_bound (n : ℕ) : (angleCount dodecahedron n : ℤ) ≤ dodecahedronBound n := by
  rw [Bridge.real_dod]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [HeptaGnomon.whole_dod_0]; simp [dodecahedronBound]
  · have h := HeptaFormula.Dod.aw_dod_le hn
    have hpsi : HeptaFormula.psi n = (∑ m ∈ Finset.Icc 2 (n + 1), m.totient) +
        ∑ m ∈ (Finset.Icc (n + 2) (2 * n + 3)).filter Odd, m.totient := by
      unfold HeptaFormula.psi
      rw [Bridge.phiSum_any]
      unfold HeptaFormula.phiSum
      rw [Bridge.listSum_eq Nat.totient (n + 2) (2 * n + 3) _ Odd Bridge.odd_iff]
    unfold HeptaFormula.Dod.fDb at h
    rw [hpsi] at h
    have hsq : 216 * n * n = 216 * (n * n) := by ring
    rw [hsq] at h
    unfold dodecahedronBound
    rw [if_neg (show n ≠ 0 by omega)]
    generalize HeptaAngles.aw HeptaAngles.dodecahedron n = A at h ⊢
    generalize (∑ m ∈ Finset.Icc 2 (n + 1), m.totient) + ∑ m ∈ (Finset.Icc (n + 2) (2 * n + 3)).filter Odd, m.totient
      = S at h ⊢
    have hN : ((n : ℤ)) ^ 2 = ((n * n : ℕ) : ℤ) := by push_cast; ring
    rw [hN]
    generalize n * n = N at h ⊢
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow]
      have h2 : n % 2 = 0 := Nat.even_iff.mp he
      by_cases h3 : 3 ∣ n
      · have h3' : n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
        simp only [h2, h3', h3, if_true] at h ⊢; omega
      · have h3' : ¬ n % 3 = 0 := fun e => h3 (Nat.dvd_iff_mod_eq_zero.mpr e)
        simp only [h2, h3', h3, if_true, if_false] at h ⊢; omega
    · rw [ho.neg_one_pow]
      have h2 : ¬ n % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
      by_cases h3 : 3 ∣ n
      · have h3' : n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
        simp only [h2, h3', h3, if_true, if_false] at h ⊢; omega
      · have h3' : ¬ n % 3 = 0 := fun e => h3 (Nat.dvd_iff_mod_eq_zero.mpr e)
        simp only [h2, h3', h3, if_false] at h ⊢; omega

end HeptaShells
