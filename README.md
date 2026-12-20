# Angles Round the Axis, Shell by Shell: the Heptahedra Builds of the Five Platonic Solids in Lean

A Lean 4 / Mathlib formalisation of the section "Angles round the axis, shell by shell" of **DICTO's paper #126**,
*The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space* (Version 5,
DICTO DOI: [__P126V5__](https://doi.org/__P126V5__); all versions
[10.5281/zenodo.24698637](https://doi.org/10.5281/zenodo.24698637)).

**Known, new, and the question answered.** Known: a tetrahedron cut at three corners by a third is half of a
parallelepiped cut through its centre, a space-filling type found by Goldberg (*On the space-filling heptahedra*,
Geom. Dedicata 7 (1978) 175–184); for the regular tetrahedron the piece and its tiling are in Conway and Torquato
(*Packing, tiling, and covering with tetrahedra*, PNAS 103 (2006) 10612–10617). Paper #126 builds each Platonic solid
from such pieces round its centre and continues the build outwards in shells. New: looking along an axis through a
corner of the solid, the number of distinct angles round the axis at which the corners of the shell-`n` pieces lie, proved
exactly: the terms for the dodecahedron (shells 0 to 13) and the icosahedron (shells 0 to 7), and for the octahedron,
the tetrahedron and the cube a formula for every shell as a sum of Euler's totient. Question answered: how many
distinct angles round the axis does shell `n` show? For the three solids with rational coordinates, a totient formula
for every `n`; for the two with the golden ratio, the first terms.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code); see `formalization.yaml`,
section `automation`.

## The definitions

All in `Challenge.lean`, in real 3-space with the centre `O` at the origin (`φ` the golden ratio).

- **The solids**: tetrahedron `(1, 1, 1), (1, −1, −1), (−1, 1, −1), (−1, −1, 1)`; octahedron `(±1, 0, 0)` and shifts;
  cube `(±1, ±1, ±1)`; icosahedron `(0, ±1, ±φ)` and cyclic shifts; dodecahedron `(±1, ±1, ±1)` and `(0, ±1/φ, ±φ)` and
  cyclic shifts.
- **The body** of a solid: the tetrahedra `O, T1, T2, T3`. For the tetrahedron, octahedron and icosahedron, `T1, T2, T3`
  are the corners of a face (`triBody`: three corners pairwise at edge length). For the cube and the dodecahedron, `T1`
  is a face centre and `T2, T3` are the ends of an edge of that face (`polyBody`: a corner `v` lies on the face of
  centre `c` when `v · c = c · c`). A body is a set of ordered triples; every order of `T1, T2, T3` occurs, and the nodes
  do not depend on the order.
- **The piece** of a tetrahedron is the tetrahedron with `T1, T2, T3` cut off at a third; its ten corners
  (`pieceCorners`) are `O` and `(2/3) Tx + (1/3) Ty` for `x = 1, 2, 3` and `y ≠ x` in `0, 1, 2, 3` (`T0 = O`).
- **Shell `n`**: the pieces moved by `(2/3)(a T1 + b T2 + c T3)`, `a + b + c = n`, `a, b, c` whole numbers ≥ 0, each piece
  along the corners of its own tetrahedron. `shellNodes B n` is the set of all corners of the shell-`n` pieces.
- **The axis**: the line from `O` through the corner `A` = `(φ, 0, 1/φ)` (dodecahedron), `(φ, 0, 1)` (icosahedron),
  `(1, 1, 1)` (cube, tetrahedron), `(1, 0, 0)` (octahedron).
- **The angle** of a node `X`: the ray of `perp A X`, its projection on the plane through `O` perpendicular to the axis.
  Nodes on the axis (`perp A X = 0`) are left out. `angleCount s n` is the number of distinct rays over the nodes of
  shell `n`.

## The result

`Challenge.lean` states 9 theorems in the namespace `HeptaShells`; `Solution.lean` proves them.

| Lean theorem (`HeptaShells.`) | Statement |
|---|---|
| `dodecahedron_terms` | shells 0 to 13: 162, 516, 1140, 1872, 3168, 4584, 6012, 8136, 10308, 12552, 15492, 18456, 21540, 25296 |
| `icosahedron_terms` | shells 0 to 7: 50, 140, 300, 500, 820, 1200, 1560, 2120 |
| `octahedron_formula` | every `n`: `4 (1 + Σ φ(m) [m even, 2 ≤ m ≤ n + 1] + Σ φ(m) [m odd, 3 ≤ m ≤ 2n + 3])` |
| `tetrahedron_formula` | every `n`: `3 (1 + Σ φ(m) [2 ≤ m ≤ n + 1] + Σ φ(m) [m odd, n + 2 ≤ m ≤ 2n + 3] + Σ φ(m) [m even, n + 2 ≤ m ≤ 2n, m ≡ 2n mod 6])` |
| `cube_formula` | every `n`: `6 (1 + Σ φ(m) [2 ≤ m ≤ 2n + 3] + 2 Σ q(m) [m odd, 2n + 5 ≤ m ≤ 4n + 5])`, `q(m)` the number of `1 ≤ r ≤ m/4` prime to `m` |
| `icosahedron_nearest_corners` | the five corners `(0, 1, φ), (0, −1, φ), (1, −φ, 0), (φ, 0, −1), (1, φ, 0)` have `v · A = φ`, and two thirds of each is a node of shell 0; all corners have the length of `A`; every other corner except `A` has `v · A < φ` |
| `icosahedron_reference` | the node `(2/3) A + (1/3)(0, 1, φ)` is a node of shell 0 off the axis; among the nodes of shell 0 off the axis its projection is shortest, and among those of equal length it has the largest product with `A`; its projection spans the same ray as that of `(0, 1, φ)`. Not stated: that it is the only such node |
| `icosahedron_opening` | the projections of the five corners have equal nonzero length; the `k`-th makes with the first the angle of cosine `cos(2πk/5)`, turning counter-clockwise seen from `A` (triple product with `A` positive for `k = 1, 2`, negative for `k = 3, 4`): they lie at 0°, 72°, 144°, 216°, 288° |
| `face_planes` | each stated face centre `c` of the dodecahedron and of the cube has `v · c ≤ c · c` for every corner `v` |

In the table `φ(m)` is Euler's totient (`Nat.totient`).

## How it is proved

The library proves the counts in an exact model with coordinates in `ℤ[φ]` (pairs of integers `a + bφ`):

- `HeptaAngles`: exact arithmetic and exact sign in `ℤ[φ]`; a canonical key of a direction, equal for two nonzero
  vectors exactly when one is a positive real multiple of the other; the count of distinct keys of a list, checked by
  the kernel from a sorted list; the solids, bodies and nodes generated by rule; the icosahedron terms and opening.
- `HeptaFormula`: for the octahedron, tetrahedron and cube the projected nodes lie in a plane lattice; the directions
  are counted sector by sector as reduced pairs (a Farey count), which gives the totient sums for every `n`.
- `HeptaGnomon`: for the dodecahedron the circle of directions is cut into twelve cones and their walls, carried into
  one another by the symmetries of the solid that keep the axis; one cone and one wall of each kind are counted by the
  kernel for each shell. The count of a region is checked tetrahedron by tetrahedron (`HeptaGnomon.Blocks`): a tetrahedron
  whose three corners lie on the wrong side of the region has no node in it and is left out, which leaves 10 of the 60
  tetrahedra for the cone and 14 and 22 for the walls.

`Solution.lean` (section `Bridge`) shows that the real definitions above are that model: the corner sets are the
images of the exact lists under the injective map `ℤ[φ] → ℝ`; each real body is the exact body up to the order of
`T1, T2, T3` and a common scale; the nodes of shell `n` are the exact nodes divided by a positive number; and two
projections span the same ray exactly when their exact keys agree.

## Scope

Not formalised: the second reading of the count (only the corners that are no corner of an earlier shell; mentioned in
a comment only); the icosahedron formula for every shell; the dodecahedron beyond shell 13 and any formula for the
dodecahedron; other axes, and the independence of the counts from the corner chosen for the axis and from the size and
position of the solid; that the ten listed corners are the corners of the cut piece as a solid, and that the stated
face centres are the centroids of the faces (`face_planes` proves only that each is the foot of a plane bounding the
solid); the numbers of body pieces; the rotation by 72° that turns the five corners of the icosahedron into one another.
`Set.ncard` is 0 for an infinite set; every stated value is positive.

DICTO's entry for the same paper, heptahedra-carbon-cages-lean (registered on Palomar as PALOMAR-2026-12-04-000069),
formalises the cut piece as a solid, its tiling and the shells; no definition or library module of it is used here.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
bash scripts/build-serial.sh
CON_RON_JOBS=1 bash scripts/verify-comparator.sh
```

The term modules are decided by the kernel and are heavy: the largest (`HeptaGnomon.Terms.D13`, the dodecahedron at
shell 13) needs about 18 GB of memory in the build, and the comparator about 24 GB (con-ron, one job).
`scripts/build-serial.sh` builds the term modules one at a time; `lake build` alone would start several side by side.
For that reason the build, documentation and comparator jobs of the CI workflow run on request only.

`Solution.lean` repeats the definitions and statements of `Challenge.lean` word for word
(`python3 scripts/compare_statements.py Challenge.lean Solution.lean` checks it). Axioms: `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`, no `axiom`.
Controls, run outside the repository on the entry's Lean files: each of these changed statements is rejected — a term
changed by one (dodecahedron shell 13, icosahedron shell 7); the dodecahedron counted about the axis of the icosahedron
and the cube about the axis of the octahedron; the second reading's value 1110 in place of 1140 at the dodecahedron's
shell 2; a changed coefficient in each formula. `CLAIMS.md` maps every claim to the theorems that prove it.

The statements and proofs were written with an AI agent (Claude Code); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
