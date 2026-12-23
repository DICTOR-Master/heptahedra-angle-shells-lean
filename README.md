# Angles Round the Axis, Shell by Shell: the Heptahedra Builds of the Five Platonic Solids in Lean

A Lean 4 / Mathlib formalisation of angle counts on the heptahedra builds of **DICTO's paper #126**,
*The DICTO Heptahedra: Every Tetrahedron Cut at Three Corners by a Third Fills Space* (Version 4,
DICTO DOI: [10.5281/zenodo.24830778](https://doi.org/10.5281/zenodo.24830778); all versions
[10.5281/zenodo.24698637](https://doi.org/10.5281/zenodo.24698637)). The pieces, the shells and the turned window
fillers are those of #126 (Theorems 7-8); the counts are new in this entry.

Repository: https://github.com/DICTOR-Master/heptahedra-angle-shells-lean

**Known, new, and the question answered.** Known: a tetrahedron cut at three corners by a third is half of a
parallelepiped cut through its centre, a space-filling type found by Goldberg (*On the space-filling heptahedra*,
Geom. Dedicata 7 (1978) 175–184); for the regular tetrahedron the piece and its tiling are in Conway and Torquato
(*Packing, tiling, and covering with tetrahedra*, PNAS 103 (2006) 10612–10617). Paper #126 builds each Platonic solid
from such pieces round its centre and continues the build outwards in shells whose windows the same pieces, turned,
fill exactly (its Theorems 7–8: the whole shells). New: looking along an axis through a corner of the solid, the number
of distinct angles round the axis at which the corners of the pieces of whole shell `n` lie, proved exactly: the terms
for the dodecahedron (whole shells 0 to 13) and the icosahedron (whole shells 0 to 12); for the octahedron, the
tetrahedron and the cube a formula for every whole shell as a sum of Euler's totient (the cube formula also counts the
`r ≤ m/4` prime to `m`); for the icosahedron a formula for every whole shell; for the dodecahedron an upper bound for
every whole shell. Also: DICTO's half-shell law (per body piece, whole shell `n` has `(n + 1)(n + 2)/2` outward and
`n(n + 1)/2` inward pieces), the numbers of body pieces of the five solids, and 96 finite facts on the cones of the
dodecahedron (48 pairs of cones whose lattices along the axis differ by the factor `φ`, 48 with equal lattices).
Question answered: how many distinct angles round the axis does whole shell `n` show? For the octahedron, tetrahedron,
cube and icosahedron, a totient formula for every `n`; for the dodecahedron, the first terms and a bound.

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
- **The turned window fillers** (#126 Theorem 7(b)): the point reflection of the piece in the centre `(1/3)(T1 + T2 + T3)`
  of its parallelepiped (a corner `Y` goes to `(2/3)(T1 + T2 + T3) − Y`), moved by `(2/3)(a T1 + b T2 + c T3)` with
  `a + b + c = n − 1`: the window pieces that come in with shell `n` (`windowNodes`; none for `n = 0`).
- **Whole shell `n`** (#126 Theorem 8, skin `n`): shell `n` together with its window fillers; whole shell 0 is the body.
  `wholeShellNodes B n` is the set of all corners of its pieces.
- **The axis**: the line from `O` through the corner `A` = `(φ, 0, 1/φ)` (dodecahedron), `(φ, 0, 1)` (icosahedron),
  `(1, 1, 1)` (cube, tetrahedron), `(1, 0, 0)` (octahedron).
- **The angle** of a node `X`: the ray of `perp A X`, its projection on the plane through `O` perpendicular to the axis.
  Nodes on the axis (`perp A X = 0`) are left out. `angleCount s n` is the number of distinct rays over the nodes of
  whole shell `n`.

## The result

`Challenge.lean` states 14 theorems in the namespace `HeptaShells`; `Solution.lean` proves them.

| Lean theorem (`HeptaShells.`) | Statement |
|---|---|
| `dodecahedron_terms` | whole shells 0 to 13: 162, 648, 1596, 2844, 4788, 7176, 9624, 12936, 16692, 20652, 25284, 30456, 35580, 41892 |
| `icosahedron_terms` | whole shells 0 to 12: 50, 160, 380, 680, 1140, 1700, 2280, 3100, 3980, 4900, 6020, 7220, 8440 |
| `octahedron_formula` | every `n`: `4 (1 + Σ φ(m) [m even, 2 ≤ m ≤ n + 1] + Σ φ(m) [m odd, 3 ≤ m ≤ 2n + 3])` |
| `tetrahedron_formula` | every `n`: `3 (1 + Σ φ(m) [2 ≤ m ≤ n + 1] + Σ φ(m) [m odd, n + 2 ≤ m ≤ 2n + 3] + Σ φ(m) [m even, n + 2 ≤ m ≤ 2n, m ≡ 2n or 2n + 4 mod 6])` |
| `cube_formula` | every `n`: `6 (1 + Σ φ(m) [2 ≤ m ≤ 2n + 3] + 2 Σ q(m) [m odd, 2n + 5 ≤ m ≤ 4n + 5])`, `q(m)` the number of `1 ≤ r ≤ m/4` prime to `m` |
| `icosahedron_nearest_corners` | the five corners `(0, 1, φ), (0, −1, φ), (1, −φ, 0), (φ, 0, −1), (1, φ, 0)` have `v · A = φ`, and two thirds of each is a node of shell 0; all corners have the length of `A`; every other corner except `A` has `v · A < φ` |
| `icosahedron_reference` | the node `(2/3) A + (1/3)(0, 1, φ)` is a node of shell 0 (the body) off the axis; among the nodes of shell 0 off the axis its projection is shortest, and among those of equal length it has the largest product with `A`; its projection spans the same ray as that of `(0, 1, φ)`. Not stated: that it is the only such node |
| `icosahedron_opening` | the projections of the five corners have equal nonzero length; the `k`-th makes with the first the angle of cosine `cos(2πk/5)`, turning counter-clockwise seen from `A` (triple product with `A` positive for `k = 1, 2`, negative for `k = 3, 4`): they lie at 0°, 72°, 144°, 216°, 288° |
| `face_planes` | each stated face centre `c` of the dodecahedron and of the cube has `v · c ≤ c · c` for every corner `v` |
| `icosahedron_formula` | every `n`: `a(0) = 50`; for `n ≥ 1`, `10 (⌊9n²/2⌋ + 2n + 4 − 2[3 ∣ n] + Σ φ(m) [3 ≤ m ≤ n + 1] + Σ φ(m) [m odd, n + 2 ≤ m ≤ 2n + 3])` |
| `dodecahedron_bound` | every `n`: `a(n) ≤ F(n)`, `F(0) = 162`; for `n ≥ 1`, `F(n) = 12 Ψ(n) + 216n² + 258n + 129 + 3(−1)ⁿ − 120[3 ∣ n]`, `Ψ(n) = Σ φ(m) [2 ≤ m ≤ n + 1] + Σ φ(m) [m odd, n + 2 ≤ m ≤ 2n + 3]` |
| `half_shell_law` | DICTO's half-shell law, per body piece, every `n`: `(n + 1)(n + 2)/2` outward moves (`a + b + c = n`), `n(n + 1)/2` inward moves (`a + b + c = n − 1`); the inward moves of whole shell `n + 1` are the outward moves of whole shell `n`; outward : inward = `(n + 2) : n`; together `(n + 1)²` |
| `body_pieces` | the body pieces (body tetrahedra up to the order of `T1, T2, T3`): 60 (dodecahedron), 20 (icosahedron), 24 (cube), 4 (tetrahedron), 8 (octahedron); with `half_shell_law`, whole shell `n` of a solid has that many times the per-piece counts |
| `dodecahedron_golden_pairs` | the 60 listed cones are body tetrahedra of the dodecahedron; for 48 listed ordered pairs `(i, j)`, `φ ·` cone `j` and cone `i` lie in each other's rational span together with the axis line `ℚ(φ) A`; for 48 listed pairs, cones `i` and `j` do; the 96 pairs are distinct |

In the table `φ(m)` is Euler's totient (`Nat.totient`).

## How it is proved

The library proves the counts in an exact model with coordinates in `ℤ[φ]` (pairs of integers `a + bφ`):

- `HeptaAngles`: exact arithmetic and exact sign in `ℤ[φ]`; a canonical key of a direction, equal for two nonzero
  vectors exactly when one is a positive real multiple of the other; the count of distinct keys of a list, checked by
  the kernel from a sorted list; the solids, bodies and nodes generated by rule; the opening of the icosahedron.
  `HeptaAngles.Whole`: the coefficient triples of a whole shell. With the common factor 3 a node is
  `m1 T1 + m2 T2 + m3 T3`; the shell pieces give `m = 2k + o` (`k` a composition of `n`, `o` a corner offset), the turned
  fillers `m = 2k + (2, 2, 2) − o` (`k` a composition of `n − 1`).
- `HeptaFormula`: for the octahedron, tetrahedron and cube the projected nodes lie in a plane lattice; the directions
  are counted sector by sector as reduced pairs (a Farey count), which gives the totient sums for every `n`.
  `HeptaFormula.Whole` does this for whole shells. The fillers add triples with all entries even and at least 2 and sum
  `2n + 4`, and triples with one odd entry and sum `2n + 1`. For the octahedron and the cube these give no new direction
  (they satisfy the same lattice conditions as the shell pieces), so the formulas are unchanged. For the tetrahedron, the
  triples of sum `2n + 1` in the piece opposite the axis corner, with the odd entry at that corner, give the new class
  `p + q` even, `p + q ≤ 2n`, `p + q ≡ 2n + 4 (mod 6)` of reduced pairs.
- `HeptaFormula.NodeCond`: the coefficient triples of whole shell `n` by a parity condition (`wcoef_iff`); the reduced
  pairs on a wall present for `n ≥ 1` exactly when `p + q` divides `n`, `n + 1`, `2n + 1` or `2n + 3`, `6n + 1 − 2[3 ∣ n]`
  of them; the triples with all entries positive, `(9n² − 3n + 2)/2`, and those with equal first and last entries,
  `⌊(5n − 1)/2⌋`.
- `HeptaFormula.IcoPlane`, `IcoCones`, `IcoCount`: the icosahedron in plane coordinates `(X · w1, X · w2)` over `ℤ[φ]`,
  where the rotation of order 10 about the axis acts by `(x, y) ↦ (φx + y, −x)`; the 20 body cones project to 20 plane
  cones permuted by it, so the count is 10 times the number of slopes in one sector. Four cones reach that sector; their
  slopes fall into six disjoint families (0, the wall pairs, two families of reduced pairs with `presO`, and the positive
  triples less the mirror ones), each counted exactly.
- `HeptaFormula.DodBound`: every node of a whole shell of the dodecahedron points the same way round the axis as one of
  an explicit set of vectors (reduced pairs of the 12 axis cones, the 6 mirror directions, corner rays, wall pairs and
  positive triples of the other 48 cones, less those in the mirror planes); the finite facts on the 60 projected cones are
  checked by the kernel, and counting the set gives the bound.
- `HeptaGnomon`: the circle of directions is cut into regions given by signs of coordinates `p · m`, and each region is
  counted by the kernel tetrahedron by tetrahedron (`HeptaGnomon.Blocks`): a tetrahedron whose three corners lie on the
  wrong side of a condition has no node in the region and is left out. `HeptaGnomon.Whole`: a region splits into its
  three parts with one more coordinate positive, negative or zero (`region_split`). For the dodecahedron, the
  symmetries that keep the axis carry each whole shell into itself, so the count is 12 cones and 6 walls of each kind,
  one of each counted (10, 14 and 22 of the 60 tetrahedra live). For the icosahedron, the nine sign classes of two
  coordinates (four quadrants, four half-lines and the origin) are counted (8 or 10 of the 20 tetrahedra live).
  `HeptaGnomon.Parts`: each region is checked in small kernel steps, one live tetrahedron at a time: the coefficient
  triples of that tetrahedron's nodes in the region are stated as a list and checked (`partOK`), and the count is then
  decided on the keys of the listed nodes alone (`wregion_of_parts`). The term modules `HeptaGnomon.WTerms.*` import one
  another in a chain, so they are built one at a time.

`Solution.lean` (section `Bridge`) shows that the real definitions above are that model: the corner sets are the
images of the exact lists under the injective map `ℤ[φ] → ℝ`; each real body is the exact body up to the order of
`T1, T2, T3` and a common scale; the nodes of whole shell `n` (shell pieces and turned fillers) are the exact nodes
divided by a positive number (`wnodes_bridge`); and two projections span the same ray exactly when their exact keys
agree.

## Scope

Not formalised: counts on the shells without the turned window fillers; the second reading of the
count (only the corners that are no corner of an earlier whole shell); the dodecahedron count beyond whole shell 13
other than the upper bound, and an exact formula for it (the bound exceeds the count by the merges `X(n)`, 36 at
`n = 1`); other axes, and the independence of the counts
from the corner chosen for the axis and from the size and position of the solid; that the ten listed corners are the
corners of the cut piece as a solid, and that the stated face centres are the centroids of the faces (`face_planes`
proves only that each is the foot of a plane bounding the solid); that the whole shells fill the solid scaled by
`2(n + 1)/3` without overlap (#126 Theorem 7(c)); the rotation by 72° that turns the five corners of the icosahedron
into one another (the plane rotation of order 10 used in the proof acts on the plane coordinates only). `Set.ncard` is 0 for an infinite set; every stated value is positive.

DICTO's entry for the same paper, heptahedra-carbon-cages-lean (registered on Palomar as PALOMAR-2026-12-04-000069),
formalises the cut piece as a solid, its tiling and the shells; no definition or library module of it is used here.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
bash scripts/build-serial.sh
CON_RON_JOBS=1 bash scripts/verify-comparator.sh
```

The term modules are decided by the kernel, one live tetrahedron at a time: the largest (`HeptaGnomon.WTerms.D13`, the
dodecahedron at whole shell 13, and `HeptaGnomon.WTerms.I12`, the icosahedron at whole shell 12) need about 12 GB and
11 GB of memory in the build; the comparator needs about 18 GB in con-ron (one job), 9 GB in NanoDa and 9 GB in the Lean
kernel check. They import one another in a chain, so `lake build` builds them one at a time.
`scripts/build-serial.sh` builds the modules in the same order and prints the time of each.
The build, documentation and comparator jobs of the CI workflow run on request only.

`Solution.lean` repeats the definitions and statements of `Challenge.lean` word for word
(`python3 scripts/compare_statements.py Challenge.lean Solution.lean` checks it). Axioms: `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry` outside `Challenge.lean`, no `native_decide`, no `axiom`.
Controls, run outside the repository on the entry's Lean files, are all rejected: the term of the shell without its
window fillers in place of the whole-shell term (icosahedron whole shell 1: 140 for 160; dodecahedron whole shell 1:
516 for 648, also as a changed `dodecahedron_terms`; tetrahedron whole shell 4: 108 for 114); the whole-shell term 114
claimed for whole shell 4 of the tetrahedron with the fillers of the body tetrahedron opposite the axis corner left out
(that count is 108, which is accepted); a term changed by one (octahedron whole shell 3; one icosahedron region at
whole shell 5; the last term of `icosahedron_terms`); the tetrahedron formula without the new class
`m ≡ 2n + 4 (mod 6)`. Leaving out the fillers of any single other body tetrahedron, or any single filler piece, leaves
the counts tested unchanged: each direction is carried by several pieces. `CLAIMS.md` maps every claim to the theorems that prove it.

The statements and proofs were written with an AI agent (Claude Code); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
