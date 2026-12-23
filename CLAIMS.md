# Claims and the theorems that prove them

Each line: claim :: kind :: checked theorems :: why the theorems prove the claim itself and not only instances of it.
`angleCount s n` (Challenge.lean): the number of distinct rays of the projections, on the plane through the centre
perpendicular to the stated axis, of all corners of the pieces of whole shell `n` of the solid `s` that are not on the axis.
A whole shell is shell `n` with the turned window fillers that come in with it (#126 Theorems 7–8): the pieces moved by
`(2/3)(a T1 + b T2 + c T3)`, `a + b + c = n`, and the point reflections of the pieces in the centres `(1/3)(T1 + T2 + T3)` of
their parallelepipeds moved by `(2/3)(a T1 + b T2 + c T3)`, `a + b + c = n - 1` (`wholeShellNodes`).

- The icosahedron, axis through the corner (φ, 0, 1), whole shells 0 to 12: 50, 160, 380, 680, 1140, 1700, 2280, 3100, 3980, 4900, 6020, 7220, 8440 :: structure :: icosahedron_terms :: the claim is these thirteen terms and the theorem states all thirteen; nothing is claimed beyond whole shell 12
- The octahedron, axis through the corner (1, 0, 0): for every whole shell n the count is 4 (1 + Σ φ(m) over even m in [2, n + 1] + Σ φ(m) over odd m in [3, 2n + 3]) :: structure :: octahedron_formula :: one statement quantified over every natural number n
- The tetrahedron, axis through the corner (1, 1, 1): for every whole shell n the count is 3 (1 + Σ φ(m) over m in [2, n + 1] + Σ φ(m) over odd m in [n + 2, 2n + 3] + Σ φ(m) over even m in [n + 2, 2n] with m ≡ 2n or m ≡ 2n + 4 mod 6) :: structure :: tetrahedron_formula :: one statement quantified over every natural number n
- The cube, axis through the corner (1, 1, 1): for every whole shell n the count is 6 (1 + Σ φ(m) over m in [2, 2n + 3] + 2 Σ q(m) over odd m in [2n + 5, 4n + 5]), q(m) the number of 1 ≤ r ≤ m/4 prime to m :: structure :: cube_formula :: one statement quantified over every natural number n
- The opening of the icosahedron: the five corners next to the axis corner lie at 0°, 72°, 144°, 216°, 288° round the axis, counter-clockwise seen from that corner, with 0° at the reference node (2/3) A + (1/3)(0, 1, φ), a node of shell 0 (the body) off the axis that is nearest the axis and, among those equally near, farthest along the axis (not stated to be the only such node) :: structure :: icosahedron_nearest_corners, icosahedron_reference, icosahedron_opening :: the five corners are shown to be exactly the corners other than the axis corner at the least angle to the axis (all twelve corners compared); the reference node is compared with every node of shell 0 off the axis; the five angles are fixed by equal lengths, the exact cosines cos(2πk/5) and the sense of turn
- The face centres used for the cube lie on planes bounding the solid :: structure :: face_planes :: stated for every listed centre and every corner
- The icosahedron, every whole shell n: a(0) = 50 and, for n ≥ 1, a(n) = 10 (⌊9n²/2⌋ + 2n + 4 − 2[3 | n] + Σ φ(m) over m in [3, n + 1] + Σ φ(m) over odd m in [n + 2, 2n + 3]) :: structure :: icosahedron_formula :: one statement quantified over every natural number n
- DICTO's half-shell law: per body piece, whole shell n has (n + 1)(n + 2)/2 outward pieces and n(n + 1)/2 inward pieces; the inward pieces of whole shell n + 1 correspond to the outward pieces of whole shell n; outward : inward = (n + 2) : n; together (n + 1)² :: structure :: half_shell_law :: one statement for every n, on the moves (a, b, c) of the definitions of shellNodes and windowNodes
- The body pieces number 20 (icosahedron), 24 (cube), 4 (tetrahedron), 8 (octahedron); with the half-shell law, whole shell n of a solid has these multiples of the per-piece counts :: structure :: body_pieces, half_shell_law :: the counts are of the stated bodies as sets of corner sets

Not formalised (stated in the paper as computations or left open): counts on the shells without the turned window
fillers; the second reading of the count (only the corners that are no corner of an earlier whole
shell); counts for the dodecahedron; other axes
and the independence of the counts from the corner chosen for the axis; that the ten listed corners are the corners of
the cut piece as a solid; that the stated face centres are the centroids of the faces; that the whole shells fill the
solid scaled by 2(n + 1)/3 without overlap (#126 Theorem 7(c), checked exactly in the study, not in this entry).
