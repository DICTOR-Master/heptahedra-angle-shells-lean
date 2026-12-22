module

public import HeptaGnomon.WTerms.D3

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 4: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 398 + 6 × 1 + 6 × 1 = 4788`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_4`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD4wconee0 : List ℕ := [
  20008, 20108, 20009, 10208, 208, 209, 10010, 110, 206, 20206, 20306, 20207, 10406, 406, 407, 10208, 308, 208, 404, 20404, 20504, 20405, 10604, 604,
  605, 10406, 506, 406, 10604, 704, 604, 20006, 40006, 40106, 40007, 30206, 20206, 20207, 30008, 20108, 20008, 20204, 40204, 40205, 30404, 20404, 20405, 30206,
  20306, 20206, 30404, 20504, 20404, 40004, 60005, 40204, 40205, 50006, 40106, 40006, 40204, 20208, 208, 108, 207, 10008, 20008, 20007, 10206, 20106, 20206, 20406,
  406, 306, 405, 10206, 20206, 20205, 10404, 20304, 20404, 20604, 604, 504, 603, 10404, 20404, 20403, 40206, 20206, 20106, 20205, 30006, 40006, 40005, 30204,
  40104, 40204, 20404, 20304, 20403, 30204, 40204, 40204, 40104, 50004]
/-- Part 1 of `wcone_4`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD4wconee1 : List ℕ := [
  20008, 20108, 20009, 10208, 10010, 20206, 20306, 20207, 10406, 10208, 20404, 20504, 20405, 10604, 10406, 20602, 20702, 20603, 10802, 10604, 10802, 20006, 40006, 40106,
  40007, 30206, 20206, 20207, 30008, 20108, 20008, 20204, 40204, 40304, 40205, 30404, 20404, 20405, 30206, 20306, 20206, 20402, 40403, 20602, 20603, 30404, 20504, 20404,
  20702, 20602, 40004, 60005, 50204, 40204, 40205, 50006, 40106, 40006, 40403, 50204, 40304, 40204, 20208, 10008, 20008, 20007, 10206, 20106, 20206, 20406, 10206, 20206,
  20205, 10404, 20304, 20404, 20604, 10404, 20404, 20403, 10602, 20502, 20602, 20802, 10602, 20602, 40206, 20206, 20106, 20205, 30006, 40006, 40005, 30204, 40104, 40204,
  40404, 20404, 20304, 20403, 30204, 40204, 40203, 20602, 20502, 40204, 40104, 40203, 50004]
/-- Part 2 of `wcone_4`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD4wconee2 : List ℕ := [
  8, 20008, 20108, 20009, 10208, 208, 209, 10010, 110, 10, 206, 20206, 20306, 20207, 10406, 406, 407, 10208, 308, 208, 20404, 20504, 20405, 10604,
  10406, 506, 406, 20602, 20702, 20603, 10604, 20006, 40006, 40106, 40007, 30206, 20206, 20207, 30008, 20108, 20008, 20204, 40204, 40304, 40205, 30404, 20404, 20405,
  30206, 20306, 20206, 20402, 40402, 40502, 40403, 30602, 20602, 20603, 30404, 20504, 20404, 20600, 40600, 40700, 40601, 30800, 30602, 20702, 20602, 40004, 60004, 60104,
  60005, 50204, 40204, 40205, 50006, 40106, 40006, 40202, 60202, 60302, 60203, 50402, 40402, 40403, 50204, 40304, 40204, 40400, 60400, 60500, 60401, 50600, 40600, 40601,
  50402, 40502, 40402, 60002, 80002, 80102, 80003, 70202, 60202, 60203, 70004, 60104, 60004, 60200, 80200, 80300, 80201, 70400, 60400, 60401, 70202, 60302, 60202, 100100,
  100001, 90200, 80200, 80201, 90002, 80102, 80002, 20208, 208, 108, 207, 10008, 20008, 20007, 10206, 20106, 20206, 20406, 406, 306, 405, 10206, 20206, 20205,
  10404, 20304, 20404, 20604, 10404, 20404, 20403, 20502, 20602, 20802, 20602, 20601, 40206, 20206, 20106, 20205, 30006, 40006, 40005, 30204, 40104, 40204, 40404, 20404,
  20304, 20403, 30204, 40204, 40203, 30402, 40302, 40402, 40602, 20602, 20502, 20601, 30402, 40402, 40401, 30600, 40500, 40600, 60204, 40204, 40104, 40203, 50004, 60004,
  60003, 50202, 60102, 60202, 60402, 40402, 40302, 40401, 50202, 60202, 60201, 50400, 60300, 60400, 80202, 60202, 60102, 60201, 70002, 80002, 80001, 70200, 80100, 80200]
/-- Part 3 of `wcone_4`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD4wconee3 : List ℕ := [
  20108, 10208, 208, 209, 110, 206, 20206, 20306, 20207, 10406, 406, 407, 10208, 308, 208, 404, 20404, 20504, 20405, 10604, 604, 605, 10406, 506,
  406, 20602, 20702, 20603, 10802, 10604, 704, 604, 20801, 10802, 40106, 30206, 20206, 20207, 20108, 20204, 40204, 40304, 40205, 30404, 20404, 20405, 30206, 20306,
  20206, 20402, 40402, 40502, 40403, 30602, 20602, 20603, 30404, 20504, 20404, 20600, 40600, 40700, 40601, 30800, 20801, 30602, 20702, 20602, 60104, 50204, 40204, 40205,
  40106, 40202, 60202, 60302, 60203, 50402, 40402, 40403, 50204, 40304, 40204, 40400, 60400, 60500, 60401, 50600, 40600, 40601, 50402, 40502, 40402, 80102, 70202, 60202,
  60203, 60104, 60200, 80200, 80300, 80201, 70400, 60400, 60401, 70202, 60302, 60202, 100100, 90200, 80200, 80201, 80102, 20208, 208, 108, 207, 10206, 20106, 20206,
  20406, 406, 306, 405, 10206, 20206, 20205, 10404, 20304, 20404, 20604, 604, 504, 603, 10404, 20404, 20403, 10602, 20502, 20602, 20802, 10602, 20602, 20601,
  40206, 20206, 20106, 20205, 30204, 40104, 40204, 40404, 20404, 20304, 20403, 30204, 40204, 40203, 30402, 40302, 40402, 40602, 20602, 20502, 20601, 30402, 40402, 40401,
  30600, 40500, 40600, 60204, 40204, 40104, 40203, 50202, 60102, 60202, 60402, 40402, 40302, 40401, 50202, 60202, 60201, 50400, 60300, 60400, 80202, 60202, 60102, 60201,
  70200, 80100, 80200]
/-- Part 4 of `wcone_4`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD4wconee4 : List ℕ := [
  20504, 10604, 604, 605, 602, 20602, 20702, 20603, 10802, 802, 803, 10604, 704, 604, 800, 20800, 20900, 20801, 11000, 1000, 1001, 10802, 902, 802,
  20402, 40402, 40502, 40403, 30602, 20602, 20603, 20504, 20600, 40600, 40700, 40601, 30800, 20800, 20801, 30602, 20702, 20602, 60302, 50402, 40402, 40403, 40400, 60400,
  60500, 60401, 50600, 40600, 40601, 50402, 40502, 40402, 60200, 80200, 80300, 80201, 70400, 60400, 60401, 60302, 100100, 90200, 80200, 80201, 20604, 604, 504, 603,
  20403, 10602, 20502, 20602, 20802, 802, 702, 801, 10602, 20602, 20601, 10800, 20700, 20800, 20403, 30402, 40302, 40402, 40602, 20602, 20502, 20601, 30402, 40402,
  40401, 30600, 40500, 40600, 60402, 40402, 40302, 40401, 60201, 50400, 60300, 60400, 60201, 70200, 80100, 80200]
/-- Part 5 of `wcone_4`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD4wconee5 : List ℕ := [
  8, 20008, 20108, 20009, 10208, 208, 209, 10010, 110, 10, 206, 406, 407, 10208, 308, 208, 506, 406, 20108, 20008, 208, 108, 207, 10008,
  20008, 20007, 10206, 406, 306, 405, 10206]
/-- Part 6 of `wcone_4`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD4wconee6 : List ℕ := [
  8, 20008, 20009, 208, 209, 10010, 110, 10, 206, 308, 208, 20008, 208, 108, 207, 10008, 20008, 20007]
/-- Part 7 of `wcone_4`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD4wconee7 : List ℕ := [
  8, 20008, 20108, 20009, 10208, 208, 209, 10010, 110, 10, 206, 20206, 20306, 20207, 10208, 308, 208, 20006, 40006, 40106, 40007, 30206, 20206, 20207,
  30008, 20108, 20008, 20204, 40204, 40304, 40205, 30206, 20306, 20206, 40403, 40004, 60004, 60104, 60005, 50204, 40204, 40205, 50006, 40106, 40006, 40202, 60202, 60302,
  60203, 50402, 40403, 50204, 40304, 40204, 60400, 60401, 50402, 60002, 80002, 80102, 80003, 70202, 60202, 60203, 70004, 60104, 60004, 60200, 80200, 80300, 80201, 70400,
  60400, 60401, 70202, 60302, 60202, 100100, 100001, 90200, 80200, 80201, 90002, 80102, 80002, 20208, 208, 108, 207, 10008, 20008, 20007, 10206, 20106, 20206, 10206,
  20206, 20205, 40206, 20206, 20106, 20205, 30006, 40006, 40005, 30204, 40104, 40204, 40404, 30204, 40204, 40203, 40302, 60204, 40204, 40104, 40203, 50004, 60004, 60003,
  50202, 60102, 60202, 60402, 40302, 50202, 60202, 60201, 60300, 60400, 80202, 60202, 60102, 60201, 70002, 80002, 80001, 70200, 80100, 80200]
/-- Part 8 of `wcone_4`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD4wconee8 : List ℕ := [
  20108, 40106, 30206, 20108, 40204, 40205, 30206, 60104, 50204, 40204, 40205, 40106, 40202, 60202, 60302, 60203, 50204, 40204, 60400, 60401, 80102, 70202, 60202, 60203,
  60104, 60200, 80200, 80300, 80201, 70400, 60400, 60401, 70202, 60302, 60202, 100100, 90200, 80200, 80201, 80102, 20106, 40206, 20106, 30204, 40104, 40204, 30204, 40204,
  40203, 60204, 40204, 40104, 40203, 50202, 60102, 60202, 60402, 50202, 60202, 60201, 60300, 60400, 80202, 60202, 60102, 60201, 70200, 80100, 80200]
/-- Part 9 of `wcone_4`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD4wconee9 : List ℕ := [
  20504, 10604, 604, 605, 602, 20602, 20702, 20603, 10802, 802, 803, 10604, 704, 604, 800, 20800, 20900, 20801, 11000, 1000, 1001, 10802, 902, 802,
  20402, 40402, 40502, 40403, 30602, 20602, 20603, 20504, 20600, 40600, 40700, 40601, 30800, 20800, 20801, 30602, 20702, 20602, 60302, 50402, 40402, 40403, 40400, 60400,
  60500, 60401, 50600, 40600, 40601, 50402, 40502, 40402, 60200, 80200, 80300, 80201, 70400, 60400, 60401, 60302, 100100, 90200, 80200, 80201, 20604, 604, 504, 603,
  20403, 10602, 20502, 20602, 20802, 802, 702, 801, 10602, 20602, 20601, 10800, 20700, 20800, 20403, 30402, 40302, 40402, 40602, 20602, 20502, 20601, 30402, 40402,
  40401, 30600, 40500, 40600, 60402, 40402, 40302, 40401, 60201, 50400, 60300, 60400, 60201, 70200, 80100, 80200]
set_option maxHeartbeats 0 in
theorem pD4wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 0 pD4wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 1 pD4wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 2 pD4wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 3 pD4wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 4 pD4wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 5 pD4wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 6 pD4wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 7 pD4wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 8 pD4wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 4 9 pD4wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_4 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 4 = 398 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 4 398 [pD4wconee0, pD4wconee1, pD4wconee2, pD4wconee3, pD4wconee4, pD4wconee5, pD4wconee6, pD4wconee7, pD4wconee8, pD4wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD4wconep0
    | 1, _ => pD4wconep1
    | 2, _ => pD4wconep2
    | 3, _ => pD4wconep3
    | 4, _ => pD4wconep4
    | 5, _ => pD4wconep5
    | 6, _ => pD4wconep6
    | 7, _ => pD4wconep7
    | 8, _ => pD4wconep8
    | 9, _ => pD4wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_4`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD4wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_4`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD4wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_4`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD4wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_4`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD4wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_4`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD4wwall0e4 : List ℕ := [
  404]
/-- Part 5 of `wwall0_4`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD4wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_4`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD4wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_4`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD4wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_4`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD4wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_4`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD4wwall0e9 : List ℕ := [
  404]
/-- Part 10 of `wwall0_4`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD4wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_4`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD4wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_4`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD4wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_4`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD4wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD4wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 0 pD4wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 1 pD4wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 2 pD4wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 3 pD4wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 4 pD4wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 5 pD4wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 6 pD4wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 7 pD4wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 8 pD4wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 9 pD4wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 10 pD4wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 11 pD4wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 12 pD4wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 4 13 pD4wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_4 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 4 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 4 1 [pD4wwall0e0, pD4wwall0e1, pD4wwall0e2, pD4wwall0e3, pD4wwall0e4, pD4wwall0e5, pD4wwall0e6, pD4wwall0e7, pD4wwall0e8, pD4wwall0e9, pD4wwall0e10, pD4wwall0e11, pD4wwall0e12, pD4wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD4wwall0p0
    | 1, _ => pD4wwall0p1
    | 2, _ => pD4wwall0p2
    | 3, _ => pD4wwall0p3
    | 4, _ => pD4wwall0p4
    | 5, _ => pD4wwall0p5
    | 6, _ => pD4wwall0p6
    | 7, _ => pD4wwall0p7
    | 8, _ => pD4wwall0p8
    | 9, _ => pD4wwall0p9
    | 10, _ => pD4wwall0p10
    | 11, _ => pD4wwall0p11
    | 12, _ => pD4wwall0p12
    | 13, _ => pD4wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_4`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD4wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_4`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD4wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_4`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD4wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_4`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD4wwall1e3 : List ℕ := [
  8, 10]
/-- Part 4 of `wwall1_4`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD4wwall1e4 : List ℕ := [
  8, 208, 209, 110, 10, 206, 406, 407, 308, 208, 404, 604, 605, 506, 406, 602, 802, 803, 704, 604, 1001, 902, 802, 208,
  108, 207, 406, 306, 405, 604, 504, 603, 802, 702, 801]
/-- Part 5 of `wwall1_4`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD4wwall1e5 : List ℕ := [
  80000, 100000]
/-- Part 6 of `wwall1_4`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD4wwall1e6 : List ℕ := [
  8, 20008, 20009, 10010, 10, 20006, 40006, 40007, 30008, 20008, 40004, 60004, 60005, 50006, 40006, 60002, 80002, 80003, 70004, 60004, 80000, 100000, 100001, 90002,
  80002, 10008, 20008, 20007, 30006, 40006, 40005, 50004, 60004, 60003, 70002, 80002, 80001]
/-- Part 7 of `wwall1_4`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD4wwall1e7 : List ℕ := [
  8, 20008, 20009, 10010, 10, 20006, 40006, 40007, 30008, 20008, 40004, 60004, 60005, 50006, 40006, 60002, 80002, 80003, 70004, 60004, 80000, 100000, 100001, 90002,
  80002, 10008, 20008, 20007, 30006, 40006, 40005, 50004, 60004, 60003, 70002, 80002, 80001]
/-- Part 8 of `wwall1_4`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD4wwall1e8 : List ℕ := [
  80000, 100000]
/-- Part 9 of `wwall1_4`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD4wwall1e9 : List ℕ := [
  404, 20404, 30404, 20404, 30404, 20404, 40202, 60202, 70202, 60202, 70202, 60202, 80000, 100000, 10404, 20404, 10404, 20404, 40404, 20404, 50202, 60202, 50202, 60202,
  80202, 60202]
/-- Part 10 of `wwall1_4`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD4wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_4`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD4wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_4`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD4wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_4`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD4wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_4`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD4wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_4`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD4wwall1e15 : List ℕ := [
  8, 10]
/-- Part 16 of `wwall1_4`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD4wwall1e16 : List ℕ := [
  8, 208, 209, 110, 10, 206, 406, 407, 308, 208, 404, 604, 605, 506, 406, 602, 802, 803, 704, 604, 1001, 902, 802, 208,
  108, 207, 406, 306, 405, 604, 504, 603, 802, 702, 801]
/-- Part 17 of `wwall1_4`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD4wwall1e17 : List ℕ := [
  80000, 100000]
/-- Part 18 of `wwall1_4`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD4wwall1e18 : List ℕ := [
  20008, 20009, 10010, 20006, 40006, 40007, 30008, 20008, 40004, 60004, 60005, 50006, 40006, 60002, 80002, 80003, 70004, 60004, 80000, 100000, 100001, 90002, 80002, 10008,
  20008, 20007, 30006, 40006, 40005, 50004, 60004, 60003, 70002, 80002, 80001]
/-- Part 19 of `wwall1_4`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD4wwall1e19 : List ℕ := [
  80000, 100000]
/-- Part 20 of `wwall1_4`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD4wwall1e20 : List ℕ := [
  20008, 20009, 10010, 20006, 40006, 40007, 30008, 20008, 40004, 60004, 60005, 50006, 40006, 60002, 80002, 80003, 70004, 60004, 80000, 100000, 100001, 90002, 80002, 10008,
  20008, 20007, 30006, 40006, 40005, 50004, 60004, 60003, 70002, 80002, 80001]
/-- Part 21 of `wwall1_4`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD4wwall1e21 : List ℕ := [
  404, 20404, 30404, 20404, 30404, 20404, 40202, 60202, 70202, 60202, 70202, 60202, 80000, 100000, 10404, 20404, 10404, 20404, 40404, 20404, 50202, 60202, 50202, 60202,
  80202, 60202]
set_option maxHeartbeats 0 in
theorem pD4wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 0 pD4wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 1 pD4wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 2 pD4wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 3 pD4wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 4 pD4wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 5 pD4wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 6 pD4wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 7 pD4wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 8 pD4wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 9 pD4wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 10 pD4wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 11 pD4wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 12 pD4wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 13 pD4wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 14 pD4wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 15 pD4wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 16 pD4wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 17 pD4wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 18 pD4wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 19 pD4wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 20 pD4wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD4wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 4 21 pD4wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_4 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 4 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 4 1 [pD4wwall1e0, pD4wwall1e1, pD4wwall1e2, pD4wwall1e3, pD4wwall1e4, pD4wwall1e5, pD4wwall1e6, pD4wwall1e7, pD4wwall1e8, pD4wwall1e9, pD4wwall1e10, pD4wwall1e11, pD4wwall1e12, pD4wwall1e13, pD4wwall1e14, pD4wwall1e15, pD4wwall1e16, pD4wwall1e17, pD4wwall1e18, pD4wwall1e19, pD4wwall1e20, pD4wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD4wwall1p0
    | 1, _ => pD4wwall1p1
    | 2, _ => pD4wwall1p2
    | 3, _ => pD4wwall1p3
    | 4, _ => pD4wwall1p4
    | 5, _ => pD4wwall1p5
    | 6, _ => pD4wwall1p6
    | 7, _ => pD4wwall1p7
    | 8, _ => pD4wwall1p8
    | 9, _ => pD4wwall1p9
    | 10, _ => pD4wwall1p10
    | 11, _ => pD4wwall1p11
    | 12, _ => pD4wwall1p12
    | 13, _ => pD4wwall1p13
    | 14, _ => pD4wwall1p14
    | 15, _ => pD4wwall1p15
    | 16, _ => pD4wwall1p16
    | 17, _ => pD4wwall1p17
    | 18, _ => pD4wwall1p18
    | 19, _ => pD4wwall1p19
    | 20, _ => pD4wwall1p20
    | 21, _ => pD4wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 4: 4788 distinct angles. -/
theorem whole_dod_4 : aw dodecahedron 4 = 4788 := by
  rw [dod_whole_regions, wcone_4, wwall0_4, wwall1_4]

end HeptaGnomon
