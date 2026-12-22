module

public import HeptaGnomon.WTerms.D4

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 5: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 597 + 6 × 1 + 6 × 1 = 7176`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_5`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD5wconee0 : List ℕ := [
  20010, 20110, 20011, 10210, 210, 211, 10012, 112, 208, 20208, 20308, 20209, 10408, 408, 409, 10210, 310, 210, 406, 20406, 20506, 20407, 10606, 606,
  607, 10408, 508, 408, 604, 20604, 20605, 10804, 804, 805, 10606, 706, 606, 10804, 904, 804, 20008, 40008, 40108, 40009, 30208, 20208, 20209, 30010,
  20110, 20010, 20206, 40206, 40306, 40207, 30406, 20406, 20407, 30208, 20308, 20208, 20404, 40405, 20604, 20605, 30406, 20506, 20406, 20604, 40006, 60006, 60106, 60007,
  50206, 40206, 40207, 50008, 40108, 40008, 40204, 40405, 50206, 40306, 40206, 70006, 60106, 60006, 20210, 210, 110, 209, 10010, 20010, 20009, 10208, 20108, 20208,
  20408, 408, 308, 407, 10208, 20208, 20207, 10406, 20306, 20406, 20606, 606, 506, 605, 10406, 20406, 20405, 10604, 20504, 20604, 804, 704, 10604, 20604,
  40208, 20208, 20108, 20207, 30008, 40008, 40007, 30206, 40106, 40206, 40406, 20406, 20306, 20405, 30206, 40206, 40205, 30404, 20604, 20504, 30404, 60206, 40206, 40106,
  40205, 50006, 60006, 60005]
/-- Part 1 of `wcone_5`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD5wconee1 : List ℕ := [
  20010, 20110, 20011, 10210, 10012, 20208, 20308, 20209, 10408, 10210, 20406, 20506, 20407, 10606, 10408, 20604, 20704, 20605, 10804, 10606, 20802, 20902, 20803, 11002,
  10804, 11002, 20008, 40008, 40108, 40009, 30208, 20208, 20209, 30010, 20110, 20010, 20206, 40206, 40306, 40207, 30406, 20406, 20407, 30208, 20308, 20208, 20404, 40404,
  40504, 40405, 30604, 20604, 20605, 30406, 20506, 20406, 20602, 40603, 20802, 20803, 30604, 20704, 20604, 20902, 20802, 40006, 60006, 60106, 60007, 50206, 40206, 40207,
  50008, 40108, 40008, 40204, 60205, 50404, 40404, 40405, 50206, 40306, 40206, 40603, 50404, 40504, 40404, 60205, 70006, 60106, 60006, 20210, 10010, 20010, 20009, 10208,
  20108, 20208, 20408, 10208, 20208, 20207, 10406, 20306, 20406, 20606, 10406, 20406, 20405, 10604, 20504, 20604, 20804, 10604, 20604, 20603, 10802, 20702, 20802, 21002,
  10802, 20802, 40208, 20208, 20108, 20207, 30008, 40008, 40007, 30206, 40106, 40206, 40406, 20406, 20306, 20405, 30206, 40206, 40205, 30404, 40304, 40404, 40604, 20604,
  20504, 20603, 30404, 40404, 40403, 20802, 20702, 60206, 40206, 40106, 40205, 50006, 60006, 60005, 50204, 40404, 40304, 40403, 50204]
/-- Part 2 of `wcone_5`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD5wconee2 : List ℕ := [
  10, 20010, 20110, 20011, 10210, 210, 211, 10012, 112, 12, 208, 20208, 20308, 20209, 10408, 408, 409, 10210, 310, 210, 406, 20406, 20506, 20407,
  10606, 607, 10408, 508, 408, 20604, 20704, 20605, 10606, 20802, 20803, 20008, 40008, 40108, 40009, 30208, 20208, 20209, 30010, 20110, 20010, 20206, 40206, 40306,
  40207, 30406, 20406, 20407, 30208, 20308, 20208, 20404, 40404, 40504, 40405, 30604, 20604, 20605, 30406, 20506, 20406, 20602, 40602, 40702, 40603, 30802, 20802, 20803,
  30604, 20704, 20604, 40800, 40900, 40801, 30802, 20802, 40006, 60006, 60106, 60007, 50206, 40206, 40207, 50008, 40108, 40008, 40204, 60204, 60304, 60205, 50404, 40404,
  40405, 50206, 40306, 40206, 40402, 60402, 60502, 60403, 50602, 40602, 40603, 50404, 40504, 40404, 40600, 60600, 60700, 60601, 50800, 40800, 40801, 50602, 40702, 40602,
  60004, 80004, 80104, 80005, 70204, 60204, 60205, 70006, 60106, 60006, 60202, 80202, 80302, 80203, 70402, 60402, 60403, 70204, 60304, 60204, 60400, 80400, 80500, 80401,
  70600, 60600, 60601, 70402, 60502, 60402, 80002, 100002, 100102, 100003, 90202, 80202, 80203, 90004, 80104, 80004, 80200, 100200, 100300, 100201, 90400, 80400, 80401, 90202,
  80302, 80202, 120100, 120001, 110200, 100200, 100201, 110002, 100102, 100002, 20210, 210, 110, 209, 10010, 20010, 20009, 10208, 20108, 20208, 20408, 408, 308, 407,
  10208, 20208, 20207, 10406, 20306, 20406, 20606, 506, 10406, 20406, 20405, 10604, 20504, 20604, 20804, 10604, 20604, 20603, 20702, 20802, 20802, 40208, 20208, 20108,
  20207, 30008, 40008, 40007, 30206, 40106, 40206, 40406, 20406, 20306, 20405, 30206, 40206, 40205, 30404, 40304, 40404, 40604, 20604, 20504, 20603, 30404, 40404, 40403,
  30602, 40502, 40602, 40802, 20802, 20702, 30602, 40602, 40601, 30800, 40700, 40800, 60206, 40206, 40106, 40205, 50006, 60006, 60005, 50204, 60104, 60204, 60404, 40404,
  40304, 40403, 50204, 60204, 60203, 50402, 60302, 60402, 60602, 40602, 40502, 40601, 50402, 60402, 60401, 50600, 60500, 60600, 80204, 60204, 60104, 60203, 70004, 80004,
  80003, 70202, 80102, 80202, 80402, 60402, 60302, 60401, 70202, 80202, 80201, 70400, 80300, 80400, 100202, 80202, 80102, 80201, 90002, 100002, 100001, 90200, 100100, 100200]
/-- Part 3 of `wcone_5`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD5wconee3 : List ℕ := [
  20110, 10210, 210, 211, 112, 208, 20208, 20308, 20209, 10408, 408, 409, 10210, 310, 210, 406, 20406, 20506, 20407, 10606, 606, 607, 10408, 508,
  408, 604, 20604, 20704, 20605, 10804, 804, 805, 10606, 706, 606, 20802, 20902, 20803, 10804, 904, 804, 40108, 30208, 20208, 20209, 20110, 20206, 40206,
  40306, 40207, 30406, 20406, 20407, 30208, 20308, 20208, 20404, 40404, 40504, 40405, 30604, 20604, 20605, 30406, 20506, 20406, 20602, 40602, 40702, 40603, 30802, 20802,
  20803, 30604, 20704, 20604, 40800, 40900, 40801, 30802, 20902, 20802, 60106, 50206, 40206, 40207, 40108, 40204, 60204, 60304, 60205, 50404, 40404, 40405, 50206, 40306,
  40206, 40402, 60402, 60502, 60403, 50602, 40602, 40603, 50404, 40504, 40404, 40600, 60600, 60700, 60601, 50800, 40800, 40801, 50602, 40702, 40602, 80104, 70204, 60204,
  60205, 60106, 60202, 80202, 80302, 80203, 70402, 60402, 60403, 70204, 60304, 60204, 60400, 80400, 80500, 80401, 70600, 60600, 60601, 70402, 60502, 60402, 100102, 90202,
  80202, 80203, 80104, 80200, 100200, 100300, 100201, 90400, 80400, 80401, 90202, 80302, 80202, 120100, 110200, 100200, 100201, 100102, 20210, 210, 110, 209, 10208, 20108,
  20208, 20408, 408, 308, 407, 10208, 20208, 20207, 10406, 20306, 20406, 20606, 606, 506, 605, 10406, 20406, 20405, 10604, 20504, 20604, 20804, 804, 704,
  10604, 20604, 20603, 10802, 20702, 20802, 21002, 10802, 20802, 20801, 40208, 20208, 20108, 20207, 30206, 40106, 40206, 40406, 20406, 20306, 20405, 30206, 40206, 40205,
  30404, 40304, 40404, 40604, 20604, 20504, 20603, 30404, 40404, 40403, 30602, 40502, 40602, 40802, 20802, 20702, 20801, 30602, 40602, 40601, 30800, 40700, 40800, 60206,
  40206, 40106, 40205, 50204, 60104, 60204, 60404, 40404, 40304, 40403, 50204, 60204, 60203, 50402, 60302, 60402, 60602, 40602, 40502, 40601, 50402, 60402, 60401, 50600,
  60500, 60600, 80204, 60204, 60104, 60203, 70202, 80102, 80202, 80402, 60402, 60302, 60401, 70202, 80202, 80201, 70400, 80300, 80400, 100202, 80202, 80102, 80201, 90200,
  100100, 100200]
/-- Part 4 of `wcone_5`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD5wconee4 : List ℕ := [
  604, 20604, 20704, 20605, 10804, 804, 805, 706, 802, 20802, 20902, 20803, 11002, 1002, 1003, 10804, 904, 804, 1000, 21000, 21100, 21001, 11200, 1200,
  1201, 11002, 1102, 1002, 40504, 30604, 20604, 20605, 20602, 40602, 40702, 40603, 30802, 20802, 20803, 30604, 20704, 20604, 20800, 40800, 40900, 40801, 31000, 21000,
  21001, 30802, 20902, 20802, 40402, 60402, 60502, 60403, 50602, 40602, 40603, 40504, 40600, 60600, 60700, 60601, 50800, 40800, 40801, 50602, 40702, 40602, 80302, 70402,
  60402, 60403, 60400, 80400, 80500, 80401, 70600, 60600, 60601, 70402, 60502, 60402, 80200, 100200, 100300, 100201, 90400, 80400, 80401, 80302, 120100, 110200, 100200, 100201,
  605, 10604, 20504, 20604, 20804, 804, 704, 803, 10604, 20604, 20603, 10802, 20702, 20802, 21002, 1002, 902, 1001, 10802, 20802, 20801, 11000, 20900, 21000,
  40604, 20604, 20504, 20603, 40403, 30602, 40502, 40602, 40802, 20802, 20702, 20801, 30602, 40602, 40601, 30800, 40700, 40800, 40403, 50402, 60302, 60402, 60602, 40602,
  40502, 40601, 50402, 60402, 60401, 50600, 60500, 60600, 80402, 60402, 60302, 60401, 80201, 70400, 80300, 80400, 80201, 90200, 100100, 100200]
/-- Part 5 of `wcone_5`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD5wconee5 : List ℕ := [
  10, 20010, 20110, 20011, 10210, 210, 211, 10012, 112, 12, 208, 20209, 10408, 408, 409, 10210, 310, 210, 406, 607, 10408, 508, 408, 20008,
  20209, 30010, 20110, 20010, 20210, 210, 110, 209, 10010, 20010, 20009, 10208, 20108, 408, 308, 407, 10208, 506, 20108]
/-- Part 6 of `wcone_5`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD5wconee6 : List ℕ := [
  10, 20010, 20110, 20011, 10210, 210, 211, 10012, 112, 12, 208, 10210, 310, 210, 20008, 30010, 20110, 20010, 210, 110, 209, 10010, 20010, 20009,
  308]
/-- Part 7 of `wcone_5`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD5wconee7 : List ℕ := [
  10, 20010, 20110, 20011, 10210, 210, 211, 10012, 112, 12, 208, 20208, 20308, 20209, 10210, 310, 210, 20407, 20008, 40008, 40108, 40009, 30208, 20208,
  20209, 30010, 20110, 20010, 20206, 40206, 40306, 40207, 30406, 20407, 30208, 20308, 20208, 40404, 40405, 30406, 40006, 60006, 60106, 60007, 50206, 40206, 40207, 50008,
  40108, 40008, 40204, 60204, 60304, 60205, 50404, 40404, 40405, 50206, 40306, 40206, 60402, 60502, 60403, 50404, 40404, 60004, 80004, 80104, 80005, 70204, 60204, 60205,
  70006, 60106, 60006, 60202, 80202, 80302, 80203, 70402, 60402, 60403, 70204, 60304, 60204, 60400, 80400, 80500, 80401, 70402, 60502, 60402, 80002, 100002, 100102, 100003,
  90202, 80202, 80203, 90004, 80104, 80004, 80200, 100200, 100300, 100201, 90400, 80400, 80401, 90202, 80302, 80202, 120100, 120001, 110200, 100200, 100201, 110002, 100102, 100002,
  20210, 210, 110, 209, 10010, 20010, 20009, 10208, 20108, 20208, 20408, 308, 10208, 20208, 20207, 20306, 40208, 20208, 20108, 20207, 30008, 40008, 40007, 30206,
  40106, 40206, 40406, 20306, 30206, 40206, 40205, 40304, 40404, 40404, 40403, 60206, 40206, 40106, 40205, 50006, 60006, 60005, 50204, 60104, 60204, 60404, 40404, 40304,
  40403, 50204, 60204, 60203, 50402, 60302, 60402, 50402, 60402, 60401, 80204, 60204, 60104, 60203, 70004, 80004, 80003, 70202, 80102, 80202, 80402, 60402, 60302, 60401,
  70202, 80202, 80201, 70400, 80300, 80400, 100202, 80202, 80102, 80201, 90002, 100002, 100001, 90200, 100100, 100200]
/-- Part 8 of `wcone_5`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD5wconee8 : List ℕ := [
  20110, 40108, 30208, 20110, 40206, 40207, 30208, 60106, 50206, 40206, 40207, 40108, 40204, 60204, 60304, 60205, 50206, 40206, 60402, 60403, 80104, 70204, 60204, 60205,
  60106, 60202, 80202, 80302, 80203, 70402, 60402, 60403, 70204, 60304, 60204, 60400, 80400, 80500, 80401, 70402, 60402, 100102, 90202, 80202, 80203, 80104, 80200, 100200,
  100300, 100201, 90400, 80400, 80401, 90202, 80302, 80202, 120100, 110200, 100200, 100201, 100102, 20108, 40208, 20108, 30206, 40106, 40206, 30206, 40206, 40205, 60206, 40206,
  40106, 40205, 50204, 60104, 60204, 60404, 50204, 60204, 60203, 60302, 60402, 60402, 60401, 80204, 60204, 60104, 60203, 70202, 80102, 80202, 80402, 60402, 60302, 60401,
  70202, 80202, 80201, 70400, 80300, 80400, 100202, 80202, 80102, 80201, 90200, 100100, 100200]
/-- Part 9 of `wcone_5`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD5wconee9 : List ℕ := [
  604, 20604, 20704, 20605, 10804, 804, 805, 706, 802, 20802, 20902, 20803, 11002, 1002, 1003, 10804, 904, 804, 1000, 21000, 21100, 21001, 11200, 1200,
  1201, 11002, 1102, 1002, 40504, 30604, 20604, 20605, 20602, 40602, 40702, 40603, 30802, 20802, 20803, 30604, 20704, 20604, 20800, 40800, 40900, 40801, 31000, 21000,
  21001, 30802, 20902, 20802, 40402, 60402, 60502, 60403, 50602, 40602, 40603, 40504, 40600, 60600, 60700, 60601, 50800, 40800, 40801, 50602, 40702, 40602, 80302, 70402,
  60402, 60403, 60400, 80400, 80500, 80401, 70600, 60600, 60601, 70402, 60502, 60402, 80200, 100200, 100300, 100201, 90400, 80400, 80401, 80302, 120100, 110200, 100200, 100201,
  605, 10604, 20504, 20604, 20804, 804, 704, 803, 10604, 20604, 20603, 10802, 20702, 20802, 21002, 1002, 902, 1001, 10802, 20802, 20801, 11000, 20900, 21000,
  40604, 20604, 20504, 20603, 40403, 30602, 40502, 40602, 40802, 20802, 20702, 20801, 30602, 40602, 40601, 30800, 40700, 40800, 40403, 50402, 60302, 60402, 60602, 40602,
  40502, 40601, 50402, 60402, 60401, 50600, 60500, 60600, 80402, 60402, 60302, 60401, 80201, 70400, 80300, 80400, 80201, 90200, 100100, 100200]
set_option maxHeartbeats 0 in
theorem pD5wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 0 pD5wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 1 pD5wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 2 pD5wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 3 pD5wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 4 pD5wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 5 pD5wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 6 pD5wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 7 pD5wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 8 pD5wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 5 9 pD5wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_5 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 5 = 597 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 5 597 [pD5wconee0, pD5wconee1, pD5wconee2, pD5wconee3, pD5wconee4, pD5wconee5, pD5wconee6, pD5wconee7, pD5wconee8, pD5wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD5wconep0
    | 1, _ => pD5wconep1
    | 2, _ => pD5wconep2
    | 3, _ => pD5wconep3
    | 4, _ => pD5wconep4
    | 5, _ => pD5wconep5
    | 6, _ => pD5wconep6
    | 7, _ => pD5wconep7
    | 8, _ => pD5wconep8
    | 9, _ => pD5wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_5`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD5wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_5`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD5wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_5`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD5wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_5`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD5wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_5`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD5wwall0e4 : List ℕ := [
  606, 606, 606]
/-- Part 5 of `wwall0_5`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD5wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_5`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD5wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_5`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD5wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_5`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD5wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_5`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD5wwall0e9 : List ℕ := [
  606, 606, 606]
/-- Part 10 of `wwall0_5`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD5wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_5`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD5wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_5`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD5wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_5`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD5wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD5wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 0 pD5wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 1 pD5wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 2 pD5wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 3 pD5wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 4 pD5wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 5 pD5wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 6 pD5wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 7 pD5wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 8 pD5wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 9 pD5wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 10 pD5wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 11 pD5wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 12 pD5wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 5 13 pD5wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_5 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 5 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 5 1 [pD5wwall0e0, pD5wwall0e1, pD5wwall0e2, pD5wwall0e3, pD5wwall0e4, pD5wwall0e5, pD5wwall0e6, pD5wwall0e7, pD5wwall0e8, pD5wwall0e9, pD5wwall0e10, pD5wwall0e11, pD5wwall0e12, pD5wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD5wwall0p0
    | 1, _ => pD5wwall0p1
    | 2, _ => pD5wwall0p2
    | 3, _ => pD5wwall0p3
    | 4, _ => pD5wwall0p4
    | 5, _ => pD5wwall0p5
    | 6, _ => pD5wwall0p6
    | 7, _ => pD5wwall0p7
    | 8, _ => pD5wwall0p8
    | 9, _ => pD5wwall0p9
    | 10, _ => pD5wwall0p10
    | 11, _ => pD5wwall0p11
    | 12, _ => pD5wwall0p12
    | 13, _ => pD5wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_5`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD5wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_5`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD5wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_5`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD5wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_5`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD5wwall1e3 : List ℕ := [
  10, 12]
/-- Part 4 of `wwall1_5`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD5wwall1e4 : List ℕ := [
  10, 210, 211, 112, 12, 208, 408, 409, 310, 210, 406, 606, 607, 508, 408, 604, 804, 805, 706, 606, 802, 1002, 1003, 904,
  804, 1201, 1102, 1002, 210, 110, 209, 408, 308, 407, 606, 506, 605, 804, 704, 803, 1002, 902, 1001]
/-- Part 5 of `wwall1_5`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD5wwall1e5 : List ℕ := [
  100000, 120000]
/-- Part 6 of `wwall1_5`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD5wwall1e6 : List ℕ := [
  10, 20010, 20011, 10012, 12, 20008, 40008, 40009, 30010, 20010, 40006, 60006, 60007, 50008, 40008, 60004, 80004, 80005, 70006, 60006, 80002, 100002, 100003, 90004,
  80004, 100000, 120000, 120001, 110002, 100002, 10010, 20010, 20009, 30008, 40008, 40007, 50006, 60006, 60005, 70004, 80004, 80003, 90002, 100002, 100001]
/-- Part 7 of `wwall1_5`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD5wwall1e7 : List ℕ := [
  10, 20010, 20011, 10012, 12, 20008, 40008, 40009, 30010, 20010, 40006, 60006, 60007, 50008, 40008, 60004, 80004, 80005, 70006, 60006, 80002, 100002, 100003, 90004,
  80004, 100000, 120000, 120001, 110002, 100002, 10010, 20010, 20009, 30008, 40008, 40007, 50006, 60006, 60005, 70004, 80004, 80003, 90002, 100002, 100001]
/-- Part 8 of `wwall1_5`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD5wwall1e8 : List ℕ := [
  100000, 120000]
/-- Part 9 of `wwall1_5`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD5wwall1e9 : List ℕ := [
  10606, 606, 10606, 606, 20404, 40404, 50404, 40404, 50404, 40404, 60202, 80202, 90202, 80202, 90202, 80202, 100000, 120000, 20606, 606, 30404, 40404, 30404, 40404,
  60404, 40404, 70202, 80202, 70202, 80202, 100202, 80202]
/-- Part 10 of `wwall1_5`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD5wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_5`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD5wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_5`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD5wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_5`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD5wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_5`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD5wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_5`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD5wwall1e15 : List ℕ := [
  10, 12]
/-- Part 16 of `wwall1_5`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD5wwall1e16 : List ℕ := [
  10, 210, 211, 112, 12, 208, 408, 409, 310, 210, 406, 606, 607, 508, 408, 604, 804, 805, 706, 606, 802, 1002, 1003, 904,
  804, 1201, 1102, 1002, 210, 110, 209, 408, 308, 407, 606, 506, 605, 804, 704, 803, 1002, 902, 1001]
/-- Part 17 of `wwall1_5`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD5wwall1e17 : List ℕ := [
  100000, 120000]
/-- Part 18 of `wwall1_5`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD5wwall1e18 : List ℕ := [
  20010, 20011, 10012, 20008, 40008, 40009, 30010, 20010, 40006, 60006, 60007, 50008, 40008, 60004, 80004, 80005, 70006, 60006, 80002, 100002, 100003, 90004, 80004, 100000,
  120000, 120001, 110002, 100002, 10010, 20010, 20009, 30008, 40008, 40007, 50006, 60006, 60005, 70004, 80004, 80003, 90002, 100002, 100001]
/-- Part 19 of `wwall1_5`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD5wwall1e19 : List ℕ := [
  100000, 120000]
/-- Part 20 of `wwall1_5`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD5wwall1e20 : List ℕ := [
  20010, 20011, 10012, 20008, 40008, 40009, 30010, 20010, 40006, 60006, 60007, 50008, 40008, 60004, 80004, 80005, 70006, 60006, 80002, 100002, 100003, 90004, 80004, 100000,
  120000, 120001, 110002, 100002, 10010, 20010, 20009, 30008, 40008, 40007, 50006, 60006, 60005, 70004, 80004, 80003, 90002, 100002, 100001]
/-- Part 21 of `wwall1_5`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD5wwall1e21 : List ℕ := [
  10606, 606, 10606, 606, 20404, 40404, 50404, 40404, 50404, 40404, 60202, 80202, 90202, 80202, 90202, 80202, 100000, 120000, 20606, 606, 30404, 40404, 30404, 40404,
  60404, 40404, 70202, 80202, 70202, 80202, 100202, 80202]
set_option maxHeartbeats 0 in
theorem pD5wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 0 pD5wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 1 pD5wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 2 pD5wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 3 pD5wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 4 pD5wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 5 pD5wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 6 pD5wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 7 pD5wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 8 pD5wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 9 pD5wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 10 pD5wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 11 pD5wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 12 pD5wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 13 pD5wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 14 pD5wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 15 pD5wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 16 pD5wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 17 pD5wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 18 pD5wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 19 pD5wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 20 pD5wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD5wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 5 21 pD5wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_5 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 5 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 5 1 [pD5wwall1e0, pD5wwall1e1, pD5wwall1e2, pD5wwall1e3, pD5wwall1e4, pD5wwall1e5, pD5wwall1e6, pD5wwall1e7, pD5wwall1e8, pD5wwall1e9, pD5wwall1e10, pD5wwall1e11, pD5wwall1e12, pD5wwall1e13, pD5wwall1e14, pD5wwall1e15, pD5wwall1e16, pD5wwall1e17, pD5wwall1e18, pD5wwall1e19, pD5wwall1e20, pD5wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD5wwall1p0
    | 1, _ => pD5wwall1p1
    | 2, _ => pD5wwall1p2
    | 3, _ => pD5wwall1p3
    | 4, _ => pD5wwall1p4
    | 5, _ => pD5wwall1p5
    | 6, _ => pD5wwall1p6
    | 7, _ => pD5wwall1p7
    | 8, _ => pD5wwall1p8
    | 9, _ => pD5wwall1p9
    | 10, _ => pD5wwall1p10
    | 11, _ => pD5wwall1p11
    | 12, _ => pD5wwall1p12
    | 13, _ => pD5wwall1p13
    | 14, _ => pD5wwall1p14
    | 15, _ => pD5wwall1p15
    | 16, _ => pD5wwall1p16
    | 17, _ => pD5wwall1p17
    | 18, _ => pD5wwall1p18
    | 19, _ => pD5wwall1p19
    | 20, _ => pD5wwall1p20
    | 21, _ => pD5wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 5: 7176 distinct angles. -/
theorem whole_dod_5 : aw dodecahedron 5 = 7176 := by
  rw [dod_whole_regions, wcone_5, wwall0_5, wwall1_5]

end HeptaGnomon
