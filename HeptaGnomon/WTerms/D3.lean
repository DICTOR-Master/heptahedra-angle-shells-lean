module

public import HeptaGnomon.WTerms.D2

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 3: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 236 + 6 × 1 + 6 × 1 = 2844`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_3`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD3wconee0 : List ℕ := [
  20006, 20106, 20007, 10206, 206, 207, 10008, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20403, 603, 10404, 504, 404,
  20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20403, 30204, 20304, 20204, 50004, 40104, 40004, 20206, 206, 106, 205, 10006, 20006, 20005,
  10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 502, 40204, 20204, 20104, 20203, 30004, 40004, 40003]
/-- Part 1 of `wcone_3`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD3wconee1 : List ℕ := [
  20006, 20106, 20007, 10206, 10008, 20204, 20304, 20205, 10404, 10206, 20402, 20502, 20403, 10602, 10404, 10602, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006,
  20106, 20006, 20202, 40203, 20402, 20403, 30204, 20304, 20204, 20502, 20402, 40203, 50004, 40104, 40004, 20206, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 10204,
  20204, 20203, 10402, 20302, 20402, 20602, 10402, 20402, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 20402, 20302]
/-- Part 2 of `wcone_3`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD3wconee2 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 405, 10206, 306, 206, 20402, 20502, 20403, 10404, 20600,
  20601, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500,
  40401, 30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401,
  50202, 40302, 40202, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 304, 10204,
  20204, 20203, 10402, 20302, 20402, 20602, 10402, 20402, 20401, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302,
  20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 3 of `wcone_3`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD3wconee3 : List ℕ := [
  20106, 10206, 206, 207, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 603, 10404, 504, 404,
  20600, 20601, 10602, 40104, 30204, 20204, 20205, 20106, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600,
  20601, 30402, 20502, 20402, 60102, 50202, 40202, 40203, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 80100, 70200, 60200, 60201, 60102,
  20206, 206, 106, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 502, 10402, 20402, 20401, 20500, 20600,
  40204, 20204, 20104, 20203, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50200, 60100, 60200]
/-- Part 4 of `wcone_3`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD3wconee4 : List ℕ := [
  402, 20402, 20502, 20403, 10602, 602, 603, 504, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 40302, 30402, 20402, 20403, 20400, 40400,
  40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 40302, 80100, 70200, 60200, 60201, 403, 10402, 20302, 20402,
  20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40402, 20402, 20302, 20401, 40201, 30400, 40300, 40400, 40201, 50200, 60100, 60200]
/-- Part 5 of `wcone_3`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD3wconee5 : List ℕ := [
  6, 20007, 10206, 206, 207, 10008, 108, 8, 204, 405, 10206, 306, 206, 206, 106, 205, 10006, 304]
/-- Part 6 of `wcone_3`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD3wconee6 : List ℕ := [
  6, 20007, 206, 207, 10008, 108, 8, 206, 206, 106, 10006]
/-- Part 7 of `wcone_3`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD3wconee7 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 20204, 20205, 10206, 206, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006,
  20202, 40202, 40302, 40203, 30204, 20204, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50202, 40302, 40202, 80100,
  80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 206, 106, 10006, 20006, 20005, 10204, 20104, 20204, 10204, 20204, 20203, 40204, 20204, 20104, 20203, 30004,
  40004, 40003, 30202, 40102, 40202, 30202, 40202, 40201, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 8 of `wcone_3`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD3wconee8 : List ℕ := [
  20106, 40104, 30204, 20106, 40202, 40203, 30204, 60102, 50202, 40202, 40203, 40104, 40200, 60200, 60300, 60201, 50202, 40202, 80100, 70200, 60200, 60201, 60102, 20104,
  40204, 20104, 30202, 40102, 40202, 30202, 40202, 40201, 60202, 40202, 40102, 40201, 50200, 60100, 60200]
/-- Part 9 of `wcone_3`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD3wconee9 : List ℕ := [
  402, 20402, 20502, 20403, 10602, 602, 603, 504, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 40302, 30402, 20402, 20403, 20400, 40400,
  40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 40302, 80100, 70200, 60200, 60201, 403, 10402, 20302, 20402,
  20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40402, 20402, 20302, 20401, 40201, 30400, 40300, 40400, 40201, 50200, 60100, 60200]
set_option maxHeartbeats 0 in
theorem pD3wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 0 pD3wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 1 pD3wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 2 pD3wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 3 pD3wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 4 pD3wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 5 pD3wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 6 pD3wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 7 pD3wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 8 pD3wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 3 9 pD3wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_3 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 3 = 236 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 3 236 [pD3wconee0, pD3wconee1, pD3wconee2, pD3wconee3, pD3wconee4, pD3wconee5, pD3wconee6, pD3wconee7, pD3wconee8, pD3wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD3wconep0
    | 1, _ => pD3wconep1
    | 2, _ => pD3wconep2
    | 3, _ => pD3wconep3
    | 4, _ => pD3wconep4
    | 5, _ => pD3wconep5
    | 6, _ => pD3wconep6
    | 7, _ => pD3wconep7
    | 8, _ => pD3wconep8
    | 9, _ => pD3wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_3`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD3wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_3`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD3wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_3`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD3wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_3`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD3wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_3`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD3wwall0e4 : List ℕ := [
  404, 404, 404]
/-- Part 5 of `wwall0_3`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD3wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_3`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD3wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_3`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD3wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_3`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD3wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_3`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD3wwall0e9 : List ℕ := [
  404, 404, 404]
/-- Part 10 of `wwall0_3`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD3wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_3`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD3wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_3`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD3wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_3`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD3wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD3wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 0 pD3wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 1 pD3wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 2 pD3wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 3 pD3wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 4 pD3wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 5 pD3wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 6 pD3wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 7 pD3wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 8 pD3wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 9 pD3wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 10 pD3wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 11 pD3wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 12 pD3wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 3 13 pD3wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_3 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 3 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 3 1 [pD3wwall0e0, pD3wwall0e1, pD3wwall0e2, pD3wwall0e3, pD3wwall0e4, pD3wwall0e5, pD3wwall0e6, pD3wwall0e7, pD3wwall0e8, pD3wwall0e9, pD3wwall0e10, pD3wwall0e11, pD3wwall0e12, pD3wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD3wwall0p0
    | 1, _ => pD3wwall0p1
    | 2, _ => pD3wwall0p2
    | 3, _ => pD3wwall0p3
    | 4, _ => pD3wwall0p4
    | 5, _ => pD3wwall0p5
    | 6, _ => pD3wwall0p6
    | 7, _ => pD3wwall0p7
    | 8, _ => pD3wwall0p8
    | 9, _ => pD3wwall0p9
    | 10, _ => pD3wwall0p10
    | 11, _ => pD3wwall0p11
    | 12, _ => pD3wwall0p12
    | 13, _ => pD3wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_3`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD3wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_3`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD3wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_3`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD3wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_3`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD3wwall1e3 : List ℕ := [
  6, 8]
/-- Part 4 of `wwall1_3`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD3wwall1e4 : List ℕ := [
  6, 206, 207, 108, 8, 204, 404, 405, 306, 206, 402, 602, 603, 504, 404, 801, 702, 602, 206, 106, 205, 404, 304, 403,
  602, 502, 601]
/-- Part 5 of `wwall1_3`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD3wwall1e5 : List ℕ := [
  60000, 80000]
/-- Part 6 of `wwall1_3`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD3wwall1e6 : List ℕ := [
  6, 20006, 20007, 10008, 8, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004,
  40004, 40003, 50002, 60002, 60001]
/-- Part 7 of `wwall1_3`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD3wwall1e7 : List ℕ := [
  6, 20006, 20007, 10008, 8, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004,
  40004, 40003, 50002, 60002, 60001]
/-- Part 8 of `wwall1_3`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD3wwall1e8 : List ℕ := [
  60000, 80000]
/-- Part 9 of `wwall1_3`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD3wwall1e9 : List ℕ := [
  10404, 404, 10404, 404, 20202, 40202, 50202, 40202, 50202, 40202, 60000, 80000, 20404, 404, 30202, 40202, 30202, 40202, 60202, 40202]
/-- Part 10 of `wwall1_3`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD3wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_3`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD3wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_3`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD3wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_3`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD3wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_3`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD3wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_3`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD3wwall1e15 : List ℕ := [
  6, 8]
/-- Part 16 of `wwall1_3`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD3wwall1e16 : List ℕ := [
  6, 206, 207, 108, 8, 204, 404, 405, 306, 206, 402, 602, 603, 504, 404, 801, 702, 602, 206, 106, 205, 404, 304, 403,
  602, 502, 601]
/-- Part 17 of `wwall1_3`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD3wwall1e17 : List ℕ := [
  60000, 80000]
/-- Part 18 of `wwall1_3`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD3wwall1e18 : List ℕ := [
  20006, 20007, 10008, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004, 40004, 40003,
  50002, 60002, 60001]
/-- Part 19 of `wwall1_3`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD3wwall1e19 : List ℕ := [
  60000, 80000]
/-- Part 20 of `wwall1_3`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD3wwall1e20 : List ℕ := [
  20006, 20007, 10008, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004, 40004, 40003,
  50002, 60002, 60001]
/-- Part 21 of `wwall1_3`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD3wwall1e21 : List ℕ := [
  10404, 404, 10404, 404, 20202, 40202, 50202, 40202, 50202, 40202, 60000, 80000, 20404, 404, 30202, 40202, 30202, 40202, 60202, 40202]
set_option maxHeartbeats 0 in
theorem pD3wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 0 pD3wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 1 pD3wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 2 pD3wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 3 pD3wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 4 pD3wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 5 pD3wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 6 pD3wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 7 pD3wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 8 pD3wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 9 pD3wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 10 pD3wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 11 pD3wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 12 pD3wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 13 pD3wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 14 pD3wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 15 pD3wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 16 pD3wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 17 pD3wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 18 pD3wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 19 pD3wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 20 pD3wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD3wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 3 21 pD3wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_3 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 3 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 3 1 [pD3wwall1e0, pD3wwall1e1, pD3wwall1e2, pD3wwall1e3, pD3wwall1e4, pD3wwall1e5, pD3wwall1e6, pD3wwall1e7, pD3wwall1e8, pD3wwall1e9, pD3wwall1e10, pD3wwall1e11, pD3wwall1e12, pD3wwall1e13, pD3wwall1e14, pD3wwall1e15, pD3wwall1e16, pD3wwall1e17, pD3wwall1e18, pD3wwall1e19, pD3wwall1e20, pD3wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD3wwall1p0
    | 1, _ => pD3wwall1p1
    | 2, _ => pD3wwall1p2
    | 3, _ => pD3wwall1p3
    | 4, _ => pD3wwall1p4
    | 5, _ => pD3wwall1p5
    | 6, _ => pD3wwall1p6
    | 7, _ => pD3wwall1p7
    | 8, _ => pD3wwall1p8
    | 9, _ => pD3wwall1p9
    | 10, _ => pD3wwall1p10
    | 11, _ => pD3wwall1p11
    | 12, _ => pD3wwall1p12
    | 13, _ => pD3wwall1p13
    | 14, _ => pD3wwall1p14
    | 15, _ => pD3wwall1p15
    | 16, _ => pD3wwall1p16
    | 17, _ => pD3wwall1p17
    | 18, _ => pD3wwall1p18
    | 19, _ => pD3wwall1p19
    | 20, _ => pD3wwall1p20
    | 21, _ => pD3wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 3: 2844 distinct angles. -/
theorem whole_dod_3 : aw dodecahedron 3 = 2844 := by
  rw [dod_whole_regions, wcone_3, wwall0_3, wwall1_3]

end HeptaGnomon
