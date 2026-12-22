module

public import HeptaGnomon.WTerms.D1

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 2: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 132 + 6 × 1 + 6 × 1 = 1596`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_2`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD2wconee0 : List ℕ := [
  20004, 20104, 20005, 10204, 204, 205, 10006, 106, 202, 20203, 402, 403, 10204, 304, 204, 502, 402, 20002, 40003, 20203, 30004, 20104, 20004, 20204,
  204, 104, 203, 10004, 20004, 20003, 10202, 20102, 402, 302, 10202, 20102]
/-- Part 1 of `wcone_2`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD2wconee1 : List ℕ := [
  20004, 20104, 20005, 10204, 10006, 20202, 20302, 20203, 10402, 10204, 10402, 20002, 40003, 20202, 20203, 30004, 20104, 20004, 20302, 20202, 20204, 10004, 20004, 20003,
  10202, 20102, 20202, 20402, 10202, 20202, 20202, 20102]
/-- Part 2 of `wcone_2`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD2wconee2 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 20202, 20302, 20203, 10402, 10204, 304, 204, 20400, 20500, 20401, 10402, 20002, 40002, 40102,
  40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 60100, 60001, 50200, 40200, 40201, 50002, 40102,
  40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001,
  30200, 40100, 40200]
/-- Part 3 of `wcone_2`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD2wconee3 : List ℕ := [
  20104, 10204, 204, 205, 106, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 20400, 20500, 20401, 10402, 502, 402, 40102, 30202, 20202,
  20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 60100, 50200, 40200, 40201, 40102, 20204, 204, 104, 203, 10202, 20102, 20202,
  20402, 402, 302, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30200, 40100, 40200]
/-- Part 4 of `wcone_2`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD2wconee4 : List ℕ := [
  20302, 10402, 402, 403, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502, 402, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 20302, 60100, 50200,
  40200, 40201, 20402, 402, 302, 401, 20201, 10400, 20300, 20400, 20201, 30200, 40100, 40200]
/-- Part 5 of `wcone_2`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD2wconee5 : List ℕ := [
  4, 204, 205, 10006, 106, 6, 304, 204, 204, 104, 203, 10004]
/-- Part 6 of `wcone_2`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD2wconee6 : List ℕ := [
  4, 10006, 106, 6, 104, 10004]
/-- Part 7 of `wcone_2`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD2wconee7 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 10006, 106, 6, 20202, 20203, 10204, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 40200, 40201, 30202,
  20202, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 104, 10004, 20004, 20003, 20102, 20202, 20202, 40202, 20202, 20102, 30002, 40002, 40001, 30200,
  40100, 40200]
/-- Part 8 of `wcone_2`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD2wconee8 : List ℕ := [
  20104, 40102, 30202, 20104, 40200, 40201, 30202, 60100, 50200, 40200, 40201, 40102, 20102, 40202, 20102, 30200, 40100, 40200]
/-- Part 9 of `wcone_2`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD2wconee9 : List ℕ := [
  20302, 10402, 402, 403, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502, 402, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 20302, 60100, 50200,
  40200, 40201, 20402, 402, 302, 401, 20201, 10400, 20300, 20400, 20201, 30200, 40100, 40200]
set_option maxHeartbeats 0 in
theorem pD2wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 0 pD2wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 1 pD2wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 2 pD2wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 3 pD2wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 4 pD2wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 5 pD2wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 6 pD2wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 7 pD2wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 8 pD2wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 2 9 pD2wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_2 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 2 = 132 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 2 132 [pD2wconee0, pD2wconee1, pD2wconee2, pD2wconee3, pD2wconee4, pD2wconee5, pD2wconee6, pD2wconee7, pD2wconee8, pD2wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD2wconep0
    | 1, _ => pD2wconep1
    | 2, _ => pD2wconep2
    | 3, _ => pD2wconep3
    | 4, _ => pD2wconep4
    | 5, _ => pD2wconep5
    | 6, _ => pD2wconep6
    | 7, _ => pD2wconep7
    | 8, _ => pD2wconep8
    | 9, _ => pD2wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_2`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD2wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_2`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD2wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_2`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD2wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_2`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD2wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_2`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD2wwall0e4 : List ℕ := [
  202]
/-- Part 5 of `wwall0_2`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD2wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_2`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD2wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_2`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD2wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_2`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD2wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_2`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD2wwall0e9 : List ℕ := [
  202]
/-- Part 10 of `wwall0_2`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD2wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_2`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD2wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_2`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD2wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_2`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD2wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD2wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 0 pD2wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 1 pD2wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 2 pD2wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 3 pD2wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 4 pD2wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 5 pD2wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 6 pD2wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 7 pD2wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 8 pD2wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 9 pD2wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 10 pD2wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 11 pD2wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 12 pD2wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 2 13 pD2wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_2 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 2 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 2 1 [pD2wwall0e0, pD2wwall0e1, pD2wwall0e2, pD2wwall0e3, pD2wwall0e4, pD2wwall0e5, pD2wwall0e6, pD2wwall0e7, pD2wwall0e8, pD2wwall0e9, pD2wwall0e10, pD2wwall0e11, pD2wwall0e12, pD2wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD2wwall0p0
    | 1, _ => pD2wwall0p1
    | 2, _ => pD2wwall0p2
    | 3, _ => pD2wwall0p3
    | 4, _ => pD2wwall0p4
    | 5, _ => pD2wwall0p5
    | 6, _ => pD2wwall0p6
    | 7, _ => pD2wwall0p7
    | 8, _ => pD2wwall0p8
    | 9, _ => pD2wwall0p9
    | 10, _ => pD2wwall0p10
    | 11, _ => pD2wwall0p11
    | 12, _ => pD2wwall0p12
    | 13, _ => pD2wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_2`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD2wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_2`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD2wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_2`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD2wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_2`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD2wwall1e3 : List ℕ := [
  4, 6]
/-- Part 4 of `wwall1_2`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD2wwall1e4 : List ℕ := [
  4, 204, 205, 106, 6, 202, 402, 403, 304, 204, 601, 502, 402, 204, 104, 203, 402, 302, 401]
/-- Part 5 of `wwall1_2`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD2wwall1e5 : List ℕ := [
  40000, 60000]
/-- Part 6 of `wwall1_2`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD2wwall1e6 : List ℕ := [
  4, 20004, 20005, 10006, 6, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 7 of `wwall1_2`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD2wwall1e7 : List ℕ := [
  4, 20004, 20005, 10006, 6, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 8 of `wwall1_2`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD2wwall1e8 : List ℕ := [
  40000, 60000]
/-- Part 9 of `wwall1_2`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD2wwall1e9 : List ℕ := [
  202, 20202, 30202, 20202, 30202, 20202, 40000, 60000, 10202, 20202, 10202, 20202, 40202, 20202]
/-- Part 10 of `wwall1_2`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD2wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_2`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD2wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_2`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD2wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_2`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD2wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_2`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD2wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_2`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD2wwall1e15 : List ℕ := [
  4, 6]
/-- Part 16 of `wwall1_2`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD2wwall1e16 : List ℕ := [
  4, 204, 205, 106, 6, 202, 402, 403, 304, 204, 601, 502, 402, 204, 104, 203, 402, 302, 401]
/-- Part 17 of `wwall1_2`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD2wwall1e17 : List ℕ := [
  40000, 60000]
/-- Part 18 of `wwall1_2`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD2wwall1e18 : List ℕ := [
  20004, 20005, 10006, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 19 of `wwall1_2`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD2wwall1e19 : List ℕ := [
  40000, 60000]
/-- Part 20 of `wwall1_2`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD2wwall1e20 : List ℕ := [
  20004, 20005, 10006, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 21 of `wwall1_2`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD2wwall1e21 : List ℕ := [
  202, 20202, 30202, 20202, 30202, 20202, 40000, 60000, 10202, 20202, 10202, 20202, 40202, 20202]
set_option maxHeartbeats 0 in
theorem pD2wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 0 pD2wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 1 pD2wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 2 pD2wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 3 pD2wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 4 pD2wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 5 pD2wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 6 pD2wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 7 pD2wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 8 pD2wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 9 pD2wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 10 pD2wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 11 pD2wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 12 pD2wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 13 pD2wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 14 pD2wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 15 pD2wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 16 pD2wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 17 pD2wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 18 pD2wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 19 pD2wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 20 pD2wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD2wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 2 21 pD2wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_2 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 2 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 2 1 [pD2wwall1e0, pD2wwall1e1, pD2wwall1e2, pD2wwall1e3, pD2wwall1e4, pD2wwall1e5, pD2wwall1e6, pD2wwall1e7, pD2wwall1e8, pD2wwall1e9, pD2wwall1e10, pD2wwall1e11, pD2wwall1e12, pD2wwall1e13, pD2wwall1e14, pD2wwall1e15, pD2wwall1e16, pD2wwall1e17, pD2wwall1e18, pD2wwall1e19, pD2wwall1e20, pD2wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD2wwall1p0
    | 1, _ => pD2wwall1p1
    | 2, _ => pD2wwall1p2
    | 3, _ => pD2wwall1p3
    | 4, _ => pD2wwall1p4
    | 5, _ => pD2wwall1p5
    | 6, _ => pD2wwall1p6
    | 7, _ => pD2wwall1p7
    | 8, _ => pD2wwall1p8
    | 9, _ => pD2wwall1p9
    | 10, _ => pD2wwall1p10
    | 11, _ => pD2wwall1p11
    | 12, _ => pD2wwall1p12
    | 13, _ => pD2wwall1p13
    | 14, _ => pD2wwall1p14
    | 15, _ => pD2wwall1p15
    | 16, _ => pD2wwall1p16
    | 17, _ => pD2wwall1p17
    | 18, _ => pD2wwall1p18
    | 19, _ => pD2wwall1p19
    | 20, _ => pD2wwall1p20
    | 21, _ => pD2wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 2: 1596 distinct angles. -/
theorem whole_dod_2 : aw dodecahedron 2 = 1596 := by
  rw [dod_whole_regions, wcone_2, wwall0_2, wwall1_2]

end HeptaGnomon
