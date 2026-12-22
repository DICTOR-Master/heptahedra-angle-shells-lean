module

public import HeptaGnomon.WTerms.D0

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 1: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 53 + 6 × 1 + 6 × 1 = 648`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_1`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD1wconee0 : List ℕ := [
  20002, 20102, 20003, 10202, 202, 203, 10004, 104, 10202, 302, 202, 20102, 20002, 202, 102, 201, 10002, 20002]
/-- Part 1 of `wcone_1`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD1wconee1 : List ℕ := [
  20002, 20102, 20003, 10202, 10004, 10202, 20102, 20002, 20202, 10002, 20002]
/-- Part 2 of `wcone_1`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD1wconee2 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 203, 10004, 104, 4, 20200, 20300, 20201, 10202, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202, 102, 10002,
  20002, 20001, 10200, 20100, 20200]
/-- Part 3 of `wcone_1`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD1wconee3 : List ℕ := [
  20102, 10202, 202, 203, 104, 20200, 20300, 20201, 10202, 302, 202, 40100, 30200, 20200, 20201, 20102, 20202, 202, 102, 201, 10200, 20100, 20200]
/-- Part 4 of `wcone_1`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD1wconee4 : List ℕ := [
  200, 20200, 20300, 20201, 10400, 400, 401, 302, 40100, 30200, 20200, 20201, 201, 10200, 20100, 20200]
/-- Part 5 of `wcone_1`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD1wconee5 : List ℕ := [
  2, 203, 10004, 104, 4, 102]
/-- Part 6 of `wcone_1`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD1wconee6 : List ℕ := [
  2, 10004, 104, 4]
/-- Part 7 of `wcone_1`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD1wconee7 : List ℕ := [
  2, 20002, 20102, 20003, 10004, 104, 4, 40100, 40001, 30200, 30002, 20102, 20002, 20202, 10002, 20002, 20001, 20100]
/-- Part 8 of `wcone_1`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD1wconee8 : List ℕ := [
  20102, 40100, 30200, 20102, 20100]
/-- Part 9 of `wcone_1`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD1wconee9 : List ℕ := [
  200, 20200, 20300, 20201, 10400, 400, 401, 302, 40100, 30200, 20200, 20201, 201, 10200, 20100, 20200]
set_option maxHeartbeats 0 in
theorem pD1wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 0 pD1wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 1 pD1wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 2 pD1wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 3 pD1wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 4 pD1wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 5 pD1wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 6 pD1wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 7 pD1wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 8 pD1wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 1 9 pD1wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_1 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 1 = 53 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 1 53 [pD1wconee0, pD1wconee1, pD1wconee2, pD1wconee3, pD1wconee4, pD1wconee5, pD1wconee6, pD1wconee7, pD1wconee8, pD1wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD1wconep0
    | 1, _ => pD1wconep1
    | 2, _ => pD1wconep2
    | 3, _ => pD1wconep3
    | 4, _ => pD1wconep4
    | 5, _ => pD1wconep5
    | 6, _ => pD1wconep6
    | 7, _ => pD1wconep7
    | 8, _ => pD1wconep8
    | 9, _ => pD1wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_1`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD1wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_1`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD1wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_1`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD1wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_1`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD1wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_1`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD1wwall0e4 : List ℕ := [
  202, 202, 202]
/-- Part 5 of `wwall0_1`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD1wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_1`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD1wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_1`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD1wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_1`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD1wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_1`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD1wwall0e9 : List ℕ := [
  202, 202, 202]
/-- Part 10 of `wwall0_1`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD1wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_1`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD1wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_1`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD1wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_1`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD1wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD1wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 0 pD1wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 1 pD1wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 2 pD1wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 3 pD1wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 4 pD1wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 5 pD1wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 6 pD1wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 7 pD1wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 8 pD1wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 9 pD1wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 10 pD1wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 11 pD1wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 12 pD1wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 1 13 pD1wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_1 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 1 = 1 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 1 1 [pD1wwall0e0, pD1wwall0e1, pD1wwall0e2, pD1wwall0e3, pD1wwall0e4, pD1wwall0e5, pD1wwall0e6, pD1wwall0e7, pD1wwall0e8, pD1wwall0e9, pD1wwall0e10, pD1wwall0e11, pD1wwall0e12, pD1wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD1wwall0p0
    | 1, _ => pD1wwall0p1
    | 2, _ => pD1wwall0p2
    | 3, _ => pD1wwall0p3
    | 4, _ => pD1wwall0p4
    | 5, _ => pD1wwall0p5
    | 6, _ => pD1wwall0p6
    | 7, _ => pD1wwall0p7
    | 8, _ => pD1wwall0p8
    | 9, _ => pD1wwall0p9
    | 10, _ => pD1wwall0p10
    | 11, _ => pD1wwall0p11
    | 12, _ => pD1wwall0p12
    | 13, _ => pD1wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_1`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD1wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_1`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD1wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_1`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD1wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_1`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD1wwall1e3 : List ℕ := [
  2, 4]
/-- Part 4 of `wwall1_1`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD1wwall1e4 : List ℕ := [
  2, 202, 203, 104, 4, 401, 302, 202, 202, 102, 201]
/-- Part 5 of `wwall1_1`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD1wwall1e5 : List ℕ := [
  20000, 40000]
/-- Part 6 of `wwall1_1`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD1wwall1e6 : List ℕ := [
  2, 20002, 20003, 10004, 4, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 7 of `wwall1_1`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD1wwall1e7 : List ℕ := [
  2, 20002, 20003, 10004, 4, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 8 of `wwall1_1`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD1wwall1e8 : List ℕ := [
  20000, 40000]
/-- Part 9 of `wwall1_1`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD1wwall1e9 : List ℕ := [
  10202, 202, 10202, 202, 20000, 40000, 20202, 202]
/-- Part 10 of `wwall1_1`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD1wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_1`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD1wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_1`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD1wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_1`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD1wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_1`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD1wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_1`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD1wwall1e15 : List ℕ := [
  2, 4]
/-- Part 16 of `wwall1_1`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD1wwall1e16 : List ℕ := [
  2, 202, 203, 104, 4, 401, 302, 202, 202, 102, 201]
/-- Part 17 of `wwall1_1`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD1wwall1e17 : List ℕ := [
  20000, 40000]
/-- Part 18 of `wwall1_1`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD1wwall1e18 : List ℕ := [
  20002, 20003, 10004, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 19 of `wwall1_1`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD1wwall1e19 : List ℕ := [
  20000, 40000]
/-- Part 20 of `wwall1_1`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD1wwall1e20 : List ℕ := [
  20002, 20003, 10004, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 21 of `wwall1_1`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD1wwall1e21 : List ℕ := [
  10202, 202, 10202, 202, 20000, 40000, 20202, 202]
set_option maxHeartbeats 0 in
theorem pD1wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 0 pD1wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 1 pD1wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 2 pD1wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 3 pD1wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 4 pD1wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 5 pD1wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 6 pD1wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 7 pD1wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 8 pD1wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 9 pD1wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 10 pD1wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 11 pD1wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 12 pD1wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 13 pD1wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 14 pD1wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 15 pD1wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 16 pD1wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 17 pD1wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 18 pD1wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 19 pD1wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 20 pD1wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD1wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 1 21 pD1wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_1 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 1 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 1 1 [pD1wwall1e0, pD1wwall1e1, pD1wwall1e2, pD1wwall1e3, pD1wwall1e4, pD1wwall1e5, pD1wwall1e6, pD1wwall1e7, pD1wwall1e8, pD1wwall1e9, pD1wwall1e10, pD1wwall1e11, pD1wwall1e12, pD1wwall1e13, pD1wwall1e14, pD1wwall1e15, pD1wwall1e16, pD1wwall1e17, pD1wwall1e18, pD1wwall1e19, pD1wwall1e20, pD1wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD1wwall1p0
    | 1, _ => pD1wwall1p1
    | 2, _ => pD1wwall1p2
    | 3, _ => pD1wwall1p3
    | 4, _ => pD1wwall1p4
    | 5, _ => pD1wwall1p5
    | 6, _ => pD1wwall1p6
    | 7, _ => pD1wwall1p7
    | 8, _ => pD1wwall1p8
    | 9, _ => pD1wwall1p9
    | 10, _ => pD1wwall1p10
    | 11, _ => pD1wwall1p11
    | 12, _ => pD1wwall1p12
    | 13, _ => pD1wwall1p13
    | 14, _ => pD1wwall1p14
    | 15, _ => pD1wwall1p15
    | 16, _ => pD1wwall1p16
    | 17, _ => pD1wwall1p17
    | 18, _ => pD1wwall1p18
    | 19, _ => pD1wwall1p19
    | 20, _ => pD1wwall1p20
    | 21, _ => pD1wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 1: 648 distinct angles. -/
theorem whole_dod_1 : aw dodecahedron 1 = 648 := by
  rw [dod_whole_regions, wcone_1, wwall0_1, wwall1_1]

end HeptaGnomon
