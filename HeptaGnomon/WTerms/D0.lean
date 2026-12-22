module

public import HeptaGnomon.WTerms.I12

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 0: one cone and one wall of each kind,
each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
`12 × 13 + 6 × 0 + 6 × 1 = 162`. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wcone_0`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD0wconee0 : List ℕ := [
  201, 10002, 102]
/-- Part 1 of `wcone_0`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD0wconee1 : List ℕ := [
  10002]
/-- Part 2 of `wcone_0`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD0wconee2 : List ℕ := [
  20100, 20001, 10200, 10002, 102, 2]
/-- Part 3 of `wcone_0`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD0wconee3 : List ℕ := [
  20100, 10200, 201, 102]
/-- Part 4 of `wcone_0`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD0wconee4 : List ℕ := [
  20100, 10200, 200, 201]
/-- Part 5 of `wcone_0`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD0wconee5 : List ℕ := [
  102, 2]
/-- Part 6 of `wcone_0`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD0wconee6 : List ℕ := [
  2]
/-- Part 7 of `wcone_0`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD0wconee7 : List ℕ := [
  20100, 20001, 10002, 2]
/-- Part 8 of `wcone_0`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD0wconee8 : List ℕ := [
  20100]
/-- Part 9 of `wcone_0`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD0wconee9 : List ℕ := [
  20100, 10200, 200, 201]
set_option maxHeartbeats 0 in
theorem pD0wconep0 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 0 pD0wconee0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep1 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 1 pD0wconee1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep2 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 2 pD0wconee2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep3 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 3 pD0wconee3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep4 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 4 pD0wconee4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep5 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 5 pD0wconee5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep6 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 6 pD0wconee6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep7 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 7 pD0wconee7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep8 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 8 pD0wconee8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wconep9 : partOK dodA dodBody [(gm1, 0), (gmd, 0)] 0 9 pD0wconee9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wcone_0 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 0 = 13 :=
  wregion_of_parts dodA dodBody [(gm1, 0), (gmd, 0)] 0 13 [pD0wconee0, pD0wconee1, pD0wconee2, pD0wconee3, pD0wconee4, pD0wconee5, pD0wconee6, pD0wconee7, pD0wconee8, pD0wconee9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD0wconep0
    | 1, _ => pD0wconep1
    | 2, _ => pD0wconep2
    | 3, _ => pD0wconep3
    | 4, _ => pD0wconep4
    | 5, _ => pD0wconep5
    | 6, _ => pD0wconep6
    | 7, _ => pD0wconep7
    | 8, _ => pD0wconep8
    | 9, _ => pD0wconep9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall0_0`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD0wwall0e0 : List ℕ := []
/-- Part 1 of `wwall0_0`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD0wwall0e1 : List ℕ := []
/-- Part 2 of `wwall0_0`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD0wwall0e2 : List ℕ := []
/-- Part 3 of `wwall0_0`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD0wwall0e3 : List ℕ := []
/-- Part 4 of `wwall0_0`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD0wwall0e4 : List ℕ := []
/-- Part 5 of `wwall0_0`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD0wwall0e5 : List ℕ := []
/-- Part 6 of `wwall0_0`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD0wwall0e6 : List ℕ := []
/-- Part 7 of `wwall0_0`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD0wwall0e7 : List ℕ := []
/-- Part 8 of `wwall0_0`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD0wwall0e8 : List ℕ := []
/-- Part 9 of `wwall0_0`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD0wwall0e9 : List ℕ := []
/-- Part 10 of `wwall0_0`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD0wwall0e10 : List ℕ := []
/-- Part 11 of `wwall0_0`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD0wwall0e11 : List ℕ := []
/-- Part 12 of `wwall0_0`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD0wwall0e12 : List ℕ := []
/-- Part 13 of `wwall0_0`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD0wwall0e13 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pD0wwall0p0 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 0 pD0wwall0e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p1 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 1 pD0wwall0e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p2 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 2 pD0wwall0e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p3 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 3 pD0wwall0e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p4 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 4 pD0wwall0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p5 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 5 pD0wwall0e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p6 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 6 pD0wwall0e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p7 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 7 pD0wwall0e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p8 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 8 pD0wwall0e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p9 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 9 pD0wwall0e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p10 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 10 pD0wwall0e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p11 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 11 pD0wwall0e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p12 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 12 pD0wwall0e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall0p13 : partOK dodA dodBody [(gm1, 2), (gm0, 0)] 0 13 pD0wwall0e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall0_0 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 0 = 0 :=
  wregion_of_parts dodA dodBody [(gm1, 2), (gm0, 0)] 0 0 [pD0wwall0e0, pD0wwall0e1, pD0wwall0e2, pD0wwall0e3, pD0wwall0e4, pD0wwall0e5, pD0wwall0e6, pD0wwall0e7, pD0wwall0e8, pD0wwall0e9, pD0wwall0e10, pD0wwall0e11, pD0wwall0e12, pD0wwall0e13] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD0wwall0p0
    | 1, _ => pD0wwall0p1
    | 2, _ => pD0wwall0p2
    | 3, _ => pD0wwall0p3
    | 4, _ => pD0wwall0p4
    | 5, _ => pD0wwall0p5
    | 6, _ => pD0wwall0p6
    | 7, _ => pD0wwall0p7
    | 8, _ => pD0wwall0p8
    | 9, _ => pD0wwall0p9
    | 10, _ => pD0wwall0p10
    | 11, _ => pD0wwall0p11
    | 12, _ => pD0wwall0p12
    | 13, _ => pD0wwall0p13
    | _ + 14, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wwall1_0`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pD0wwall1e0 : List ℕ := []
/-- Part 1 of `wwall1_0`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pD0wwall1e1 : List ℕ := []
/-- Part 2 of `wwall1_0`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pD0wwall1e2 : List ℕ := []
/-- Part 3 of `wwall1_0`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pD0wwall1e3 : List ℕ := [
  2]
/-- Part 4 of `wwall1_0`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pD0wwall1e4 : List ℕ := [
  201, 102, 2]
/-- Part 5 of `wwall1_0`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pD0wwall1e5 : List ℕ := [
  20000]
/-- Part 6 of `wwall1_0`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pD0wwall1e6 : List ℕ := [
  20000, 20001, 10002, 2]
/-- Part 7 of `wwall1_0`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pD0wwall1e7 : List ℕ := [
  20000, 20001, 10002, 2]
/-- Part 8 of `wwall1_0`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pD0wwall1e8 : List ℕ := [
  20000]
/-- Part 9 of `wwall1_0`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pD0wwall1e9 : List ℕ := [
  20000]
/-- Part 10 of `wwall1_0`: the triples of the nodes of live tetrahedron 10 in the region. -/
def pD0wwall1e10 : List ℕ := []
/-- Part 11 of `wwall1_0`: the triples of the nodes of live tetrahedron 11 in the region. -/
def pD0wwall1e11 : List ℕ := []
/-- Part 12 of `wwall1_0`: the triples of the nodes of live tetrahedron 12 in the region. -/
def pD0wwall1e12 : List ℕ := []
/-- Part 13 of `wwall1_0`: the triples of the nodes of live tetrahedron 13 in the region. -/
def pD0wwall1e13 : List ℕ := []
/-- Part 14 of `wwall1_0`: the triples of the nodes of live tetrahedron 14 in the region. -/
def pD0wwall1e14 : List ℕ := []
/-- Part 15 of `wwall1_0`: the triples of the nodes of live tetrahedron 15 in the region. -/
def pD0wwall1e15 : List ℕ := [
  2]
/-- Part 16 of `wwall1_0`: the triples of the nodes of live tetrahedron 16 in the region. -/
def pD0wwall1e16 : List ℕ := [
  201, 102, 2]
/-- Part 17 of `wwall1_0`: the triples of the nodes of live tetrahedron 17 in the region. -/
def pD0wwall1e17 : List ℕ := [
  20000]
/-- Part 18 of `wwall1_0`: the triples of the nodes of live tetrahedron 18 in the region. -/
def pD0wwall1e18 : List ℕ := [
  20000, 20001, 10002]
/-- Part 19 of `wwall1_0`: the triples of the nodes of live tetrahedron 19 in the region. -/
def pD0wwall1e19 : List ℕ := [
  20000]
/-- Part 20 of `wwall1_0`: the triples of the nodes of live tetrahedron 20 in the region. -/
def pD0wwall1e20 : List ℕ := [
  20000, 20001, 10002]
/-- Part 21 of `wwall1_0`: the triples of the nodes of live tetrahedron 21 in the region. -/
def pD0wwall1e21 : List ℕ := [
  20000]
set_option maxHeartbeats 0 in
theorem pD0wwall1p0 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 0 pD0wwall1e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p1 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 1 pD0wwall1e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p2 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 2 pD0wwall1e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p3 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 3 pD0wwall1e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p4 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 4 pD0wwall1e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p5 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 5 pD0wwall1e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p6 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 6 pD0wwall1e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p7 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 7 pD0wwall1e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p8 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 8 pD0wwall1e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p9 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 9 pD0wwall1e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p10 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 10 pD0wwall1e10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p11 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 11 pD0wwall1e11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p12 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 12 pD0wwall1e12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p13 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 13 pD0wwall1e13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p14 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 14 pD0wwall1e14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p15 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 15 pD0wwall1e15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p16 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 16 pD0wwall1e16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p17 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 17 pD0wwall1e17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p18 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 18 pD0wwall1e18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p19 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 19 pD0wwall1e19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p20 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 20 pD0wwall1e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pD0wwall1p21 : partOK dodA dodBody [(gmd, 2), (gm0, 0)] 0 21 pD0wwall1e21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wwall1_0 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 0 = 1 :=
  wregion_of_parts dodA dodBody [(gmd, 2), (gm0, 0)] 0 1 [pD0wwall1e0, pD0wwall1e1, pD0wwall1e2, pD0wwall1e3, pD0wwall1e4, pD0wwall1e5, pD0wwall1e6, pD0wwall1e7, pD0wwall1e8, pD0wwall1e9, pD0wwall1e10, pD0wwall1e11, pD0wwall1e12, pD0wwall1e13, pD0wwall1e14, pD0wwall1e15, pD0wwall1e16, pD0wwall1e17, pD0wwall1e18, pD0wwall1e19, pD0wwall1e20, pD0wwall1e21] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pD0wwall1p0
    | 1, _ => pD0wwall1p1
    | 2, _ => pD0wwall1p2
    | 3, _ => pD0wwall1p3
    | 4, _ => pD0wwall1p4
    | 5, _ => pD0wwall1p5
    | 6, _ => pD0wwall1p6
    | 7, _ => pD0wwall1p7
    | 8, _ => pD0wwall1p8
    | 9, _ => pD0wwall1p9
    | 10, _ => pD0wwall1p10
    | 11, _ => pD0wwall1p11
    | 12, _ => pD0wwall1p12
    | 13, _ => pD0wwall1p13
    | 14, _ => pD0wwall1p14
    | 15, _ => pD0wwall1p15
    | 16, _ => pD0wwall1p16
    | 17, _ => pD0wwall1p17
    | 18, _ => pD0wwall1p18
    | 19, _ => pD0wwall1p19
    | 20, _ => pD0wwall1p20
    | 21, _ => pD0wwall1p21
    | _ + 22, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 0: 162 distinct angles. -/
theorem whole_dod_0 : aw dodecahedron 0 = 162 := by
  rw [dod_whole_regions, wcone_0, wwall0_0, wwall1_0]

end HeptaGnomon
