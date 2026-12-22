module

public import HeptaGnomon.WTerms.I0

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 1: the nine sign classes of
`(p · im0, p · im1)`, each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
39 + 39 + 1 + 39 + 39 + 1 + 1 + 1 + 0 = 160. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wico_1_00`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r00e0 : List ℕ := [
  202, 203, 104, 200, 10400, 400, 401, 302, 202, 202, 102, 201]
/-- Part 1 of `wico_1_00`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r00e1 : List ℕ := [
  200, 10400, 400, 401, 302, 201]
/-- Part 2 of `wico_1_00`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r00e2 : List ℕ := [
  20002, 20102, 20003, 10202, 10004, 20200, 20300, 20201, 10400, 10202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202, 10002, 20002, 20001,
  10200, 20100, 20200]
/-- Part 3 of `wico_1_00`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r00e3 : List ℕ := [
  20102, 10202, 202, 203, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20202,
  202, 102, 201, 20001, 10200, 20100, 20200]
/-- Part 4 of `wico_1_00`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r00e4 : List ℕ := [
  20002, 20102, 20003, 10202, 202, 203, 10004, 104, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 20000, 40000, 40100, 40001, 30200, 20200,
  20201, 30002, 20102, 20002, 20202, 202, 102, 201, 10002, 20002, 20001, 10200, 20100, 20200]
/-- Part 5 of `wico_1_00`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r00e5 : List ℕ := [
  20002, 20102, 20003, 10202, 10004, 20200, 20300, 20201, 10202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202, 10002, 20002, 20001, 10200,
  20100, 20200]
/-- Part 6 of `wico_1_00`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r00e6 : List ℕ := [
  20200, 20300, 20201, 10400, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20001, 10200, 20100, 20200]
/-- Part 7 of `wico_1_00`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r00e7 : List ℕ := [
  20002, 20102, 20003, 10004, 20000, 40000, 40100, 40001, 30200, 30002, 20102, 20002, 10002, 20002, 20001, 20100]
set_option maxHeartbeats 0 in
theorem pI1r00p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 0 pI1r00e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 1 pI1r00e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 2 pI1r00e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 3 pI1r00e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 4 pI1r00e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 5 pI1r00e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 6 pI1r00e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r00p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 7 pI1r00e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 1 = 39 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 39 [pI1r00e0, pI1r00e1, pI1r00e2, pI1r00e3, pI1r00e4, pI1r00e5, pI1r00e6, pI1r00e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r00p0
    | 1, _ => pI1r00p1
    | 2, _ => pI1r00p2
    | 3, _ => pI1r00p3
    | 4, _ => pI1r00p4
    | 5, _ => pI1r00p5
    | 6, _ => pI1r00p6
    | 7, _ => pI1r00p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_01`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r01e0 : List ℕ := [
  20002, 20102, 20003, 10202, 10004, 20200, 20300, 20201, 10202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202, 10002, 20002, 20001, 10200,
  20100, 20200]
/-- Part 1 of `wico_1_01`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r01e1 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 203, 10004, 104, 4, 20200, 20300, 20201, 10202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202,
  102, 10002, 20002, 20001, 10200, 20100, 20200]
/-- Part 2 of `wico_1_01`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r01e2 : List ℕ := [
  20200, 20300, 20201, 10400, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20001, 10200, 20100, 20200]
/-- Part 3 of `wico_1_01`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r01e3 : List ℕ := [
  20200, 20300, 20201, 10400, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20001, 10200, 20100, 20200]
/-- Part 4 of `wico_1_01`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r01e4 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 202, 203, 10004, 104, 4, 20200, 20300, 20201, 10400, 401, 10202, 302, 202, 20000, 40000, 40100, 40001, 30200, 20200,
  20201, 30002, 20102, 20002, 20202, 202, 102, 201, 10002, 20002, 20001, 10200, 20100, 20200]
/-- Part 5 of `wico_1_01`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r01e5 : List ℕ := [
  2, 20003, 10004, 104, 4, 10002]
/-- Part 6 of `wico_1_01`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r01e6 : List ℕ := [
  202, 203, 104, 200, 10400, 400, 401, 302, 202, 202, 102, 201]
/-- Part 7 of `wico_1_01`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r01e7 : List ℕ := [
  20102, 10202, 202, 203, 104, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 40100, 30200, 20200, 20201, 20102, 20202, 202, 102, 201,
  10200, 20100, 20200]
set_option maxHeartbeats 0 in
theorem pI1r01p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 0 pI1r01e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 1 pI1r01e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 2 pI1r01e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 3 pI1r01e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 4 pI1r01e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 5 pI1r01e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 6 pI1r01e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r01p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 7 pI1r01e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 1 = 39 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 39 [pI1r01e0, pI1r01e1, pI1r01e2, pI1r01e3, pI1r01e4, pI1r01e5, pI1r01e6, pI1r01e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r01p0
    | 1, _ => pI1r01p1
    | 2, _ => pI1r01p2
    | 3, _ => pI1r01p3
    | 4, _ => pI1r01p4
    | 5, _ => pI1r01p5
    | 6, _ => pI1r01p6
    | 7, _ => pI1r01p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_02`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r02e0 : List ℕ := []
/-- Part 1 of `wico_1_02`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r02e1 : List ℕ := [
  202, 202, 202]
/-- Part 2 of `wico_1_02`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r02e2 : List ℕ := []
/-- Part 3 of `wico_1_02`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r02e3 : List ℕ := []
/-- Part 4 of `wico_1_02`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r02e4 : List ℕ := [
  20002, 20002, 20002]
/-- Part 5 of `wico_1_02`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r02e5 : List ℕ := []
/-- Part 6 of `wico_1_02`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r02e6 : List ℕ := []
/-- Part 7 of `wico_1_02`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r02e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI1r02p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 0 pI1r02e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 1 pI1r02e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 2 pI1r02e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 3 pI1r02e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 4 pI1r02e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 5 pI1r02e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 6 pI1r02e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r02p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 7 pI1r02e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 1 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 1 [pI1r02e0, pI1r02e1, pI1r02e2, pI1r02e3, pI1r02e4, pI1r02e5, pI1r02e6, pI1r02e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r02p0
    | 1, _ => pI1r02p1
    | 2, _ => pI1r02p2
    | 3, _ => pI1r02p3
    | 4, _ => pI1r02p4
    | 5, _ => pI1r02p5
    | 6, _ => pI1r02p6
    | 7, _ => pI1r02p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_10`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r10e0 : List ℕ := [
  200, 20200, 20300, 10400, 400, 401, 40100, 30200, 20200, 10200, 20100, 20200]
/-- Part 1 of `wico_1_10`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r10e1 : List ℕ := [
  20102, 10202, 202, 203, 104, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 40100, 30200, 20200, 20201, 20102, 20202, 202, 102, 201,
  10200, 20100, 20200]
/-- Part 2 of `wico_1_10`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r10e2 : List ℕ := [
  2, 20003, 10202, 202, 203, 10004, 104, 4, 401, 10202, 302, 202, 202, 102, 201, 10002]
/-- Part 3 of `wico_1_10`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r10e3 : List ℕ := [
  10202, 202, 203, 104, 200, 20300, 10400, 400, 401, 10202, 302, 202, 202, 102, 201, 10200]
/-- Part 4 of `wico_1_10`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r10e4 : List ℕ := [
  20000, 40000, 40100, 40001, 30002, 20001]
/-- Part 5 of `wico_1_10`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r10e5 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 202, 203, 10004, 104, 4, 20200, 20300, 20201, 10400, 401, 10202, 302, 202, 20000, 40000, 40100, 40001, 30200, 20200,
  20201, 30002, 20102, 20002, 20202, 202, 102, 201, 10002, 20002, 20001, 10200, 20100, 20200]
/-- Part 6 of `wico_1_10`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r10e6 : List ℕ := [
  20102, 10202, 202, 203, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20202,
  202, 102, 201, 20001, 10200, 20100, 20200]
/-- Part 7 of `wico_1_10`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r10e7 : List ℕ := [
  20002, 20102, 20003, 10202, 10004, 20200, 20300, 20201, 10202, 20000, 40000, 40100, 40001, 30200, 20200, 20201, 30002, 20102, 20002, 20202, 10002, 20002, 20001, 10200,
  20100, 20200]
set_option maxHeartbeats 0 in
theorem pI1r10p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 0 pI1r10e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 1 pI1r10e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 2 pI1r10e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 3 pI1r10e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 4 pI1r10e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 5 pI1r10e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 6 pI1r10e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r10p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 7 pI1r10e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 1 = 39 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 39 [pI1r10e0, pI1r10e1, pI1r10e2, pI1r10e3, pI1r10e4, pI1r10e5, pI1r10e6, pI1r10e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r10p0
    | 1, _ => pI1r10p1
    | 2, _ => pI1r10p2
    | 3, _ => pI1r10p3
    | 4, _ => pI1r10p4
    | 5, _ => pI1r10p5
    | 6, _ => pI1r10p6
    | 7, _ => pI1r10p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_11`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r11e0 : List ℕ := [
  2, 20003, 10202, 202, 203, 10004, 104, 4, 401, 10202, 302, 202, 202, 102, 201, 10002]
/-- Part 1 of `wico_1_11`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r11e1 : List ℕ := [
  2, 20003, 10202, 202, 203, 10004, 104, 4, 401, 10202, 302, 202, 202, 102, 201, 10002]
/-- Part 2 of `wico_1_11`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r11e2 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 202, 203, 10004, 104, 4, 20201, 10202, 302, 202, 40001, 20201, 30002, 20102, 20002, 20202, 202, 102, 201, 10002,
  20002, 20001]
/-- Part 3 of `wico_1_11`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r11e3 : List ℕ := [
  2, 20102, 20003, 10202, 202, 203, 10004, 104, 4, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 30200, 20200, 20201, 20102, 20202,
  202, 102, 201, 10002, 10200, 20100, 20200]
/-- Part 4 of `wico_1_11`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r11e4 : List ℕ := [
  2, 20003, 10004, 104, 4, 10002]
/-- Part 5 of `wico_1_11`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r11e5 : List ℕ := [
  2, 20002, 20102, 20003, 10202, 202, 203, 10004, 104, 4, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 40100, 40001, 30200, 20200,
  20201, 30002, 20102, 20002, 20202, 202, 102, 201, 10002, 20002, 20001, 10200, 20100, 20200]
/-- Part 6 of `wico_1_11`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r11e6 : List ℕ := [
  20102, 10202, 202, 203, 104, 200, 20200, 20300, 20201, 10400, 400, 401, 10202, 302, 202, 40100, 30200, 20200, 20201, 20102, 20202, 202, 102, 201,
  10200, 20100, 20200]
/-- Part 7 of `wico_1_11`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r11e7 : List ℕ := [
  202, 203, 104, 200, 10400, 400, 401, 302, 202, 202, 102, 201]
set_option maxHeartbeats 0 in
theorem pI1r11p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 0 pI1r11e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 1 pI1r11e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 2 pI1r11e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 3 pI1r11e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 4 pI1r11e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 5 pI1r11e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 6 pI1r11e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r11p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 7 pI1r11e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 1 = 39 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 39 [pI1r11e0, pI1r11e1, pI1r11e2, pI1r11e3, pI1r11e4, pI1r11e5, pI1r11e6, pI1r11e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r11p0
    | 1, _ => pI1r11p1
    | 2, _ => pI1r11p2
    | 3, _ => pI1r11p3
    | 4, _ => pI1r11p4
    | 5, _ => pI1r11p5
    | 6, _ => pI1r11p6
    | 7, _ => pI1r11p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_12`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r12e0 : List ℕ := []
/-- Part 1 of `wico_1_12`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r12e1 : List ℕ := []
/-- Part 2 of `wico_1_12`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r12e2 : List ℕ := []
/-- Part 3 of `wico_1_12`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r12e3 : List ℕ := []
/-- Part 4 of `wico_1_12`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r12e4 : List ℕ := [
  20002, 20002, 20002]
/-- Part 5 of `wico_1_12`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r12e5 : List ℕ := [
  20002, 20002, 20002]
/-- Part 6 of `wico_1_12`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r12e6 : List ℕ := []
/-- Part 7 of `wico_1_12`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r12e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI1r12p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 0 pI1r12e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 1 pI1r12e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 2 pI1r12e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 3 pI1r12e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 4 pI1r12e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 5 pI1r12e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 6 pI1r12e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r12p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 7 pI1r12e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 1 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 1 [pI1r12e0, pI1r12e1, pI1r12e2, pI1r12e3, pI1r12e4, pI1r12e5, pI1r12e6, pI1r12e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r12p0
    | 1, _ => pI1r12p1
    | 2, _ => pI1r12p2
    | 3, _ => pI1r12p3
    | 4, _ => pI1r12p4
    | 5, _ => pI1r12p5
    | 6, _ => pI1r12p6
    | 7, _ => pI1r12p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_20`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r20e0 : List ℕ := []
/-- Part 1 of `wico_1_20`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r20e1 : List ℕ := [
  2, 202, 203, 104, 4, 401, 302, 202, 202, 102, 201]
/-- Part 2 of `wico_1_20`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r20e2 : List ℕ := [
  2, 4]
/-- Part 3 of `wico_1_20`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r20e3 : List ℕ := []
/-- Part 4 of `wico_1_20`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r20e4 : List ℕ := [
  2, 20002, 20003, 10004, 4, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 5 of `wico_1_20`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r20e5 : List ℕ := []
/-- Part 6 of `wico_1_20`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r20e6 : List ℕ := [
  20002, 20102, 200, 400, 20102, 20002, 20202, 20002]
/-- Part 7 of `wico_1_20`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r20e7 : List ℕ := [
  20200, 20201, 20200, 20201, 20202, 20200]
/-- Part 8 of `wico_1_20`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI1r20e8 : List ℕ := [
  200, 400]
/-- Part 9 of `wico_1_20`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI1r20e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI1r20p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 0 pI1r20e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 1 pI1r20e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 2 pI1r20e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 3 pI1r20e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 4 pI1r20e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 5 pI1r20e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 6 pI1r20e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 7 pI1r20e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 8 pI1r20e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r20p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 9 pI1r20e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 1 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 1 [pI1r20e0, pI1r20e1, pI1r20e2, pI1r20e3, pI1r20e4, pI1r20e5, pI1r20e6, pI1r20e7, pI1r20e8, pI1r20e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r20p0
    | 1, _ => pI1r20p1
    | 2, _ => pI1r20p2
    | 3, _ => pI1r20p3
    | 4, _ => pI1r20p4
    | 5, _ => pI1r20p5
    | 6, _ => pI1r20p6
    | 7, _ => pI1r20p7
    | 8, _ => pI1r20p8
    | 9, _ => pI1r20p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_21`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r21e0 : List ℕ := []
/-- Part 1 of `wico_1_21`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r21e1 : List ℕ := [
  20002, 20102, 20102, 20002, 20202, 20002]
/-- Part 2 of `wico_1_21`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r21e2 : List ℕ := [
  20002, 20102, 200, 400, 20102, 20002, 20202, 20002]
/-- Part 3 of `wico_1_21`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r21e3 : List ℕ := [
  200, 400]
/-- Part 4 of `wico_1_21`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r21e4 : List ℕ := []
/-- Part 5 of `wico_1_21`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r21e5 : List ℕ := []
/-- Part 6 of `wico_1_21`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r21e6 : List ℕ := [
  20000, 40000]
/-- Part 7 of `wico_1_21`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r21e7 : List ℕ := [
  20002, 20003, 10004, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 8 of `wico_1_21`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI1r21e8 : List ℕ := [
  20002, 20003, 10004, 20000, 40000, 40001, 30002, 20002, 10002, 20002, 20001]
/-- Part 9 of `wico_1_21`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI1r21e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI1r21p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 0 pI1r21e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 1 pI1r21e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 2 pI1r21e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 3 pI1r21e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 4 pI1r21e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 5 pI1r21e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 6 pI1r21e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 7 pI1r21e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 8 pI1r21e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r21p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 9 pI1r21e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 1 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 1 [pI1r21e0, pI1r21e1, pI1r21e2, pI1r21e3, pI1r21e4, pI1r21e5, pI1r21e6, pI1r21e7, pI1r21e8, pI1r21e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r21p0
    | 1, _ => pI1r21p1
    | 2, _ => pI1r21p2
    | 3, _ => pI1r21p3
    | 4, _ => pI1r21p4
    | 5, _ => pI1r21p5
    | 6, _ => pI1r21p6
    | 7, _ => pI1r21p7
    | 8, _ => pI1r21p8
    | 9, _ => pI1r21p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_1_22`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI1r22e0 : List ℕ := [
  2, 4]
/-- Part 1 of `wico_1_22`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI1r22e1 : List ℕ := [
  200, 400]
/-- Part 2 of `wico_1_22`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI1r22e2 : List ℕ := [
  200, 400]
/-- Part 3 of `wico_1_22`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI1r22e3 : List ℕ := [
  20000, 40000]
/-- Part 4 of `wico_1_22`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI1r22e4 : List ℕ := [
  20000, 40000]
/-- Part 5 of `wico_1_22`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI1r22e5 : List ℕ := [
  2, 4]
/-- Part 6 of `wico_1_22`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI1r22e6 : List ℕ := [
  2, 4]
/-- Part 7 of `wico_1_22`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI1r22e7 : List ℕ := [
  2, 4]
/-- Part 8 of `wico_1_22`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI1r22e8 : List ℕ := [
  2, 4]
/-- Part 9 of `wico_1_22`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI1r22e9 : List ℕ := [
  2, 4]
set_option maxHeartbeats 0 in
theorem pI1r22p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 0 pI1r22e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 1 pI1r22e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 2 pI1r22e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 3 pI1r22e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 4 pI1r22e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 5 pI1r22e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 6 pI1r22e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 7 pI1r22e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 8 pI1r22e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI1r22p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 9 pI1r22e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_1_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 1 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 0 [pI1r22e0, pI1r22e1, pI1r22e2, pI1r22e3, pI1r22e4, pI1r22e5, pI1r22e6, pI1r22e7, pI1r22e8, pI1r22e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI1r22p0
    | 1, _ => pI1r22p1
    | 2, _ => pI1r22p2
    | 3, _ => pI1r22p3
    | 4, _ => pI1r22p4
    | 5, _ => pI1r22p5
    | 6, _ => pI1r22p6
    | 7, _ => pI1r22p7
    | 8, _ => pI1r22p8
    | 9, _ => pI1r22p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 1: 160 distinct angles. -/
theorem whole_ico_1 : aw icosahedron 1 = 160 := by
  rw [ico_whole_regions, wico_1_00, wico_1_01, wico_1_02, wico_1_10, wico_1_11, wico_1_12, wico_1_20, wico_1_21, wico_1_22]

end HeptaGnomon
