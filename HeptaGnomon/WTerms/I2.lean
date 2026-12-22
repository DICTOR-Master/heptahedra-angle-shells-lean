module

public import HeptaGnomon.WTerms.I1

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 2: the nine sign classes of
`(p · im0, p · im1)`, each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
94 + 94 + 1 + 94 + 94 + 1 + 1 + 1 + 0 = 380. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wico_2_00`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r00e0 : List ℕ := [
  204, 205, 106, 202, 10402, 402, 403, 304, 204, 400, 10600, 600, 601, 10402, 502, 402, 204, 104, 203, 402, 302, 401, 10400]
/-- Part 1 of `wico_2_00`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r00e1 : List ℕ := [
  402, 403, 400, 10600, 600, 601, 502, 402, 402, 302, 401, 10400]
/-- Part 2 of `wico_2_00`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r00e2 : List ℕ := [
  20004, 20104, 20005, 10204, 10006, 20202, 20302, 20203, 10402, 10204, 20400, 20500, 20401, 10600, 10402, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104,
  20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 10004, 20004,
  20003, 10202, 20102, 20202, 20402, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 3 of `wico_2_00`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r00e3 : List ℕ := [
  20104, 10204, 204, 205, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502, 402,
  40002, 40102, 40003, 30202, 20202, 20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201,
  50002, 40102, 40002, 20204, 204, 203, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002,
  40002, 40001, 30200, 40100, 40200]
/-- Part 4 of `wico_2_00`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r00e4 : List ℕ := [
  20004, 20104, 20005, 10204, 204, 205, 10006, 106, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600,
  601, 10402, 502, 402, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202,
  40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 402, 302, 401,
  10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 5 of `wico_2_00`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r00e5 : List ℕ := [
  20004, 20104, 20005, 10204, 10006, 20202, 20302, 20203, 10204, 20400, 20500, 20401, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200,
  40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 10004, 20004, 20003, 10202, 20102,
  20202, 20402, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 6 of `wico_2_00`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r00e6 : List ℕ := [
  20400, 20500, 20401, 10600, 40002, 40102, 40003, 30202, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002,
  40102, 40002, 20201, 10400, 20300, 20400, 40202, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 7 of `wico_2_00`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r00e7 : List ℕ := [
  20004, 20104, 20005, 10006, 20002, 40002, 40102, 40003, 30202, 30004, 20104, 20004, 40200, 40300, 40201, 30202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002,
  40102, 40002, 10004, 20004, 20003, 20102, 40202, 20102, 30002, 40002, 40001, 30200, 40100, 40200]
set_option maxHeartbeats 0 in
theorem pI2r00p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 0 pI2r00e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 1 pI2r00e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 2 pI2r00e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 3 pI2r00e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 4 pI2r00e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 5 pI2r00e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 6 pI2r00e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r00p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 7 pI2r00e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 2 = 94 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 94 [pI2r00e0, pI2r00e1, pI2r00e2, pI2r00e3, pI2r00e4, pI2r00e5, pI2r00e6, pI2r00e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r00p0
    | 1, _ => pI2r00p1
    | 2, _ => pI2r00p2
    | 3, _ => pI2r00p3
    | 4, _ => pI2r00p4
    | 5, _ => pI2r00p5
    | 6, _ => pI2r00p6
    | 7, _ => pI2r00p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_01`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r01e0 : List ℕ := [
  20004, 20104, 20005, 10204, 10006, 20202, 20302, 20203, 10204, 20400, 20500, 20401, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200,
  40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 10004, 20004, 20003, 10202, 20102,
  20202, 20402, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 1 of `wico_2_01`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r01e1 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 20202, 20302, 20203, 10402, 10204, 304, 204, 20400, 20500, 20401, 10402, 20002, 40002, 40102,
  40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201,
  50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30002,
  40002, 40001, 30200, 40100, 40200]
/-- Part 2 of `wico_2_01`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r01e2 : List ℕ := [
  20400, 20500, 20401, 10600, 40002, 40102, 40003, 30202, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002,
  40102, 40002, 20201, 10400, 20300, 20400, 40202, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 3 of `wico_2_01`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r01e3 : List ℕ := [
  20400, 20500, 20401, 10600, 40002, 40102, 40003, 30202, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002,
  40102, 40002, 20201, 10400, 20300, 20400, 40202, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 4 of `wico_2_01`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r01e4 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 20400, 20500, 20401, 10600,
  601, 10402, 502, 402, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202,
  40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 402, 302, 401,
  10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 5 of `wico_2_01`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r01e5 : List ℕ := [
  4, 20004, 20005, 10006, 106, 6, 30004, 20004, 104, 10004, 20004, 20003]
/-- Part 6 of `wico_2_01`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r01e6 : List ℕ := [
  204, 205, 106, 202, 10402, 402, 403, 304, 204, 400, 10600, 600, 601, 10402, 502, 402, 204, 104, 203, 402, 302, 401, 10400]
/-- Part 7 of `wico_2_01`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r01e7 : List ℕ := [
  20104, 10204, 204, 205, 106, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502,
  402, 40102, 30202, 20202, 20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 60100, 50200, 40200, 40201, 40102, 20204, 204, 104,
  203, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30200, 40100, 40200]
set_option maxHeartbeats 0 in
theorem pI2r01p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 0 pI2r01e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 1 pI2r01e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 2 pI2r01e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 3 pI2r01e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 4 pI2r01e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 5 pI2r01e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 6 pI2r01e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r01p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 7 pI2r01e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 2 = 94 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 94 [pI2r01e0, pI2r01e1, pI2r01e2, pI2r01e3, pI2r01e4, pI2r01e5, pI2r01e6, pI2r01e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r01p0
    | 1, _ => pI2r01p1
    | 2, _ => pI2r01p2
    | 3, _ => pI2r01p3
    | 4, _ => pI2r01p4
    | 5, _ => pI2r01p5
    | 6, _ => pI2r01p6
    | 7, _ => pI2r01p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_02`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r02e0 : List ℕ := []
/-- Part 1 of `wico_2_02`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r02e1 : List ℕ := [
  202]
/-- Part 2 of `wico_2_02`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r02e2 : List ℕ := []
/-- Part 3 of `wico_2_02`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r02e3 : List ℕ := []
/-- Part 4 of `wico_2_02`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r02e4 : List ℕ := [
  20002]
/-- Part 5 of `wico_2_02`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r02e5 : List ℕ := []
/-- Part 6 of `wico_2_02`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r02e6 : List ℕ := []
/-- Part 7 of `wico_2_02`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r02e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI2r02p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 0 pI2r02e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 1 pI2r02e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 2 pI2r02e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 3 pI2r02e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 4 pI2r02e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 5 pI2r02e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 6 pI2r02e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r02p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 7 pI2r02e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 2 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 1 [pI2r02e0, pI2r02e1, pI2r02e2, pI2r02e3, pI2r02e4, pI2r02e5, pI2r02e6, pI2r02e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r02p0
    | 1, _ => pI2r02p1
    | 2, _ => pI2r02p2
    | 3, _ => pI2r02p3
    | 4, _ => pI2r02p4
    | 5, _ => pI2r02p5
    | 6, _ => pI2r02p6
    | 7, _ => pI2r02p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_10`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r10e0 : List ℕ := [
  400, 20400, 20500, 20401, 10600, 600, 601, 20200, 40200, 40300, 30400, 20400, 20401, 60100, 50200, 40200, 401, 10400, 20300, 20400, 30200, 40100, 40200]
/-- Part 1 of `wico_2_10`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r10e1 : List ℕ := [
  20104, 10204, 204, 205, 106, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502,
  402, 40102, 30202, 20202, 20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 60100, 50200, 40200, 40201, 40102, 20204, 204, 104,
  203, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30200, 40100, 40200]
/-- Part 2 of `wico_2_10`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r10e2 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20203, 10402, 402, 403, 10204, 304, 204, 601, 10402, 502, 402, 20203, 30004,
  20104, 20004, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 402, 302, 401, 10202]
/-- Part 3 of `wico_2_10`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r10e3 : List ℕ := [
  10204, 204, 205, 106, 202, 20302, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502, 402, 30400, 20400,
  20401, 20302, 204, 104, 203, 10202, 20402, 402, 302, 401, 10202, 10400, 20300, 20400]
/-- Part 4 of `wico_2_10`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r10e4 : List ℕ := [
  40002, 40003, 40000, 60000, 60100, 60001, 50002, 40002, 30002, 40002, 40001, 40100]
/-- Part 5 of `wico_2_10`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r10e5 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 20400, 20500, 20401, 10600,
  601, 10402, 502, 402, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202,
  40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 402, 302, 401,
  10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 6 of `wico_2_10`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r10e6 : List ℕ := [
  20104, 10204, 204, 205, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502, 402,
  40002, 40102, 40003, 30202, 20202, 20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201,
  50002, 40102, 40002, 20204, 204, 203, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002,
  40002, 40001, 30200, 40100, 40200]
/-- Part 7 of `wico_2_10`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r10e7 : List ℕ := [
  20004, 20104, 20005, 10204, 10006, 20202, 20302, 20203, 10204, 20400, 20500, 20401, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200,
  40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 40000, 60000, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 10004, 20004, 20003, 10202, 20102,
  20202, 20402, 10202, 20202, 20201, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
set_option maxHeartbeats 0 in
theorem pI2r10p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 0 pI2r10e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 1 pI2r10e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 2 pI2r10e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 3 pI2r10e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 4 pI2r10e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 5 pI2r10e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 6 pI2r10e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r10p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 7 pI2r10e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 2 = 94 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 94 [pI2r10e0, pI2r10e1, pI2r10e2, pI2r10e3, pI2r10e4, pI2r10e5, pI2r10e6, pI2r10e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r10p0
    | 1, _ => pI2r10p1
    | 2, _ => pI2r10p2
    | 3, _ => pI2r10p3
    | 4, _ => pI2r10p4
    | 5, _ => pI2r10p5
    | 6, _ => pI2r10p6
    | 7, _ => pI2r10p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_11`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r11e0 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20203, 10402, 402, 403, 10204, 304, 204, 601, 10402, 502, 402, 20203, 30004,
  20104, 20004, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 402, 302, 401, 10202]
/-- Part 1 of `wico_2_11`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r11e1 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20203, 10402, 402, 403, 10204, 304, 204, 601, 10402, 502, 402, 20203, 30004,
  20104, 20004, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 402, 302, 401, 10202]
/-- Part 2 of `wico_2_11`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r11e2 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 10402, 502, 402, 20002,
  40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 40201, 30202, 20302, 20202, 60001, 40201, 50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004,
  20003, 10202, 20102, 20202, 20402, 402, 302, 10202, 20202, 20201, 40202, 20202, 20102, 20201, 30002, 40002, 40001]
/-- Part 3 of `wico_2_11`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r11e3 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401,
  10600, 600, 601, 10402, 502, 402, 40102, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 50200,
  40200, 40201, 40102, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202,
  20202, 20102, 20201, 30200, 40200]
/-- Part 4 of `wico_2_11`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r11e4 : List ℕ := [
  4, 20004, 20005, 10006, 106, 6, 30004, 20004, 104, 10004, 20004, 20003]
/-- Part 5 of `wico_2_11`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r11e5 : List ℕ := [
  4, 20004, 20104, 20005, 10204, 204, 205, 10006, 106, 6, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401,
  10600, 600, 601, 10402, 502, 402, 20002, 40002, 40102, 40003, 30202, 20202, 20203, 30004, 20104, 20004, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202,
  20302, 20202, 60100, 60001, 50200, 40200, 40201, 50002, 40102, 40002, 20204, 204, 104, 203, 10004, 20004, 20003, 10202, 20102, 20202, 20402, 402, 302, 401,
  10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30002, 40002, 40001, 30200, 40100, 40200]
/-- Part 6 of `wico_2_11`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r11e6 : List ℕ := [
  20104, 10204, 204, 205, 106, 202, 20202, 20302, 20203, 10402, 402, 403, 10204, 304, 204, 400, 20400, 20500, 20401, 10600, 600, 601, 10402, 502,
  402, 40102, 30202, 20202, 20203, 20104, 20200, 40200, 40300, 40201, 30400, 20400, 20401, 30202, 20302, 20202, 60100, 50200, 40200, 40201, 40102, 20204, 204, 104,
  203, 10202, 20102, 20202, 20402, 402, 302, 401, 10202, 20202, 20201, 10400, 20300, 20400, 40202, 20202, 20102, 20201, 30200, 40100, 40200]
/-- Part 7 of `wico_2_11`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r11e7 : List ℕ := [
  204, 205, 106, 202, 10402, 402, 403, 304, 204, 400, 10600, 600, 601, 10402, 502, 402, 204, 104, 203, 402, 302, 401, 10400]
set_option maxHeartbeats 0 in
theorem pI2r11p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 0 pI2r11e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 1 pI2r11e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 2 pI2r11e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 3 pI2r11e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 4 pI2r11e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 5 pI2r11e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 6 pI2r11e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r11p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 7 pI2r11e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 2 = 94 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 94 [pI2r11e0, pI2r11e1, pI2r11e2, pI2r11e3, pI2r11e4, pI2r11e5, pI2r11e6, pI2r11e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r11p0
    | 1, _ => pI2r11p1
    | 2, _ => pI2r11p2
    | 3, _ => pI2r11p3
    | 4, _ => pI2r11p4
    | 5, _ => pI2r11p5
    | 6, _ => pI2r11p6
    | 7, _ => pI2r11p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_12`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r12e0 : List ℕ := []
/-- Part 1 of `wico_2_12`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r12e1 : List ℕ := []
/-- Part 2 of `wico_2_12`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r12e2 : List ℕ := []
/-- Part 3 of `wico_2_12`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r12e3 : List ℕ := []
/-- Part 4 of `wico_2_12`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r12e4 : List ℕ := [
  20002]
/-- Part 5 of `wico_2_12`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r12e5 : List ℕ := [
  20002]
/-- Part 6 of `wico_2_12`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r12e6 : List ℕ := []
/-- Part 7 of `wico_2_12`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r12e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI2r12p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 0 pI2r12e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 1 pI2r12e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 2 pI2r12e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 3 pI2r12e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 4 pI2r12e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 5 pI2r12e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 6 pI2r12e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r12p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 7 pI2r12e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 2 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 1 [pI2r12e0, pI2r12e1, pI2r12e2, pI2r12e3, pI2r12e4, pI2r12e5, pI2r12e6, pI2r12e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r12p0
    | 1, _ => pI2r12p1
    | 2, _ => pI2r12p2
    | 3, _ => pI2r12p3
    | 4, _ => pI2r12p4
    | 5, _ => pI2r12p5
    | 6, _ => pI2r12p6
    | 7, _ => pI2r12p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_20`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r20e0 : List ℕ := []
/-- Part 1 of `wico_2_20`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r20e1 : List ℕ := [
  4, 204, 205, 106, 6, 202, 402, 403, 304, 204, 601, 502, 402, 204, 104, 203, 402, 302, 401]
/-- Part 2 of `wico_2_20`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r20e2 : List ℕ := [
  4, 6]
/-- Part 3 of `wico_2_20`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r20e3 : List ℕ := []
/-- Part 4 of `wico_2_20`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r20e4 : List ℕ := [
  4, 20004, 20005, 10006, 6, 20002, 40002, 40003, 30004, 20004, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 5 of `wico_2_20`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r20e5 : List ℕ := []
/-- Part 6 of `wico_2_20`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r20e6 : List ℕ := [
  20202, 20302, 400, 600, 20002, 20202, 20302, 20202, 20102, 20202, 20402, 20202, 20202, 20102]
/-- Part 7 of `wico_2_20`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r20e7 : List ℕ := [
  20202, 20203, 20202, 20203, 20200, 20202, 20204, 20202, 20202, 20201, 20202, 20201]
/-- Part 8 of `wico_2_20`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI2r20e8 : List ℕ := [
  400, 600]
/-- Part 9 of `wico_2_20`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI2r20e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI2r20p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 0 pI2r20e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 1 pI2r20e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 2 pI2r20e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 3 pI2r20e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 4 pI2r20e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 5 pI2r20e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 6 pI2r20e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 7 pI2r20e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 8 pI2r20e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r20p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 9 pI2r20e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 2 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 1 [pI2r20e0, pI2r20e1, pI2r20e2, pI2r20e3, pI2r20e4, pI2r20e5, pI2r20e6, pI2r20e7, pI2r20e8, pI2r20e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r20p0
    | 1, _ => pI2r20p1
    | 2, _ => pI2r20p2
    | 3, _ => pI2r20p3
    | 4, _ => pI2r20p4
    | 5, _ => pI2r20p5
    | 6, _ => pI2r20p6
    | 7, _ => pI2r20p7
    | 8, _ => pI2r20p8
    | 9, _ => pI2r20p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_21`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r21e0 : List ℕ := []
/-- Part 1 of `wico_2_21`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r21e1 : List ℕ := [
  20202, 20302, 20002, 20202, 20302, 20202, 20102, 20202, 20402, 20202, 20202, 20102]
/-- Part 2 of `wico_2_21`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r21e2 : List ℕ := [
  20202, 20302, 400, 600, 20002, 20202, 20302, 20202, 20102, 20202, 20402, 20202, 20202, 20102]
/-- Part 3 of `wico_2_21`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r21e3 : List ℕ := [
  400, 600]
/-- Part 4 of `wico_2_21`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r21e4 : List ℕ := []
/-- Part 5 of `wico_2_21`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r21e5 : List ℕ := []
/-- Part 6 of `wico_2_21`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r21e6 : List ℕ := [
  40000, 60000]
/-- Part 7 of `wico_2_21`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r21e7 : List ℕ := [
  20004, 20005, 10006, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 8 of `wico_2_21`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI2r21e8 : List ℕ := [
  20004, 20005, 10006, 20002, 40002, 40003, 30004, 20004, 40000, 60000, 60001, 50002, 40002, 10004, 20004, 20003, 30002, 40002, 40001]
/-- Part 9 of `wico_2_21`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI2r21e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI2r21p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 0 pI2r21e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 1 pI2r21e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 2 pI2r21e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 3 pI2r21e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 4 pI2r21e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 5 pI2r21e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 6 pI2r21e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 7 pI2r21e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 8 pI2r21e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r21p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 9 pI2r21e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 2 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 1 [pI2r21e0, pI2r21e1, pI2r21e2, pI2r21e3, pI2r21e4, pI2r21e5, pI2r21e6, pI2r21e7, pI2r21e8, pI2r21e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r21p0
    | 1, _ => pI2r21p1
    | 2, _ => pI2r21p2
    | 3, _ => pI2r21p3
    | 4, _ => pI2r21p4
    | 5, _ => pI2r21p5
    | 6, _ => pI2r21p6
    | 7, _ => pI2r21p7
    | 8, _ => pI2r21p8
    | 9, _ => pI2r21p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_2_22`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI2r22e0 : List ℕ := [
  4, 6]
/-- Part 1 of `wico_2_22`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI2r22e1 : List ℕ := [
  400, 600]
/-- Part 2 of `wico_2_22`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI2r22e2 : List ℕ := [
  400, 600]
/-- Part 3 of `wico_2_22`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI2r22e3 : List ℕ := [
  40000, 60000]
/-- Part 4 of `wico_2_22`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI2r22e4 : List ℕ := [
  40000, 60000]
/-- Part 5 of `wico_2_22`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI2r22e5 : List ℕ := [
  4, 6]
/-- Part 6 of `wico_2_22`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI2r22e6 : List ℕ := [
  4, 6]
/-- Part 7 of `wico_2_22`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI2r22e7 : List ℕ := [
  4, 6]
/-- Part 8 of `wico_2_22`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI2r22e8 : List ℕ := [
  4, 6]
/-- Part 9 of `wico_2_22`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI2r22e9 : List ℕ := [
  4, 6]
set_option maxHeartbeats 0 in
theorem pI2r22p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 0 pI2r22e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 1 pI2r22e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 2 pI2r22e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 3 pI2r22e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 4 pI2r22e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 5 pI2r22e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 6 pI2r22e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 7 pI2r22e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 8 pI2r22e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI2r22p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 9 pI2r22e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_2_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 2 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 0 [pI2r22e0, pI2r22e1, pI2r22e2, pI2r22e3, pI2r22e4, pI2r22e5, pI2r22e6, pI2r22e7, pI2r22e8, pI2r22e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI2r22p0
    | 1, _ => pI2r22p1
    | 2, _ => pI2r22p2
    | 3, _ => pI2r22p3
    | 4, _ => pI2r22p4
    | 5, _ => pI2r22p5
    | 6, _ => pI2r22p6
    | 7, _ => pI2r22p7
    | 8, _ => pI2r22p8
    | 9, _ => pI2r22p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 2: 380 distinct angles. -/
theorem whole_ico_2 : aw icosahedron 2 = 380 := by
  rw [ico_whole_regions, wico_2_00, wico_2_01, wico_2_02, wico_2_10, wico_2_11, wico_2_12, wico_2_20, wico_2_21, wico_2_22]

end HeptaGnomon
