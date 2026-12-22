module

public import HeptaGnomon.Parts

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 0: the nine sign classes of
`(p · im0, p · im1)`, each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
12 + 12 + 0 + 12 + 12 + 0 + 1 + 1 + 0 = 50. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wico_0_00`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r00e0 : List ℕ := [
  200, 201, 102]
/-- Part 1 of `wico_0_00`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r00e1 : List ℕ := [
  200, 201]
/-- Part 2 of `wico_0_00`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r00e2 : List ℕ := [
  20000, 20100, 20001, 10200, 10002]
/-- Part 3 of `wico_0_00`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r00e3 : List ℕ := [
  20000, 20100, 20001, 10200, 200, 201, 102]
/-- Part 4 of `wico_0_00`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r00e4 : List ℕ := [
  20000, 20100, 20001, 10200, 200, 201, 10002, 102]
/-- Part 5 of `wico_0_00`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r00e5 : List ℕ := [
  20000, 20100, 20001, 10200, 10002]
/-- Part 6 of `wico_0_00`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r00e6 : List ℕ := [
  20000, 20100, 20001, 10200]
/-- Part 7 of `wico_0_00`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r00e7 : List ℕ := [
  20000, 20100, 20001, 10002]
set_option maxHeartbeats 0 in
theorem pI0r00p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 0 pI0r00e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 1 pI0r00e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 2 pI0r00e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 3 pI0r00e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 4 pI0r00e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 5 pI0r00e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 6 pI0r00e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r00p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 7 pI0r00e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 0 = 12 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 12 [pI0r00e0, pI0r00e1, pI0r00e2, pI0r00e3, pI0r00e4, pI0r00e5, pI0r00e6, pI0r00e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r00p0
    | 1, _ => pI0r00p1
    | 2, _ => pI0r00p2
    | 3, _ => pI0r00p3
    | 4, _ => pI0r00p4
    | 5, _ => pI0r00p5
    | 6, _ => pI0r00p6
    | 7, _ => pI0r00p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_01`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r01e0 : List ℕ := [
  20000, 20100, 20001, 10200, 10002]
/-- Part 1 of `wico_0_01`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r01e1 : List ℕ := [
  20000, 20100, 20001, 10200, 10002, 102, 2]
/-- Part 2 of `wico_0_01`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r01e2 : List ℕ := [
  20000, 20100, 20001, 10200]
/-- Part 3 of `wico_0_01`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r01e3 : List ℕ := [
  20000, 20100, 20001, 10200]
/-- Part 4 of `wico_0_01`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r01e4 : List ℕ := [
  20000, 20100, 20001, 10200, 201, 10002, 102, 2]
/-- Part 5 of `wico_0_01`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r01e5 : List ℕ := [
  10002, 2]
/-- Part 6 of `wico_0_01`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r01e6 : List ℕ := [
  200, 201, 102]
/-- Part 7 of `wico_0_01`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r01e7 : List ℕ := [
  20100, 10200, 200, 201, 102]
set_option maxHeartbeats 0 in
theorem pI0r01p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 0 pI0r01e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 1 pI0r01e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 2 pI0r01e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 3 pI0r01e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 4 pI0r01e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 5 pI0r01e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 6 pI0r01e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r01p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 7 pI0r01e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 0 = 12 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 12 [pI0r01e0, pI0r01e1, pI0r01e2, pI0r01e3, pI0r01e4, pI0r01e5, pI0r01e6, pI0r01e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r01p0
    | 1, _ => pI0r01p1
    | 2, _ => pI0r01p2
    | 3, _ => pI0r01p3
    | 4, _ => pI0r01p4
    | 5, _ => pI0r01p5
    | 6, _ => pI0r01p6
    | 7, _ => pI0r01p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_02`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r02e0 : List ℕ := []
/-- Part 1 of `wico_0_02`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r02e1 : List ℕ := []
/-- Part 2 of `wico_0_02`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r02e2 : List ℕ := []
/-- Part 3 of `wico_0_02`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r02e3 : List ℕ := []
/-- Part 4 of `wico_0_02`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r02e4 : List ℕ := []
/-- Part 5 of `wico_0_02`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r02e5 : List ℕ := []
/-- Part 6 of `wico_0_02`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r02e6 : List ℕ := []
/-- Part 7 of `wico_0_02`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r02e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI0r02p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 0 pI0r02e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 1 pI0r02e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 2 pI0r02e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 3 pI0r02e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 4 pI0r02e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 5 pI0r02e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 6 pI0r02e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r02p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 7 pI0r02e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 0 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 0 [pI0r02e0, pI0r02e1, pI0r02e2, pI0r02e3, pI0r02e4, pI0r02e5, pI0r02e6, pI0r02e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r02p0
    | 1, _ => pI0r02p1
    | 2, _ => pI0r02p2
    | 3, _ => pI0r02p3
    | 4, _ => pI0r02p4
    | 5, _ => pI0r02p5
    | 6, _ => pI0r02p6
    | 7, _ => pI0r02p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_10`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r10e0 : List ℕ := [
  20100, 10200, 200]
/-- Part 1 of `wico_0_10`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r10e1 : List ℕ := [
  20100, 10200, 200, 201, 102]
/-- Part 2 of `wico_0_10`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r10e2 : List ℕ := [
  201, 10002, 102, 2]
/-- Part 3 of `wico_0_10`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r10e3 : List ℕ := [
  10200, 200, 201, 102]
/-- Part 4 of `wico_0_10`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r10e4 : List ℕ := [
  20000, 20001]
/-- Part 5 of `wico_0_10`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r10e5 : List ℕ := [
  20000, 20100, 20001, 10200, 201, 10002, 102, 2]
/-- Part 6 of `wico_0_10`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r10e6 : List ℕ := [
  20000, 20100, 20001, 10200, 200, 201, 102]
/-- Part 7 of `wico_0_10`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r10e7 : List ℕ := [
  20000, 20100, 20001, 10200, 10002]
set_option maxHeartbeats 0 in
theorem pI0r10p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 0 pI0r10e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 1 pI0r10e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 2 pI0r10e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 3 pI0r10e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 4 pI0r10e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 5 pI0r10e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 6 pI0r10e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r10p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 7 pI0r10e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 0 = 12 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 12 [pI0r10e0, pI0r10e1, pI0r10e2, pI0r10e3, pI0r10e4, pI0r10e5, pI0r10e6, pI0r10e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r10p0
    | 1, _ => pI0r10p1
    | 2, _ => pI0r10p2
    | 3, _ => pI0r10p3
    | 4, _ => pI0r10p4
    | 5, _ => pI0r10p5
    | 6, _ => pI0r10p6
    | 7, _ => pI0r10p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_11`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r11e0 : List ℕ := [
  201, 10002, 102, 2]
/-- Part 1 of `wico_0_11`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r11e1 : List ℕ := [
  201, 10002, 102, 2]
/-- Part 2 of `wico_0_11`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r11e2 : List ℕ := [
  20001, 201, 10002, 102, 2]
/-- Part 3 of `wico_0_11`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r11e3 : List ℕ := [
  20100, 10200, 200, 201, 10002, 102, 2]
/-- Part 4 of `wico_0_11`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r11e4 : List ℕ := [
  10002, 2]
/-- Part 5 of `wico_0_11`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r11e5 : List ℕ := [
  20100, 20001, 10200, 200, 201, 10002, 102, 2]
/-- Part 6 of `wico_0_11`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r11e6 : List ℕ := [
  20100, 10200, 200, 201, 102]
/-- Part 7 of `wico_0_11`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r11e7 : List ℕ := [
  200, 201, 102]
set_option maxHeartbeats 0 in
theorem pI0r11p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 0 pI0r11e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 1 pI0r11e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 2 pI0r11e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 3 pI0r11e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 4 pI0r11e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 5 pI0r11e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 6 pI0r11e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r11p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 7 pI0r11e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 0 = 12 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 12 [pI0r11e0, pI0r11e1, pI0r11e2, pI0r11e3, pI0r11e4, pI0r11e5, pI0r11e6, pI0r11e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r11p0
    | 1, _ => pI0r11p1
    | 2, _ => pI0r11p2
    | 3, _ => pI0r11p3
    | 4, _ => pI0r11p4
    | 5, _ => pI0r11p5
    | 6, _ => pI0r11p6
    | 7, _ => pI0r11p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_12`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r12e0 : List ℕ := []
/-- Part 1 of `wico_0_12`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r12e1 : List ℕ := []
/-- Part 2 of `wico_0_12`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r12e2 : List ℕ := []
/-- Part 3 of `wico_0_12`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r12e3 : List ℕ := []
/-- Part 4 of `wico_0_12`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r12e4 : List ℕ := []
/-- Part 5 of `wico_0_12`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r12e5 : List ℕ := []
/-- Part 6 of `wico_0_12`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r12e6 : List ℕ := []
/-- Part 7 of `wico_0_12`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r12e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI0r12p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 0 pI0r12e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 1 pI0r12e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 2 pI0r12e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 3 pI0r12e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 4 pI0r12e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 5 pI0r12e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 6 pI0r12e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r12p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 7 pI0r12e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 0 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 0 [pI0r12e0, pI0r12e1, pI0r12e2, pI0r12e3, pI0r12e4, pI0r12e5, pI0r12e6, pI0r12e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r12p0
    | 1, _ => pI0r12p1
    | 2, _ => pI0r12p2
    | 3, _ => pI0r12p3
    | 4, _ => pI0r12p4
    | 5, _ => pI0r12p5
    | 6, _ => pI0r12p6
    | 7, _ => pI0r12p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_20`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r20e0 : List ℕ := []
/-- Part 1 of `wico_0_20`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r20e1 : List ℕ := [
  201, 102, 2]
/-- Part 2 of `wico_0_20`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r20e2 : List ℕ := [
  2]
/-- Part 3 of `wico_0_20`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r20e3 : List ℕ := []
/-- Part 4 of `wico_0_20`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r20e4 : List ℕ := [
  20001, 10002, 2]
/-- Part 5 of `wico_0_20`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r20e5 : List ℕ := []
/-- Part 6 of `wico_0_20`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r20e6 : List ℕ := [
  200]
/-- Part 7 of `wico_0_20`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r20e7 : List ℕ := []
/-- Part 8 of `wico_0_20`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI0r20e8 : List ℕ := [
  200]
/-- Part 9 of `wico_0_20`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI0r20e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI0r20p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 0 pI0r20e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 1 pI0r20e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 2 pI0r20e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 3 pI0r20e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 4 pI0r20e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 5 pI0r20e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 6 pI0r20e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 7 pI0r20e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 8 pI0r20e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r20p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 9 pI0r20e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 0 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 1 [pI0r20e0, pI0r20e1, pI0r20e2, pI0r20e3, pI0r20e4, pI0r20e5, pI0r20e6, pI0r20e7, pI0r20e8, pI0r20e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r20p0
    | 1, _ => pI0r20p1
    | 2, _ => pI0r20p2
    | 3, _ => pI0r20p3
    | 4, _ => pI0r20p4
    | 5, _ => pI0r20p5
    | 6, _ => pI0r20p6
    | 7, _ => pI0r20p7
    | 8, _ => pI0r20p8
    | 9, _ => pI0r20p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_21`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r21e0 : List ℕ := []
/-- Part 1 of `wico_0_21`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r21e1 : List ℕ := []
/-- Part 2 of `wico_0_21`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r21e2 : List ℕ := [
  200]
/-- Part 3 of `wico_0_21`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r21e3 : List ℕ := [
  200]
/-- Part 4 of `wico_0_21`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r21e4 : List ℕ := []
/-- Part 5 of `wico_0_21`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r21e5 : List ℕ := []
/-- Part 6 of `wico_0_21`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r21e6 : List ℕ := [
  20000]
/-- Part 7 of `wico_0_21`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r21e7 : List ℕ := [
  20000, 20001, 10002]
/-- Part 8 of `wico_0_21`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI0r21e8 : List ℕ := [
  20000, 20001, 10002]
/-- Part 9 of `wico_0_21`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI0r21e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI0r21p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 0 pI0r21e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 1 pI0r21e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 2 pI0r21e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 3 pI0r21e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 4 pI0r21e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 5 pI0r21e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 6 pI0r21e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 7 pI0r21e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 8 pI0r21e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r21p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 9 pI0r21e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 0 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 1 [pI0r21e0, pI0r21e1, pI0r21e2, pI0r21e3, pI0r21e4, pI0r21e5, pI0r21e6, pI0r21e7, pI0r21e8, pI0r21e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r21p0
    | 1, _ => pI0r21p1
    | 2, _ => pI0r21p2
    | 3, _ => pI0r21p3
    | 4, _ => pI0r21p4
    | 5, _ => pI0r21p5
    | 6, _ => pI0r21p6
    | 7, _ => pI0r21p7
    | 8, _ => pI0r21p8
    | 9, _ => pI0r21p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_0_22`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI0r22e0 : List ℕ := [
  0, 2]
/-- Part 1 of `wico_0_22`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI0r22e1 : List ℕ := [
  0, 200]
/-- Part 2 of `wico_0_22`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI0r22e2 : List ℕ := [
  0, 200]
/-- Part 3 of `wico_0_22`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI0r22e3 : List ℕ := [
  0, 20000]
/-- Part 4 of `wico_0_22`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI0r22e4 : List ℕ := [
  0, 20000]
/-- Part 5 of `wico_0_22`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI0r22e5 : List ℕ := [
  0, 2]
/-- Part 6 of `wico_0_22`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI0r22e6 : List ℕ := [
  0, 2]
/-- Part 7 of `wico_0_22`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI0r22e7 : List ℕ := [
  0, 2]
/-- Part 8 of `wico_0_22`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI0r22e8 : List ℕ := [
  0, 2]
/-- Part 9 of `wico_0_22`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI0r22e9 : List ℕ := [
  0, 2]
set_option maxHeartbeats 0 in
theorem pI0r22p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 0 pI0r22e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 1 pI0r22e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 2 pI0r22e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 3 pI0r22e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 4 pI0r22e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 5 pI0r22e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 6 pI0r22e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 7 pI0r22e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 8 pI0r22e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI0r22p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 9 pI0r22e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_0_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 0 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 0 [pI0r22e0, pI0r22e1, pI0r22e2, pI0r22e3, pI0r22e4, pI0r22e5, pI0r22e6, pI0r22e7, pI0r22e8, pI0r22e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI0r22p0
    | 1, _ => pI0r22p1
    | 2, _ => pI0r22p2
    | 3, _ => pI0r22p3
    | 4, _ => pI0r22p4
    | 5, _ => pI0r22p5
    | 6, _ => pI0r22p6
    | 7, _ => pI0r22p7
    | 8, _ => pI0r22p8
    | 9, _ => pI0r22p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 0: 50 distinct angles. -/
theorem whole_ico_0 : aw icosahedron 0 = 50 := by
  rw [ico_whole_regions, wico_0_00, wico_0_01, wico_0_02, wico_0_10, wico_0_11, wico_0_12, wico_0_20, wico_0_21, wico_0_22]

end HeptaGnomon
