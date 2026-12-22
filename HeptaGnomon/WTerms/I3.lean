module

public import HeptaGnomon.WTerms.I2

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 3: the nine sign classes of
`(p · im0, p · im1)`, each checked in parts, one live tetrahedron at a time (`wregion_of_parts`), and the term
169 + 169 + 1 + 169 + 169 + 1 + 1 + 1 + 0 = 680. -/

namespace HeptaGnomon

open HeptaAngles

set_option Elab.async false

/-- Part 0 of `wico_3_00`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r00e0 : List ℕ := [
  206, 207, 108, 204, 10404, 404, 405, 306, 206, 402, 10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602,
  702, 602, 20600, 20601, 206, 106, 205, 404, 304, 403, 10402, 20602, 602, 502, 601, 10402, 10600, 20600]
/-- Part 1 of `wico_3_00`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r00e1 : List ℕ := [
  402, 10602, 602, 603, 504, 600, 20600, 20700, 10800, 800, 801, 10602, 702, 602, 20600, 403, 602, 502, 601, 10600, 20600]
/-- Part 2 of `wico_3_00`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r00e2 : List ℕ := [
  20006, 20106, 20007, 10206, 10008, 20204, 20304, 20205, 10404, 10206, 20402, 20502, 20403, 10602, 10404, 20600, 20700, 20601, 10800, 10602, 20004, 40004, 40104, 40005,
  30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402,
  20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000,
  80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 10402,
  20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300,
  40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 3 of `wico_3_00`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r00e3 : List ℕ := [
  10206, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601,
  10800, 800, 801, 10602, 702, 602, 40104, 30204, 20204, 20205, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401,
  30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302,
  40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402,
  20302, 20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401,
  30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 4 of `wico_3_00`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r00e4 : List ℕ := [
  20006, 20106, 20007, 10206, 206, 207, 10008, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 602,
  603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006,
  20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003,
  50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002,
  60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 602,
  502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 5 of `wico_3_00`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r00e5 : List ℕ := [
  20006, 20106, 20007, 10206, 10008, 20204, 20304, 20205, 10206, 20402, 20502, 20403, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202,
  40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 10006,
  20006, 20005, 10204, 20104, 20204, 20404, 10204, 20204, 20203, 20302, 20402, 20402, 20401, 20500, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202,
  40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 6 of `wico_3_00`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r00e6 : List ℕ := [
  20600, 20700, 20601, 10800, 40202, 40302, 40203, 30402, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20401, 10600, 20500, 20600,
  40003, 30202, 40102, 40202, 40402, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 7 of `wico_3_00`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r00e7 : List ℕ := [
  20006, 20106, 20007, 10008, 20004, 40004, 40104, 40005, 30204, 30006, 20106, 20006, 40202, 40302, 40203, 30204, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40104, 40004, 40200, 60200, 60300, 60201, 50400, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 10006, 20006, 20005, 20104,
  40204, 20104, 30004, 40004, 40003, 30202, 40102, 40202, 30202, 40202, 40201, 40300, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
set_option maxHeartbeats 0 in
theorem pI3r00p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 0 pI3r00e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 1 pI3r00e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 2 pI3r00e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 3 pI3r00e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 4 pI3r00e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 5 pI3r00e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 6 pI3r00e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r00p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 7 pI3r00e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 3 = 169 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 169 [pI3r00e0, pI3r00e1, pI3r00e2, pI3r00e3, pI3r00e4, pI3r00e5, pI3r00e6, pI3r00e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r00p0
    | 1, _ => pI3r00p1
    | 2, _ => pI3r00p2
    | 3, _ => pI3r00p3
    | 4, _ => pI3r00p4
    | 5, _ => pI3r00p5
    | 6, _ => pI3r00p6
    | 7, _ => pI3r00p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_01`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r01e0 : List ℕ := [
  20006, 20106, 20007, 10206, 10008, 20204, 20304, 20205, 10206, 20402, 20502, 20403, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202,
  40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 10006,
  20006, 20005, 10204, 20104, 20204, 20404, 10204, 20204, 20203, 20302, 20402, 20402, 20401, 20500, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202,
  40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 1 of `wico_3_01`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r01e1 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 405, 10206, 306, 206, 20402, 20502, 20403, 10404, 20601,
  20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401,
  30600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302,
  40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 304, 10204,
  20204, 20203, 10402, 20302, 20402, 20602, 10402, 20402, 20401, 20500, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401,
  30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 2 of `wico_3_01`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r01e2 : List ℕ := [
  20600, 20700, 20601, 10800, 40202, 40302, 40203, 30402, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20401, 10600, 20500, 20600,
  40003, 30202, 40102, 40202, 40402, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 3 of `wico_3_01`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r01e3 : List ℕ := [
  20600, 20700, 20601, 10800, 40202, 40302, 40203, 30402, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20401, 10600, 20500, 20600,
  40003, 30202, 40102, 40202, 40402, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 4 of `wico_3_01`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r01e4 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403,
  10602, 602, 603, 10404, 504, 404, 20600, 20700, 20601, 10800, 801, 10602, 702, 602, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006,
  20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003,
  50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002,
  60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 602,
  502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 5 of `wico_3_01`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r01e5 : List ℕ := [
  6, 20006, 20106, 20007, 206, 207, 10008, 108, 8, 206, 20004, 40005, 30006, 20106, 20006, 206, 106, 10006, 20006, 20005, 30004]
/-- Part 6 of `wico_3_01`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r01e6 : List ℕ := [
  206, 207, 108, 204, 10404, 404, 405, 306, 206, 402, 10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602,
  702, 602, 20600, 20601, 206, 106, 205, 404, 304, 403, 10402, 20602, 602, 502, 601, 10402, 10600, 20600]
/-- Part 7 of `wico_3_01`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r01e7 : List ℕ := [
  20106, 10206, 206, 207, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504,
  404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 40104, 30204, 20204, 20205, 20106, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204,
  20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 60102, 50202, 40202, 40203, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401,
  50202, 40302, 40202, 80100, 70200, 60200, 60201, 60102, 20206, 206, 106, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302,
  20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50200, 60100, 60200]
set_option maxHeartbeats 0 in
theorem pI3r01p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 0 pI3r01e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 1 pI3r01e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 2 pI3r01e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 3 pI3r01e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 4 pI3r01e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 5 pI3r01e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 6 pI3r01e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r01p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 7 pI3r01e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 3 = 169 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 169 [pI3r01e0, pI3r01e1, pI3r01e2, pI3r01e3, pI3r01e4, pI3r01e5, pI3r01e6, pI3r01e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r01p0
    | 1, _ => pI3r01p1
    | 2, _ => pI3r01p2
    | 3, _ => pI3r01p3
    | 4, _ => pI3r01p4
    | 5, _ => pI3r01p5
    | 6, _ => pI3r01p6
    | 7, _ => pI3r01p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_02`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r02e0 : List ℕ := []
/-- Part 1 of `wico_3_02`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r02e1 : List ℕ := [
  404, 404, 404]
/-- Part 2 of `wico_3_02`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r02e2 : List ℕ := []
/-- Part 3 of `wico_3_02`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r02e3 : List ℕ := []
/-- Part 4 of `wico_3_02`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r02e4 : List ℕ := [
  40004, 40004, 40004]
/-- Part 5 of `wico_3_02`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r02e5 : List ℕ := []
/-- Part 6 of `wico_3_02`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r02e6 : List ℕ := []
/-- Part 7 of `wico_3_02`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r02e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI3r02p0 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 0 pI3r02e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p1 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 1 pI3r02e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p2 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 2 pI3r02e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p3 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 3 pI3r02e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p4 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 4 pI3r02e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p5 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 5 pI3r02e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p6 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 6 pI3r02e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r02p7 : partOK icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 7 pI3r02e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 3 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 1 [pI3r02e0, pI3r02e1, pI3r02e2, pI3r02e3, pI3r02e4, pI3r02e5, pI3r02e6, pI3r02e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r02p0
    | 1, _ => pI3r02p1
    | 2, _ => pI3r02p2
    | 3, _ => pI3r02p3
    | 4, _ => pI3r02p4
    | 5, _ => pI3r02p5
    | 6, _ => pI3r02p6
    | 7, _ => pI3r02p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_10`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r10e0 : List ℕ := [
  10602, 602, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 40200, 60200, 60300, 50400, 40400,
  40401, 80100, 70200, 60200, 20602, 602, 601, 20401, 10600, 20500, 20600, 20401, 30400, 40300, 40400, 50200, 60100, 60200]
/-- Part 1 of `wico_3_10`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r10e1 : List ℕ := [
  20106, 10206, 206, 207, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504,
  404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 40104, 30204, 20204, 20205, 20106, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204,
  20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 60102, 50202, 40202, 40203, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401,
  50202, 40302, 40202, 80100, 70200, 60200, 60201, 60102, 20206, 206, 106, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302,
  20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50200, 60100, 60200]
/-- Part 2 of `wico_3_10`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r10e2 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20403, 10602, 602,
  603, 10404, 504, 404, 801, 10602, 702, 602, 20004, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20403, 30204, 20304, 20204, 20206, 206, 106, 205,
  10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 602, 502, 601, 10402, 20204, 20104, 20203, 30004]
/-- Part 3 of `wico_3_10`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r10e3 : List ℕ := [
  10206, 206, 207, 108, 204, 20304, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504, 404, 600, 20600,
  20700, 20601, 10800, 800, 801, 10602, 702, 602, 30402, 20402, 20403, 20304, 20400, 40500, 30600, 20600, 20601, 30402, 20502, 20402, 206, 106, 205, 10204,
  20404, 404, 304, 403, 10204, 10402, 20302, 20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 20402, 20302, 20401, 30400]
/-- Part 4 of `wico_3_10`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r10e4 : List ℕ := [
  40002, 60002, 60102, 60003, 50004, 60200, 60000, 80000, 80100, 80001, 70200, 60200, 70002, 60102, 60002, 40003, 50002, 60002, 60001, 60100, 60200]
/-- Part 5 of `wico_3_10`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r10e5 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403,
  10602, 602, 603, 10404, 504, 404, 20600, 20700, 20601, 10800, 801, 10602, 702, 602, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006,
  20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003,
  50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002,
  60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 602,
  502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 6 of `wico_3_10`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r10e6 : List ℕ := [
  10206, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601,
  10800, 800, 801, 10602, 702, 602, 40104, 30204, 20204, 20205, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401,
  30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302,
  40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402,
  20302, 20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401,
  30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 7 of `wico_3_10`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r10e7 : List ℕ := [
  20006, 20106, 20007, 10206, 10008, 20204, 20304, 20205, 10206, 20402, 20502, 20403, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202,
  40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004,
  40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60000, 80000, 80100, 80001, 70200, 60200, 60201, 70002, 60102, 60002, 20206, 10006,
  20006, 20005, 10204, 20104, 20204, 20404, 10204, 20204, 20203, 20302, 20402, 20402, 20401, 20500, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202,
  40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
set_option maxHeartbeats 0 in
theorem pI3r10p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 0 pI3r10e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 1 pI3r10e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 2 pI3r10e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 3 pI3r10e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 4 pI3r10e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 5 pI3r10e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 6 pI3r10e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r10p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 7 pI3r10e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 3 = 169 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 169 [pI3r10e0, pI3r10e1, pI3r10e2, pI3r10e3, pI3r10e4, pI3r10e5, pI3r10e6, pI3r10e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r10p0
    | 1, _ => pI3r10p1
    | 2, _ => pI3r10p2
    | 3, _ => pI3r10p3
    | 4, _ => pI3r10p4
    | 5, _ => pI3r10p5
    | 6, _ => pI3r10p6
    | 7, _ => pI3r10p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_11`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r11e0 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20403, 10602, 602,
  603, 10404, 504, 404, 801, 10602, 702, 602, 20004, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20403, 30204, 20304, 20204, 20206, 206, 106, 205,
  10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 602, 502, 601, 10402, 20204, 20104, 20203, 30004]
/-- Part 1 of `wico_3_11`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r11e1 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20403, 10602, 602,
  603, 10404, 504, 404, 801, 10602, 702, 602, 20004, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20403, 30204, 20304, 20204, 20206, 206, 106, 205,
  10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 602, 502, 601, 10402, 20204, 20104, 20203, 30004]
/-- Part 2 of `wico_3_11`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r11e2 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403,
  603, 10404, 504, 404, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006, 20106, 20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204,
  30402, 20502, 20402, 40002, 60002, 60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 60201, 50202, 40302, 40202, 80001, 60201, 70002, 60102, 60002, 20206, 206,
  106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 502, 10402, 20402, 40204, 20204, 20104,
  20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 30202, 40202, 40201, 60202, 40202, 40102, 40201, 50002, 60002, 60001]
/-- Part 3 of `wico_3_11`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r11e3 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403,
  10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 20004, 40104, 40005, 30204, 20204, 20205, 30006, 20106,
  20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 50202, 40202, 40203,
  40104, 40200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 60201, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304,
  403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 30202, 40102,
  40202, 40402, 20402, 20302, 20401, 30202, 40202, 40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50200]
/-- Part 4 of `wico_3_11`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r11e4 : List ℕ := [
  6, 20006, 20106, 20007, 206, 207, 10008, 108, 8, 206, 20004, 40005, 30006, 20106, 20006, 206, 106, 10006, 20006, 20005, 30004]
/-- Part 5 of `wico_3_11`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r11e5 : List ℕ := [
  6, 20006, 20106, 20007, 10206, 206, 207, 10008, 108, 8, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403,
  10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 20004, 40004, 40104, 40005, 30204, 20204, 20205, 30006,
  20106, 20006, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204, 20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 40002, 60002,
  60102, 60003, 50202, 40202, 40203, 50004, 40104, 40004, 40200, 60200, 60300, 60201, 50400, 40400, 40401, 50202, 40302, 40202, 80100, 80001, 70200, 60200, 60201, 70002,
  60102, 60002, 20206, 206, 106, 205, 10006, 20006, 20005, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302, 20402, 20602, 602,
  502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30004, 40004, 40003, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50002, 60002, 60001, 50200, 60100, 60200]
/-- Part 6 of `wico_3_11`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r11e6 : List ℕ := [
  20106, 10206, 206, 207, 108, 204, 20204, 20304, 20205, 10404, 404, 405, 10206, 306, 206, 402, 20402, 20502, 20403, 10602, 602, 603, 10404, 504,
  404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602, 702, 602, 40104, 30204, 20204, 20205, 20106, 20202, 40202, 40302, 40203, 30402, 20402, 20403, 30204,
  20304, 20204, 20400, 40400, 40500, 40401, 30600, 20600, 20601, 30402, 20502, 20402, 60102, 50202, 40202, 40203, 40104, 40200, 60200, 60300, 60201, 50400, 40400, 40401,
  50202, 40302, 40202, 80100, 70200, 60200, 60201, 60102, 20206, 206, 106, 205, 10204, 20104, 20204, 20404, 404, 304, 403, 10204, 20204, 20203, 10402, 20302,
  20402, 20602, 602, 502, 601, 10402, 20402, 20401, 10600, 20500, 20600, 40204, 20204, 20104, 20203, 30202, 40102, 40202, 40402, 20402, 20302, 20401, 30202, 40202,
  40201, 30400, 40300, 40400, 60202, 40202, 40102, 40201, 50200, 60100, 60200]
/-- Part 7 of `wico_3_11`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r11e7 : List ℕ := [
  206, 207, 108, 204, 10404, 404, 405, 306, 206, 402, 10602, 602, 603, 10404, 504, 404, 600, 20600, 20700, 20601, 10800, 800, 801, 10602,
  702, 602, 20600, 20601, 206, 106, 205, 404, 304, 403, 10402, 20602, 602, 502, 601, 10402, 10600, 20600]
set_option maxHeartbeats 0 in
theorem pI3r11p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 0 pI3r11e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 1 pI3r11e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 2 pI3r11e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 3 pI3r11e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 4 pI3r11e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 5 pI3r11e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 6 pI3r11e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r11p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 7 pI3r11e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 3 = 169 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 169 [pI3r11e0, pI3r11e1, pI3r11e2, pI3r11e3, pI3r11e4, pI3r11e5, pI3r11e6, pI3r11e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r11p0
    | 1, _ => pI3r11p1
    | 2, _ => pI3r11p2
    | 3, _ => pI3r11p3
    | 4, _ => pI3r11p4
    | 5, _ => pI3r11p5
    | 6, _ => pI3r11p6
    | 7, _ => pI3r11p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_12`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r12e0 : List ℕ := []
/-- Part 1 of `wico_3_12`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r12e1 : List ℕ := []
/-- Part 2 of `wico_3_12`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r12e2 : List ℕ := []
/-- Part 3 of `wico_3_12`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r12e3 : List ℕ := []
/-- Part 4 of `wico_3_12`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r12e4 : List ℕ := [
  40004, 40004, 40004]
/-- Part 5 of `wico_3_12`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r12e5 : List ℕ := [
  40004, 40004, 40004]
/-- Part 6 of `wico_3_12`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r12e6 : List ℕ := []
/-- Part 7 of `wico_3_12`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r12e7 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI3r12p0 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 0 pI3r12e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p1 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 1 pI3r12e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p2 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 2 pI3r12e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p3 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 3 pI3r12e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p4 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 4 pI3r12e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p5 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 5 pI3r12e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p6 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 6 pI3r12e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r12p7 : partOK icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 7 pI3r12e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 3 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 1 [pI3r12e0, pI3r12e1, pI3r12e2, pI3r12e3, pI3r12e4, pI3r12e5, pI3r12e6, pI3r12e7] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r12p0
    | 1, _ => pI3r12p1
    | 2, _ => pI3r12p2
    | 3, _ => pI3r12p3
    | 4, _ => pI3r12p4
    | 5, _ => pI3r12p5
    | 6, _ => pI3r12p6
    | 7, _ => pI3r12p7
    | _ + 8, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_20`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r20e0 : List ℕ := []
/-- Part 1 of `wico_3_20`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r20e1 : List ℕ := [
  6, 206, 207, 108, 8, 204, 404, 405, 306, 206, 402, 602, 603, 504, 404, 801, 702, 602, 206, 106, 205, 404, 304, 403,
  602, 502, 601]
/-- Part 2 of `wico_3_20`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r20e2 : List ℕ := [
  6, 8]
/-- Part 3 of `wico_3_20`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r20e3 : List ℕ := []
/-- Part 4 of `wico_3_20`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r20e4 : List ℕ := [
  6, 20006, 20007, 10008, 8, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 80001, 70002, 60002, 10006, 20006, 20005, 30004, 40004, 40003,
  50002, 60002, 60001]
/-- Part 5 of `wico_3_20`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r20e5 : List ℕ := []
/-- Part 6 of `wico_3_20`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r20e6 : List ℕ := [
  20402, 20502, 600, 800, 40004, 40104, 20202, 20402, 20502, 20402, 40104, 40004, 20302, 20402, 20602, 20402, 40204, 40004, 20402, 20302]
/-- Part 7 of `wico_3_20`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r20e7 : List ℕ := [
  20204, 20205, 20204, 20205, 20202, 20204, 40400, 40401, 40400, 40401, 20206, 20204, 20204, 20203, 20204, 20203, 40402, 40400]
/-- Part 8 of `wico_3_20`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI3r20e8 : List ℕ := [
  600, 800]
/-- Part 9 of `wico_3_20`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI3r20e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI3r20p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 0 pI3r20e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 1 pI3r20e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 2 pI3r20e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 3 pI3r20e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 4 pI3r20e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 5 pI3r20e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 6 pI3r20e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 7 pI3r20e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 8 pI3r20e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r20p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 9 pI3r20e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 3 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 1 [pI3r20e0, pI3r20e1, pI3r20e2, pI3r20e3, pI3r20e4, pI3r20e5, pI3r20e6, pI3r20e7, pI3r20e8, pI3r20e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r20p0
    | 1, _ => pI3r20p1
    | 2, _ => pI3r20p2
    | 3, _ => pI3r20p3
    | 4, _ => pI3r20p4
    | 5, _ => pI3r20p5
    | 6, _ => pI3r20p6
    | 7, _ => pI3r20p7
    | 8, _ => pI3r20p8
    | 9, _ => pI3r20p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_21`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r21e0 : List ℕ := []
/-- Part 1 of `wico_3_21`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r21e1 : List ℕ := [
  20402, 20502, 40004, 40104, 20202, 20402, 20502, 20402, 40104, 40004, 20302, 20402, 20602, 20402, 40204, 40004, 20402, 20302]
/-- Part 2 of `wico_3_21`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r21e2 : List ℕ := [
  20402, 20502, 600, 800, 40004, 40104, 20202, 20402, 20502, 20402, 40104, 40004, 20302, 20402, 20602, 20402, 40204, 40004, 20402, 20302]
/-- Part 3 of `wico_3_21`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r21e3 : List ℕ := [
  600, 800]
/-- Part 4 of `wico_3_21`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r21e4 : List ℕ := []
/-- Part 5 of `wico_3_21`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r21e5 : List ℕ := []
/-- Part 6 of `wico_3_21`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r21e6 : List ℕ := [
  60000, 80000]
/-- Part 7 of `wico_3_21`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r21e7 : List ℕ := [
  20006, 20007, 10008, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004, 40004, 40003,
  50002, 60002, 60001]
/-- Part 8 of `wico_3_21`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI3r21e8 : List ℕ := [
  20006, 20007, 10008, 20004, 40004, 40005, 30006, 20006, 40002, 60002, 60003, 50004, 40004, 60000, 80000, 80001, 70002, 60002, 10006, 20006, 20005, 30004, 40004, 40003,
  50002, 60002, 60001]
/-- Part 9 of `wico_3_21`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI3r21e9 : List ℕ := []
set_option maxHeartbeats 0 in
theorem pI3r21p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 0 pI3r21e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 1 pI3r21e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 2 pI3r21e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 3 pI3r21e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 4 pI3r21e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 5 pI3r21e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 6 pI3r21e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 7 pI3r21e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 8 pI3r21e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r21p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 9 pI3r21e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 3 = 1 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 1 [pI3r21e0, pI3r21e1, pI3r21e2, pI3r21e3, pI3r21e4, pI3r21e5, pI3r21e6, pI3r21e7, pI3r21e8, pI3r21e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r21p0
    | 1, _ => pI3r21p1
    | 2, _ => pI3r21p2
    | 3, _ => pI3r21p3
    | 4, _ => pI3r21p4
    | 5, _ => pI3r21p5
    | 6, _ => pI3r21p6
    | 7, _ => pI3r21p7
    | 8, _ => pI3r21p8
    | 9, _ => pI3r21p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)
/-- Part 0 of `wico_3_22`: the triples of the nodes of live tetrahedron 0 in the region. -/
def pI3r22e0 : List ℕ := [
  6, 8]
/-- Part 1 of `wico_3_22`: the triples of the nodes of live tetrahedron 1 in the region. -/
def pI3r22e1 : List ℕ := [
  600, 800]
/-- Part 2 of `wico_3_22`: the triples of the nodes of live tetrahedron 2 in the region. -/
def pI3r22e2 : List ℕ := [
  600, 800]
/-- Part 3 of `wico_3_22`: the triples of the nodes of live tetrahedron 3 in the region. -/
def pI3r22e3 : List ℕ := [
  60000, 80000]
/-- Part 4 of `wico_3_22`: the triples of the nodes of live tetrahedron 4 in the region. -/
def pI3r22e4 : List ℕ := [
  60000, 80000]
/-- Part 5 of `wico_3_22`: the triples of the nodes of live tetrahedron 5 in the region. -/
def pI3r22e5 : List ℕ := [
  6, 8]
/-- Part 6 of `wico_3_22`: the triples of the nodes of live tetrahedron 6 in the region. -/
def pI3r22e6 : List ℕ := [
  6, 8]
/-- Part 7 of `wico_3_22`: the triples of the nodes of live tetrahedron 7 in the region. -/
def pI3r22e7 : List ℕ := [
  6, 8]
/-- Part 8 of `wico_3_22`: the triples of the nodes of live tetrahedron 8 in the region. -/
def pI3r22e8 : List ℕ := [
  6, 8]
/-- Part 9 of `wico_3_22`: the triples of the nodes of live tetrahedron 9 in the region. -/
def pI3r22e9 : List ℕ := [
  6, 8]
set_option maxHeartbeats 0 in
theorem pI3r22p0 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 0 pI3r22e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p1 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 1 pI3r22e1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p2 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 2 pI3r22e2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p3 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 3 pI3r22e3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p4 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 4 pI3r22e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p5 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 5 pI3r22e5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p6 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 6 pI3r22e6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p7 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 7 pI3r22e7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p8 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 8 pI3r22e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem pI3r22p9 : partOK icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 9 pI3r22e9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem wico_3_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 3 = 0 :=
  wregion_of_parts icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 0 [pI3r22e0, pI3r22e1, pI3r22e2, pI3r22e3, pI3r22e4, pI3r22e5, pI3r22e6, pI3r22e7, pI3r22e8, pI3r22e9] (by decide +kernel)
    (fun i h => match i, h with
    | 0, _ => pI3r22p0
    | 1, _ => pI3r22p1
    | 2, _ => pI3r22p2
    | 3, _ => pI3r22p3
    | 4, _ => pI3r22p4
    | 5, _ => pI3r22p5
    | 6, _ => pI3r22p6
    | 7, _ => pI3r22p7
    | 8, _ => pI3r22p8
    | 9, _ => pI3r22p9
    | _ + 10, h => absurd h (by simp)) (by decide +kernel)

/-- Whole shell 3: 680 distinct angles. -/
theorem whole_ico_3 : aw icosahedron 3 = 680 := by
  rw [ico_whole_regions, wico_3_00, wico_3_01, wico_3_02, wico_3_10, wico_3_11, wico_3_12, wico_3_20, wico_3_21, wico_3_22]

end HeptaGnomon
