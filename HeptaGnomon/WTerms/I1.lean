module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 1: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 39 + 39 + 1 + 39 + 39 + 1 + 1 + 1 + 0 = 160. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_1_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 1 = 39 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 1 39 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 1 = 39 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 1 39 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 1 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 1 = 39 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 1 39 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 1 = 39 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 1 39 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 1 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 1 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 1 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_1_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 1 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 1 0 (by decide +kernel)

/-- Whole shell 1: 160 distinct angles. -/
theorem whole_ico_1 : aw icosahedron 1 = 160 := by
  rw [ico_whole_regions, wico_1_00, wico_1_01, wico_1_02, wico_1_10, wico_1_11, wico_1_12, wico_1_20, wico_1_21, wico_1_22]

end HeptaGnomon
