module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 9: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 1224 + 1224 + 1 + 1224 + 1224 + 1 + 1 + 1 + 0 = 4900. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_9_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 9 = 1224 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 9 1224 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 9 = 1224 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 9 1224 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 9 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 9 = 1224 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 9 1224 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 9 = 1224 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 9 1224 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 9 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 9 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 9 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_9_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 9 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 9 0 (by decide +kernel)

/-- Whole shell 9: 4900 distinct angles. -/
theorem whole_ico_9 : aw icosahedron 9 = 4900 := by
  rw [ico_whole_regions, wico_9_00, wico_9_01, wico_9_02, wico_9_10, wico_9_11, wico_9_12, wico_9_20, wico_9_21, wico_9_22]

end HeptaGnomon
