module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 10: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 1504 + 1504 + 1 + 1504 + 1504 + 1 + 1 + 1 + 0 = 6020. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_10_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 10 = 1504 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 10 1504 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 10 = 1504 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 10 1504 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 10 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 10 = 1504 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 10 1504 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 10 = 1504 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 10 1504 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 10 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 10 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 10 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_10_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 10 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 10 0 (by decide +kernel)

/-- Whole shell 10: 6020 distinct angles. -/
theorem whole_ico_10 : aw icosahedron 10 = 6020 := by
  rw [ico_whole_regions, wico_10_00, wico_10_01, wico_10_02, wico_10_10, wico_10_11, wico_10_12, wico_10_20, wico_10_21, wico_10_22]

end HeptaGnomon
