module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 7: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 774 + 774 + 1 + 774 + 774 + 1 + 1 + 1 + 0 = 3100. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_7_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 7 = 774 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 7 774 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 7 = 774 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 7 774 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 7 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 7 = 774 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 7 774 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 7 = 774 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 7 774 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 7 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 7 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 7 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_7_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 7 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 7 0 (by decide +kernel)

/-- Whole shell 7: 3100 distinct angles. -/
theorem whole_ico_7 : aw icosahedron 7 = 3100 := by
  rw [ico_whole_regions, wico_7_00, wico_7_01, wico_7_02, wico_7_10, wico_7_11, wico_7_12, wico_7_20, wico_7_21, wico_7_22]

end HeptaGnomon
