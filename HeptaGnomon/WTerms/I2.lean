module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 2: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 94 + 94 + 1 + 94 + 94 + 1 + 1 + 1 + 0 = 380. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_2_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 2 = 94 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 2 94 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 2 = 94 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 2 94 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 2 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 2 = 94 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 2 94 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 2 = 94 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 2 94 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 2 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 2 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 2 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_2_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 2 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 2 0 (by decide +kernel)

/-- Whole shell 2: 380 distinct angles. -/
theorem whole_ico_2 : aw icosahedron 2 = 380 := by
  rw [ico_whole_regions, wico_2_00, wico_2_01, wico_2_02, wico_2_10, wico_2_11, wico_2_12, wico_2_20, wico_2_21, wico_2_22]

end HeptaGnomon
