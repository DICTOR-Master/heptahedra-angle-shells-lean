module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 0: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 12 + 12 + 0 + 12 + 12 + 0 + 1 + 1 + 0 = 50. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_0_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 0 = 12 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 0 12 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 0 = 12 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 0 12 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 0 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 0 0 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 0 = 12 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 0 12 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 0 = 12 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 0 12 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 0 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 0 0 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 0 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 0 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 0 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 0 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_0_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 0 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 0 0 (by decide +kernel)

/-- Whole shell 0: 50 distinct angles. -/
theorem whole_ico_0 : aw icosahedron 0 = 50 := by
  rw [ico_whole_regions, wico_0_00, wico_0_01, wico_0_02, wico_0_10, wico_0_11, wico_0_12, wico_0_20, wico_0_21, wico_0_22]

end HeptaGnomon
