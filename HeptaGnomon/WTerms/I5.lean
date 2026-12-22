module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 5: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 424 + 424 + 1 + 424 + 424 + 1 + 1 + 1 + 0 = 1700. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_5_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 5 = 424 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 5 424 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 5 = 424 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 5 424 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 5 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 5 = 424 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 5 424 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 5 = 424 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 5 424 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 5 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 5 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 5 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_5_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 5 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 5 0 (by decide +kernel)

/-- Whole shell 5: 1700 distinct angles. -/
theorem whole_ico_5 : aw icosahedron 5 = 1700 := by
  rw [ico_whole_regions, wico_5_00, wico_5_01, wico_5_02, wico_5_10, wico_5_11, wico_5_12, wico_5_20, wico_5_21, wico_5_22]

end HeptaGnomon
