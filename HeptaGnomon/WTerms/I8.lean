module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 8: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 994 + 994 + 1 + 994 + 994 + 1 + 1 + 1 + 0 = 3980. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_8_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 8 = 994 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 8 994 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 8 = 994 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 8 994 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 8 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 8 = 994 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 8 994 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 8 = 994 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 8 994 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 8 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 8 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 8 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_8_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 8 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 8 0 (by decide +kernel)

/-- Whole shell 8: 3980 distinct angles. -/
theorem whole_ico_8 : aw icosahedron 8 = 3980 := by
  rw [ico_whole_regions, wico_8_00, wico_8_01, wico_8_02, wico_8_10, wico_8_11, wico_8_12, wico_8_20, wico_8_21, wico_8_22]

end HeptaGnomon
