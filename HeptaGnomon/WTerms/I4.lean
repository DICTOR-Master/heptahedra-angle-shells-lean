module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 4: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 284 + 284 + 1 + 284 + 284 + 1 + 1 + 1 + 0 = 1140. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_4_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 4 = 284 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 4 = 284 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 4 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 4 = 284 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 4 = 284 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 4 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 4 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 4 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_4_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 4 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 4 0 (by decide +kernel)

/-- Whole shell 4: 1140 distinct angles. -/
theorem whole_ico_4 : aw icosahedron 4 = 1140 := by
  rw [ico_whole_regions, wico_4_00, wico_4_01, wico_4_02, wico_4_10, wico_4_11, wico_4_12, wico_4_20, wico_4_21, wico_4_22]

end HeptaGnomon
