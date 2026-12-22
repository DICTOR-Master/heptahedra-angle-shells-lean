module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 6: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 569 + 569 + 1 + 569 + 569 + 1 + 1 + 1 + 0 = 2280. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_6_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 6 = 569 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 6 569 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 6 = 569 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 6 569 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 6 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 6 = 569 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 6 569 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 6 = 569 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 6 569 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 6 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 6 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 6 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_6_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 6 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 6 0 (by decide +kernel)

/-- Whole shell 6: 2280 distinct angles. -/
theorem whole_ico_6 : aw icosahedron 6 = 2280 := by
  rw [ico_whole_regions, wico_6_00, wico_6_01, wico_6_02, wico_6_10, wico_6_11, wico_6_12, wico_6_20, wico_6_21, wico_6_22]

end HeptaGnomon
