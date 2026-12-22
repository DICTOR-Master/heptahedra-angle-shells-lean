module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 11: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 1804 + 1804 + 1 + 1804 + 1804 + 1 + 1 + 1 + 0 = 7220. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_11_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 11 = 1804 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 11 1804 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 11 = 1804 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 11 1804 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 11 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 11 = 1804 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 11 1804 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 11 = 1804 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 11 1804 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 11 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 11 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 11 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_11_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 11 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 11 0 (by decide +kernel)

/-- Whole shell 11: 7220 distinct angles. -/
theorem whole_ico_11 : aw icosahedron 11 = 7220 := by
  rw [ico_whole_regions, wico_11_00, wico_11_01, wico_11_02, wico_11_10, wico_11_11, wico_11_12, wico_11_20, wico_11_21, wico_11_22]

end HeptaGnomon
