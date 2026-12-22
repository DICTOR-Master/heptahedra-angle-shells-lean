module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 12: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 2109 + 2109 + 1 + 2109 + 2109 + 1 + 1 + 1 + 0 = 8440. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_12_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 12 = 2109 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 12 2109 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 12 = 2109 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 12 2109 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 12 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 12 = 2109 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 12 2109 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 12 = 2109 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 12 2109 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 12 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 12 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 12 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_12_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 12 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 12 0 (by decide +kernel)

/-- Whole shell 12: 8440 distinct angles. -/
theorem whole_ico_12 : aw icosahedron 12 = 8440 := by
  rw [ico_whole_regions, wico_12_00, wico_12_01, wico_12_02, wico_12_10, wico_12_11, wico_12_12, wico_12_20, wico_12_21, wico_12_22]

end HeptaGnomon
