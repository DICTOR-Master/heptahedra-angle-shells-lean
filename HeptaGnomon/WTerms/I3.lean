module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), icosahedron, whole shell 3: the nine sign classes of `(p · im0, p · im1)`
(by the kernel, on the live tetrahedra of each region) and the term 169 + 169 + 1 + 169 + 169 + 1 + 1 + 1 + 0 = 680. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wico_3_00 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) 3 = 169 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 0)] 3 169 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_01 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) 3 = 169 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 1)] 3 169 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_02 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) 3 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 0), (im1, 2)] 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_10 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) 3 = 169 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 0)] 3 169 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_11 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) 3 = 169 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 1)] 3 169 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_12 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) 3 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 1), (im1, 2)] 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_20 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) 3 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 0)] 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_21 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) 3 = 1 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 1)] 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wico_3_22 : wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) 3 = 0 :=
  wregion_of_live icosahedron.axis icosahedron.body [(im0, 2), (im1, 2)] 3 0 (by decide +kernel)

/-- Whole shell 3: 680 distinct angles. -/
theorem whole_ico_3 : aw icosahedron 3 = 680 := by
  rw [ico_whole_regions, wico_3_00, wico_3_01, wico_3_02, wico_3_10, wico_3_11, wico_3_12, wico_3_20, wico_3_21, wico_3_22]

end HeptaGnomon
