module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 10: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 2106 + 6 × 1 + 6 × 1 = 25284`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_10 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 10 = 2106 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 10 2106 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_10 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 10 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 10 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_10 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 10 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 10 1 (by decide +kernel)

/-- Whole shell 10: 25284 distinct angles. -/
theorem whole_dod_10 : aw dodecahedron 10 = 25284 := by
  rw [dod_whole_regions, wcone_10, wwall0_10, wwall1_10]

end HeptaGnomon
