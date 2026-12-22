module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 7: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1077 + 6 × 1 + 6 × 1 = 12936`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_7 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 7 = 1077 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 7 1077 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_7 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 7 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 7 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_7 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 7 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 7 1 (by decide +kernel)

/-- Whole shell 7: 12936 distinct angles. -/
theorem whole_dod_7 : aw dodecahedron 7 = 12936 := by
  rw [dod_whole_regions, wcone_7, wwall0_7, wwall1_7]

end HeptaGnomon
