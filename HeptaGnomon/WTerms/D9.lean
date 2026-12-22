module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 9: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1720 + 6 × 1 + 6 × 1 = 20652`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_9 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 9 = 1720 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 9 1720 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_9 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 9 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 9 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_9 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 9 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 9 1 (by decide +kernel)

/-- Whole shell 9: 20652 distinct angles. -/
theorem whole_dod_9 : aw dodecahedron 9 = 20652 := by
  rw [dod_whole_regions, wcone_9, wwall0_9, wwall1_9]

end HeptaGnomon
