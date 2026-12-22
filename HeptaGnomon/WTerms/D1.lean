module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 1: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 53 + 6 × 1 + 6 × 1 = 648`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_1 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 1 = 53 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 1 53 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_1 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 1 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_1 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 1 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 1 1 (by decide +kernel)

/-- Whole shell 1: 648 distinct angles. -/
theorem whole_dod_1 : aw dodecahedron 1 = 648 := by
  rw [dod_whole_regions, wcone_1, wwall0_1, wwall1_1]

end HeptaGnomon
