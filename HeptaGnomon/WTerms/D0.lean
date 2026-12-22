module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 0: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 13 + 6 × 0 + 6 × 1 = 162`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_0 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 0 = 13 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 0 13 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_0 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 0 = 0 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 0 0 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_0 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 0 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 0 1 (by decide +kernel)

/-- Whole shell 0: 162 distinct angles. -/
theorem whole_dod_0 : aw dodecahedron 0 = 162 := by
  rw [dod_whole_regions, wcone_0, wwall0_0, wwall1_0]

end HeptaGnomon
