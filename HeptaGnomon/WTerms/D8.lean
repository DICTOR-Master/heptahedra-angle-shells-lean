module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 8: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1390 + 6 × 1 + 6 × 1 = 16692`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_8 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 8 = 1390 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 8 1390 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_8 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 8 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 8 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_8 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 8 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 8 1 (by decide +kernel)

/-- Whole shell 8: 16692 distinct angles. -/
theorem whole_dod_8 : aw dodecahedron 8 = 16692 := by
  rw [dod_whole_regions, wcone_8, wwall0_8, wwall1_8]

end HeptaGnomon
