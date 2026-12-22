module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 13: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 3490 + 6 × 1 + 6 × 1 = 41892`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_13 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 13 = 3490 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 13 3490 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_13 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 13 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 13 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_13 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 13 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 13 1 (by decide +kernel)

/-- Whole shell 13: 41892 distinct angles. -/
theorem whole_dod_13 : aw dodecahedron 13 = 41892 := by
  rw [dod_whole_regions, wcone_13, wwall0_13, wwall1_13]

end HeptaGnomon
