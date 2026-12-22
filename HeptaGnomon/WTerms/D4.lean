module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 4: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 398 + 6 × 1 + 6 × 1 = 4788`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_4 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 4 = 398 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 4 398 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_4 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 4 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 4 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_4 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 4 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 4 1 (by decide +kernel)

/-- Whole shell 4: 4788 distinct angles. -/
theorem whole_dod_4 : aw dodecahedron 4 = 4788 := by
  rw [dod_whole_regions, wcone_4, wwall0_4, wwall1_4]

end HeptaGnomon
