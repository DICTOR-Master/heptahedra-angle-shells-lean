module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 11: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 2537 + 6 × 1 + 6 × 1 = 30456`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_11 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 11 = 2537 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 11 2537 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_11 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 11 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 11 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_11 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 11 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 11 1 (by decide +kernel)

/-- Whole shell 11: 30456 distinct angles. -/
theorem whole_dod_11 : aw dodecahedron 11 = 30456 := by
  rw [dod_whole_regions, wcone_11, wwall0_11, wwall1_11]

end HeptaGnomon
