module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 12: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 2964 + 6 × 1 + 6 × 1 = 35580`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_12 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 12 = 2964 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 12 2964 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_12 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 12 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 12 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_12 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 12 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 12 1 (by decide +kernel)

/-- Whole shell 12: 35580 distinct angles. -/
theorem whole_dod_12 : aw dodecahedron 12 = 35580 := by
  rw [dod_whole_regions, wcone_12, wwall0_12, wwall1_12]

end HeptaGnomon
