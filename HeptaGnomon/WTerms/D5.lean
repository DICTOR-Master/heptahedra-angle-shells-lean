module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 5: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 597 + 6 × 1 + 6 × 1 = 7176`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_5 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 5 = 597 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 5 597 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_5 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 5 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 5 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_5 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 5 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 5 1 (by decide +kernel)

/-- Whole shell 5: 7176 distinct angles. -/
theorem whole_dod_5 : aw dodecahedron 5 = 7176 := by
  rw [dod_whole_regions, wcone_5, wwall0_5, wwall1_5]

end HeptaGnomon
