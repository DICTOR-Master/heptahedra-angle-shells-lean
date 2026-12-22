module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 3: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 236 + 6 × 1 + 6 × 1 = 2844`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_3 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 3 = 236 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 3 236 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_3 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 3 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_3 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 3 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 3 1 (by decide +kernel)

/-- Whole shell 3: 2844 distinct angles. -/
theorem whole_dod_3 : aw dodecahedron 3 = 2844 := by
  rw [dod_whole_regions, wcone_3, wwall0_3, wwall1_3]

end HeptaGnomon
