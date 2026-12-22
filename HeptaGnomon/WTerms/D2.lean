module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 2: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 132 + 6 × 1 + 6 × 1 = 1596`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_2 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 2 = 132 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 2 132 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_2 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 2 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_2 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 2 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 2 1 (by decide +kernel)

/-- Whole shell 2: 1596 distinct angles. -/
theorem whole_dod_2 : aw dodecahedron 2 = 1596 := by
  rw [dod_whole_regions, wcone_2, wwall0_2, wwall1_2]

end HeptaGnomon
