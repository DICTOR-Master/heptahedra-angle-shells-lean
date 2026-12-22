module

public import HeptaGnomon.Whole

@[expose] public section

/-! Whole shells (with the turned window pieces), dodecahedron, whole shell 6: one cone and one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 801 + 6 × 1 + 6 × 1 = 9624`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem wcone_6 : wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) 6 = 801 :=
  wregion_of_live dodA dodBody [(gm1, 0), (gmd, 0)] 6 801 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall0_6 : wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) 6 = 1 :=
  wregion_of_live dodA dodBody [(gm1, 2), (gm0, 0)] 6 1 (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wwall1_6 : wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) 6 = 1 :=
  wregion_of_live dodA dodBody [(gmd, 2), (gm0, 0)] 6 1 (by decide +kernel)

/-- Whole shell 6: 9624 distinct angles. -/
theorem whole_dod_6 : aw dodecahedron 6 = 9624 := by
  rw [dod_whole_regions, wcone_6, wwall0_6, wwall1_6]

end HeptaGnomon
