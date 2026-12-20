module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 0, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 13 + 6 × 0 + 6 × 1 = 162`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_0 : coneCount offs 0 = 13 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_0 : wall0Count offs 0 = 0 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_0 : wall1Count offs 0 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 0: 162 distinct angles. -/
theorem gnomon_R1_0 : a1 dodecahedron 0 = 162 := by
  rw [dod_R1_gnomon, cone_R1_0, wall0_R1_0, wall1_R1_0]

/-- Reading R2 at shell 0 (no earlier shell): 162 distinct angles. -/
theorem gnomon_R2_0 : a2 dodecahedron 0 = 162 := by rw [a2_zero]; exact gnomon_R1_0

end HeptaGnomon
