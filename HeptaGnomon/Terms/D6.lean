module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 6, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 500 + 6 × 1 + 6 × 1 = 6012`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_6 : coneCount offs 6 = 500 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_6 : wall0Count offs 6 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_6 : wall1Count offs 6 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 6: 6012 distinct angles. -/
theorem gnomon_R1_6 : a1 dodecahedron 6 = 6012 := by
  rw [dod_R1_gnomon, cone_R1_6, wall0_R1_6, wall1_R1_6]

end HeptaGnomon
