module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 2, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 94 + 6 × 1 + 6 × 1 = 1140`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_2 : coneCount offs 2 = 94 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_2 : wall0Count offs 2 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_2 : wall1Count offs 2 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 2: 1140 distinct angles. -/
theorem gnomon_R1_2 : a1 dodecahedron 2 = 1140 := by
  rw [dod_R1_gnomon, cone_R1_2, wall0_R1_2, wall1_R1_2]

end HeptaGnomon
