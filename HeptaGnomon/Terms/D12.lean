module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 12, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1794 + 6 × 1 + 6 × 1 = 21540`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_12 : coneCount offs 12 = 1794 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_12 : wall0Count offs 12 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_12 : wall1Count offs 12 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 12: 21540 distinct angles. -/
theorem gnomon_R1_12 : a1 dodecahedron 12 = 21540 := by
  rw [dod_R1_gnomon, cone_R1_12, wall0_R1_12, wall1_R1_12]

end HeptaGnomon
