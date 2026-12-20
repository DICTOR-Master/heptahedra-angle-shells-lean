module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 9, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1045 + 6 × 1 + 6 × 1 = 12552`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_9 : coneCount offs 9 = 1045 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_9 : wall0Count offs 9 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_9 : wall1Count offs 9 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 9: 12552 distinct angles. -/
theorem gnomon_R1_9 : a1 dodecahedron 9 = 12552 := by
  rw [dod_R1_gnomon, cone_R1_9, wall0_R1_9, wall1_R1_9]

end HeptaGnomon
