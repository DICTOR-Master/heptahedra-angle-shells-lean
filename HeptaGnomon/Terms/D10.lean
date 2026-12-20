module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 10, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1290 + 6 × 1 + 6 × 1 = 15492`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_10 : coneCount offs 10 = 1290 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_10 : wall0Count offs 10 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_10 : wall1Count offs 10 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 10: 15492 distinct angles. -/
theorem gnomon_R1_10 : a1 dodecahedron 10 = 15492 := by
  rw [dod_R1_gnomon, cone_R1_10, wall0_R1_10, wall1_R1_10]

end HeptaGnomon
