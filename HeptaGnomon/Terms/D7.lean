module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 7, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 677 + 6 × 1 + 6 × 1 = 8136`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_7 : coneCount offs 7 = 677 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_7 : wall0Count offs 7 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_7 : wall1Count offs 7 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 7: 8136 distinct angles. -/
theorem gnomon_R1_7 : a1 dodecahedron 7 = 8136 := by
  rw [dod_R1_gnomon, cone_R1_7, wall0_R1_7, wall1_R1_7]

end HeptaGnomon
