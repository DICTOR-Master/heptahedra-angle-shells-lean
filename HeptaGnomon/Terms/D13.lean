module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 13, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 2107 + 6 × 1 + 6 × 1 = 25296`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_13 : coneCount offs 13 = 2107 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_13 : wall0Count offs 13 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_13 : wall1Count offs 13 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 13: 25296 distinct angles. -/
theorem gnomon_R1_13 : a1 dodecahedron 13 = 25296 := by
  rw [dod_R1_gnomon, cone_R1_13, wall0_R1_13, wall1_R1_13]

end HeptaGnomon
