module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 8, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 858 + 6 × 1 + 6 × 1 = 10308`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_8 : coneCount offs 8 = 858 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_8 : wall0Count offs 8 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_8 : wall1Count offs 8 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 8: 10308 distinct angles. -/
theorem gnomon_R1_8 : a1 dodecahedron 8 = 10308 := by
  rw [dod_R1_gnomon, cone_R1_8, wall0_R1_8, wall1_R1_8]

end HeptaGnomon
