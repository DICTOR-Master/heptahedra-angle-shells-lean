module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 5, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 381 + 6 × 1 + 6 × 1 = 4584`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_5 : coneCount offs 5 = 381 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_5 : wall0Count offs 5 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_5 : wall1Count offs 5 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 5: 4584 distinct angles. -/
theorem gnomon_R1_5 : a1 dodecahedron 5 = 4584 := by
  rw [dod_R1_gnomon, cone_R1_5, wall0_R1_5, wall1_R1_5]

end HeptaGnomon
