module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 11, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 1537 + 6 × 1 + 6 × 1 = 18456`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_11 : coneCount offs 11 = 1537 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_11 : wall0Count offs 11 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_11 : wall1Count offs 11 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 11: 18456 distinct angles. -/
theorem gnomon_R1_11 : a1 dodecahedron 11 = 18456 := by
  rw [dod_R1_gnomon, cone_R1_11, wall0_R1_11, wall1_R1_11]

end HeptaGnomon
