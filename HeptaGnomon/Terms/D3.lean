module

public import HeptaGnomon.Blocks

@[expose] public section

/-! Heptahedral gnomon, dodecahedron, shell 3, reading R1 (all nodes of the shell): one cone, one wall of each kind (by the
kernel, on the live tetrahedra of each region), and the term `12 × 155 + 6 × 1 + 6 × 1 = 1872`. -/

namespace HeptaGnomon

open HeptaAngles

set_option maxHeartbeats 0 in
theorem cone_R1_3 : coneCount offs 3 = 155 := cone_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall0_R1_3 : wall0Count offs 3 = 1 := wall0_of_live _ _ _ (by decide +kernel)
set_option maxHeartbeats 0 in
theorem wall1_R1_3 : wall1Count offs 3 = 1 := wall1_of_live _ _ _ (by decide +kernel)

/-- Reading R1, shell 3: 1872 distinct angles. -/
theorem gnomon_R1_3 : a1 dodecahedron 3 = 1872 := by
  rw [dod_R1_gnomon, cone_R1_3, wall0_R1_3, wall1_R1_3]

end HeptaGnomon
