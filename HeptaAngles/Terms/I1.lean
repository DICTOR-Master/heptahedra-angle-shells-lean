module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 1, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 1): 140 distinct angles. -/
theorem ico_R1_1 : a1 icosahedron 1 = 140 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
