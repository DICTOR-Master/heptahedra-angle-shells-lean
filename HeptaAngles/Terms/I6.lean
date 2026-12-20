module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 6, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 6): 1560 distinct angles. -/
theorem ico_R1_6 : a1 icosahedron 6 = 1560 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
