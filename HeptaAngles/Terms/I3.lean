module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 3, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 3): 500 distinct angles. -/
theorem ico_R1_3 : a1 icosahedron 3 = 500 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
