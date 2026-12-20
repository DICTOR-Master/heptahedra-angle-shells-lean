module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 7, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 7): 2120 distinct angles. -/
theorem ico_R1_7 : a1 icosahedron 7 = 2120 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
