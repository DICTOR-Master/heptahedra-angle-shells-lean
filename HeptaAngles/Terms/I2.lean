module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 2, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 2): 300 distinct angles. -/
theorem ico_R1_2 : a1 icosahedron 2 = 300 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
