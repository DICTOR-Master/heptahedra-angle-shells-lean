module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 4, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 4): 820 distinct angles. -/
theorem ico_R1_4 : a1 icosahedron 4 = 820 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
