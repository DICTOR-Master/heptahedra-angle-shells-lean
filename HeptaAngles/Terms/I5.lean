module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 5, reading R1, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 5): 1200 distinct angles. -/
theorem ico_R1_5 : a1 icosahedron 5 = 1200 := a1_of_check _ _ _ (by decide +kernel)

end HeptaAngles
