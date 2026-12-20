module

public import HeptaAngles.Checks

@[expose] public section

/-! Heptahedra angle sequence, icosahedron, shell 0, reading R1, and reading R2 at shell 0, decided by the kernel. -/

namespace HeptaAngles

/-- Reading R1 (all nodes of shell 0): 50 distinct angles. -/
theorem ico_R1_0 : a1 icosahedron 0 = 50 := a1_of_check _ _ _ (by decide +kernel)

/-- Reading R2 at shell 0 (no earlier shell): 50 distinct angles. -/
theorem ico_R2_0 : a2 icosahedron 0 = 50 := by rw [a2_zero]; exact ico_R1_0

end HeptaAngles
