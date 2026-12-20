module

public import HeptaAngles.Solids

@[expose] public section

/-!
# Checks of the construction

* `proj_eq_zero_iff`: `proj A X = 0` exactly when `X` lies on the line `O A` (the nodes left out are the nodes on the axis).
* `body_counts`: the rule gives D 60, I 20, C 24, T 4, O 8 body pieces.
* `axis_*`: each axis passes through a corner; `faces_bound`: every face plane of the cube and dodecahedron bounds the solid (`x · c ≤ h` for all
  corners), so `polyBody` takes true faces.
* `faceOK_*` and `R2_rule_*`: for every solid and every shell `n ≥ 1`, the nodes of shell `n` that are no node of an earlier
  shell are exactly the corners other than the centre corners (reading R2 = the outer corners).

With Claude (Anthropic).
-/

namespace HeptaAngles

set_option synthInstance.maxHeartbeats 400000

theorem proj_eq_zero_iff {A : ZV} (hA : A ≠ zvZero) (X : ZV) :
    proj A X = zvZero ↔ ∃ t : ℝ, ev X.1 = t * ev A.1 ∧ ev X.2.1 = t * ev A.2.1 ∧ ev X.2.2 = t * ev A.2.2 := by
  have hA' : ¬ (ev A.1 = 0 ∧ ev A.2.1 = 0 ∧ ev A.2.2 = 0) := fun h => hA ((zv_eq_zero_iff A).mpr h)
  have hs : 0 < ev A.1 * ev A.1 + ev A.2.1 * ev A.2.1 + ev A.2.2 * ev A.2.2 := by
    by_contra h
    push Not at h
    apply hA'
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [mul_self_nonneg (ev A.1), mul_self_nonneg (ev A.2.1), mul_self_nonneg (ev A.2.2)]
  rw [zv_eq_zero_iff]
  simp only [proj, zvSub, zvSmul, zvDot, ev_sub, ev_mul, ev_add]
  set a0 := ev A.1; set a1 := ev A.2.1; set a2 := ev A.2.2
  set x0 := ev X.1; set x1 := ev X.2.1; set x2 := ev X.2.2
  set N := a0 * a0 + a1 * a1 + a2 * a2
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(x0 * a0 + x1 * a1 + x2 * a2) / N, ?_, ?_, ?_⟩ <;> field_simp <;> linarith
  · rintro ⟨t, h0, h1, h2⟩
    rw [h0, h1, h2]
    refine ⟨by ring, by ring, by ring⟩

theorem body_counts :
    dodBody.length = 60 ∧ icoBody.length = 20 ∧ cubeBody.length = 24 ∧ tetBody.length = 4 ∧ octBody.length = 8 := by
  decide +kernel

theorem axis_dod : dodecahedron.axis ∈ dodVerts := by decide +kernel
theorem axis_ico : icosahedron.axis ∈ icoVerts := by decide +kernel
theorem axis_cube : cube.axis ∈ cubeVerts := by decide +kernel
theorem axis_tet : tetrahedron.axis ∈ tetVerts := by decide +kernel
theorem axis_oct : octahedron.axis ∈ octVerts := by decide +kernel

theorem faces_bound :
    (∀ c ∈ dodNormals, ∀ v ∈ dodVerts, zpLe (zvDot v c) dodLevel = true) ∧
    (∀ c ∈ octVerts, ∀ v ∈ cubeVerts, zpLe (zvDot v c) (1, 0) = true) := by
  decide +kernel

theorem faceOK_dod : faceOK dodecahedron = true := by decide +kernel
theorem faceOK_ico : faceOK icosahedron = true := by decide +kernel
theorem faceOK_cube : faceOK cube = true := by decide +kernel
theorem faceOK_tet : faceOK tetrahedron = true := by decide +kernel
theorem faceOK_oct : faceOK octahedron = true := by decide +kernel

theorem R2_rule_dod {n : ℕ} (hn : 1 ≤ n) :
    a2 dodecahedron n = angleCount dodecahedron.axis (outerNodes dodecahedron.body n).toFinset := a2_eq _ faceOK_dod hn
theorem R2_rule_ico {n : ℕ} (hn : 1 ≤ n) :
    a2 icosahedron n = angleCount icosahedron.axis (outerNodes icosahedron.body n).toFinset := a2_eq _ faceOK_ico hn
theorem R2_rule_cube {n : ℕ} (hn : 1 ≤ n) :
    a2 cube n = angleCount cube.axis (outerNodes cube.body n).toFinset := a2_eq _ faceOK_cube hn
theorem R2_rule_tet {n : ℕ} (hn : 1 ≤ n) :
    a2 tetrahedron n = angleCount tetrahedron.axis (outerNodes tetrahedron.body n).toFinset := a2_eq _ faceOK_tet hn
theorem R2_rule_oct {n : ℕ} (hn : 1 ≤ n) :
    a2 octahedron n = angleCount octahedron.axis (outerNodes octahedron.body n).toFinset := a2_eq _ faceOK_oct hn

end HeptaAngles
