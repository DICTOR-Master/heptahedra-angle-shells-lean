module

public import HeptaAngles.Solids

@[expose] public section

/-!
# The opening of the icosahedron: 0°, 72°, 144°, 216°, 288°

The centre beams of the icosahedron cluster run from `O` to `(2/3) T_x`, `T_x` a corner. Seen along the axis `O A`
(`A = (φ, 0, 1)`), the five beams nearest the axis (the five corners next to `A`) lie at exactly `0°, 72°, 144°, 216°, 288°`
counter-clockwise seen from `A`, with `0°` at the reference node (the body node nearest the axis, on `A`'s side):

* `beams_are_centre_beams`, `corners_equal_length`, `beams_nearest`: the five beams `b0 … b4` are corners of body pieces,
  and they are exactly the corners other than `A` at the smallest angle to the axis (largest `x · A`, all corners having the
  same length);
* `ref_nearest`, `ref_at_b0`: the reference node `(2/3) A + (1/3) b0` is a body node, nearest the axis (largest component
  along `A` among the nearest), and its angle is the angle of `b0`;
* `opening_angles`: with `p_k` the projection of `b_k`, `|p_k| = |p_0|`, `p_0 · p_k = |p_0|² cos (2πk/5)` and the turn from
  `p_0` to `p_k` is counter-clockwise seen from `A` for `k = 1, 2` and clockwise for `k = 3, 4`; so `b_k` lies at `72k°`;
* `rotation_72`: the exact matrix `R = M/2` (entries in `ℤ[φ]/2`) is a rotation (`R Rᵀ = I`, `det R = 1`) fixing `A`, with
  `tr R = 1 + 2 cos 72°` (a rotation by 72°), and maps `b_k` to `b_{k+1}` (indices mod 5).

With Claude (Anthropic).
-/

namespace HeptaAngles

set_option synthInstance.maxHeartbeats 400000

open Real

def icoA : ZV := icosahedron.axis

/-- The five beams nearest the axis, in counter-clockwise order seen from `A`. -/
def icoBeams : List ZV :=
  [((0, 0), (1, 0), (0, 1)), ((0, 0), (-1, 0), (0, 1)), ((1, 0), (0, -1), (0, 0)), ((0, 1), (0, 0), (-1, 0)),
    ((1, 0), (0, 1), (0, 0))]

def bm (k : ℕ) : ZV := icoBeams.getD k zvZero

/-- `3 ×` the reference node `(2/3) A + (1/3) b0`. -/
def icoRef : ZV := zvAdd (zvZsmul 2 icoA) (bm 0)

theorem beams_are_centre_beams : ∀ b ∈ icoBeams, b ∈ icoVerts ∧
    icoBody.any (fun T => decide (T.1 = b) || decide (T.2.1 = b) || decide (T.2.2 = b)) = true := by
  decide +kernel

theorem corners_equal_length : icoA ∈ icoVerts ∧ ∀ v ∈ icoVerts, zvDot v v = zvDot icoA icoA := by
  decide +kernel

theorem beams_nearest : ∀ v ∈ icoVerts, v ≠ icoA → (v ∈ icoBeams → zvDot v icoA = (0, 1)) ∧
    (v ∉ icoBeams → zpLt (zvDot v icoA) (0, 1) = true) := by
  decide +kernel

theorem ref_nearest :
    icoRef ∈ nodes icoBody 0 ∧ proj icoA icoRef ≠ zvZero ∧
    ∀ X ∈ nodes icoBody 0, proj icoA X ≠ zvZero →
      zpLe (zvDot (proj icoA icoRef) (proj icoA icoRef)) (zvDot (proj icoA X) (proj icoA X)) = true ∧
      (zvDot (proj icoA X) (proj icoA X) = zvDot (proj icoA icoRef) (proj icoA icoRef) →
        zpLe (zvDot X icoA) (zvDot icoRef icoA) = true) := by
  decide +kernel

theorem ref_at_b0 : sameDir (proj icoA (bm 0)) (proj icoA icoRef) := by
  decide +kernel

def pk (k : ℕ) : ZV := proj icoA (bm k)

/-- `2 cos (2πk/5)` in `ℤ[φ]`: `2, φ - 1, -φ, -φ, φ - 1`. -/
def twoCos : List ZP := [(2, 0), (-1, 1), (0, -1), (0, -1), (-1, 1)]

theorem opening_exact :
    (∀ k < 5, zvDot (pk k) (pk k) = zvDot (pk 0) (pk 0)) ∧
    (∀ k < 5, zpZsmul 2 (zvDot (pk 0) (pk k)) = zpMul (zvDot (pk 0) (pk 0)) (twoCos.getD k (0, 0))) ∧
    zpPos (zvDot (pk 0) (pk 0)) = true ∧
    zpPos (zvDot (zvCross (pk 0) (pk 1)) icoA) = true ∧ zpPos (zvDot (zvCross (pk 0) (pk 2)) icoA) = true ∧
    zpPos (zpNeg (zvDot (zvCross (pk 0) (pk 3)) icoA)) = true ∧
    zpPos (zpNeg (zvDot (zvCross (pk 0) (pk 4)) icoA)) = true := by
  decide +kernel

lemma goldenRatio_eq : goldenRatio = (1 + √5) / 2 := rfl

lemma cos_72 : cos (2 * π / 5) = (goldenRatio - 1) / 2 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five, goldenRatio_eq]
  linear_combination (1 / 8 : ℝ) * h5

lemma cos_144 : cos (2 * π * 2 / 5) = - goldenRatio / 2 := by
  rw [show 2 * π * 2 / 5 = π - π / 5 by ring, cos_pi_sub, cos_pi_div_five, goldenRatio_eq]; ring

lemma cos_216 : cos (2 * π * 3 / 5) = - goldenRatio / 2 := by
  rw [show 2 * π * 3 / 5 = π / 5 + π by ring, cos_add_pi, cos_pi_div_five, goldenRatio_eq]; ring

lemma cos_288 : cos (2 * π * 4 / 5) = (goldenRatio - 1) / 2 := by
  rw [show 2 * π * 4 / 5 = 2 * π - 2 * π / 5 by ring, cos_two_pi_sub, cos_72]

lemma ev_twoCos (k : ℕ) (hk : k < 5) : ev (twoCos.getD k (0, 0)) = 2 * cos (2 * π * k / 5) := by
  interval_cases k
  · simp [twoCos, ev]
  · simp only [twoCos, ev]; norm_num; rw [cos_72]; ring
  · simp only [twoCos, ev]; norm_num; rw [cos_144]; ring
  · simp only [twoCos, ev]; norm_num; rw [cos_216]; ring
  · simp only [twoCos, ev]; norm_num; rw [cos_288]; ring

/-- **The opening (c)**: the beam `b_k` lies at `72k°` round the axis, counter-clockwise seen from `A` from `b0`: equal
lengths of the projections, `cos` of the angle exactly `cos (2πk/5)`, and the sense of turn (`+` for `k = 1, 2`, `-` for
`k = 3, 4`). -/
theorem opening_angles (k : ℕ) (hk : k < 5) :
    ev (zvDot (pk k) (pk k)) = ev (zvDot (pk 0) (pk 0)) ∧
    ev (zvDot (pk 0) (pk k)) = ev (zvDot (pk 0) (pk 0)) * cos (2 * π * k / 5) ∧
    (k = 1 ∨ k = 2 → 0 < ev (zvDot (zvCross (pk 0) (pk k)) icoA)) ∧
    (k = 3 ∨ k = 4 → ev (zvDot (zvCross (pk 0) (pk k)) icoA) < 0) := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := opening_exact
  refine ⟨by rw [h1 k hk], ?_, ?_, ?_⟩
  · have e := congrArg ev (h2 k hk)
    rw [ev_zsmul, ev_mul, ev_twoCos k hk] at e
    push_cast at e
    linarith
  · rintro (rfl | rfl)
    · exact ev_pos h4
    · exact ev_pos h5
  · rintro (rfl | rfl)
    · have := ev_pos h6; rw [ev_neg] at this; linarith
    · have := ev_pos h7; rw [ev_neg] at this; linarith

/-- `M = 2R`, `R` the rotation by 72° about `O A`. -/
def rotM : ZV × ZV × ZV :=
  (((0, 1), (-1, 0), (-1, 1)), ((1, 0), (-1, 1), (0, -1)), ((-1, 1), (0, 1), (1, 0)))

def mulMV (M : ZV × ZV × ZV) (v : ZV) : ZV := (zvDot M.1 v, zvDot M.2.1 v, zvDot M.2.2 v)

theorem rotation_72_exact :
    -- `M Mᵀ = 4 I`
    zvDot rotM.1 rotM.1 = (4, 0) ∧ zvDot rotM.2.1 rotM.2.1 = (4, 0) ∧ zvDot rotM.2.2 rotM.2.2 = (4, 0) ∧
    zvDot rotM.1 rotM.2.1 = (0, 0) ∧ zvDot rotM.1 rotM.2.2 = (0, 0) ∧ zvDot rotM.2.1 rotM.2.2 = (0, 0) ∧
    -- `det M = 8`
    zvDot rotM.1 (zvCross rotM.2.1 rotM.2.2) = (8, 0) ∧
    -- `M A = 2 A`
    mulMV rotM icoA = zvZsmul 2 icoA ∧
    -- `M b_k = 2 b_{k+1}`
    (∀ k < 5, mulMV rotM (bm k) = zvZsmul 2 (bm ((k + 1) % 5))) ∧
    -- `tr M = 2 φ`
    zpAdd (zpAdd rotM.1.1 rotM.2.1.2.1) rotM.2.2.2.2 = (0, 2) := by
  decide +kernel

/-- The trace of `R = M/2` is `1 + 2 cos 72°`: with `R` orthogonal of determinant 1 fixing `A`, `R` is the rotation by 72°
about `O A`; its sense (counter-clockwise seen from `A`) is the sense of `b0 → b1` in `opening_angles`. -/
theorem rotation_72_trace : ev (zpAdd (zpAdd rotM.1.1 rotM.2.1.2.1) rotM.2.2.2.2) / 2 = 1 + 2 * cos (2 * π / 5) := by
  rw [rotation_72_exact.2.2.2.2.2.2.2.2.2, cos_72]
  simp [ev]; ring

end HeptaAngles
