module

public import HeptaFormula.IcoPlane
public import HeptaFormula.Whole

@[expose] public section

/-!
# The icosahedron in the plane of its axis

The axis `A = (φ, 0, 1)`. The plane coordinates `ell X = (X · w1, X · w2)` with `w1 = A × B3`, `w2 = A × B0`
(`B0 = (0, 1, φ)`, `B3 = (φ, 0, -1)`, two corners next to `A`): the projections of `X` and `Y` along the axis point the
same way exactly when `ell X` and `ell Y` do (`sameDir_iff_ell`). The ten corners next to the axis line project to
`2φ u_j`, `u_j` at `36° j`: in these coordinates `u_0 = (1, 0)`, `u_1 = (0, 1)`, and `rinv u_j = u_(j-1)`. The body
pieces project to the 20 cones `(0, u_i, u_(i+2))` (the 10 faces at `A` and `-A`) and `(u_i, u_(i+1), u_(i+2))` (the 10
middle faces), `i < 10` (`ell_body`, `body_ell`); the cones are permuted by `rinv` (`rinv_cones`). Hence the number of
angles of whole shell `n` is 10 times the number of slopes in sector 0 of the plane nodes `Du n` (`aw_ico_slopes`).

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula.Ico

local notation "φ" => Real.goldenRatio

def icoA : ZV := ((0, 1), (0, 0), (1, 0))

def w1 : ZV := ((0, 0), (0, 2), (0, 0))
def w2 : ZV := ((-1, 0), (-1, -1), (0, 1))

lemma w1_eq : w1 = zvCross icoA ((0, 1), (0, 0), (-1, 0)) := by decide
lemma w2_eq : w2 = zvCross icoA ((0, 0), (1, 0), (0, 1)) := by decide

lemma ev_const (a b : ℤ) : ev (a, b) = a + b * φ := rfl

/-- The plane coordinates of a point. -/
def ell (X : ZV) : P2 := (zvDot X w1, zvDot X w2)

lemma ev_ell1 (X : ZV) : ev (ell X).1 = 2 * φ * ev X.2.1 := by
  simp only [ell, zvDot, w1, ev_add, ev_mul, ev_const]; push_cast; ring

lemma ev_ell2 (X : ZV) : ev (ell X).2 = - ev X.1 - (1 + φ) * ev X.2.1 + φ * ev X.2.2 := by
  simp only [ell, zvDot, w2, ev_add, ev_mul, ev_const]; push_cast; ring

lemma ev_proj (X : ZV) : ev (proj icoA X).1 = ev X.1 - φ * ev X.2.2 ∧
    ev (proj icoA X).2.1 = (φ ^ 2 + 1) * ev X.2.1 ∧ ev (proj icoA X).2.2 = -φ * (ev X.1 - φ * ev X.2.2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [proj, zvSub, zvSmul, zvDot, icoA, ev_sub, ev_add, ev_mul, ev_const] <;>
    push_cast <;> ring

lemma proj_zero_iff (X : ZV) : proj icoA X = zvZero ↔ ell X = p2z := by
  rw [zv_eq_zero_iff, p2_eq_zero_iff, ev_ell1, ev_ell2]
  obtain ⟨h1, h2, h3⟩ := ev_proj X
  rw [h1, h2, h3]
  have hp := Real.goldenRatio_pos
  have hq : (φ ^ 2 + 1) ≠ 0 := by positivity
  constructor
  · rintro ⟨a, b, -⟩
    have hb : ev X.2.1 = 0 := (mul_eq_zero.mp b).resolve_left hq
    refine ⟨by rw [hb]; ring, by rw [hb]; linear_combination (-1) * a⟩
  · rintro ⟨a, b⟩
    have ha : ev X.2.1 = 0 := by
      have : (2 * φ) * ev X.2.1 = 0 := a
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have h1' : ev X.1 - φ * ev X.2.2 = 0 := by rw [ha] at b; linear_combination (-1) * b
    exact ⟨h1', by rw [ha]; ring, by rw [h1']; ring⟩

theorem sameDir_iff_ell (X Y : ZV) (hX : ell X ≠ p2z) :
    sameDir (proj icoA X) (proj icoA Y) ↔ PD (ell X) (ell Y) := by
  have hp : proj icoA X ≠ zvZero := fun h => hX ((proj_zero_iff X).mp h)
  rw [sameDir_iff_par hp]
  unfold Par PD
  obtain ⟨a1, a2, a3⟩ := ev_proj X
  obtain ⟨b1, b2, b3⟩ := ev_proj Y
  rw [a1, a2, a3, b1, b2, b3, ev_ell1, ev_ell1, ev_ell2, ev_ell2]
  have hφ := Real.goldenRatio_pos
  have hq : (φ ^ 2 + 1) ≠ 0 := by positivity
  constructor
  · rintro ⟨t, ht, e1, e2, -⟩
    have e2' : ev Y.2.1 = t * ev X.2.1 := mul_left_cancel₀ hq (by rw [e2]; ring)
    exact ⟨t, ht, by rw [e2']; ring, by linear_combination (-1) * e1 - (1 + φ) * e2'⟩
  · rintro ⟨t, ht, e1, e2⟩
    have h2 : (2 * φ) ≠ 0 := by positivity
    have e1' : ev Y.2.1 = t * ev X.2.1 := mul_left_cancel₀ h2 (by linear_combination e1)
    refine ⟨t, ht, ?_, by rw [e1']; ring, ?_⟩
    · linear_combination (-1) * e2 - (1 + φ) * e1'
    · linear_combination φ * e2 + φ * (1 + φ) * e1'

theorem angleCount_ico (S : Finset ZV) :
    angleCount icoA S = (((S.image ell).filter (fun v => v ≠ p2z)).image key).card := by
  unfold angleCount
  rw [classCount_eq_card_image _ _ (fun X => key (ell X))]
  · congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨X, ⟨hX, h0⟩, rfl⟩
      exact ⟨ell X, ⟨⟨X, hX, rfl⟩, fun h => h0 ((proj_zero_iff X).mpr h)⟩, rfl⟩
    · rintro ⟨v, ⟨⟨X, hX, rfl⟩, h0⟩, rfl⟩
      exact ⟨X, ⟨hX, fun h => h0 ((proj_zero_iff X).mp h)⟩, rfl⟩
  · intro X hX Y hY
    rw [Finset.mem_filter] at hX hY
    have hx : ell X ≠ p2z := fun h => hX.2 ((proj_zero_iff X).mpr h)
    have hy : ell Y ≠ p2z := fun h => hY.2 ((proj_zero_iff Y).mpr h)
    rw [key_eq_iff hx hy, sameDir_iff_ell X Y hx]

/-! ## The cones -/

/-- `u_j`, `j < 10`, at `36° j`. -/
def uL : List P2 :=
  [((1, 0), (0, 0)), ((0, 0), (1, 0)), ((-1, 0), (0, 1)), ((0, -1), (0, 1)), ((0, -1), (1, 0)),
   ((-1, 0), (0, 0)), ((0, 0), (-1, 0)), ((1, 0), (0, -1)), ((0, 1), (0, -1)), ((0, 1), (-1, 0))]

def u (j : ℕ) : P2 := uL.getD (j % 10) p2z

abbrev C2 := P2 × P2 × P2

instance decEqC2 : DecidableEq C2 :=
  @instDecidableEqProd _ _ (inferInstance : DecidableEq P2)
    (@instDecidableEqProd _ _ (inferInstance : DecidableEq P2) (inferInstance : DecidableEq P2))

def axisC (i : ℕ) : C2 := (p2z, u i, u (i + 2))
def midC (i : ℕ) : C2 := (u i, u (i + 1), u (i + 2))

def conesU : List C2 := (List.range 10).map axisC ++ (List.range 10).map midC

def sc (x : ZP) : ZP := zpMul (0, 2) x
def sc2 (v : P2) : P2 := (sc v.1, sc v.2)
def sc3 (c : C2) : C2 := (sc2 c.1, sc2 c.2.1, sc2 c.2.2)
def ellT (T : Tet) : C2 := (ell T.1, ell T.2.1, ell T.2.2)
def rinvC (c : C2) : C2 := (rinv c.1, rinv c.2.1, rinv c.2.2)

def memC (x : C2) (L : List C2) : Bool := L.any (fun y => @decide (y = x) (decEqC2 y x))

lemma memC_iff {x : C2} {L : List C2} (h : memC x L = true) : x ∈ L := by
  simp only [memC, List.any_eq_true] at h
  obtain ⟨y, hy, e⟩ := h
  rw [← of_decide_eq_true e]; exact hy

def chkBody : Bool := HeptaAngles.icosahedron.body.all (fun T => conesU.any (fun c => memC (ellT T) (perms3 (sc3 c))))
def chkCones : Bool := conesU.all (fun c => HeptaAngles.icosahedron.body.any (fun T => memC (ellT T) (perms3 (sc3 c))))
def chkRinv : Bool := conesU.all (fun c => conesU.any (fun c' => memC (rinvC c) (perms3 c')))

lemma ell_body : ∀ T ∈ HeptaAngles.icosahedron.body, ∃ c ∈ conesU, ellT T ∈ perms3 (sc3 c) := by
  have h : chkBody = true := by decide +kernel
  intro T hT
  obtain ⟨c, hc, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h T hT)
  exact ⟨c, hc, memC_iff e⟩

lemma body_ell : ∀ c ∈ conesU, ∃ T ∈ HeptaAngles.icosahedron.body, ellT T ∈ perms3 (sc3 c) := by
  have h : chkCones = true := by decide +kernel
  intro c hc
  obtain ⟨T, hT, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  exact ⟨T, hT, memC_iff e⟩

lemma rinv_cones : ∀ c ∈ conesU, ∃ c' ∈ conesU, rinvC c ∈ perms3 c' := by
  have h : chkRinv = true := by decide +kernel
  intro c hc
  obtain ⟨c', hc', e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
  exact ⟨c', hc', memC_iff e⟩

/-- The node `m1 c1 + m2 c2 + m3 c3` of a plane cone. -/
def comb2 (m : ℕ × ℕ × ℕ) (c : C2) : P2 :=
  (zpAdd (zpAdd (zpZsmul m.1 c.1.1) (zpZsmul m.2.1 c.2.1.1)) (zpZsmul m.2.2 c.2.2.1),
   zpAdd (zpAdd (zpZsmul m.1 c.1.2) (zpZsmul m.2.1 c.2.1.2)) (zpZsmul m.2.2 c.2.2.2))

lemma ev_comb2 (m : ℕ × ℕ × ℕ) (c : C2) :
    ev (comb2 m c).1 = m.1 * ev c.1.1 + m.2.1 * ev c.2.1.1 + m.2.2 * ev c.2.2.1 ∧
    ev (comb2 m c).2 = m.1 * ev c.1.2 + m.2.1 * ev c.2.1.2 + m.2.2 * ev c.2.2.2 := by
  simp [comb2]

lemma p2_ext {v w : P2} (h1 : ev v.1 = ev w.1) (h2 : ev v.2 = ev w.2) : v = w :=
  Prod.ext (ev_injective h1) (ev_injective h2)

lemma ell_lin (T : Tet) (m : ℕ × ℕ × ℕ) : ell (lin3n T m) = comb2 m (ellT T) := by
  apply p2_ext
  · rw [(ev_comb2 _ _).1]; simp only [ell, lin3n, ev_dot_lin, ellT]
  · rw [(ev_comb2 _ _).2]; simp only [ell, lin3n, ev_dot_lin, ellT]

lemma comb2_perm (m : ℕ × ℕ × ℕ) {c c' : C2} (h : c' ∈ perms3 c) : ∃ m' ∈ perms3 m, comb2 m' c' = comb2 m c := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨m1, m2, m3⟩ := m
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(m1, m2, m3), by simp [perms3], rfl⟩
  · exact ⟨(m1, m3, m2), by simp [perms3], p2_ext (by simp [comb2]; ring) (by simp [comb2]; ring)⟩
  · exact ⟨(m2, m1, m3), by simp [perms3], p2_ext (by simp [comb2]; ring) (by simp [comb2]; ring)⟩
  · exact ⟨(m2, m3, m1), by simp [perms3], p2_ext (by simp [comb2]; ring) (by simp [comb2]; ring)⟩
  · exact ⟨(m3, m1, m2), by simp [perms3], p2_ext (by simp [comb2]; ring) (by simp [comb2]; ring)⟩
  · exact ⟨(m3, m2, m1), by simp [perms3], p2_ext (by simp [comb2]; ring) (by simp [comb2]; ring)⟩

lemma ev_sc (x : ZP) : ev (sc x) = 2 * φ * ev x := by simp only [sc, ev_mul, ev_const]; push_cast; ring

lemma comb2_sc3 (m : ℕ × ℕ × ℕ) (c : C2) : comb2 m (sc3 c) = sc2 (comb2 m c) := by
  apply p2_ext
  · simp only [sc2, sc3, ev_sc, (ev_comb2 _ _).1]; ring
  · simp only [sc2, sc3, ev_sc, (ev_comb2 _ _).2]; ring

lemma rinv_comb2 (m : ℕ × ℕ × ℕ) (c : C2) : rinv (comb2 m c) = comb2 m (rinvC c) := by
  apply p2_ext
  · simp only [rinvC, ev_rinv1, ev_rinv2, (ev_comb2 _ _).1, (ev_comb2 _ _).2]; ring
  · simp only [rinvC, ev_rinv1, ev_rinv2, (ev_comb2 _ _).1, (ev_comb2 _ _).2]; ring

lemma sc2_ne {v : P2} (h : v ≠ p2z) : sc2 v ≠ p2z := by
  intro e
  rw [p2_eq_zero_iff, sc2, ev_sc, ev_sc] at e
  have hp : (2 * φ) ≠ 0 := by have := Real.goldenRatio_pos; positivity
  exact h ((p2_eq_zero_iff v).mpr ⟨(mul_eq_zero.mp e.1).resolve_left hp, (mul_eq_zero.mp e.2).resolve_left hp⟩)

lemma key_sc2 {v : P2} (h : v ≠ p2z) : key (sc2 v) = key v := by
  rw [key_eq_iff (sc2_ne h) h]
  have hp := Real.goldenRatio_pos
  refine ⟨1 / (2 * φ), by positivity, ?_, ?_⟩ <;> simp only [sc2, ev_sc] <;> field_simp

lemma rinv_ne {v : P2} (h : v ≠ p2z) : rinv v ≠ p2z := by
  intro e
  rw [p2_eq_zero_iff, ev_rinv1, ev_rinv2] at e
  apply h
  rw [p2_eq_zero_iff]
  have h1 : ev v.1 = 0 := by linarith [e.2]
  exact ⟨h1, by rw [h1] at e; linarith [e.1]⟩

/-- The plane nodes of whole shell `n`, in the coordinates `u`. -/
def Du (n : ℕ) : Finset P2 :=
  ((conesU.flatMap (fun c => (wcoef n).map (fun m => comb2 m c))).toFinset).filter (fun v => v ≠ p2z)

lemma mem_Du {n : ℕ} {v : P2} : v ∈ Du n ↔ (∃ c ∈ conesU, ∃ m ∈ wcoef n, comb2 m c = v) ∧ v ≠ p2z := by
  simp [Du, List.mem_flatMap]

lemma Du_rinv {n : ℕ} : ∀ v ∈ Du n, rinv v ∈ Du n := by
  intro v hv
  obtain ⟨⟨c, hc, m, hm, rfl⟩, h0⟩ := mem_Du.mp hv
  obtain ⟨c', hc', hp⟩ := rinv_cones c hc
  obtain ⟨m', hm', e⟩ := comb2_perm m (perms3_symm hp)
  refine mem_Du.mpr ⟨⟨c', hc', m', wcoef_perm hm m' hm', ?_⟩, rinv_ne h0⟩
  rw [rinv_comb2, ← e]

theorem aw_ico_slopes (n : ℕ) : aw HeptaAngles.icosahedron n = 10 * (slopes (Du n)).card := by
  unfold aw
  have hax : HeptaAngles.icosahedron.axis = icoA := rfl
  rw [hax, angleCount_ico, ← card_image_key (Du n) (fun v hv => (mem_Du.mp hv).2) Du_rinv]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨v, ⟨⟨X, hX, rfl⟩, h0⟩, rfl⟩
    obtain ⟨T, hT, m, hm, rfl⟩ := (mem_wnodes _ _ _).mp hX
    obtain ⟨c, hc, hp⟩ := ell_body T hT
    obtain ⟨m', hm', e⟩ := comb2_perm m (perms3_symm hp)
    rw [ell_lin, ← e, comb2_sc3] at h0 ⊢
    have h0' : comb2 m' c ≠ p2z := fun h => h0 (by rw [h]; simp [sc2, sc, p2z, zpMul])
    exact ⟨comb2 m' c, mem_Du.mpr ⟨⟨c, hc, m', wcoef_perm hm m' hm', rfl⟩, h0'⟩, (key_sc2 h0').symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨⟨c, hc, m, hm, rfl⟩, h0⟩ := mem_Du.mp hv
    obtain ⟨T, hT, hp⟩ := body_ell c hc
    obtain ⟨m', hm', e⟩ := comb2_perm m hp
    refine ⟨ell (lin3n T m'), ⟨⟨lin3n T m', (mem_wnodes _ _ _).mpr ⟨T, hT, m', wcoef_perm hm m' hm', rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · rw [ell_lin, e, comb2_sc3]; exact sc2_ne h0
    · rw [ell_lin, e, comb2_sc3, key_sc2 h0]

end HeptaFormula.Ico
