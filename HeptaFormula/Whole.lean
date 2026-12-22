module

public import HeptaFormula.Cube
public import HeptaAngles.Whole

@[expose] public section

/-!
# Whole shells (with the turned window pieces): the octahedron, cube and tetrahedron formulas for every shell

`aw s n` counts the distinct angles round the axis of all corners of whole shell `n` (`HeptaAngles.Whole`: the shell pieces
and the turned window pieces that come in with shell `n`, paper #126 Theorems 7(b) and 8). The coefficient triples of the
turned pieces are `2k + o'` with `k` a composition of `n - 1` and `o'` in `woffs`; their parities (`wcoef_par`) add two kinds
to those of the shell pieces: all entries even and at least 2 with sum `2n + 4`, and one odd entry with sum `2n + 1`.

* `octahedron_whole`: `aw octahedron n = fO n`. The projected pairs of the new kinds satisfy the same rule as before
  (`wcoef_proj`), so the presence rule and the count are unchanged.
* `cube_whole`: `aw cube n = fC n`. The new kinds fill the same pairs of a sector (`fillW_t1` to `fillW_t4`).
* `tetrahedron_whole`: `aw tetrahedron n = fTW n`. In the piece opposite the axis corner the triples of sum `2n + 1` with
  the odd entry at that corner give a new class of directions, `p + q` even, `p + q ≤ 2n`, `p + q ≡ 2n + 4 (mod 6)`
  (`presTW`), and the count gains that class.

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula

/-! ## The coefficient triples of a whole shell -/

/-- The parities of a coefficient triple of whole shell `n`. -/
lemma wcoef_par {n a b c : ℕ} (h : (a, b, c) ∈ wcoef n) :
    (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ a + b + c ≤ 2 * n + 2) ∨
    (a + b + c = 2 * n + 3 ∧ ((a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0) ∨
        (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1))) ∨
    (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a + b + c = 2 * n + 4) ∨
    (a + b + c = 2 * n + 1 ∧ ((a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0) ∨
        (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1))) := by
  rcases (mem_wcoef n _).mp h with hm | ⟨n', rfl, ⟨k1, k2, k3⟩, hk, o, ho, hm⟩
  · rcases Mn_par hm with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rw [mem_comps] at hk
    simp only [Prod.mk.injEq] at hm hk
    obtain ⟨rfl, rfl, rfl⟩ := hm
    simp only [woffs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- The outer corners of shell `n` are corners of whole shell `n`. -/
lemma wcoef_of_out {n : ℕ} {m : ℕ × ℕ × ℕ} (h : MnO n m) : m ∈ wcoef n := by
  obtain ⟨k, hk, o, ho, rfl⟩ := h
  exact (mem_wcoef n _).mpr (Or.inl ⟨k, hk, o, List.mem_cons_of_mem _ ho, rfl⟩)

lemma wcoef_perm {n : ℕ} {m : ℕ × ℕ × ℕ} (h : m ∈ wcoef n) : ∀ m' ∈ perms3 m, m' ∈ wcoef n := by
  obtain ⟨a, b, c⟩ := m
  intro m' hm'
  simp only [perms3, List.mem_cons, List.not_mem_nil, or_false] at hm'
  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact wcoef_swap23 h
  · exact wcoef_swap12 h
  · exact wcoef_swap23 (wcoef_swap12 h)
  · exact wcoef_swap12 (wcoef_swap23 h)
  · exact wcoef_swap12 (wcoef_swap23 (wcoef_swap12 h))

/-! ## Octahedron -/

/-- The pairs `(m2, m3)` of whole shell `n` obey the rule of the shell pieces. -/
lemma wcoef_proj {n m1 m2 m3 : ℕ} (h : (m1, m2, m3) ∈ wcoef n) :
    (m2 % 2 = 0 ∧ m3 % 2 = 0 ∧ m2 + m3 ≤ 2 * n + 2) ∨ ((m2 + m3) % 2 = 1 ∧ m2 + m3 ≤ 2 * n + 3) := by
  have := wcoef_par h; omega

/-- Every node of whole shell `n` is `(± m1, ± m2, ± m3)`. -/
lemma nodes_octW {n : ℕ} {X : ZV} (hX : X ∈ wnodes octBody n) :
    ∃ s1 s2 s3 : ℤ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ ∃ m1 m2 m3 : ℕ,
      (m1, m2, m3) ∈ wcoef n ∧ X = (((m1 : ℤ) * s1, 0), ((m2 : ℤ) * s2, 0), ((m3 : ℤ) * s3, 0)) := by
  obtain ⟨T, hT, ⟨m1, m2, m3⟩, hm, rfl⟩ := (mem_wnodes _ _ _).mp hX
  obtain ⟨s1, s2, s3, h1, h2, h3, rfl⟩ := (mem_octBody T).mp hT
  exact ⟨s1, s2, s3, h1, h2, h3, m1, m2, m3, hm, lin_oct _ _ _ _ _ _⟩

theorem image_kOW (n : ℕ) (S : Finset ZV) (hsub : ∀ X ∈ S, X ∈ wnodes octBody n)
    (hsup : ∀ X, X ∈ outerNodes octBody n → X ∈ S) :
    (S.filter (fun X => proj octahedron.axis X ≠ zvZero)).image kO = anglesO n := by
  ext ⟨s, t, p, q⟩
  simp only [Finset.mem_image, Finset.mem_filter, anglesO, Finset.mem_union, Finset.mem_product,
    mem_pm, mem_sector _ _ (presO_le n)]
  constructor
  · rintro ⟨X, ⟨hX, h0⟩, hk⟩
    obtain ⟨s1, s2, s3, h1, h2, h3, m1, m2, m3, hM, rfl⟩ := nodes_octW (hsub X hX)
    simp only [kO, key2, natAbs_pm_mul _ h2, natAbs_pm_mul _ h3, Prod.mk.injEq] at hk
    obtain ⟨hs, ht, hr⟩ := hk
    have hne : ¬ (m2 = 0 ∧ m3 = 0) := by
      rintro ⟨rfl, rfl⟩
      apply h0
      rw [proj_oct]
      simp [zvZero]
    obtain ⟨g, hg, hc, e2, e3⟩ := red_spec m2 m3 hne
    rw [hr] at hc e2 e3
    simp only at hc e2 e3
    rcases Nat.eq_zero_or_pos p with hp | hp
    · left
      subst hp
      have hq1 : q = 1 := by simpa using hc
      subst hq1
      have hm2 : m2 = 0 := by rw [e2]; simp
      have hm3 : 0 < m3 := by omega
      subst hm2
      rw [sign_pm_mul _ h3 _ hm3] at ht
      simp only [Nat.cast_zero, zero_mul, Int.sign_zero] at hs
      subst hs ht
      rcases h3 with rfl | rfl <;> simp [axis4]
    rcases Nat.eq_zero_or_pos q with hq | hq
    · left
      subst hq
      have hp1 : p = 1 := by simpa using hc
      subst hp1
      have hm3 : m3 = 0 := by rw [e3]; simp
      have hm2 : 0 < m2 := by omega
      subst hm3
      rw [sign_pm_mul _ h2 _ hm2] at hs
      simp only [Nat.cast_zero, zero_mul, Int.sign_zero] at ht
      subst hs ht
      rcases h2 with rfl | rfl <;> simp [axis4]
    · right
      have hm2 : 0 < m2 := by rw [e2]; exact Nat.mul_pos hg hp
      have hm3 : 0 < m3 := by rw [e3]; exact Nat.mul_pos hg hq
      rw [sign_pm_mul _ h2 _ hm2] at hs
      rw [sign_pm_mul _ h3 _ hm3] at ht
      subst hs ht
      refine ⟨h2, h3, hp, hq, hc, ?_⟩
      have := wcoef_proj hM
      rw [e2, e3] at this
      exact pres_only_if n g p q hc hg this
  · rintro (hax | ⟨hs, ht, hp, hq, hc, hpr⟩)
    · simp only [axis4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hax
      have hM2 : MnO n (2 * n, 2, 0) := ⟨(n, 0, 0), by rw [mem_comps]; simp, (0, 2, 0), by simp [offsOut], by simp⟩
      have hM3 : MnO n (2 * n, 0, 2) := ⟨(n, 0, 0), by rw [mem_comps]; simp, (0, 0, 2), by simp [offsOut], by simp⟩
      have r20 : red (2, 0) = (1, 0) := by decide
      have r02 : red (0, 2) = (0, 1) := by decide
      rcases hax with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨_, ⟨hsup _ (outer_oct (s1 := 1) (s2 := 1) (s3 := 1) (by simp) (by simp) (by simp) hM2), ?_⟩, ?_⟩
        · rw [proj_oct]; simp [zvZero]
        · simp [kO, key2, r20]
      · refine ⟨_, ⟨hsup _ (outer_oct (s1 := 1) (s2 := -1) (s3 := 1) (by simp) (by simp) (by simp) hM2), ?_⟩, ?_⟩
        · rw [proj_oct]; simp [zvZero]
        · simp [kO, key2, r20]
      · refine ⟨_, ⟨hsup _ (outer_oct (s1 := 1) (s2 := 1) (s3 := 1) (by simp) (by simp) (by simp) hM3), ?_⟩, ?_⟩
        · rw [proj_oct]; simp [zvZero]
        · simp [kO, key2, r02]
      · refine ⟨_, ⟨hsup _ (outer_oct (s1 := 1) (s2 := 1) (s3 := -1) (by simp) (by simp) (by simp) hM3), ?_⟩, ?_⟩
        · rw [proj_oct]; simp [zvZero]
        · simp [kO, key2, r02]
    · obtain ⟨g, m1, hg, hM⟩ := pres_if n p q hp hq hpr
      have hgp : 0 < g * p := Nat.mul_pos hg hp
      have hgq : 0 < g * q := Nat.mul_pos hg hq
      refine ⟨_, ⟨hsup _ (outer_oct (s1 := 1) (by simp) hs ht hM), ?_⟩, ?_⟩
      · rw [proj_oct]
        intro e
        simp only [zvZero, Prod.mk.injEq] at e
        have := e.2.1.1
        rcases hs with rfl | rfl <;> simp at this <;> omega
      · simp only [kO, key2, natAbs_pm_mul _ hs, natAbs_pm_mul _ ht, sign_pm_mul _ hs _ hgp, sign_pm_mul _ ht _ hgq,
          red_mul g p q hg hc]


/-- The count for any set of nodes between the outer corners and all corners of shell `n`. -/
theorem angleCount_octW (n : ℕ) (S : Finset ZV) (hsub : ∀ X ∈ S, X ∈ wnodes octBody n)
    (hsup : ∀ X, X ∈ outerNodes octBody n → X ∈ S) : angleCount octahedron.axis S = fO n := by
  have hk : ∀ X ∈ S.filter (fun X => proj octahedron.axis X ≠ zvZero),
      ∀ Y ∈ S.filter (fun X => proj octahedron.axis X ≠ zvZero),
      kO X = kO Y ↔ sameDir (proj octahedron.axis X) (proj octahedron.axis Y) := by
    intro X hX Y hY
    rw [Finset.mem_filter] at hX hY
    obtain ⟨hX, hX0⟩ := hX
    obtain ⟨hY, hY0⟩ := hY
    obtain ⟨s1, s2, s3, -, -, -, m1, m2, m3, -, rfl⟩ := nodes_octW (hsub X hX)
    obtain ⟨t1, t2, t3, -, -, -, l1, l2, l3, -, rfl⟩ := nodes_octW (hsub Y hY)
    rw [proj_oct] at hX0 hY0 ⊢
    rw [proj_oct]
    simp only [kO]
    rw [sameDir_int]
    apply key2_eq_iff
    · rintro ⟨e1, e2⟩; apply hX0; simp [zvZero, e1, e2]
    · rintro ⟨e1, e2⟩; apply hY0; simp [zvZero, e1, e2]
  unfold angleCount
  rw [classCount_eq_card_image _ _ kO hk, image_kOW n S hsub hsup, card_anglesO, card_sector _ _ (presO_le n), sum_presO]
  unfold fO
  ring


/-- Octahedron, whole shells: the number of distinct angles of whole shell `n` is the formula, for every `n`. -/
theorem octahedron_whole (n : ℕ) : aw octahedron n = fO n :=
  angleCount_octW n _ (fun _ hX => List.mem_toFinset.mp hX)
    (fun _ hX => List.mem_toFinset.mpr (outer_sub_wnodes _ _ hX))

/-! ## Solids with axis `(1, 1, 1)` -/

/-- The projected nodes of whole shell `n` of the pieces `B`. -/
def DpW (n : ℕ) (B : List Cone2) (v : ℤ × ℤ) : Prop := ∃ c ∈ B, ∃ m ∈ wcoef n, v = comb m c

lemma DpW_map {M : Mat} {B B' : List Cone2} (h : mapsTo M B B' = true) {n : ℕ} {v : ℤ × ℤ} (hv : DpW n B v) :
    DpW n B' (app M v) := by
  obtain ⟨c, hc, m, hm, rfl⟩ := hv
  simp only [mapsTo, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨c', hc', hp⟩ := h c hc
  obtain ⟨m', hm', e⟩ := comb_perm m hp
  exact ⟨c', hc', m', wcoef_perm hm m' hm', by rw [app_comb, e]⟩

lemma DpW_map_inv {M : Mat} {B B' : List Cone2} (h : mapsOnto M B B' = true) {n : ℕ} {w : ℤ × ℤ}
    (hw : DpW n B' w) : ∃ v, DpW n B v ∧ app M v = w := by
  obtain ⟨c', hc', m, hm, rfl⟩ := hw
  simp only [mapsOnto, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hc, hp⟩ := h c' hc'
  obtain ⟨m', hm', e⟩ := comb_perm m (perms3_symm hp)
  exact ⟨comb m' c, ⟨c, hc, m', wcoef_perm hm m' hm', rfl⟩, by rw [app_comb, e]⟩

lemma DpW_of_out {n : ℕ} {B : List Cone2} {w : ℤ × ℤ} (h : Dp offsOut n B w) : DpW n B w := by
  obtain ⟨c, hc, m, hm, rfl⟩ := h
  exact ⟨c, hc, m, wcoef_of_out hm, rfl⟩

lemma wnodes_emb {BI : List IT} {n : ℕ} {X : ZV} (hX : X ∈ wnodes (BI.map embT) n) :
    ∃ t ∈ BI, ∃ m ∈ wcoef n, X = embV (lin3 t m) := by
  obtain ⟨T, hT, m, hm, rfl⟩ := (mem_wnodes _ _ _).mp hX
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
  exact ⟨t, ht, m, hm, lin_emb _ _ _ _⟩

lemma emb_wnodes {BI : List IT} {n : ℕ} {t : IT} (ht : t ∈ BI) {m : ℕ × ℕ × ℕ} (hm : m ∈ wcoef n) :
    embV (lin3 t m) ∈ wnodes (BI.map embT) n :=
  (mem_wnodes _ _ _).mpr ⟨embT t, List.mem_map_of_mem ht, m, hm, lin_emb _ _ _ _⟩

/-- The angle count of the nodes of whole shell `n` of a solid with axis `(1, 1, 1)` and integer body pieces `BI`:
sectors times reduced pairs. -/
theorem angleCount_111W (BI : List IT) (n : ℕ)
    (Ms : List Mat) (hnd : Ms.Nodup) (hdet : ∀ M ∈ Ms, det M ≠ 0)
    (hdisj : ∀ v, ∀ M ∈ Ms, ∀ M' ∈ Ms, inSec M v → inSec M' v → M = M')
    (cover : ∀ v : ℤ × ℤ, v ≠ (0, 0) → ∃ M ∈ Ms, inSec M v)
    (B' : List Cone2) (h1 : ∀ M ∈ Ms, mapsTo M (BI.map cone2) B' = true)
    (h2 : ∀ M ∈ Ms, mapsOnto M (BI.map cone2) B' = true) (R : Finset (ℕ × ℕ))
    (hR1 : ∀ w, DpW n B' w → 0 < w.1 → 0 ≤ w.2 → redZ w ∈ R)
    (hR2 : ∀ r ∈ R, ∃ w, DpW n B' w ∧ 0 < w.1 ∧ 0 ≤ w.2 ∧ redZ w = r) :
    angleCount ax111 (wnodes (BI.map embT) n).toFinset = Ms.length * R.card := by
  have hsub : ∀ X ∈ (wnodes (BI.map embT) n).toFinset, ∃ t ∈ BI, ∃ m ∈ wcoef n, X = embV (lin3 t m) :=
    fun X hX => wnodes_emb (List.mem_toFinset.mp hX)
  have hk : ∀ X ∈ (wnodes (BI.map embT) n).toFinset.filter (fun X => proj ax111 X ≠ zvZero),
      ∀ Y ∈ (wnodes (BI.map embT) n).toFinset.filter (fun X => proj ax111 X ≠ zvZero),
      secKey Ms (pxy X) = secKey Ms (pxy Y) ↔ sameDir (proj ax111 X) (proj ax111 Y) := by
    intro X hX Y hY
    rw [Finset.mem_filter] at hX hY
    obtain ⟨t, -, m, -, rfl⟩ := hsub X hX.1
    obtain ⟨t', -, m', -, rfl⟩ := hsub Y hY.1
    have hx := (proj_111_ne _).mp hX.2
    have hy := (proj_111_ne _).mp hY.2
    rw [sameDir_111 _ _ hx]
    exact secKey_eq_iff Ms hdet _ _ (cover _ hx) (cover _ hy)
  unfold angleCount
  rw [classCount_eq_card_image _ _ (fun X => secKey Ms (pxy X)) hk]
  have himg : ((wnodes (BI.map embT) n).toFinset.filter (fun X => proj ax111 X ≠ zvZero)).image
        (fun X => secKey Ms (pxy X))
      = (((wnodes (BI.map embT) n).toFinset.image pxy).filter (fun v => v ≠ (0, 0))).image (secKey Ms) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨X, ⟨hX, h0⟩, rfl⟩
      obtain ⟨t, -, m, -, rfl⟩ := hsub X hX
      exact ⟨_, ⟨⟨_, hX, rfl⟩, (proj_111_ne _).mp h0⟩, rfl⟩
    · rintro ⟨v, ⟨⟨X, hX, rfl⟩, h0⟩, rfl⟩
      obtain ⟨t, -, m, -, rfl⟩ := hsub X hX
      exact ⟨_, ⟨hX, (proj_111_ne _).mpr h0⟩, rfl⟩
  rw [himg, secKey_image Ms hdisj ((wnodes (BI.map embT) n).toFinset.image pxy) (DpW n (BI.map cone2))
    (DpW n (BI.map cone2)) (DpW n B') (DpW n B') R ?_ ?_ cover ?_ ?_ hR1 hR2, card_secKey_image Ms hnd]
  · intro v hv
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨t, ht, m, hm, rfl⟩ := hsub X hX
    exact ⟨cone2 t, List.mem_map_of_mem ht, m, hm, pxy_lin3 t m⟩
  · rintro v ⟨c, hc, m, hm, rfl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (emb_wnodes ht hm), pxy_lin3 t m⟩
  · intro M hM v hv
    exact DpW_map (h1 M hM) hv
  · intro M hM w hw
    exact DpW_map_inv (h2 M hM) hw

/-! ## Cube -/

lemma fillW_t1 {n m1 m2 m3 : ℕ} (h : (m1, m2, m3) ∈ wcoef n) : fillC n m1 (2 * m3) := by
  have := wcoef_par h; unfold fillC; omega

lemma fillW_t2 {n m1 m2 m3 : ℕ} (h : (m1, m2, m3) ∈ wcoef n) : fillC n (m1 + 2 * m3) (2 * m2) := by
  have := wcoef_par h; unfold fillC; omega

lemma fillW_t3 {n m1 m2 m3 : ℕ} (h : (m1, m2, m3) ∈ wcoef n) : fillC n (2 * m3) (m1 + 2 * m2) := by
  have := wcoef_par h; unfold fillC; omega

lemma fillW_t4 {n m1 m2 m3 : ℕ} (h : (m1, m2, m3) ∈ wcoef n) : fillC n (2 * m2) m1 := by
  have := wcoef_par h; unfold fillC; omega

theorem cubeW_R1 (n : ℕ) : ∀ w, DpW n cubeE w → 0 < w.1 → 0 ≤ w.2 → redZ w ∈ pairsC n := by
  rintro w ⟨c, hc, ⟨m1, m2, m3⟩, hm, rfl⟩ h1 h2
  rcases cubeE_class c hc with ht | hneg | hneg
  · simp only [cubeTypes, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have e : comb (m1, m2, m3) ((4, 0), (0, 0), 0, 8) = (4 * ((m1 : ℕ) : ℤ), 4 * ((2 * m3 : ℕ) : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> push_cast <;> ring
      rw [e] at h1 ⊢
      rw [redZ_four]
      apply mem_pairsC_of n _ _ (by simp only at h1; omega)
      rintro g p q hg hcp e1 e2
      have := fillW_t1 hm
      rw [e1, e2] at this
      exact presC_only_if n g p q hcp hg this
    · have e : comb (m1, m2, m3) ((4, 0), (0, 8), 8, 0) = (4 * ((m1 + 2 * m3 : ℕ) : ℤ), 4 * ((2 * m2 : ℕ) : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> push_cast <;> ring
      rw [e] at h1 ⊢
      rw [redZ_four]
      apply mem_pairsC_of n _ _ (by simp only at h1; omega)
      rintro g p q hg hcp e1 e2
      have := fillW_t2 hm
      rw [e1, e2] at this
      exact presC_only_if n g p q hcp hg this
    · have e : comb (m1, m2, m3) ((0, 4), (0, 8), 8, 0) = (4 * ((2 * m3 : ℕ) : ℤ), 4 * ((m1 + 2 * m2 : ℕ) : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> push_cast <;> ring
      rw [e] at h1 ⊢
      rw [redZ_four]
      apply mem_pairsC_of n _ _ (by simp only at h1; omega)
      rintro g p q hg hcp e1 e2
      have := fillW_t3 hm
      rw [e1, e2] at this
      exact presC_only_if n g p q hcp hg this
    · have e : comb (m1, m2, m3) ((0, 4), (8, 0), 0, 0) = (4 * ((2 * m2 : ℕ) : ℤ), 4 * ((m1 : ℕ) : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> push_cast <;> ring
      rw [e] at h1 ⊢
      rw [redZ_four]
      apply mem_pairsC_of n _ _ (by simp only at h1; omega)
      rintro g p q hg hcp e1 e2
      have := fillW_t4 hm
      rw [e1, e2] at this
      exact presC_only_if n g p q hcp hg this
  · exfalso
    have := comb_fst_nonpos (m1, m2, m3) c hneg
    omega
  · have := comb_snd_nonpos (m1, m2, m3) c hneg
    rw [redZ_ray _ h1 (by omega)]
    exact Finset.mem_insert_self _ _

/-- Cube, whole shells: the number of distinct angles of whole shell `n` is the formula, for every `n`. -/
theorem cube_whole (n : ℕ) : aw cube n = fC n := by
  show angleCount ax111 (wnodes (cubeI.map embT) n).toFinset = fC n
  rw [angleCount_111W cubeI n Ms6 Ms6_nodup Ms6_det Ms6_disj Ms6_cover cubeE cube_mapsTo cube_mapsOnto
    (pairsC n) (cubeW_R1 n) (fun r hr => by obtain ⟨w, hw, h⟩ := cube_R2 n r hr; exact ⟨w, DpW_of_out hw, h⟩),
    card_pairsC]
  rfl

/-! ## Tetrahedron -/

/-- Tetrahedron, whole shells. -/
def fTW (n : ℕ) : ℕ :=
  3 * (1 + psi n + phiSum (n + 2) (2 * n) (fun m => isEven m && (m % 6 == (2 * n) % 6 || m % 6 == (2 * n + 4) % 6)))

/-- The sums `m = p + q` of the reduced pairs present in a sector of whole shell `n`: those of the shell pieces, and the
new class `m` even, `m ≤ 2n`, `m ≡ 2n + 4 (mod 6)` of the turned pieces. -/
def presTW (n m : ℕ) : Prop := presT n m ∨ (m % 2 = 0 ∧ m ≤ 2 * n ∧ m % 6 = (2 * n + 4) % 6)

instance (n : ℕ) : DecidablePred (presTW n) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

lemma presTW_le (n : ℕ) : ∀ m, presTW n m → m ≤ 2 * n + 3 := by
  intro m h
  unfold presTW presT at h; omega

/-- Presence, only if, pieces holding the axis corner. -/
theorem presTW_only_if_A (n g p q m1 : ℕ) (hc : Nat.Coprime p q) (hg : 0 < g) (h : (m1, g * p, g * q) ∈ wcoef n) :
    presTW n (p + q) :=
  Or.inl (presT_of_presO (pres_only_if n g p q hc hg (wcoef_proj h)))

/-- Presence, only if, the piece opposite the axis corner: the node `(g p + c) T1 + (g q + c) T2 + c T3`. -/
theorem presTW_only_if_B (n g p q c : ℕ) (hc : Nat.Coprime p q) (hg : 0 < g)
    (h : (g * p + c, g * q + c, c) ∈ wcoef n) : presTW n (p + q) := by
  have hadd : g * (p + q) = g * p + g * q := Nat.mul_add g p q
  have hle : p + q ≤ g * (p + q) := Nat.le_mul_of_pos_left _ hg
  have odd3 : (g * p) % 2 = 1 → (g * q) % 2 = 1 → (g = 1 ∨ 3 * (p + q) ≤ g * (p + q)) := by
    intro hgp _
    have hg1 := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hgp)).1
    rcases Nat.lt_or_ge g 3 with hlt | hge
    · left; omega
    · right; exact Nat.mul_le_mul_right _ hge
  rcases wcoef_par h with ⟨h1, h2, h3, h4⟩ | ⟨h0, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ |
      ⟨h1, h2, h3, -, -, h6, h4⟩ | ⟨h0, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inl ⟨by omega, by omega, by omega⟩)))
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inr ⟨by omega, by omega⟩)))
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inr ⟨by omega, by omega⟩)))
  · rcases odd3 (by omega) (by omega) with rfl | h3g
    · unfold presTW presT; omega
    · unfold presTW presT; omega
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inl ⟨by omega, by omega, by omega⟩)))
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inr ⟨by omega, by omega⟩)))
  · exact Or.inl (presT_of_presO (pres_only_if n g p q hc hg (Or.inr ⟨by omega, by omega⟩)))
  · rcases odd3 (by omega) (by omega) with rfl | h3g
    · unfold presTW presT; omega
    · unfold presTW presT; omega

/-- Presence, if: a node of a piece holding the axis corner, or of the piece opposite it (a turned piece for the new
class). -/
theorem presTW_if (n p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hc : Nat.Coprime p q) (h : presTW n (p + q)) :
    (∃ g m1, 0 < g ∧ (m1, g * p, g * q) ∈ wcoef n) ∨ (∃ c, (p + c, q + c, c) ∈ wcoef n) := by
  rcases h with h | h
  · rcases presT_if n p q hp hq hc h with ⟨g, m1, hg, hM⟩ | ⟨c, hM⟩
    · exact Or.inl ⟨g, m1, hg, wcoef_of_out hM⟩
    · exact Or.inr ⟨c, wcoef_of_out hM⟩
  · right
    obtain ⟨hp1, hq1⟩ := odd_of_coprime_even_sum hc h.1
    refine ⟨(2 * n + 1 - (p + q)) / 3, (mem_wcoef n _).mpr (Or.inr ⟨n - 1, by omega,
      ((p + (2 * n + 1 - (p + q)) / 3 - 2) / 2, (q + (2 * n + 1 - (p + q)) / 3) / 2,
        ((2 * n + 1 - (p + q)) / 3 - 1) / 2), by rw [mem_comps]; simp only; omega, (2, 0, 1), by simp [woffs], ?_⟩)⟩
    simp only [Prod.mk.injEq]; omega

/-! ## The reduced pairs of a sector -/

/-- The reduced pairs of the sector of whole shell `n`. -/
def pairsTW (n : ℕ) : Finset (ℕ × ℕ) := insert (1, 0) (sector (2 * n + 3) (presTW n))

lemma mem_pairsTW_of (n a b : ℕ) (ha : 0 < a)
    (h : ∀ g p q, 0 < g → Nat.Coprime p q → a = g * p → b = g * q → presTW n (p + q)) : red (a, b) ∈ pairsTW n := by
  unfold pairsTW
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [red_zero_right a ha]; exact Finset.mem_insert_self _ _
  · obtain ⟨g, hg, hc, e1, e2⟩ := red_spec a b (by omega)
    apply Finset.mem_insert_of_mem
    rw [show red (a, b) = ((red (a, b)).1, (red (a, b)).2) from rfl, mem_sector _ _ (presTW_le n)]
    refine ⟨?_, ?_, hc, h g _ _ hg hc e1 e2⟩
    · rcases Nat.eq_zero_or_pos (red (a, b)).1 with h0 | h0
      · rw [h0] at e1; omega
      · exact h0
    · rcases Nat.eq_zero_or_pos (red (a, b)).2 with h0 | h0
      · rw [h0] at e2; omega
      · exact h0


theorem tetW_R1 (n : ℕ) : ∀ w, DpW n tetB2 w → 0 < w.1 → 0 ≤ w.2 → redZ w ∈ pairsTW n := by
  rintro w ⟨c, hc, ⟨m1, m2, m3⟩, hm, rfl⟩ h1 h2
  simp only [tetB2, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [comb] at h1 h2 ⊢
  · have e : ((m1 : ℤ) * 0 + m2 * 2 + m3 * 0, (m1 : ℤ) * 0 + m2 * 0 + m3 * 2) = (2 * (m2 : ℤ), 2 * (m3 : ℤ)) := by
      simp only [Prod.mk.injEq]; constructor <;> ring
    rw [e, redZ_two]
    apply mem_pairsTW_of n m2 m3 (by omega)
    rintro g p q hg hcp rfl rfl
    exact presTW_only_if_A n g p q m1 hcp hg hm
  · have hm3 : m3 = 0 := by omega
    subst hm3
    have e : ((m1 : ℤ) * 0 + m2 * 2 + ((0 : ℕ) : ℤ) * -2, (m1 : ℤ) * 0 + m2 * 0 + ((0 : ℕ) : ℤ) * -2)
        = (2 * (m2 : ℤ), 2 * ((0 : ℕ) : ℤ)) := by
      simp only [Prod.mk.injEq]; constructor <;> push_cast <;> ring
    rw [e, redZ_two]
    apply mem_pairsTW_of n m2 0 (by omega)
    rintro g p q hg hcp rfl e0
    rw [e0] at hm
    exact presTW_only_if_A n g p q m1 hcp hg hm
  · exfalso; omega
  · obtain ⟨a, rfl⟩ : ∃ a, m1 = a + m3 := ⟨m1 - m3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, m2 = b + m3 := ⟨m2 - m3, by omega⟩
    have e : (((a + m3 : ℕ) : ℤ) * 2 + ((b + m3 : ℕ) : ℤ) * 0 + (m3 : ℤ) * -2,
        ((a + m3 : ℕ) : ℤ) * 0 + ((b + m3 : ℕ) : ℤ) * 2 + (m3 : ℤ) * -2) = (2 * (a : ℤ), 2 * (b : ℤ)) := by
      simp only [Prod.mk.injEq]; constructor <;> push_cast <;> ring
    rw [e, redZ_two]
    apply mem_pairsTW_of n a b (by push_cast at h1; omega)
    rintro g p q hg hcp rfl rfl
    exact presTW_only_if_B n g p q m3 hcp hg hm

theorem tetW_R2 (n : ℕ) : ∀ r ∈ pairsTW n, ∃ w, DpW n tetB2 w ∧ 0 < w.1 ∧ 0 ≤ w.2 ∧ redZ w = r := by
  rintro ⟨p, q⟩ hr
  unfold pairsTW at hr
  rw [Finset.mem_insert, mem_sector _ _ (presTW_le n)] at hr
  rcases hr with hr | ⟨hp, hq, hc, hpr⟩
  · obtain ⟨w, hw, h⟩ := tet_R2 n (p, q) (by unfold pairsT; rw [hr]; exact Finset.mem_insert_self _ _)
    exact ⟨w, DpW_of_out hw, h⟩
  · rcases presTW_if n p q hp hq hc hpr with ⟨g, m1, hg, hM⟩ | ⟨c, hM⟩
    · have e : comb (m1, g * p, g * q) ((0, 0), (2, 0), (0, 2)) = (2 * ((g * p : ℕ) : ℤ), 2 * ((g * q : ℕ) : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> ring
      have hgp : 0 < g * p := Nat.mul_pos hg hp
      refine ⟨comb (m1, g * p, g * q) ((0, 0), (2, 0), (0, 2)), ⟨_, by simp [tetB2], _, hM, rfl⟩, ?_, ?_, ?_⟩
      · rw [e]; simp only; omega
      · rw [e]; simp only; omega
      · rw [e, redZ_two, red_mul g p q hg hc]
    · have e : comb (p + c, q + c, c) ((2, 0), (0, 2), (-2, -2)) = (2 * (p : ℤ), 2 * (q : ℤ)) := by
        simp only [comb, Prod.mk.injEq]; constructor <;> push_cast <;> ring
      refine ⟨comb (p + c, q + c, c) ((2, 0), (0, 2), (-2, -2)), ⟨_, by simp [tetB2], _, hM, rfl⟩, ?_, ?_, ?_⟩
      · rw [e]; simp only; omega
      · rw [e]; simp only; omega
      · rw [e, redZ_two]
        have := red_mul 1 p q (by norm_num) hc
        rwa [one_mul, one_mul] at this

/-! ## The count -/

theorem sum_presTW (n : ℕ) :
    ∑ m ∈ (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ presTW n m), Nat.totient m
      = psi n + phiSum (n + 2) (2 * n) (fun m => isEven m && (m % 6 == (2 * n) % 6 || m % 6 == (2 * n + 4) % 6)) := by
  have hset : (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ presTW n m)
      = (Finset.range (n + 1 + 1)).filter (fun m => 2 ≤ m ∧ anyM m = true) ∪
        (Finset.range (2 * n + 3 + 1)).filter (fun m => n + 2 ≤ m ∧ isOdd m = true) ∪
        (Finset.range (2 * n + 1)).filter
          (fun m => n + 2 ≤ m ∧ (isEven m && (m % 6 == (2 * n) % 6 || m % 6 == (2 * n + 4) % 6)) = true) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, isEven, isOdd, anyM, beq_iff_eq, Bool.or_eq_true,
      Bool.and_eq_true, and_true]
    unfold presTW presT
    omega
  have d1 : Disjoint ((Finset.range (n + 1 + 1)).filter (fun m => 2 ≤ m ∧ anyM m = true))
      ((Finset.range (2 * n + 3 + 1)).filter (fun m => n + 2 ≤ m ∧ isOdd m = true)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, isOdd, anyM, beq_iff_eq] at h1 h2
    omega
  have d2 : Disjoint ((Finset.range (n + 1 + 1)).filter (fun m => 2 ≤ m ∧ anyM m = true) ∪
      (Finset.range (2 * n + 3 + 1)).filter (fun m => n + 2 ≤ m ∧ isOdd m = true))
      ((Finset.range (2 * n + 1)).filter (fun m => n + 2 ≤ m ∧ (isEven m && (m % 6 == (2 * n) % 6 || m % 6 == (2 * n + 4) % 6)) = true)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, isEven, isOdd, beq_iff_eq, Bool.or_eq_true,
      Bool.and_eq_true] at h1 h2
    omega
  unfold psi
  rw [phiSum_eq, phiSum_eq, phiSum_eq, hset, Finset.sum_union d2, Finset.sum_union d1]

theorem card_pairsTW (n : ℕ) :
    (pairsTW n).card = 1 + psi n + phiSum (n + 2) (2 * n) (fun m => isEven m && (m % 6 == (2 * n) % 6 || m % 6 == (2 * n + 4) % 6)) := by
  unfold pairsTW
  rw [Finset.card_insert_of_notMem, card_sector _ _ (presTW_le n), sum_presTW]
  · ring
  · rw [mem_sector _ _ (presTW_le n)]
    omega


/-- Tetrahedron, whole shells: the number of distinct angles of whole shell `n` is the formula `fTW`, for every `n`. -/
theorem tetrahedron_whole (n : ℕ) : aw tetrahedron n = fTW n := by
  show angleCount ax111 (wnodes (tetI.map embT) n).toFinset = fTW n
  rw [angleCount_111W tetI n Ms3 Ms3_nodup Ms3_det Ms3_disj Ms3_cover tetB2
    (by rw [tetB2_eq]; exact tet_mapsTo) (by rw [tetB2_eq]; exact tet_mapsOnto) (pairsTW n) (tetW_R1 n) (tetW_R2 n),
    card_pairsTW]
  rfl

end HeptaFormula
