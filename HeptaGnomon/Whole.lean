module

public import HeptaGnomon.Blocks
public import HeptaAngles.Whole

@[expose] public section

/-!
# Whole shells: regions of the circle of directions, checked tetrahedron by tetrahedron

The count of whole shell `n` (`aw`, `HeptaAngles.Whole`) is cut into regions of the circle of directions round the axis:

* `region_split`: the count of a region given by sign conditions is the sum of the counts of its three parts on which one
  more coordinate `p · m` is positive, negative or zero (the parts are unions of directions, so no direction is counted
  twice).
* `wregion_of_live`: the count of a region from a kernel check on the nodes of the tetrahedra that can have a node in it (a
  tetrahedron whose three corners lie on the wrong side of a condition is left out, `HeptaGnomon.Blocks`).
* `dod_whole_gnomon`: for the dodecahedron, the symmetries that keep the axis carry the nodes of a whole shell into
  themselves as for the shell pieces, so the count is `12 × one cone + 6 × one wall of each kind`.

With Claude (Anthropic).
-/

namespace HeptaGnomon

open HeptaAngles

/-- The number of distinct angles round the axis `A` of the nodes of whole shell `n` of `body` whose direction lies in the
region `b`. -/
def wregionCount (A : ZV) (body : List Tet) (b : ZV → Bool) (n : ℕ) : ℕ :=
  angleCount A ((wnodes body n).filter (fun X => b (proj A X))).toFinset

lemma wregion_all (s : Solid) (n : ℕ) : aw s n = wregionCount s.axis s.body (reg []) n := by
  unfold aw wregionCount
  simp [reg]

/-! ## Kernel check of a region on its live tetrahedra -/

/-- The nodes of whole shell `n` of one tetrahedron. -/
def wtnodes (n : ℕ) (T : Tet) : List ZV := (wcoef n).map (lin3n T)

/-- The keys of the projected nodes of whole shell `n` in the region, tetrahedron by tetrahedron; tetrahedra with no node
in the region are left out. -/
def wliveKeys (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (n : ℕ) : List (List ℕ) :=
  ((body.map (projTet A)).filter (fun T => !skip L T)).flatMap (fun T => keysP ((wtnodes n T).filter (reg L)))

lemma wliveKeys_eq (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (n : ℕ) :
    wliveKeys A body L n = keysP (((wnodes body n).map (proj A)).filter (reg L)) := by
  rw [map_proj_wnodes]
  unfold wliveKeys
  rw [flatMap_filter_nil]
  · simp only [wnodes, wtnodes, keysP, List.filter_flatMap, List.filterMap_flatMap]
  · intro T _ hT
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false] at hT
    simp only [keysP, List.filterMap_eq_nil_iff, List.mem_filter]
    rintro p ⟨hp, hr⟩
    by_cases h0 : p = zvZero
    · simp [h0]
    · exfalso
      simp only [wtnodes, List.mem_map] at hp
      obtain ⟨m, -, rfl⟩ := hp
      simp only [skip, List.any_eq_true] at hT
      obtain ⟨a, ha, hd⟩ := hT
      have := dead_sound hd m.1 m.2.1 m.2.2 h0
      simp only [reg, List.all_eq_true] at hr
      exact Bool.noConfusion ((hr a ha).symm.trans this)

/-- The count of a region from a kernel check on the keys of its live tetrahedra. -/
theorem wregion_of_live (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (n k : ℕ)
    (h : countCheck (wliveKeys A body L n) k = true) : wregionCount A body (reg L) n = k := by
  unfold wregionCount
  apply angleCount_of_check
  have e : (fun X => reg L (proj A X)) = reg L ∘ proj A := rfl
  rw [keysOf, e, ← List.filter_map, ← wliveKeys_eq]
  exact h

/-! ## Splitting a region by one more sign condition -/

/-- The sign class of `p · m`: 0 positive, 1 negative, 2 zero (the kinds of `holds`). -/
def sgnK (m p : ZV) : ℕ := if zpPos (zvDot p m) then 0 else if zpPos (zpNeg (zvDot p m)) then 1 else 2

lemma sgnK_eq (m p : ZV) : sgnK m p = if 0 < co m p then 0 else if co m p < 0 then 1 else 2 := by
  unfold sgnK co
  simp only [zpPos_iff, ev_neg, neg_pos]

lemma sgnK_lt (m p : ZV) : sgnK m p < 3 := by
  unfold sgnK; split_ifs <;> norm_num

lemma sgnK_dir (m : ZV) : ∀ p q, p ≠ zvZero → q ≠ zvZero → sameDir p q → sgnK m p = sgnK m q := by
  intro p q hp _ h
  obtain ⟨t, ht, hc⟩ := co_par ((sameDir_iff_par hp).mp h)
  rw [sgnK_eq, sgnK_eq, hc m]
  have e1 : 0 < t * co m p ↔ 0 < co m p := mul_pos_iff_of_pos_left ht
  have e2 : t * co m p < 0 ↔ co m p < 0 := by constructor <;> intro h <;> nlinarith
  simp only [e1, e2]

lemma holds_iff (m p : ZV) (i : ℕ) (hi : i < 3) : holds (m, i) p = true ↔ sgnK m p = i := by
  have tri := zpPos_trichotomy (zvDot p m)
  have np : zpPos (zvDot p m) = true → zpPos (zpNeg (zvDot p m)) = false := by
    intro h; by_contra h'; rw [Bool.not_eq_false, zpPos_iff, ev_neg] at h'; rw [zpPos_iff] at h; linarith
  have nz1 : zpPos (zvDot p m) = true → zvDot p m ≠ (0, 0) := by
    intro h e; rw [e] at h; exact absurd h (by decide)
  have nz2 : zpPos (zpNeg (zvDot p m)) = true → zvDot p m ≠ (0, 0) := by
    intro h e; rw [e] at h; exact absurd h (by decide)
  interval_cases i <;> simp only [holds, sgnK] <;> split_ifs with h1 h2 <;> simp_all

lemma filter_reg_append (A : ZV) (l : List ZV) (L : List (ZV × ℕ)) (m : ZV) (i : ℕ) (hi : i < 3) :
    ((l.filter (fun X => reg L (proj A X))).toFinset).filter (fun X => sgnK m (proj A X) = i)
      = (l.filter (fun X => reg (L ++ [(m, i)]) (proj A X))).toFinset := by
  ext X
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, reg, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, holds_iff m _ i hi]
  tauto

/-- **The split**: a region is the sum of its three parts on which `p · m` is positive, negative, zero. -/
theorem region_split (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (m : ZV) (n : ℕ) :
    wregionCount A body (reg L) n = wregionCount A body (reg (L ++ [(m, 0)])) n
      + wregionCount A body (reg (L ++ [(m, 1)])) n + wregionCount A body (reg (L ++ [(m, 2)])) n := by
  unfold wregionCount
  rw [angleCount_eq_dirs, angleCount_eq_dirs, angleCount_eq_dirs, angleCount_eq_dirs,
    dirs_split A _ (sgnK m) (sgnK_dir m) 3 (fun _ _ _ => sgnK_lt m _)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [filter_reg_append A _ L m 0 (by norm_num), filter_reg_append A _ L m 1 (by norm_num),
    filter_reg_append A _ L m 2 (by norm_num)]

/-! ## The dodecahedron: the gnomon for whole shells -/

theorem inv_wnodes (M : ZV × ZV × ZV) (s : ℤ) (hs : 0 < s) (hb : bodyOK M s = true) (n : ℕ) :
    Inv (wnodes dodBody n).toFinset (app M) := by
  intro X hX
  rw [List.mem_toFinset, mem_wnodes] at hX
  obtain ⟨T, hT, m, hm, rfl⟩ := hX
  simp only [bodyOK, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain ⟨T', hT', h⟩ := hb T hT
  rcases h with h | h
  · refine ⟨lin3n T' m, ?_, s, hs, ?_⟩
    · rw [List.mem_toFinset, mem_wnodes]; exact ⟨T', hT', m, hm, rfl⟩
    · simp only [lin3n]; rw [app_lin, h, lin_smulT]
  · refine ⟨lin3n T' (m.1, m.2.2, m.2.1), ?_, s, hs, ?_⟩
    · rw [List.mem_toFinset, mem_wnodes]; exact ⟨T', hT', _, wcoef_swap23 hm, rfl⟩
    · simp only [lin3n]; rw [app_lin, h, lin_smulT, lin_swapT]

/-- **The gnomon for whole shells**: for every `n`, the count of whole shell `n` of the dodecahedron is
`12 × one cone + 6 × one wall of the first kind + 6 × one wall of the second kind`. -/
theorem dod_whole_gnomon (n : ℕ) :
    aw dodecahedron n = 12 * wregionCount dodA dodBody inCone n + 6 * wregionCount dodA dodBody inWall0 n
      + 6 * wregionCount dodA dodBody inWall1 n := by
  have h6 := six_fold (m0 := gm0) (m1 := gm1) symRot (inv_wnodes rotG 2 (by norm_num) body_rot n) frame_ok rot_co
  have h2 := mirror_fold (m0 := gm0) (m1 := gm1) symRef (inv_wnodes refS 1 (by norm_num) body_ref n) ref_co
  show angleCount dodA (wnodes dodBody n).toFinset = _
  rw [angleCount_eq_dirs, h6, h2]
  unfold wregionCount
  rw [angleCount_eq_dirs, angleCount_eq_dirs, angleCount_eq_dirs, List.toFinset_filter, List.toFinset_filter,
    List.toFinset_filter]
  simp only [inCone_iff, inWall0_iff, inWall1_iff]
  ring

/-- The cone and the walls as sign conditions. -/
theorem dod_whole_regions (n : ℕ) :
    aw dodecahedron n = 12 * wregionCount dodA dodBody (reg [(gm1, 0), (gmd, 0)]) n
      + 6 * wregionCount dodA dodBody (reg [(gm1, 2), (gm0, 0)]) n
      + 6 * wregionCount dodA dodBody (reg [(gmd, 2), (gm0, 0)]) n := by
  rw [dod_whole_gnomon, inCone_eq, inWall0_eq, inWall1_eq]

/-! ## The icosahedron: four quadrants and their walls -/

/-- `(0, 1, 0)`, perpendicular to the icosahedron's axis `(φ, 0, 1)`. -/
def im0 : ZV := ((0, 0), (1, 0), (0, 0))
/-- `(1, 0, -φ)`, perpendicular to the icosahedron's axis `(φ, 0, 1)`. -/
def im1 : ZV := ((1, 0), (0, 0), (0, -1))

/-- The count of whole shell `n` of the icosahedron is the sum over the nine sign classes of `(p · im0, p · im1)`. -/
theorem ico_whole_regions (n : ℕ) :
    aw icosahedron n =
      wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 0)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 1)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 0), (im1, 2)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 0)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 1)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 1), (im1, 2)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 0)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 1)]) n
      + wregionCount icosahedron.axis icosahedron.body (reg [(im0, 2), (im1, 2)]) n := by
  rw [wregion_all, region_split _ _ [] im0]
  simp only [List.nil_append]
  rw [region_split _ _ [(im0, 0)] im1, region_split _ _ [(im0, 1)] im1, region_split _ _ [(im0, 2)] im1]
  simp only [List.cons_append, List.nil_append]
  ring

end HeptaGnomon
