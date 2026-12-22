module

public import HeptaGnomon.Whole

@[expose] public section

/-!
# Whole shells: a region checked in parts, one live tetrahedron at a time

`wregion_of_live` decides the count of a region in one kernel check, which builds every node of every live tetrahedron.
Here the same count is split into small checks: for each live tetrahedron, the coefficient triples of its nodes in the
region are stated as a list (`partOK`, one kernel check per tetrahedron), and the count is then decided on the keys of
those nodes alone (`wregion_of_parts`). A triple `(m1, m2, m3)` (entries below 100) is written as the number
`10000 m1 + 100 m2 + m3` (`dec3`).

With Claude (Anthropic).
-/

namespace HeptaGnomon

open HeptaAngles

/-- The live tetrahedra of a region (projected), as in `wliveKeys`. -/
def liveT (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) : List Tet :=
  (body.map (projTet A)).filter (fun T => !skip L T)

/-- The coefficient triples of the nodes of whole shell `n` of `T` in the region. -/
def cfilter (L : List (ZV × ℕ)) (n : ℕ) (T : Tet) : List (ℕ × ℕ × ℕ) :=
  (wcoef n).filter (fun m => reg L (lin3n T m))

/-- `10000 m1 + 100 m2 + m3 ↦ (m1, m2, m3)`. -/
def dec3 (c : ℕ) : ℕ × ℕ × ℕ := (c / 10000, c / 100 % 100, c % 100)

/-- The check of one part: the triples of the `i`-th live tetrahedron in the region are the list `E`. -/
def partOK (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (n i : ℕ) (E : List ℕ) : Bool :=
  match (liveT A body L)[i]? with
  | some T => cfilter L n T == E.map dec3
  | none => false

/-- The keys of the region from the stated triples. -/
def partsKeys (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (Es : List (List ℕ)) : List (List ℕ) :=
  (List.zipWith (fun T E => keysP ((E.map dec3).map (lin3n T))) (liveT A body L) Es).flatten

lemma filter_wtnodes (L : List (ZV × ℕ)) (n : ℕ) (T : Tet) :
    (wtnodes n T).filter (reg L) = (cfilter L n T).map (lin3n T) := by
  unfold wtnodes cfilter
  rw [List.filter_map]
  rfl

lemma flatMap_eq_parts (L : List (ZV × ℕ)) (n : ℕ) :
    ∀ (l : List Tet) (Es : List (List ℕ)), l.length = Es.length →
      (∀ i (h : i < Es.length) (h' : i < l.length), cfilter L n l[i] = Es[i].map dec3) →
      l.flatMap (fun T => keysP ((wtnodes n T).filter (reg L)))
        = (List.zipWith (fun T E => keysP ((E.map dec3).map (lin3n T))) l Es).flatten
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | T :: l, E :: Es, hl, hp => by
    simp only [List.flatMap_cons, List.zipWith_cons_cons, List.flatten_cons]
    have h0 := hp 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [filter_wtnodes, h0]
    congr 1
    apply flatMap_eq_parts L n l Es (by simpa using hl)
    intro i h h'
    have := hp (i + 1) (by simpa using h) (by simpa using h')
    simpa using this

/-- **The count of a region from its parts.** -/
theorem wregion_of_parts (A : ZV) (body : List Tet) (L : List (ZV × ℕ)) (n k : ℕ) (Es : List (List ℕ))
    (hlen : (liveT A body L).length = Es.length)
    (hp : ∀ i (h : i < Es.length), partOK A body L n i Es[i] = true)
    (hc : countCheck (partsKeys A body L Es) k = true) : wregionCount A body (reg L) n = k := by
  apply wregion_of_live
  have e : wliveKeys A body L n = partsKeys A body L Es := by
    unfold partsKeys
    apply flatMap_eq_parts L n (liveT A body L) Es hlen
    intro i h h'
    have := hp i h
    unfold partOK at this
    rw [List.getElem?_eq_getElem h'] at this
    simpa using this
  rw [e]; exact hc

end HeptaGnomon
