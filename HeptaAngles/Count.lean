module

public import Mathlib

@[expose] public section

/-!
# Counting distinct elements and equivalence classes

`countCheck L k = true` (each list of ten naturals below `2^64` coded injectively as one natural; merge sort with fuel,
removal of adjacent repeats, then a strict order check and the length) proves `L.toFinset.card = k` (`card_of_countCheck`). The sort is only proved to permute its input; that the result is
strictly increasing is checked by the kernel on each instance, so no sorting correctness is assumed.

`classCount T r` is the number of classes `{y ∈ T | r x y}`; when `k x = k y ↔ r x y` on `T`, it equals the number of
distinct values of `k` on `T` (`classCount_eq_card_image`).

With Claude (Anthropic).
-/

namespace HeptaAngles

/-! ## Merge sort with fuel (only the permutation property is proved) -/

def evens {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l

def odds {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: odds l

def mergeF {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeF le f xs (y :: ys) else y :: mergeF le f (x :: xs) ys

def msort {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, a :: b :: l =>
    mergeF le (l.length + 2) (msort le f (evens (a :: b :: l))) (msort le f (odds (a :: b :: l)))

lemma evens_odds_perm {α : Type} : ∀ l : List α, (evens l ++ odds l).Perm l
  | [] => List.Perm.refl _
  | [a] => List.Perm.refl _
  | a :: b :: l => by
    have ih := evens_odds_perm l
    simp only [evens, odds, List.cons_append]
    refine List.Perm.cons a ?_
    exact List.perm_middle.trans (List.Perm.cons b ih)

lemma mergeF_perm {α : Type} (le : α → α → Bool) : ∀ (f : ℕ) (xs ys : List α), (mergeF le f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => by simp [mergeF]
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeF]
    split
    · exact List.Perm.cons x (mergeF_perm le f xs (y :: ys))
    · have := mergeF_perm le f (x :: xs) ys
      exact (List.Perm.cons y this).trans List.perm_middle.symm

lemma msort_perm {α : Type} (le : α → α → Bool) : ∀ (f : ℕ) (l : List α), (msort le f l).Perm l
  | 0, l => by simp [msort]
  | _ + 1, [] => by simp [msort]
  | _ + 1, [a] => by simp [msort]
  | f + 1, a :: b :: l => by
    simp only [msort]
    refine (mergeF_perm _ _ _ _).trans ?_
    exact ((msort_perm le f _).append (msort_perm le f _)).trans (evens_odds_perm _)

/-! ## One natural per key -/

/-- The base of the code. -/
def base : ℕ := 18446744073709551616

/-- `[d1, …, dk] ↦ (…(d1 B + d2) B + …) B + dk`, injective on lists of one length with digits below `B`. -/
def enc (l : List ℕ) : ℕ := l.foldl (fun a d => a * base + d) 0

lemma foldl_enc_inj : ∀ (l1 l2 : List ℕ) (a1 a2 : ℕ), l1.length = l2.length → (∀ d ∈ l1, d < base) →
    (∀ d ∈ l2, d < base) → l1.foldl (fun a d => a * base + d) a1 = l2.foldl (fun a d => a * base + d) a2 →
    a1 = a2 ∧ l1 = l2
  | [], [], _, _, _, _, _, h => ⟨h, rfl⟩
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | d1 :: l1, d2 :: l2, a1, a2, hl, h1, h2, h => by
    simp only [List.foldl_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨e, rfl⟩ := foldl_enc_inj l1 l2 _ _ hl (fun d hd => h1 d (List.mem_cons_of_mem _ hd))
      (fun d hd => h2 d (List.mem_cons_of_mem _ hd)) h
    have b1 := h1 d1 List.mem_cons_self
    have b2 := h2 d2 List.mem_cons_self
    unfold base at e b1 b2
    have : a1 = a2 ∧ d1 = d2 := by omega
    exact ⟨this.1, by rw [this.2]⟩

lemma enc_inj {l1 l2 : List ℕ} (hl : l1.length = l2.length) (h1 : ∀ d ∈ l1, d < base) (h2 : ∀ d ∈ l2, d < base)
    (h : enc l1 = enc l2) : l1 = l2 :=
  (foldl_enc_inj l1 l2 0 0 hl h1 h2 h).2

/-! ## Adjacent repeats, and the final check -/

def dedupN : List ℕ → List ℕ
  | a :: b :: l => if a = b then dedupN (b :: l) else a :: dedupN (b :: l)
  | l => l

lemma mem_dedupN : ∀ (l : List ℕ) (x : ℕ), x ∈ dedupN l ↔ x ∈ l
  | [], _ => by simp [dedupN]
  | [a], _ => by simp [dedupN]
  | a :: b :: l, x => by
    have ih := mem_dedupN (b :: l) x
    simp only [dedupN]
    split
    · next h => subst h; rw [ih]; simp
    · rw [List.mem_cons, ih]; simp

/-- Strictly increasing and of length `k`. -/
def sortedLen : List ℕ → ℕ → Bool
  | [], k => k == 0
  | [_], k => k == 1
  | a :: b :: l, k => Nat.blt a b && sortedLen (b :: l) (k - 1) && k != 0

lemma sortedLen_spec : ∀ (l : List ℕ) (k : ℕ), sortedLen l k = true → l.Nodup ∧ l.length = k ∧ ∀ x ∈ l.tail, l.head! < x
  | [], k, h => by simp [sortedLen] at h; simp [h]
  | [_], k, h => by simp [sortedLen] at h; simp [h]
  | a :: b :: l, k, h => by
    simp only [sortedLen, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at h
    obtain ⟨⟨hab, hrest⟩, hk⟩ := h
    obtain ⟨hnd, hl, hall⟩ := sortedLen_spec (b :: l) (k - 1) hrest
    have hgt : ∀ x ∈ b :: l, a < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact Nat.lt_trans hab (hall x (by simpa using hx))
    refine ⟨List.nodup_cons.mpr ⟨fun ha => Nat.lt_irrefl a (hgt a ha), hnd⟩, by simp at hl ⊢; omega, ?_⟩
    intro x hx
    simpa using hgt x (by simpa using hx)

/-- The kernel check: digits below `2^64`, code, sort, drop adjacent repeats, check strictly increasing of length `k`. -/
def countCheck (L : List (List ℕ)) (k : ℕ) : Bool :=
  L.all (fun l => l.all (fun d => decide (d < base))) &&
  sortedLen (dedupN (msort Nat.ble 64 (L.map enc))) k

theorem card_of_countCheck (L : List (List ℕ)) (k : ℕ) (hlen : ∀ l ∈ L, l.length = 10) (h : countCheck L k = true) :
    L.toFinset.card = k := by
  simp only [countCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, h⟩ := h
  obtain ⟨hnd, hl, -⟩ := sortedLen_spec _ _ h
  have e1 : (L.map enc).toFinset = L.toFinset.image enc := by ext; simp
  have e2 : (dedupN (msort Nat.ble 64 (L.map enc))).toFinset = (L.map enc).toFinset := by
    ext x; simp only [List.mem_toFinset, mem_dedupN]; exact (msort_perm _ _ _).mem_iff
  rw [← hl, ← List.toFinset_card_of_nodup hnd, e2, e1, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [Finset.coe_image, List.coe_toFinset, Set.mem_setOf_eq] at hx hy
  exact enc_inj (by rw [hlen x hx, hlen y hy]) (hb x hx) (hb y hy) hxy

/-! ## Classes and keys -/

/-- The number of classes `{y ∈ T | r x y}`, `x ∈ T`. -/
def classCount {α : Type} [DecidableEq α] (T : Finset α) (r : α → α → Prop) [DecidableRel r] : ℕ :=
  (T.image (fun x => T.filter (fun y => r x y))).card

lemma card_image_congr {α β γ : Type} [DecidableEq β] [DecidableEq γ] (T : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) : (T.image f).card = (T.image g).card := by
  classical
  have e1 : (T.image (fun x => (f x, g x))).image Prod.fst = T.image f := by
    rw [Finset.image_image]; rfl
  have e2 : (T.image (fun x => (f x, g x))).image Prod.snd = T.image g := by
    rw [Finset.image_image]; rfl
  have i1 : Set.InjOn Prod.fst (↑(T.image (fun x => (f x, g x))) : Set (β × γ)) := by
    intro a ha b hb hab
    rw [Finset.coe_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    simp only at hab
    exact Prod.ext hab ((h x hx y hy).mp hab)
  have i2 : Set.InjOn Prod.snd (↑(T.image (fun x => (f x, g x))) : Set (β × γ)) := by
    intro a ha b hb hab
    rw [Finset.coe_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    simp only at hab
    exact Prod.ext ((h x hx y hy).mpr hab) hab
  rw [← e1, ← e2, Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]

theorem classCount_eq_card_image {α β : Type} [DecidableEq α] [DecidableEq β] (T : Finset α) (r : α → α → Prop)
    [DecidableRel r] (k : α → β) (hk : ∀ x ∈ T, ∀ y ∈ T, k x = k y ↔ r x y) :
    classCount T r = (T.image k).card := by
  unfold classCount
  apply card_image_congr
  intro x hx y hy
  constructor
  · intro h
    have hy' : y ∈ T.filter (fun z => r y z) := Finset.mem_filter.mpr ⟨hy, (hk y hy y hy).mp rfl⟩
    rw [← h, Finset.mem_filter] at hy'
    exact (hk x hx y hy).mpr hy'.2
  · intro h
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hr⟩; exact ⟨hz, (hk y hy z hz).mp (h.symm.trans ((hk x hx z hz).mpr hr))⟩
    · rintro ⟨hz, hr⟩; exact ⟨hz, (hk x hx z hz).mp (h.trans ((hk y hy z hz).mpr hr))⟩

end HeptaAngles
