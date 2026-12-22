module

public import HeptaAngles.Shells

@[expose] public section

/-!
# Whole shells: the shell pieces with the turned window pieces (paper #126, Theorems 7(b) and 8)

In the cone of a body tetrahedron `T = (O, T1, T2, T3)`, shell `n` is the pieces moved by `(2/3)(a T1 + b T2 + c T3)`,
`a + b + c = n`; its windows are filled by the turned pieces, the point reflection of the piece in the centre
`(1/3)(T1 + T2 + T3)` of its parallelepiped, moved by `(2/3)(a T1 + b T2 + c T3)` with `a + b + c = n - 1` (the window pieces
that come in with shell `n`, #126 Theorem 7(b); shell and window pieces together are skin `n` of Theorem 8). The whole shell
`n` is both together; whole shell 0 is the body.

With the common factor 3, a corner of a turned piece is `(2a + 2 - o1) T1 + (2b + 2 - o2) T2 + (2c + 2 - o3) T3`, `o` a corner
offset of the piece (`offs`): the offsets `woffs = (2, 2, 2) - offs`. `wcoef n` lists the coefficient triples of whole shell
`n`; `wnodes` its nodes; `aw s n` the number of distinct angles round the axis of the nodes of whole shell `n`.

With Claude (Anthropic).
-/

namespace HeptaAngles

/-- The corner offsets of the turned piece: `(2, 2, 2) - o` for `o` in `offs`. -/
def woffs : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 2), (0, 2, 2), (0, 1, 2), (0, 2, 1), (1, 0, 2), (2, 0, 2), (2, 0, 1), (1, 2, 0), (2, 1, 0), (2, 2, 0)]

theorem woffs_eq : woffs = offs.map (fun o => (2 - o.1, 2 - o.2.1, 2 - o.2.2)) := by decide

/-- `2k + o` for `k` a composition of `n` and `o` in `O`. -/
def coefs (O : List (ℕ × ℕ × ℕ)) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (comps n).flatMap (fun k => O.map (fun o => (2 * k.1 + o.1, 2 * k.2.1 + o.2.1, 2 * k.2.2 + o.2.2)))

/-- The coefficient triples of whole shell `n`: the shell pieces (compositions of `n`), and for `n ≥ 1` the turned pieces
(compositions of `n - 1`). -/
def wcoef : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => coefs offs 0
  | n + 1 => coefs offs (n + 1) ++ coefs woffs n

/-- `m1 T1 + m2 T2 + m3 T3`. -/
def lin3n (T : Tet) (m : ℕ × ℕ × ℕ) : ZV := lin T m.1 m.2.1 m.2.2

/-- The nodes of whole shell `n` (3 × the corners of its pieces). -/
def wnodes (body : List Tet) (n : ℕ) : List ZV := body.flatMap (fun T => (wcoef n).map (lin3n T))

/-- The number of distinct angles round the axis of the nodes of whole shell `n`. -/
def aw (s : Solid) (n : ℕ) : ℕ := angleCount s.axis (wnodes s.body n).toFinset

lemma mem_coefs (O : List (ℕ × ℕ × ℕ)) (n : ℕ) (m : ℕ × ℕ × ℕ) :
    m ∈ coefs O n ↔ ∃ k ∈ comps n, ∃ o ∈ O, m = (2 * k.1 + o.1, 2 * k.2.1 + o.2.1, 2 * k.2.2 + o.2.2) := by
  simp only [coefs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨k, hk, o, ho, rfl⟩; exact ⟨k, hk, o, ho, rfl⟩
  · rintro ⟨k, hk, o, ho, rfl⟩; exact ⟨k, hk, o, ho, rfl⟩

lemma mem_wcoef (n : ℕ) (m : ℕ × ℕ × ℕ) : m ∈ wcoef n ↔
    (∃ k ∈ comps n, ∃ o ∈ offs, m = (2 * k.1 + o.1, 2 * k.2.1 + o.2.1, 2 * k.2.2 + o.2.2)) ∨
    (∃ n', n = n' + 1 ∧ ∃ k ∈ comps n', ∃ o ∈ woffs, m = (2 * k.1 + o.1, 2 * k.2.1 + o.2.1, 2 * k.2.2 + o.2.2)) := by
  cases n with
  | zero => simp only [wcoef, mem_coefs]; simp
  | succ n =>
    simp only [wcoef, List.mem_append, mem_coefs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨n, rfl, h⟩
    · rintro (h | ⟨n', e, h⟩)
      · exact Or.inl h
      · obtain rfl : n = n' := by omega
        exact Or.inr h

lemma mem_wnodes (body : List Tet) (n : ℕ) (X : ZV) :
    X ∈ wnodes body n ↔ ∃ T ∈ body, ∃ m ∈ wcoef n, lin3n T m = X := by
  simp [wnodes, List.mem_flatMap]

lemma nodes_sub_wnodes (body : List Tet) (n : ℕ) {X : ZV} (h : X ∈ nodes body n) : X ∈ wnodes body n := by
  obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := (mem_nodes _ _ _).mp h
  exact (mem_wnodes _ _ _).mpr ⟨T, hT, _, (mem_wcoef n _).mpr (Or.inl ⟨k, hk, o, ho, rfl⟩), rfl⟩

lemma outer_sub_wnodes (body : List Tet) (n : ℕ) {X : ZV} (h : X ∈ outerNodes body n) : X ∈ wnodes body n := by
  obtain ⟨T, hT, k, hk, o, ho, rfl⟩ := (mem_outerNodes _ _ _).mp h
  exact (mem_wnodes _ _ _).mpr ⟨T, hT, _, (mem_wcoef n _).mpr (Or.inl ⟨k, hk, o, List.mem_cons_of_mem _ ho, rfl⟩), rfl⟩

lemma map_proj_wnodes (A : ZV) (body : List Tet) (n : ℕ) :
    (wnodes body n).map (proj A) = wnodes (body.map (projTet A)) n := by
  simp only [wnodes, List.map_flatMap, List.flatMap_map, List.map_map]
  congr 1; funext T; congr 1; funext m
  simp only [Function.comp, lin3n, proj_lin]

theorem aw_of_check (s : Solid) (n k : ℕ)
    (h : countCheck (keysP (wnodes (s.body.map (projTet s.axis)) n)) k = true) : aw s n = k := by
  apply angleCount_of_check
  rw [keysOf, map_proj_wnodes]; exact h

/-- The coefficient triples of a whole shell are kept by every order of `T1, T2, T3` (two transpositions suffice). -/
lemma wcoef_swap12 {n : ℕ} {m : ℕ × ℕ × ℕ} (h : m ∈ wcoef n) : (m.2.1, m.1, m.2.2) ∈ wcoef n := by
  have o12 : ∀ o ∈ offs, (o.2.1, o.1, o.2.2) ∈ offs := by decide
  have w12 : ∀ o ∈ woffs, (o.2.1, o.1, o.2.2) ∈ woffs := by decide
  rw [mem_wcoef] at h ⊢
  rcases h with ⟨k, hk, o, ho, rfl⟩ | ⟨n', e, k, hk, o, ho, rfl⟩
  · refine Or.inl ⟨(k.2.1, k.1, k.2.2), ?_, _, o12 o ho, rfl⟩
    rw [mem_comps] at hk ⊢; simp only; omega
  · refine Or.inr ⟨n', e, (k.2.1, k.1, k.2.2), ?_, _, w12 o ho, rfl⟩
    rw [mem_comps] at hk ⊢; simp only; omega

lemma wcoef_swap23 {n : ℕ} {m : ℕ × ℕ × ℕ} (h : m ∈ wcoef n) : (m.1, m.2.2, m.2.1) ∈ wcoef n := by
  have o23 : ∀ o ∈ offs, (o.1, o.2.2, o.2.1) ∈ offs := by decide
  have w23 : ∀ o ∈ woffs, (o.1, o.2.2, o.2.1) ∈ woffs := by decide
  rw [mem_wcoef] at h ⊢
  rcases h with ⟨k, hk, o, ho, rfl⟩ | ⟨n', e, k, hk, o, ho, rfl⟩
  · refine Or.inl ⟨(k.1, k.2.2, k.2.1), ?_, _, o23 o ho, rfl⟩
    rw [mem_comps] at hk ⊢; simp only; omega
  · refine Or.inr ⟨n', e, (k.1, k.2.2, k.2.1), ?_, _, w23 o ho, rfl⟩
    rw [mem_comps] at hk ⊢; simp only; omega

end HeptaAngles
