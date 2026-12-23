module

public import HeptaFormula.Whole

@[expose] public section

/-!
# The coefficient triples of a whole shell, exactly, and their counts

`wcoef_iff`: a triple `(a, b, c)` is a coefficient triple of whole shell `n` (a corner of a shell piece or of a turned
window piece, `HeptaAngles.wcoef`) exactly when `NC n a b c`: all entries even with sum `2n` or `2n + 2`; all even and at
least 2 with sum `2n + 4`; or exactly one odd entry, the two even entries not both 0, with sum `2n + 1` or `2n + 3`.

Counts (for `n ≥ 1`):
* `card_posNC`: the triples with all entries positive number `(9n² - 3n + 2) / 2` (`two_card_posNC`);
* `card_mirNC`: those of them with `a = c` number `⌊n / 2⌋ ...` (`(5n - 1) / 2` in all, `card_mirNC_eq`);
* `wall_only_if`, `wall_if`: a reduced pair `(p, q)`, `p, q ≥ 1`, has a multiple `(g p, g q, 0)` among the triples exactly
  when `p + q` divides `n`, `n + 1`, `2n + 1` or `2n + 3` (`wallPres`); `card_wallSec`: there are `6n + 1 - 2 [3 ∣ n]`
  such pairs.
* `card_CP`: the triples with sum `N` number `(N + 1)(N + 2) / 2` (the moves of one body piece in a shell).

With Claude (Anthropic).
-/

open HeptaAngles

namespace HeptaFormula

/-- Exactly one odd entry, and the two even entries not both 0. -/
def odd1 (a b c : ℕ) : Prop :=
  (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ 2 ≤ b + c) ∨ (a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 0 ∧ 2 ≤ a + c) ∨
    (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 1 ∧ 2 ≤ a + b)

/-- The coefficient triples of whole shell `n`. -/
def NC (n a b c : ℕ) : Prop :=
  (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ (a + b + c = 2 * n ∨ a + b + c = 2 * n + 2)) ∨
  (a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a + b + c = 2 * n + 4) ∨
  (odd1 a b c ∧ (a + b + c = 2 * n + 1 ∨ a + b + c = 2 * n + 3))

instance (n a b c : ℕ) : Decidable (NC n a b c) := by unfold NC odd1; infer_instance

lemma shell_mem {n a b c : ℕ} (k1 k2 k3 o1 o2 o3 : ℕ) (hk : k1 + k2 + k3 = n) (ho : (o1, o2, o3) ∈ offs)
    (h1 : a = 2 * k1 + o1) (h2 : b = 2 * k2 + o2) (h3 : c = 2 * k3 + o3) : (a, b, c) ∈ wcoef n := by
  subst h1 h2 h3
  exact (mem_wcoef n _).mpr (Or.inl ⟨(k1, k2, k3), by rw [mem_comps]; exact hk, (o1, o2, o3), ho, rfl⟩)

lemma window_mem {n a b c : ℕ} (k1 k2 k3 o1 o2 o3 : ℕ) (hk : k1 + k2 + k3 + 1 = n) (ho : (o1, o2, o3) ∈ woffs)
    (h1 : a = 2 * k1 + o1) (h2 : b = 2 * k2 + o2) (h3 : c = 2 * k3 + o3) : (a, b, c) ∈ wcoef n := by
  subst h1 h2 h3
  exact (mem_wcoef n _).mpr (Or.inr ⟨k1 + k2 + k3, hk.symm, (k1, k2, k3), by rw [mem_comps], (o1, o2, o3), ho, rfl⟩)

/-- The coefficient triples of whole shell `n`, exactly. -/
theorem wcoef_iff (n a b c : ℕ) : (a, b, c) ∈ wcoef n ↔ NC n a b c := by
  constructor
  · intro h
    rcases (mem_wcoef n _).mp h with ⟨⟨k1, k2, k3⟩, hk, o, ho, hm⟩ | ⟨n', rfl, ⟨k1, k2, k3⟩, hk, o, ho, hm⟩
    · rw [mem_comps] at hk
      simp only [Prod.mk.injEq] at hm hk
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [offs, offsOut, List.mem_cons, List.not_mem_nil, or_false] at ho
      unfold NC odd1
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    · rw [mem_comps] at hk
      simp only [Prod.mk.injEq] at hm hk
      obtain ⟨rfl, rfl, rfl⟩ := hm
      simp only [woffs, List.mem_cons, List.not_mem_nil, or_false] at ho
      unfold NC odd1
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  · intro h
    unfold NC odd1 at h
    rcases h with ⟨ha, hb, hc, hs | hs⟩ | ⟨ha, hb, hc, h2a, h2b, h2c, hs⟩ |
      ⟨⟨ha, hb, hc, he⟩ | ⟨ha, hb, hc, he⟩ | ⟨ha, hb, hc, he⟩, hs | hs⟩
    · exact shell_mem (a / 2) (b / 2) (c / 2) 0 0 0 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ a
      · exact shell_mem ((a - 2) / 2) (b / 2) (c / 2) 2 0 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      by_cases h2' : 2 ≤ b
      · exact shell_mem (a / 2) ((b - 2) / 2) (c / 2) 0 2 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact shell_mem (a / 2) (b / 2) ((c - 2) / 2) 0 0 2 (by omega) (by decide) (by omega) (by omega) (by omega)
    · exact window_mem ((a - 2) / 2) ((b - 2) / 2) ((c - 2) / 2) 2 2 2 (by omega) (by decide) (by omega) (by omega)
        (by omega)
    · by_cases h2 : 2 ≤ b
      · exact window_mem ((a - 1) / 2) ((b - 2) / 2) (c / 2) 1 2 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact window_mem ((a - 1) / 2) (b / 2) ((c - 2) / 2) 1 0 2 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ b
      · exact shell_mem ((a - 1) / 2) ((b - 2) / 2) (c / 2) 1 2 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact shell_mem ((a - 1) / 2) (b / 2) ((c - 2) / 2) 1 0 2 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ a
      · exact window_mem ((a - 2) / 2) ((b - 1) / 2) (c / 2) 2 1 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact window_mem (a / 2) ((b - 1) / 2) ((c - 2) / 2) 0 1 2 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ a
      · exact shell_mem ((a - 2) / 2) ((b - 1) / 2) (c / 2) 2 1 0 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact shell_mem (a / 2) ((b - 1) / 2) ((c - 2) / 2) 0 1 2 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ a
      · exact window_mem ((a - 2) / 2) (b / 2) ((c - 1) / 2) 2 0 1 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact window_mem (a / 2) ((b - 2) / 2) ((c - 1) / 2) 0 2 1 (by omega) (by decide) (by omega) (by omega) (by omega)
    · by_cases h2 : 2 ≤ a
      · exact shell_mem ((a - 2) / 2) (b / 2) ((c - 1) / 2) 2 0 1 (by omega) (by decide) (by omega) (by omega) (by omega)
      · exact shell_mem (a / 2) ((b - 2) / 2) ((c - 1) / 2) 0 2 1 (by omega) (by decide) (by omega) (by omega) (by omega)

lemma NC_le {n a b c : ℕ} (h : NC n a b c) : a + b + c ≤ 2 * n + 4 := by
  unfold NC odd1 at h; omega

/-! ## Walls: triples with one entry 0 -/

/-- The levels `m = p + q` of the reduced pairs on a wall at whole shell `n ≥ 1`. -/
def wallPres (n m : ℕ) : Prop := m ∣ n ∨ m ∣ n + 1 ∨ m ∣ 2 * n + 1 ∨ m ∣ 2 * n + 3

instance (n : ℕ) : DecidablePred (wallPres n) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

lemma wallPres_le {n : ℕ} (hn : 1 ≤ n) : ∀ m, wallPres n m → m ≤ 2 * n + 3 := by
  intro m h
  rcases h with h | h | h | h
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · have := Nat.le_of_dvd (by omega) h; omega
  · exact Nat.le_of_dvd (by omega) h

lemma not_both_even {p q : ℕ} (hc : Nat.Coprime p q) (hp : p % 2 = 0) (hq : q % 2 = 0) : False := by
  have d : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hp) (Nat.dvd_of_mod_eq_zero hq)
  rw [hc.gcd_eq_one] at d
  omega

lemma even_of_mul_even {g p q : ℕ} (hc : Nat.Coprime p q) (h1 : (g * p) % 2 = 0) (h2 : (g * q) % 2 = 0) :
    g % 2 = 0 := by
  by_contra hg
  have hg1 : g % 2 = 1 := by omega
  have e1 := Nat.mul_mod g p 2
  have e2 := Nat.mul_mod g q 2
  rw [hg1, one_mul, Nat.mod_mod] at e1 e2
  exact not_both_even hc (by omega) (by omega)

/-- Presence on a wall, only if. -/
theorem wall_only_if {n g p q : ℕ} (hc : Nat.Coprime p q) (hg : 0 < g) (h : NC n (g * p) (g * q) 0) :
    wallPres n (p + q) := by
  unfold NC odd1 at h
  rcases h with ⟨h1, h2, -, hs⟩ | ⟨-, -, -, -, -, h0, -⟩ | ⟨-, hs⟩
  · obtain ⟨k, rfl⟩ : ∃ k, g = 2 * k := ⟨g / 2, by have := even_of_mul_even hc h1 h2; omega⟩
    have e1 : 2 * k * p = 2 * (k * p) := by ring
    have e2 : 2 * k * q = 2 * (k * q) := by ring
    rw [e1, e2] at hs
    rcases hs with hs | hs
    · exact Or.inl ⟨k, by rw [mul_comm, mul_add]; omega⟩
    · exact Or.inr (Or.inl ⟨k, by rw [mul_comm, mul_add]; omega⟩)
  · omega
  · rcases hs with hs | hs
    · exact Or.inr (Or.inr (Or.inl ⟨g, by rw [Nat.add_mul, Nat.mul_comm p g, Nat.mul_comm q g]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨g, by rw [Nat.add_mul, Nat.mul_comm p g, Nat.mul_comm q g]; omega⟩))

/-- Presence on a wall, if. -/
theorem wall_if {n p q : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (h : wallPres n (p + q)) :
    ∃ g, 0 < g ∧ NC n (g * p) (g * q) 0 := by
  have key : ∀ g, 0 < g → (g * p + g * q = 2 * n ∨ g * p + g * q = 2 * n + 2) → g % 2 = 0 →
      ∃ g, 0 < g ∧ NC n (g * p) (g * q) 0 := by
    intro g hg hs he
    refine ⟨g, hg, Or.inl ⟨?_, ?_, rfl, by omega⟩⟩
    · rw [Nat.mul_mod, he, zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, he, zero_mul, Nat.zero_mod]
  have keyo : ∀ g, 0 < g → (g * p + g * q = 2 * n + 1 ∨ g * p + g * q = 2 * n + 3) →
      ∃ g, 0 < g ∧ NC n (g * p) (g * q) 0 := by
    intro g hg hs
    have hp' : 1 ≤ g * p := Nat.mul_pos hg hp
    have hq' : 1 ≤ g * q := Nat.mul_pos hg hq
    refine ⟨g, hg, Or.inr (Or.inr ⟨?_, by omega⟩)⟩
    unfold odd1
    generalize g * p = x at hs hp' ⊢
    generalize g * q = y at hs hq' ⊢
    omega
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
    exact key (2 * k) (by omega) (Or.inl (by rw [hk]; ring)) (by omega)
  · have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
    exact key (2 * k) (by omega) (Or.inr (by rw [show 2 * n + 2 = 2 * (n + 1) by ring, hk]; ring)) (by omega)
  · have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
    exact keyo k hk0 (Or.inl (by rw [hk]; ring))
  · have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
    exact keyo k hk0 (Or.inr (by rw [hk]; ring))

/-! ## The number of wall directions -/

/-- The divisors at least 2. -/
def dv2 (N : ℕ) : Finset ℕ := N.divisors.filter (fun m => 2 ≤ m)

lemma sum_dv2 {N : ℕ} (hN : 1 ≤ N) : ∑ m ∈ dv2 N, Nat.totient m = N - 1 := by
  have h := Nat.sum_totient N
  have hs : N.divisors = insert 1 (dv2 N) := by
    ext m
    simp only [dv2, Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hN0⟩
      rcases Nat.lt_or_ge m 2 with hm | hm
      · left
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [zero_dvd_iff] at hd; omega
        · omega
      · right; exact ⟨⟨hd, hN0⟩, hm⟩
    · rintro (rfl | ⟨h1, -⟩)
      · exact ⟨one_dvd _, by omega⟩
      · exact h1
  rw [hs, Finset.sum_insert (by simp [dv2]), Nat.totient_one] at h
  omega

lemma mem_dv2 {N m : ℕ} (hN : 1 ≤ N) : m ∈ dv2 N ↔ m ∣ N ∧ 2 ≤ m := by
  simp only [dv2, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨h, by omega⟩, h2⟩

lemma dvd_one_of {m a b : ℕ} (h1 : m ∣ a) (h2 : m ∣ b) (h : b = a + 1) : m ≤ 1 := by
  rw [h] at h2
  exact Nat.le_of_dvd one_pos ((Nat.dvd_add_right h1).mp h2)

/-- The number of reduced pairs on a wall at whole shell `n ≥ 1`. -/
theorem sum_wallPres {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ wallPres n m), Nat.totient m
      = 6 * n + 1 - (if n % 3 = 0 then 2 else 0) := by
  have hset : (Finset.range (2 * n + 3 + 1)).filter (fun m => 2 ≤ m ∧ wallPres n m)
      = dv2 n ∪ dv2 (n + 1) ∪ dv2 (2 * n + 1) ∪ (dv2 (2 * n + 3) \ dv2 n) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range]
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_dv2 hn,
      mem_dv2 (show 1 ≤ n + 1 by omega), mem_dv2 (show 1 ≤ 2 * n + 1 by omega), mem_dv2 (show 1 ≤ 2 * n + 3 by omega),
      wallPres]
    constructor
    · rintro ⟨hm, h2, h | h | h | h⟩
      · exact Or.inl (Or.inl (Or.inl ⟨h, h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, h2⟩))
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · by_cases hn' : m ∣ n
        · exact Or.inl (Or.inl (Or.inl ⟨hn', h2⟩))
        · exact Or.inr ⟨⟨h, h2⟩, fun h' => hn' h'.1⟩
    · rintro (((⟨h, h2⟩ | ⟨h, h2⟩) | ⟨h, h2⟩) | ⟨⟨h, h2⟩, -⟩)
      · exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h2, Or.inl h⟩
      · exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h2, Or.inr (Or.inl h)⟩
      · exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h2, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨by have := Nat.le_of_dvd (by omega) h; omega, h2, Or.inr (Or.inr (Or.inr h))⟩
  have d1 : Disjoint (dv2 n) (dv2 (n + 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [mem_dv2 hn] at h1; rw [mem_dv2 (by omega)] at h2
    have := dvd_one_of h1.1 h2.1 rfl; omega
  have d2 : Disjoint (dv2 n ∪ dv2 (n + 1)) (dv2 (2 * n + 1)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [Finset.mem_union, mem_dv2 hn, mem_dv2 (by omega)] at h1; rw [mem_dv2 (by omega)] at h2
    rcases h1 with h1 | h1
    · have := dvd_one_of (Dvd.dvd.mul_left h1.1 2) h2.1 rfl; omega
    · have := dvd_one_of h2.1 (Dvd.dvd.mul_left h1.1 2) (by ring); omega
  have d3 : Disjoint (dv2 n ∪ dv2 (n + 1) ∪ dv2 (2 * n + 1)) (dv2 (2 * n + 3) \ dv2 n) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    rw [Finset.mem_sdiff, mem_dv2 (by omega), mem_dv2 hn] at h2
    rw [Finset.mem_union, Finset.mem_union, mem_dv2 hn, mem_dv2 (by omega), mem_dv2 (by omega)] at h1
    rcases h1 with (h1 | h1) | h1
    · exact h2.2 h1
    · have := dvd_one_of (Dvd.dvd.mul_left h1.1 2) h2.1.1 (by ring)
      omega
    · have h3 : m ∣ 2 := (Nat.dvd_add_right h1.1).mp (by rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]; exact h2.1.1)
      have hm2 : m = 2 := by have := Nat.le_of_dvd (by norm_num) h3; omega
      subst hm2
      omega
  have hint : dv2 (2 * n + 3) ∩ dv2 n = if n % 3 = 0 then {3} else ∅ := by
    ext m
    simp only [Finset.mem_inter, mem_dv2 hn, mem_dv2 (show 1 ≤ 2 * n + 3 by omega)]
    split_ifs with h3
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha, h2⟩, hb, -⟩
        have : m ∣ 3 := (Nat.dvd_add_right (Dvd.dvd.mul_left hb 2)).mp ha
        have := Nat.le_of_dvd (by norm_num) this
        interval_cases m <;> omega
      · rintro rfl; exact ⟨⟨by omega, by norm_num⟩, by omega, by norm_num⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha, h2⟩, hb, -⟩
      have : m ∣ 3 := (Nat.dvd_add_right (Dvd.dvd.mul_left hb 2)).mp ha
      have := Nat.le_of_dvd (by norm_num) this
      interval_cases m <;> omega
  have hsd : ∑ m ∈ dv2 (2 * n + 3) \ dv2 n, Nat.totient m
      = ∑ m ∈ dv2 (2 * n + 3), Nat.totient m - ∑ m ∈ dv2 (2 * n + 3) ∩ dv2 n, Nat.totient m := by
    have hsub : dv2 (2 * n + 3) ∩ dv2 n ⊆ dv2 (2 * n + 3) := Finset.inter_subset_left
    have := Finset.sum_sdiff hsub (f := Nat.totient)
    rw [Finset.sdiff_inter_self_left] at this
    omega
  rw [hset, Finset.sum_union d3, Finset.sum_union d2, Finset.sum_union d1, hsd, hint, sum_dv2 hn,
    sum_dv2 (N := n + 1) (by omega), sum_dv2 (N := 2 * n + 1) (by omega), sum_dv2 (N := 2 * n + 3) (by omega)]
  split_ifs with h3
  · rw [Finset.sum_singleton, Nat.totient_prime Nat.prime_three]; omega
  · rw [Finset.sum_empty]; omega

/-- The reduced pairs on a wall. -/
def wallSec (n : ℕ) : Finset (ℕ × ℕ) := sector (2 * n + 3) (wallPres n)

theorem card_wallSec {n : ℕ} (hn : 1 ≤ n) : (wallSec n).card = 6 * n + 1 - (if n % 3 = 0 then 2 else 0) := by
  unfold wallSec
  rw [card_sector _ _ (wallPres_le hn), sum_wallPres hn]

/-! ## Counting triples -/

lemma t3_eq {a b c a' b' c' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') : (a, b, c) = (a', b', c') := by
  subst h1 h2 h3; rfl

lemma t3_inj {a b c a' b' c' : ℕ} (h : (a, b, c) = (a', b', c')) : a = a' ∧ b = b' ∧ c = c' :=
  ⟨congrArg Prod.fst h, congrArg (fun t => t.2.1) h, congrArg (fun t => t.2.2) h⟩

lemma disj_of {α : Type*} {s t : Finset α} (P Q : α → Prop) (hs : ∀ x ∈ s, P x) (ht : ∀ x ∈ t, Q x)
    (h : ∀ x, P x → Q x → False) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  exact h x (hs x h1) (ht x h2)

lemma all_union {α : Type*} [DecidableEq α] {s t : Finset α} {P : α → Prop} (hs : ∀ x ∈ s, P x)
    (ht : ∀ x ∈ t, P x) : ∀ x ∈ s ∪ t, P x := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hs x h
  · exact ht x h

lemma all_image {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β} {P : β → Prop} (h : ∀ x ∈ s, P (f x)) :
    ∀ y ∈ s.image f, P y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact h x hx

/-- The triples with sum `N` (the moves of one body piece in shell `N`). -/
def CP (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun t => t.1 + t.2.1 + t.2.2 = N)

lemma mem_CP_mk {N x y z : ℕ} : (x, y, z) ∈ CP N ↔ x + y + z = N := by
  simp only [CP, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma mem_CP {N : ℕ} {t : ℕ × ℕ × ℕ} : t ∈ CP N ↔ t.1 + t.2.1 + t.2.2 = N := by
  obtain ⟨x, y, z⟩ := t
  exact mem_CP_mk

theorem two_card_CP (N : ℕ) : 2 * (CP N).card = (N + 1) * (N + 2) := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hset : CP (N + 1) = (CP N).image (fun t => (t.1 + 1, t.2.1, t.2.2)) ∪
        (Finset.range (N + 2)).image (fun y => (0, y, N + 1 - y)) := by
      ext ⟨a, b, c⟩
      constructor
      · intro h
        rw [mem_CP_mk] at h
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr (by (try dsimp only at *); omega), t3_eq rfl rfl (by (try dsimp only at *); omega)⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(a - 1, b, c), mem_CP_mk.mpr (by (try dsimp only at *); omega), t3_eq (by (try dsimp only at *); omega) rfl rfl⟩)
      · intro h
        rw [mem_CP_mk]
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨⟨x, y, z⟩, hx, e⟩ := Finset.mem_image.mp h
          rw [mem_CP_mk] at hx
          obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
          omega
        · obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
          rw [Finset.mem_range] at hy
          obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
          omega
    have hd : Disjoint ((CP N).image (fun t => (t.1 + 1, t.2.1, t.2.2)))
        ((Finset.range (N + 2)).image (fun y => (0, y, N + 1 - y))) :=
      disj_of (fun t => 1 ≤ t.1) (fun t => t.1 = 0) (all_image (fun x _ => by simp only; omega))
        (all_image (fun y _ => rfl)) (fun x h h' => by (try dsimp only at *); omega)
    have i1 : Function.Injective (fun t : ℕ × ℕ × ℕ => (t.1 + 1, t.2.1, t.2.2)) := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
      exact t3_eq (by (try dsimp only at *); omega) e2 e3
    have i2 : Function.Injective (fun y : ℕ => ((0 : ℕ), y, N + 1 - y)) := by
      intro y y' e
      exact (t3_inj e).2.1
    rw [hset, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1,
      Finset.card_image_of_injective _ i2, Finset.card_range, mul_add, ih]
    ring

theorem card_CP (N : ℕ) : (CP N).card = (N + 1) * (N + 2) / 2 := by
  have := two_card_CP N
  omega

/-- The triples with sum `N` and all entries at least 1. -/
def PC (N : ℕ) : Finset (ℕ × ℕ × ℕ) := (CP N).filter (fun t => 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2)

/-- The triples with sum `N` and the last two entries at least 1. -/
def SC (N : ℕ) : Finset (ℕ × ℕ × ℕ) := (CP N).filter (fun t => 1 ≤ t.2.1 ∧ 1 ≤ t.2.2)

lemma mem_PC_mk {N x y z : ℕ} : (x, y, z) ∈ PC N ↔ x + y + z = N ∧ 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z := by
  simp only [PC, Finset.mem_filter, mem_CP_mk]

lemma mem_SC_mk {N x y z : ℕ} : (x, y, z) ∈ SC N ↔ x + y + z = N ∧ 1 ≤ y ∧ 1 ≤ z := by
  simp only [SC, Finset.mem_filter, mem_CP_mk]

theorem two_card_PC (N : ℕ) : 2 * (PC N).card = (N - 1) * (N - 2) := by
  rcases Nat.lt_or_ge N 3 with h | h
  · interval_cases N <;> decide
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by (try dsimp only at *); omega⟩
    have hset : PC (M + 3) = (CP M).image (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) := by
      ext ⟨a, b, c⟩
      rw [mem_PC_mk]
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨(a - 1, b - 1, c - 1), mem_CP_mk.mpr (by (try dsimp only at *); omega),
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩
      · intro h
        obtain ⟨⟨x, y, z⟩, hx, e⟩ := Finset.mem_image.mp h
        rw [mem_CP_mk] at hx
        obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
        omega
    have i1 : Function.Injective (fun t : ℕ × ℕ × ℕ => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
      exact t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)
    rw [hset, Finset.card_image_of_injective _ i1, two_card_CP,
      show M + 3 - 1 = M + 2 by (try dsimp only at *); omega, show M + 3 - 2 = M + 1 by (try dsimp only at *); omega]
    ring

theorem two_card_SC (N : ℕ) : 2 * (SC N).card = N * (N - 1) := by
  rcases Nat.lt_or_ge N 2 with h | h
  · interval_cases N <;> decide
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by (try dsimp only at *); omega⟩
    have hset : SC (M + 2) = (CP M).image (fun t => (t.1, t.2.1 + 1, t.2.2 + 1)) := by
      ext ⟨a, b, c⟩
      rw [mem_SC_mk]
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨(a, b - 1, c - 1), mem_CP_mk.mpr (by (try dsimp only at *); omega), t3_eq rfl (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩
      · intro h
        obtain ⟨⟨x, y, z⟩, hx, e⟩ := Finset.mem_image.mp h
        rw [mem_CP_mk] at hx
        obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
        omega
    have i1 : Function.Injective (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2 + 1)) := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
      exact t3_eq e1 (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)
    rw [hset, Finset.card_image_of_injective _ i1, two_card_CP, show M + 2 - 1 = M + 1 by (try dsimp only at *); omega]
    ring

/-- The box holding the coefficient triples of whole shell `n`. -/
def box (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (2 * n + 5) ×ˢ Finset.range (2 * n + 5) ×ˢ Finset.range (2 * n + 5)

/-- The coefficient triples of whole shell `n` with all entries positive. -/
def posNC (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (box n).filter (fun t => 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ NC n t.1 t.2.1 t.2.2)

lemma mem_posNC_mk {n a b c : ℕ} : (a, b, c) ∈ posNC n ↔ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ NC n a b c := by
  simp only [posNC, box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2, h3, h⟩
    have := NC_le h
    exact ⟨⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, h1, h2, h3, h⟩

def dbl (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2 * t.1, 2 * t.2.1, 2 * t.2.2)
def oA (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2 * t.1 + 1, 2 * t.2.1, 2 * t.2.2)
def oB (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2 * t.2.1, 2 * t.1 + 1, 2 * t.2.2)
def oC (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (2 * t.2.1, 2 * t.2.2, 2 * t.1 + 1)

lemma dbl_inj : Function.Injective dbl := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; exact t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)
lemma oA_inj : Function.Injective oA := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; exact t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)
lemma oB_inj : Function.Injective oB := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; exact t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)
lemma oC_inj : Function.Injective oC := by
  intro ⟨a, b, c⟩ ⟨a', b', c'⟩ e; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; exact t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)

/-- The positive coefficient triples, layer by layer. -/
theorem posNC_eq (n : ℕ) : posNC n =
    (PC n).image dbl ∪ (PC (n + 1)).image dbl ∪ (PC (n + 2)).image dbl ∪
    ((SC (n + 1)).image oA ∪ (SC (n + 1)).image oB ∪ (SC (n + 1)).image oC) ∪
    ((SC n).image oA ∪ (SC n).image oB ∪ (SC n).image oC) := by
  ext ⟨a, b, c⟩
  rw [mem_posNC_mk]
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3, h⟩
    unfold NC odd1 at h
    rcases h with ⟨ha, hb, hc, hs | hs⟩ | ⟨ha, hb, hc, -, -, -, hs⟩ |
      ⟨⟨ha, hb, hc, -⟩ | ⟨ha, hb, hc, -⟩ | ⟨ha, hb, hc, -⟩, hs | hs⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨(a / 2, b / 2, c / 2),
        mem_PC_mk.mpr ⟨by omega, by omega, by omega, by omega⟩, t3_eq (by dsimp only [dbl]; omega)
          (by dsimp only [dbl]; omega) (by dsimp only [dbl]; omega)⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(a / 2, b / 2, c / 2),
        mem_PC_mk.mpr ⟨by omega, by omega, by omega, by omega⟩, t3_eq (by dsimp only [dbl]; omega)
          (by dsimp only [dbl]; omega) (by dsimp only [dbl]; omega)⟩))))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(a / 2, b / 2, c / 2),
        mem_PC_mk.mpr ⟨by omega, by omega, by omega, by omega⟩, t3_eq (by dsimp only [dbl]; omega)
          (by dsimp only [dbl]; omega) (by dsimp only [dbl]; omega)⟩)))
    · exact Or.inr (Or.inl (Or.inl (Finset.mem_image.mpr ⟨((a - 1) / 2, b / 2, c / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Finset.mem_image.mpr ⟨((a - 1) / 2, b / 2, c / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))))
    · exact Or.inr (Or.inl (Or.inr (Finset.mem_image.mpr ⟨((b - 1) / 2, a / 2, c / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Finset.mem_image.mpr ⟨((b - 1) / 2, a / 2, c / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))))
    · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨((c - 1) / 2, a / 2, b / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))
    · exact Or.inl (Or.inr (Or.inr (Finset.mem_image.mpr ⟨((c - 1) / 2, a / 2, b / 2),
        mem_SC_mk.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩, t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩)))
  · intro h
    unfold NC odd1
    rcases h with ((((h | h) | h) | ((h | h) | h)) | ((h | h) | h))
    all_goals
      obtain ⟨⟨x, y, z⟩, hx, e⟩ := Finset.mem_image.mp h
      first
        | (rw [mem_PC_mk] at hx; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; omega)
        | (rw [mem_SC_mk] at hx; obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *; omega)

/-- `2 × (9n² - 3n + 2) / 2` positive coefficient triples in whole shell `n ≥ 1`. -/
theorem two_card_posNC {n : ℕ} (hn : 1 ≤ n) : 2 * (posNC n).card = 9 * n * n + 2 - 3 * n := by
  have pcs : ∀ N, ∀ t ∈ PC N, t.1 + t.2.1 + t.2.2 = N := fun N t ht => mem_CP.mp (Finset.mem_filter.mp ht).1
  have scs : ∀ N, ∀ t ∈ SC N, t.1 + t.2.1 + t.2.2 = N := fun N t ht => mem_CP.mp (Finset.mem_filter.mp ht).1
  have fE : ∀ N, ∀ y ∈ (PC N).image dbl, y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0 ∧ y.1 + y.2.1 + y.2.2 = 2 * N :=
    fun N => all_image (fun t ht => by have := pcs N t ht; simp only [dbl]; omega)
  have fA : ∀ N, ∀ y ∈ (SC N).image oA, y.1 % 2 = 1 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0 ∧ y.1 + y.2.1 + y.2.2 = 2 * N + 1 :=
    fun N => all_image (fun t ht => by have := scs N t ht; simp only [oA]; omega)
  have fB : ∀ N, ∀ y ∈ (SC N).image oB, y.1 % 2 = 0 ∧ y.2.1 % 2 = 1 ∧ y.2.2 % 2 = 0 ∧ y.1 + y.2.1 + y.2.2 = 2 * N + 1 :=
    fun N => all_image (fun t ht => by have := scs N t ht; simp only [oB]; omega)
  have fC : ∀ N, ∀ y ∈ (SC N).image oC, y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 1 ∧ y.1 + y.2.1 + y.2.2 = 2 * N + 1 :=
    fun N => all_image (fun t ht => by have := scs N t ht; simp only [oC]; omega)
  have dE01 : Disjoint ((PC n).image dbl) ((PC (n + 1)).image dbl) :=
    disj_of _ _ (fE n) (fE (n + 1)) (fun x h h' => by (try dsimp only at *); omega)
  have dE2 : Disjoint ((PC n).image dbl ∪ (PC (n + 1)).image dbl) ((PC (n + 2)).image dbl) :=
    disj_of (fun y => y.1 + y.2.1 + y.2.2 ≤ 2 * n + 2) _
      (all_union (fun y hy => by have := fE n y hy; omega) (fun y hy => by have := fE (n + 1) y hy; omega))
      (fE (n + 2)) (fun x h h' => by (try dsimp only at *); omega)
  have dAB : ∀ N, Disjoint ((SC N).image oA) ((SC N).image oB) :=
    fun N => disj_of _ _ (fA N) (fB N) (fun x h h' => by (try dsimp only at *); omega)
  have dC : ∀ N, Disjoint ((SC N).image oA ∪ (SC N).image oB) ((SC N).image oC) :=
    fun N => disj_of (fun y => y.1 % 2 = 1 ∨ y.2.1 % 2 = 1) _
      (all_union (fun y hy => by have := fA N y hy; omega) (fun y hy => by have := fB N y hy; omega))
      (fC N) (fun x h h' => by (try dsimp only at *); omega)
  have oddsum : ∀ N, ∀ y ∈ (SC N).image oA ∪ (SC N).image oB ∪ (SC N).image oC,
      ¬ (y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0) ∧ y.1 + y.2.1 + y.2.2 = 2 * N + 1 :=
    fun N => all_union (all_union (fun y hy => by have := fA N y hy; omega) (fun y hy => by have := fB N y hy; omega))
      (fun y hy => by have := fC N y hy; omega)
  have evens : ∀ y ∈ (PC n).image dbl ∪ (PC (n + 1)).image dbl ∪ (PC (n + 2)).image dbl,
      y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0 :=
    all_union (all_union (fun y hy => by have := fE n y hy; omega) (fun y hy => by have := fE (n + 1) y hy; omega))
      (fun y hy => by have := fE (n + 2) y hy; omega)
  have dEO : Disjoint ((PC n).image dbl ∪ (PC (n + 1)).image dbl ∪ (PC (n + 2)).image dbl)
      ((SC (n + 1)).image oA ∪ (SC (n + 1)).image oB ∪ (SC (n + 1)).image oC) :=
    disj_of _ _ evens (oddsum (n + 1)) (fun x h h' => h'.1 h)
  have dEOO : Disjoint ((PC n).image dbl ∪ (PC (n + 1)).image dbl ∪ (PC (n + 2)).image dbl ∪
      ((SC (n + 1)).image oA ∪ (SC (n + 1)).image oB ∪ (SC (n + 1)).image oC))
      ((SC n).image oA ∪ (SC n).image oB ∪ (SC n).image oC) :=
    disj_of (fun y => (y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0) ∨ y.1 + y.2.1 + y.2.2 = 2 * n + 3) _
      (all_union (fun y hy => Or.inl (evens y hy)) (fun y hy => by have := oddsum (n + 1) y hy; omega))
      (oddsum n) (fun x h h' => by rcases h with h | h
                                   · exact h'.1 h
                                   · omega)
  rw [posNC_eq, Finset.card_union_of_disjoint dEOO, Finset.card_union_of_disjoint dEO,
    Finset.card_union_of_disjoint dE2, Finset.card_union_of_disjoint dE01, Finset.card_union_of_disjoint (dC _),
    Finset.card_union_of_disjoint (dAB _), Finset.card_union_of_disjoint (dC _), Finset.card_union_of_disjoint (dAB _)]
  simp only [Finset.card_image_of_injective _ dbl_inj, Finset.card_image_of_injective _ oA_inj,
    Finset.card_image_of_injective _ oB_inj, Finset.card_image_of_injective _ oC_inj]
  have g0 := two_card_PC n
  have g1 := two_card_PC (n + 1)
  have g2 := two_card_PC (n + 2)
  have s1 := two_card_SC (n + 1)
  have s0 := two_card_SC n
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by (try dsimp only at *); omega
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at g0 g1 g2 s1 s0 ⊢
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by (try dsimp only at *); omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at g0
    rw [show k + 2 - 1 = k + 1 by omega] at s0
    rw [show k + 2 + 1 - 1 = k + 2 by (try dsimp only at *); omega, show k + 2 + 1 - 2 = k + 1 by (try dsimp only at *); omega] at g1
    rw [show k + 2 + 2 - 1 = k + 3 by (try dsimp only at *); omega, show k + 2 + 2 - 2 = k + 2 by (try dsimp only at *); omega] at g2
    rw [show k + 2 + 1 - 1 = k + 2 by (try dsimp only at *); omega] at s1
    have e : 9 * (k + 2) * (k + 2) = 9 * (k * k) + 36 * k + 36 := by ring
    have f0 : (k + 1) * k = k * k + k := by ring
    have f1 : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by ring
    have f2 : (k + 3) * (k + 2) = k * k + 5 * k + 6 := by ring
    have f3 : (k + 2 + 1) * (k + 2) = k * k + 5 * k + 6 := by ring
    rw [f0] at g0; rw [f1] at g1 s0; rw [f2] at g2; rw [f3] at s1; rw [e]
    omega

/-- The positive coefficient triples with first and last entries equal. -/
def mirNC (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (posNC n).filter (fun t => t.1 = t.2.2)

theorem card_mirNC (n : ℕ) : (mirNC n).card = (n - 1) / 2 + 2 * (n / 2) + 2 * ((n + 1) / 2) := by
  have hset : mirNC n = (Finset.Icc 1 ((n - 1) / 2)).image (fun x => (2 * x, 2 * (n - 2 * x), 2 * x)) ∪
      (Finset.Icc 1 (n / 2)).image (fun x => (2 * x, 2 * (n + 1 - 2 * x), 2 * x)) ∪
      (Finset.Icc 1 ((n + 1) / 2)).image (fun x => (2 * x, 2 * (n + 2 - 2 * x), 2 * x)) ∪
      (Finset.Icc 1 ((n + 1) / 2)).image (fun x => (2 * x, 2 * (n + 1 - 2 * x) + 1, 2 * x)) ∪
      (Finset.Icc 1 (n / 2)).image (fun x => (2 * x, 2 * (n - 2 * x) + 1, 2 * x)) := by
    ext ⟨a, b, c⟩
    rw [mirNC, Finset.mem_filter, mem_posNC_mk]
    simp only [Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2, h3, h⟩, hac⟩
      try dsimp only at hac
      subst hac
      unfold NC odd1 at h
      rcases h with ⟨ha, hb, hc, hs | hs⟩ | ⟨ha, hb, hc, -, -, -, hs⟩ |
        ⟨⟨ha, hb, hc, -⟩ | ⟨ha, hb, hc, -⟩ | ⟨ha, hb, hc, -⟩, hs | hs⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.mpr ⟨a / 2, Finset.mem_Icc.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩,
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨a / 2, Finset.mem_Icc.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩,
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))))
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨a / 2, Finset.mem_Icc.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩,
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩)))
      · omega
      · omega
      · exact Or.inr (Finset.mem_image.mpr ⟨a / 2, Finset.mem_Icc.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩,
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩)
      · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨a / 2, Finset.mem_Icc.mpr ⟨by (try dsimp only at *); omega, by (try dsimp only at *); omega⟩,
          t3_eq (by (try dsimp only at *); omega) (by (try dsimp only at *); omega) (by (try dsimp only at *); omega)⟩))
      · omega
      · omega
    · intro h
      rcases h with ((((h | h) | h) | h) | h)
      all_goals
        obtain ⟨x, hx, e⟩ := Finset.mem_image.mp h
        rw [Finset.mem_Icc] at hx
        obtain ⟨e1, e2, e3⟩ := t3_inj e; try dsimp only at *
        unfold NC odd1
        omega
  have inj : ∀ f : ℕ → ℕ × ℕ × ℕ, (∀ x, (f x).1 = 2 * x) → Function.Injective f := by
    intro f hf x y e
    have := congrArg Prod.fst e
    rw [hf, hf] at this
    omega
  have sm : ∀ (f : ℕ → ℕ × ℕ × ℕ) (s : Finset ℕ) (L : ℕ), (∀ x ∈ s, (f x).1 + (f x).2.1 + (f x).2.2 = L) →
      ∀ y ∈ s.image f, y.1 + y.2.1 + y.2.2 = L := fun f s L h => all_image h
  have sA := sm (fun x => (2 * x, 2 * (n - 2 * x), 2 * x)) (Finset.Icc 1 ((n - 1) / 2)) (2 * n)
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp only; omega)
  have sB := sm (fun x => (2 * x, 2 * (n + 1 - 2 * x), 2 * x)) (Finset.Icc 1 (n / 2)) (2 * n + 2)
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp only; omega)
  have sC := sm (fun x => (2 * x, 2 * (n + 2 - 2 * x), 2 * x)) (Finset.Icc 1 ((n + 1) / 2)) (2 * n + 4)
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp only; omega)
  have sD := sm (fun x => (2 * x, 2 * (n + 1 - 2 * x) + 1, 2 * x)) (Finset.Icc 1 ((n + 1) / 2)) (2 * n + 3)
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp only; omega)
  have sE := sm (fun x => (2 * x, 2 * (n - 2 * x) + 1, 2 * x)) (Finset.Icc 1 (n / 2)) (2 * n + 1)
    (fun x hx => by rw [Finset.mem_Icc] at hx; simp only; omega)
  have d1 := disj_of _ _ sA sB (fun x h h' => by (try dsimp only at *); omega)
  have d2 := disj_of (fun y => y.1 + y.2.1 + y.2.2 ≤ 2 * n + 2) _
    (all_union (fun y hy => by have := sA y hy; omega) (fun y hy => by have := sB y hy; omega)) sC
    (fun x h h' => by (try dsimp only at *); omega)
  have d3 := disj_of (fun y => y.1 + y.2.1 + y.2.2 ≠ 2 * n + 3) _
    (all_union (all_union (fun y hy => by have := sA y hy; omega) (fun y hy => by have := sB y hy; omega))
      (fun y hy => by have := sC y hy; omega)) sD (fun x h h' => h h')
  have d4 := disj_of (fun y => y.1 + y.2.1 + y.2.2 ≠ 2 * n + 1) _
    (all_union (all_union (all_union (fun y hy => by have := sA y hy; omega) (fun y hy => by have := sB y hy; omega))
      (fun y hy => by have := sC y hy; omega)) (fun y hy => by have := sD y hy; omega)) sE (fun x h h' => h h')
  rw [hset, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ (inj _ (fun _ => rfl)),
    Finset.card_image_of_injective _ (inj _ (fun _ => rfl)), Finset.card_image_of_injective _ (inj _ (fun _ => rfl)),
    Finset.card_image_of_injective _ (inj _ (fun _ => rfl)), Finset.card_image_of_injective _ (inj _ (fun _ => rfl))]
  simp only [Nat.card_Icc]
  omega

theorem card_mirNC_eq {n : ℕ} (hn : 1 ≤ n) : (mirNC n).card = (5 * n - 1) / 2 := by
  rw [card_mirNC]; omega

end HeptaFormula
