import MathsFactory.OeisA381079.Statement

/-!
Helper lemmas for A381079 (claude family): a complete enumeration of partitions as sorted
lists (used to show `a n = 0` for `n = 2, 3, 6, 12`), and an explicit counted partition for
every `n ≥ 16`.
-/

namespace MathsFactory.OeisA381079

/-- `IsCounted` as a property of the multiset of parts. -/
def Good (s : Multiset ℕ) : Prop :=
  ∃ i ∈ s, (∀ j ∈ s, s.count j ≤ s.count i) ∧ s.count i = s.dedup.sum

instance : DecidablePred Good := fun _ => Multiset.decidableExistsMultiset

theorem isCounted_iff {n : ℕ} (p : n.Partition) : IsCounted p ↔ Good p.parts := Iff.rfl

/-- `enumAux f n lo` lists nondecreasing lists of integers `≥ lo` with sum `n`; it contains all
of them when `n ≤ f` and `0 < lo` (`f` is fuel for structural recursion). -/
def enumAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, lo => if n = 0 then [[]] else
      (List.range' lo (n + 1 - lo)).flatMap fun x => (enumAux f (n - x) x).map (x :: ·)

theorem mem_enumAux : ∀ (l : List ℕ) (f n lo : ℕ), l.Pairwise (· ≤ ·) → (∀ x ∈ l, lo ≤ x) →
    0 < lo → l.sum = n → n ≤ f → l ∈ enumAux f n lo := by
  intro l
  induction l with
  | nil =>
    intro f n lo _ _ _ hs _
    simp only [List.sum_nil] at hs
    subst hs
    cases f <;> simp [enumAux]
  | cons x t ih =>
    intro f n lo hp hlo hpos hs hf
    rw [List.pairwise_cons] at hp
    have hx : lo ≤ x := hlo x (by simp)
    simp only [List.sum_cons] at hs
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hn : n ≠ 0 := by omega
    simp only [enumAux, hn, ite_false, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    exact ⟨x, ⟨hx, by omega⟩, t,
      ih f (n - x) x hp.2 (fun z hz => hp.1 z hz) (by omega) (by omega) (by omega), rfl⟩

/-- Every partition of `n` is, as a multiset, one of the lists in `enumAux n n 1`. -/
theorem exists_mem_enum {n : ℕ} (p : n.Partition) :
    ∃ l ∈ enumAux n n 1, (l : Multiset ℕ) = p.parts := by
  refine ⟨p.parts.sort, mem_enumAux _ _ _ _ (Multiset.pairwise_sort _ _) ?_ one_pos ?_ le_rfl,
    Multiset.sort_eq _ _⟩
  · intro x hx
    rw [Multiset.mem_sort] at hx
    exact p.parts_pos hx
  · rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

theorem a_eq_zero_of {n : ℕ} (h : ∀ l ∈ enumAux n n 1, ¬ Good (l : Multiset ℕ)) : a n = 0 := by
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  obtain ⟨l, hl, hlp⟩ := exists_mem_enum p
  exact h l hl (by rw [hlp]; exact hp)

theorem a_ne_zero_of {n : ℕ} (p : n.Partition) (hp : IsCounted p) : a n ≠ 0 :=
  Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩

/-- The family for `n ≥ 16`: part `k` once, part `2` repeated `k + 3` times, part `1` repeated
`j` times, with `k ≥ 3` and `1 ≤ j ≤ 3`. The greatest multiplicity is `k + 3 = 1 + 2 + k`. -/
theorem good_family (k j : ℕ) (hk : 3 ≤ k) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    Good (k ::ₘ (Multiset.replicate (k + 3) 2 + Multiset.replicate j 1)) := by
  set s := k ::ₘ (Multiset.replicate (k + 3) 2 + Multiset.replicate j 1) with hs
  have hk2 : k ≠ 2 := by omega
  have hk1 : k ≠ 1 := by omega
  have c2 : s.count 2 = k + 3 := by
    simp [hs, Multiset.count_replicate, Ne.symm hk2]
  have ht : s.toFinset = {k, 2, 1} := by
    ext x
    simp only [hs, Multiset.toFinset_cons, Multiset.toFinset_add, Finset.mem_insert,
      Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
    omega
  have hsum : s.dedup.sum = k + 3 := by
    have : s.dedup.sum = ∑ x ∈ s.toFinset, x := by
      rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.map_id']
    rw [this, ht, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_singleton]
  refine ⟨2, by simp [hs], ?_, by rw [c2, hsum]⟩
  intro x hx
  rw [c2]
  have hx' : x = k ∨ x = 2 ∨ x = 1 := by
    simp only [hs, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hx
    omega
  rcases hx' with rfl | rfl | rfl
  · simp [hs, Multiset.count_replicate, hk2]
    split_ifs <;> omega
  · omega
  · simp [hs, Multiset.count_replicate, hk1.symm]
    omega

/-- `a n ≠ 0` for every `n ≥ 16`. -/
theorem a_ne_zero_of_ge {n : ℕ} (hn : 16 ≤ n) : a n ≠ 0 := by
  set k := (n - 7) / 3 with hk
  set j := n - 3 * k - 6 with hj
  have hk3 : 3 ≤ k := by omega
  have hj1 : 1 ≤ j := by omega
  have hj3 : j ≤ 3 := by omega
  let s : Multiset ℕ := k ::ₘ (Multiset.replicate (k + 3) 2 + Multiset.replicate j 1)
  have hpos : ∀ {i}, i ∈ s → 0 < i := by
    intro i hi
    simp only [s, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hi
    omega
  have hsum : s.sum = n := by
    simp only [s, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega
  exact a_ne_zero_of ⟨s, hpos, hsum⟩ (good_family k j hk3 hj1 hj3)

end MathsFactory.OeisA381079
