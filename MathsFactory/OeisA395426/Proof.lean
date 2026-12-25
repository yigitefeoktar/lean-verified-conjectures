import MathsFactory.OeisA395426.Statement

/-!
Proof of the OEIS A395426 formula (claude-opus-5-5, 2026-12-24).

Idea: every nonempty pattern has exactly one translate inside the grid that touches row 0
and column 0 (subtract the minimum row and the minimum column). So `T n k` is one more than
the number of subsets of the grid that touch row 0 and column 0, and inclusion-exclusion
counts those.
-/

namespace MathsFactory.OeisA395426

open Finset

/-- Subsets of the grid that avoid row 0. -/
def noRow (n k : ℕ) : Finset Pattern := ((grid n k).filter fun p => p.1 ≠ 0).powerset

/-- Subsets of the grid that avoid column 0. -/
def noCol (n k : ℕ) : Finset Pattern := ((grid n k).filter fun p => p.2 ≠ 0).powerset

/-- Subsets of the grid that touch both row 0 and column 0. -/
def touching (n k : ℕ) : Finset Pattern := (grid n k).powerset \ (noRow n k ∪ noCol n k)

theorem mem_grid {n k : ℕ} {p : Dot} :
    p ∈ grid n k ↔ (0 ≤ p.1 ∧ p.1 < n) ∧ (0 ≤ p.2 ∧ p.2 < k) := by
  simp [grid, Finset.mem_product, Finset.mem_Ico]

theorem mem_touching {n k : ℕ} {s : Pattern} :
    s ∈ touching n k ↔ s ⊆ grid n k ∧ (∃ p ∈ s, p.1 = 0) ∧ (∃ p ∈ s, p.2 = 0) := by
  simp only [touching, noRow, noCol, mem_sdiff, mem_union, mem_powerset, not_or]
  constructor
  · rintro ⟨hs, h1, h2⟩
    refine ⟨hs, ?_, ?_⟩
    · by_contra h
      push Not at h
      exact h1 fun p hp => mem_filter.mpr ⟨hs hp, h p hp⟩
    · by_contra h
      push Not at h
      exact h2 fun p hp => mem_filter.mpr ⟨hs hp, h p hp⟩
  · rintro ⟨hs, ⟨p, hp, hp1⟩, ⟨q, hq, hq2⟩⟩
    exact ⟨hs, fun h => (mem_filter.mp (h hp)).2 hp1, fun h => (mem_filter.mp (h hq)).2 hq2⟩

/-! ### Counting the touching subsets -/

theorem card_grid (n k : ℕ) : (grid n k).card = n * k := by
  simp [grid, card_product, Int.card_Ico]

theorem filter_row (n k : ℕ) :
    (grid n k).filter (fun p => p.1 ≠ 0) = Finset.Ico (1 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) k := by
  ext ⟨a, b⟩
  simp only [grid, mem_filter, mem_product, mem_Ico]
  omega

theorem filter_col (n k : ℕ) :
    (grid n k).filter (fun p => p.2 ≠ 0) = Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (1 : ℤ) k := by
  ext ⟨a, b⟩
  simp only [grid, mem_filter, mem_product, mem_Ico]
  omega

theorem filter_row_inter_col (n k : ℕ) :
    (grid n k).filter (fun p => p.1 ≠ 0) ∩ (grid n k).filter (fun p => p.2 ≠ 0) =
      Finset.Ico (1 : ℤ) n ×ˢ Finset.Ico (1 : ℤ) k := by
  ext ⟨a, b⟩
  simp only [grid, mem_inter, mem_filter, mem_product, mem_Ico]
  omega

theorem toNat_sub_one (n : ℕ) : ((n : ℤ) - 1).toNat = n - 1 := by
  omega

theorem card_noRow (n k : ℕ) : (noRow n k).card = 2 ^ ((n - 1) * k) := by
  rw [noRow, card_powerset, filter_row, card_product, Int.card_Ico, Int.card_Ico]
  simp

theorem card_noCol (n k : ℕ) : (noCol n k).card = 2 ^ (n * (k - 1)) := by
  rw [noCol, card_powerset, filter_col, card_product, Int.card_Ico, Int.card_Ico]
  simp

theorem card_noRow_inter_noCol (n k : ℕ) :
    (noRow n k ∩ noCol n k).card = 2 ^ ((n - 1) * (k - 1)) := by
  rw [noRow, noCol, ← powerset_inter_eq_inter, card_powerset, filter_row_inter_col, card_product,
    Int.card_Ico, Int.card_Ico]
  simp

theorem card_touching (n k : ℕ) :
    (touching n k).card + 2 ^ (n * (k - 1)) + 2 ^ ((n - 1) * k) =
      2 ^ (n * k) + 2 ^ ((n - 1) * (k - 1)) := by
  have hsub : noRow n k ∪ noCol n k ⊆ (grid n k).powerset := by
    intro s hs
    rcases mem_union.mp hs with h | h
    · exact mem_powerset.mpr ((mem_powerset.mp h).trans (filter_subset _ _))
    · exact mem_powerset.mpr ((mem_powerset.mp h).trans (filter_subset _ _))
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_union_add_card_inter (noRow n k) (noCol n k)
  rw [card_powerset, card_grid] at h1
  rw [card_noRow, card_noCol, card_noRow_inter_noCol] at h2
  rw [touching]
  omega

/-! ### One representative per nonempty class -/

theorem rooted_empty : rooted (∅ : Pattern) = ∅ := by
  simp [rooted]

theorem rooted_eq_empty {s : Pattern} : rooted s = ∅ ↔ s = ∅ := by
  simp [rooted]

/-- Every nonempty pattern in the grid has a translate that touches row 0 and column 0. -/
theorem exists_touching {n k : ℕ} {s : Pattern} (hs : s ⊆ grid n k) (hne : s.Nonempty) :
    ∃ t ∈ touching n k, rooted t = rooted s := by
  have h1 : (s.image Prod.fst).Nonempty := hne.image _
  have h2 : (s.image Prod.snd).Nonempty := hne.image _
  set m1 := (s.image Prod.fst).min' h1 with hm1
  set m2 := (s.image Prod.snd).min' h2 with hm2
  have hle1 : ∀ p ∈ s, m1 ≤ p.1 := fun p hp => min'_le _ _ (mem_image_of_mem _ hp)
  have hle2 : ∀ p ∈ s, m2 ≤ p.2 := fun p hp => min'_le _ _ (mem_image_of_mem _ hp)
  obtain ⟨q1, hq1, hq1e⟩ := mem_image.mp (min'_mem (s.image Prod.fst) h1)
  obtain ⟨q2, hq2, hq2e⟩ := mem_image.mp (min'_mem (s.image Prod.snd) h2)
  rw [← hm1] at hq1e
  rw [← hm2] at hq2e
  have hm1nn : 0 ≤ m1 := hq1e ▸ (mem_grid.mp (hs hq1)).1.1
  have hm2nn : 0 ≤ m2 := hq2e ▸ (mem_grid.mp (hs hq2)).2.1
  refine ⟨shift s (-(m1, m2)), ?_, rooted_shift s _⟩
  rw [mem_touching]
  refine ⟨?_, ⟨q1 + -(m1, m2), mem_image_of_mem _ hq1, ?_⟩,
    ⟨q2 + -(m1, m2), mem_image_of_mem _ hq2, ?_⟩⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    have hg := mem_grid.mp (hs hp)
    have a1 := hle1 p hp
    have a2 := hle2 p hp
    rw [mem_grid]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    omega
  · simp [hq1e]
  · simp [hq2e]

/-- Two touching patterns that are translates of each other are equal. -/
theorem touching_injOn (n k : ℕ) : Set.InjOn rooted (touching n k : Set Pattern) := by
  intro s hs t ht hst
  rw [mem_coe, mem_touching] at hs ht
  obtain ⟨v, hv⟩ := (rooted_eq_iff s t).mp hst
  obtain ⟨hsg, ⟨p1, hp1, hp1e⟩, ⟨p2, hp2, hp2e⟩⟩ := hs
  obtain ⟨htg, ⟨q1, hq1, hq1e⟩, ⟨q2, hq2, hq2e⟩⟩ := ht
  -- translating a dot of `s` on row 0 (column 0) lands in the grid, so `v` is nonnegative
  have hm1 : p1 + v ∈ t := hv ▸ mem_image_of_mem _ hp1
  have hm2 : p2 + v ∈ t := hv ▸ mem_image_of_mem _ hp2
  have g1 := mem_grid.mp (htg hm1)
  have g2 := mem_grid.mp (htg hm2)
  -- a dot of `t` on row 0 (column 0) comes from a dot of `s`, so `v` is nonpositive
  rw [← hv] at hq1 hq2
  obtain ⟨r1, hr1, hr1e⟩ := mem_image.mp hq1
  obtain ⟨r2, hr2, hr2e⟩ := mem_image.mp hq2
  have f1 := mem_grid.mp (hsg hr1)
  have f2 := mem_grid.mp (hsg hr2)
  have e1 : (r1 + v).1 = q1.1 := by rw [hr1e]
  have e2 : (r2 + v).2 = q2.2 := by rw [hr2e]
  simp only [Prod.fst_add, Prod.snd_add] at g1 g2 e1 e2
  have hv0 : v = 0 := Prod.ext (by simp; omega) (by simp; omega)
  rw [← hv, hv0, shift_zero]

theorem image_rooted (n k : ℕ) :
    (grid n k).powerset.image rooted = insert ∅ ((touching n k).image rooted) := by
  ext c
  simp only [mem_image, mem_powerset, mem_insert]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases s.eq_empty_or_nonempty with h | h
    · left
      rw [h, rooted_empty]
    · right
      exact exists_touching hs h
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨∅, empty_subset _, rooted_empty⟩
    · exact ⟨t, (mem_touching.mp ht).1, rfl⟩

theorem T_eq (n k : ℕ) : T n k = (touching n k).card + 1 := by
  rw [T, image_rooted, card_insert_of_notMem, card_image_of_injOn (touching_injOn n k)]
  rw [mem_image]
  rintro ⟨t, ht, h⟩
  obtain ⟨_, ⟨p, hp, _⟩, _⟩ := mem_touching.mp ht
  rw [rooted_eq_empty] at h
  simp [h] at hp

theorem proof : Claim := by
  intro n k _ _
  rw [T_eq]
  have := card_touching n k
  omega

end MathsFactory.OeisA395426
