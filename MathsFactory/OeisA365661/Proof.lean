import MathsFactory.OeisA365661.Statement

/-!
Proof that the triangle A365661 has exactly two zeros, `T(2,1)` and `T(4,2)`.

Witnesses, for `0 ≤ k ≤ n` outside the two zeros:
* `k = 0`: any strict partition with the empty subset (`∅` for `n = 0`, `{n}` for `n > 0`);
* `k = n > 0`: the partition `{n}` with the subset `{n}`;
* `0 < k < n`, `2k ≠ n`: the partition `{k, n - k}` with the subset `{k}`;
* `n = 2k`, `k ≥ 3`: the partition `{k, k - 1, 1}` with the subset `{k}`.
The cases left are `(n, k) = (2, 1)` and `(4, 2)`, and there `T n k = 0` is checked by `decide`.
-/

namespace MathsFactory.OeisA365661

/-- A strict partition `s` of `n` with a subset `t` summing to `k` makes `T n k` positive. -/
theorem T_pos_of {n k : ℕ} (s t : Finset ℕ) (h0 : 0 ∉ s) (hs : ∑ i ∈ s, i = n)
    (ht : t ⊆ s) (htk : ∑ i ∈ t, i = k) : 0 < T n k := by
  unfold T
  apply Finset.card_pos.mpr
  refine ⟨s, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, t, Finset.mem_powerset.mpr ht, htk⟩
  unfold strictPartitions
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, h0, hs⟩
  intro i hi
  rw [Finset.mem_range]
  have : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (fun j _ => Nat.zero_le j) hi
  omega

theorem T_two_one : T 2 1 = 0 := by decide +kernel

theorem T_four_two : T 4 2 = 0 := by decide +kernel

/-- Every entry of the triangle other than `T(2,1)` and `T(4,2)` is positive. -/
theorem T_pos {n k : ℕ} (hk : k ≤ n) (h : ¬ ((n = 2 ∧ k = 1) ∨ (n = 4 ∧ k = 2))) :
    0 < T n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact T_pos_of ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    · refine T_pos_of {n} ∅ ?_ (by simp) (by simp) (by simp)
      simp only [Finset.mem_singleton]
      omega
  rcases eq_or_lt_of_le hk with rfl | hkn
  · refine T_pos_of {k} {k} ?_ (by simp) le_rfl (by simp)
    simp only [Finset.mem_singleton]
    omega
  by_cases h2 : 2 * k = n
  · subst h2
    have hk3 : 3 ≤ k := by omega
    refine T_pos_of {k, k - 1, 1} {k} ?_ ?_ ?_ (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega)]
      omega
    · simp
  · refine T_pos_of {k, n - k} {k} ?_ ?_ ?_ (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [Finset.sum_pair (by omega)]
      omega
    · simp

theorem proof : Claim := by
  intro n k hk
  constructor
  · intro h0
    by_contra hne
    exact (Nat.pos_iff_ne_zero.mp (T_pos hk hne)) h0
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T_two_one
    · exact T_four_two

end MathsFactory.OeisA365661
