import MathsFactory.OeisA377464.OpenaiTriangle

/-! Read the two triangular sums one binary digit at a time. -/

namespace MathsFactory.OeisA377464

private theorem weight_even {n : ℕ} (hn : 0 < n) : weight (2*n) = weight n := by
  unfold weight
  rw [Nat.digits_base_mul (by decide : 1 < 2) hn, List.sum_cons, zero_add]

private theorem weight_odd (n : ℕ) : weight (2*n+1) = weight n + 1 := by
  unfold weight
  rw [Nat.add_comm (2*n) 1, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide)),
      List.sum_cons, Nat.add_comm 1]

/-- The leading 1 accounts for the offset in the disjoint-pair count.
The total is odd as soon as a second 1 has appeared. -/
theorem counts_by_weight (n : ℕ) (hn : 0 < n) :
    apart n + 1 = (weight n : ZMod 2) ∧ (2 ≤ weight n → total n = 1) := by
  revert hn
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn
  by_cases h : n = 1
  · subst n
    rw [show weight 1 = 1 by decide]
    exact ⟨by decide, by omega⟩
  have hp : 0 < n / 2 := by omega
  obtain ⟨hd, ht⟩ := ih (n / 2) (by omega) hp
  have cases₂ : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  rcases cases₂ with he | ho
  · rw [he, apart_even, weight_even hp, total_even]
    exact ⟨hd, ht⟩
  · rw [ho, apart_odd hp, weight_odd, total_odd hp, hd, Nat.cast_add, Nat.cast_one]
    exact ⟨rfl, fun _ => rfl⟩

theorem proof : Claim := by
  intro n h hodd
  have hn : 0 < n := by
    by_contra! hz
    have h0 : n = 0 := by omega
    simp [h0, weight] at h
  obtain ⟨hd, ht⟩ := counts_by_weight n hn
  have hw := (ZMod.natCast_eq_natCast_iff' (weight n) 1 2).mpr hodd
  rw [Nat.cast_one] at hw
  have hz : apart n = 0 := add_right_cancel (hd.trans (hw.trans (zero_add 1).symm))
  apply (ZMod.natCast_eq_natCast_iff' (a n) 1 2).mp
  rw [splitCount, ht (by omega), hz, sub_zero, Nat.cast_one]

end MathsFactory.OeisA377464
