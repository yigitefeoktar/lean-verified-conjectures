import MathsFactory.OeisA387911.OpenaiSuffixes

namespace MathsFactory.OeisA387911

open Finset

/-- The left part is positive. An all-zero right part cannot match, even
when the left part is a multiple of nine. -/
theorem root_test {a b : ℕ} (ha : 0 < a) :
    digitalRoot a = digitalRoot b ↔ 0 < b ∧ 2 * b % 9 = (b + a) % 9 := by
  unfold digitalRoot
  split_ifs <;> omega

theorem split_iff {k x : ℕ} (hx : 10 ^ k ≤ x) :
    hasSplit (k + 1) x ↔ hit k x (x % 9) := by
  unfold hasSplit hit
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hjk := Nat.le_of_lt_succ (mem_Ico.mp hj).2
  have hp : 0 < x / 10 ^ j :=
    Nat.div_pos ((Nat.pow_le_pow_right (by decide) hjk).trans hx) (by positivity)
  have he : x % 9 = (x % 10 ^ j + x / 10 ^ j) % 9 :=
    (congrArg (fun z => z % 9) (Nat.mod_add_div x (10 ^ j))).symm.trans (place_mod _ _ _)
  rw [root_test hp, he]

/-- Exclude the block with a zero leading digit. -/
theorem sum_leading (w : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Ico w (w * 10), f x =
      ∑ y ∈ range w, ∑ i ∈ range 9, f (y + w * (i + 1)) := by
  suffices h : (∑ x ∈ range w, f x) + (∑ x ∈ Ico w (w * 10), f x) =
      (∑ x ∈ range w, f x) + (∑ y ∈ range w, ∑ i ∈ range 9, f (y + w * (i + 1))) from
    Nat.add_left_cancel h
  rw [sum_range_add_sum_Ico _ (by omega : w ≤ w * 10), sum_blocks, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [sum_range_succ' _ 9]
  simp [add_comm]

theorem leading_miss (k y i : ℕ) :
    (if ¬hasSplit (k + 1) (y + 10 ^ k * (i + 1)) then 1 else 0 : ℕ) =
      miss k y ((y + (i + 1)) % 9) := by
  have hw : 10 ^ k ≤ y + 10 ^ k * (i + 1) := by rw [Nat.mul_succ]; omega
  have ht : (y + 10 ^ k * (i + 1)) % 10 ^ k = y % 10 ^ k :=
    Nat.add_mul_mod_self_left _ _ _
  simp only [split_iff hw, hit_congr ht, place_mod, miss, ite_not]

/-- For every fixed tail, the nine leading digits exhaust the nine possible
residues of the whole number exactly once. Sum over the residues first. -/
theorem no_split_count (k : ℕ) :
    ((Ico (10 ^ k) (10 ^ (k + 1))).filter fun x => ¬hasSplit (k + 1) x).card =
      9 ^ (k + 1) := by
  rw [card_filter, pow_succ, sum_leading]
  calc
    _ = ∑ y ∈ range (10 ^ k), ∑ t ∈ range 9, miss k y t := by
      apply sum_congr rfl
      intro y _
      rw [← sum_digits (miss k y) y 1 (Or.inl rfl)]
      simp only [one_mul, leading_miss]
    _ = ∑ _t ∈ range 9, 9 ^ k := by
      rw [sum_comm]
      exact sum_congr rfl fun t ht => sum_tails k t (mem_range.mp ht)
    _ = 9 ^ (k + 1) := by simp [pow_succ, mul_comm]

theorem proof : Claim := by
  rintro (_ | k) hn
  · omega
  have h := card_filter_add_card_filter_not (s := Ico (10 ^ k) (10 ^ (k + 1)))
    (hasSplit (k + 1))
  rw [no_split_count, Nat.card_Ico] at h
  have size : (10 : ℕ) ^ (k + 1) - 10 ^ k = 9 * 10 ^ k := by rw [pow_succ]; omega
  rw [size] at h
  unfold count
  rw [Nat.add_sub_cancel, ← h, Nat.add_sub_cancel]

end MathsFactory.OeisA387911
