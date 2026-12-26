import MathsFactory.OeisA381079.ClaudeLemmas

/-!
Proof of A381079's Claim: for `n ≥ 1`, `a n = 0` exactly when `n` is 2, 3, 6 or 12.

* `n ≥ 16`: the partition with part `k = (n - 7) / 3` once, part 2 repeated `k + 3` times and
  part 1 repeated `n - 3k - 6` (1 to 3) times is counted (`a_ne_zero_of_ge`).
* `n ≤ 15`, `n ∉ {2, 3, 6, 12}`: an explicit counted partition, checked by `decide`.
* `n ∈ {2, 3, 6, 12}`: every partition of `n` appears in the complete enumeration `enumAux n n 1`
  of sorted lists, and `decide` checks that none of them is counted (`a_eq_zero_of`).
-/

namespace MathsFactory.OeisA381079

theorem a_ne_zero {n : ℕ} (hn : 1 ≤ n) (h : ¬ (n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 12)) : a n ≠ 0 := by
  rcases le_or_gt 16 n with h16 | h16
  · exact a_ne_zero_of_ge h16
  · interval_cases n
    · exact a_ne_zero_of (Nat.Partition.ofSums 1 {1} rfl) (by decide +kernel)
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr (Or.inl rfl)) h
    · exact a_ne_zero_of (Nat.Partition.ofSums 4 {2, 2} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 5 {2, 1, 1, 1} rfl) (by decide +kernel)
    · exact absurd (Or.inr (Or.inr (Or.inl rfl))) h
    · exact a_ne_zero_of (Nat.Partition.ofSums 7 {3, 1, 1, 1, 1} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 8 {2, 2, 2, 1, 1} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 9 {3, 3, 3} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 10 {3, 3, 1, 1, 1, 1} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 11 {5, 1, 1, 1, 1, 1, 1} rfl) (by decide +kernel)
    · exact absurd (Or.inr (Or.inr (Or.inr rfl))) h
    · exact a_ne_zero_of (Nat.Partition.ofSums 13 {6, 1, 1, 1, 1, 1, 1, 1} rfl)
        (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 14 {3, 3, 3, 3, 1, 1} rfl) (by decide +kernel)
    · exact a_ne_zero_of (Nat.Partition.ofSums 15 {7, 1, 1, 1, 1, 1, 1, 1, 1} rfl)
        (by decide +kernel)

theorem a_two : a 2 = 0 := a_eq_zero_of (by decide +kernel)

theorem a_three : a 3 = 0 := a_eq_zero_of (by decide +kernel)

theorem a_six : a 6 = 0 := a_eq_zero_of (by decide +kernel)

theorem a_twelve : a 12 = 0 := a_eq_zero_of (by decide +kernel)

theorem proof : Claim := by
  intro n hn
  constructor
  · intro h
    by_contra hne
    exact a_ne_zero hn hne h
  · rintro (rfl | rfl | rfl | rfl)
    · exact a_two
    · exact a_three
    · exact a_six
    · exact a_twelve

end MathsFactory.OeisA381079
