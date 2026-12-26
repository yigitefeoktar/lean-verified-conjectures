import Mathlib

/-!
OEIS A372438, https://oeis.org/A372438 (entry by Gus Wiseman, May 04 2024):
"Least binary index equals greatest prime index."
Offset 1. Data: 6, 18, 20, 54, 56, 60, 100, 162, 168, 176, 180, 280, 300, 392, 416, 486, ...
Comments: "A binary index of n is any position of a 1 in its reversed binary expansion. The
binary indices of n are row n of A048793."
"A prime index of n is a number m such that prime(m) divides n. The multiset of prime indices
of n is row n of A112798."
"Are there any squarefree terms > 6?"
Formula: "A001511(a(n)) = A061395(a(n))."
Example: "The binary indices of 60 are {3,4,5,6}, the prime indices are {1,1,2,3}, and 3 = 3,
so 60 is in the sequence."
Mathematica: `Select[Range[1000], Min[bix[#]] == Max[prix[#]] &]`, where `bix[n]` lists the
positions of the 1s in `Reverse[IntegerDigits[n, 2]]` and `prix[1] = {}`.

This file formalizes the question with the answer "no": no squarefree term exceeds 6.

Formalization choices:
* `binaryIndices n`: the positions `k ≥ 1` of the 1s in the reversed binary expansion of `n`
  (least significant bit first, positions counted from 1), i.e. the `k ≥ 1` with
  `Nat.testBit n (k - 1)`. A set bit `k - 1` has `2 ^ (k - 1) ≤ n`, so `k ≤ n` and
  `Finset.range (n + 1)` holds them all.
* `primeIndices n`: the set of prime indices of `n`. For a prime `p`, `Nat.primeCounting p`
  (the number of primes `≤ p`) is the `m` with `prime(m) = p`, so the image of `n`'s prime
  divisors under `Nat.primeCounting` is the set of `m` with `prime(m) ∣ n`. The entry uses
  the multiset, but its maximum equals the maximum of the set. The last example below checks
  this against the literal comment: for `n ≠ 0`, `m ∈ primeIndices n` iff `m ≥ 1` and
  `prime(m) = Nat.nth Nat.Prime (m - 1)` divides `n`.
* `IsTerm n`: some `k` is both the least binary index and the greatest prime index of `n`,
  i.e. Min[bix[n]] == Max[prix[n]]. For `n = 1` there are no prime indices (Mathematica's
  `Max[{}]` is `-Infinity`), so `1` is not a term, as in the data.
* The sequence runs over positive integers (`Range[1000]` starts at 1), so `Claim` says: every
  positive squarefree `n` that is a term satisfies `n ≤ 6`, i.e. there are no squarefree
  terms `> 6`. (`Squarefree 0` is false anyway.)
-/

namespace MathsFactory.OeisA372438

/-- The binary indices of `n`: the positions (counted from 1) of the 1s in the reversed binary
expansion of `n`, i.e. the `k ≥ 1` with bit `k - 1` of `n` set. -/
def binaryIndices (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun k => 0 < k ∧ n.testBit (k - 1) = true)

/-- The prime indices of `n` (as a set): `π(p)` for the primes `p ∣ n`, where `π(p)` is the
index `m` with `prime(m) = p`. -/
def primeIndices (n : ℕ) : Finset ℕ :=
  n.primeFactors.image Nat.primeCounting

/-- `n` is a term of A372438: its least binary index equals its greatest prime index. -/
def IsTerm (n : ℕ) : Prop :=
  ∃ k ∈ binaryIndices n, k ∈ primeIndices n ∧
    (∀ b ∈ binaryIndices n, k ≤ b) ∧ (∀ m ∈ primeIndices n, m ≤ k)

instance : DecidablePred IsTerm := fun n => by
  unfold IsTerm
  infer_instance

/-- Wiseman's question "Are there any squarefree terms > 6?", answered "no": every positive
squarefree term of A372438 is at most `6`. -/
def Claim : Prop :=
  ∀ n : ℕ, 0 < n → Squarefree n → IsTerm n → n ≤ 6

/-! ### Sanity checks against the entry -/

/- The entry's example: the binary indices of 60 are {3,4,5,6}, its prime indices are
{1,2,3} (the multiset {1,1,2,3} as a set), and 60 is a term. -/
example : binaryIndices 60 = {3, 4, 5, 6} ∧ primeIndices 60 = {1, 2, 3} ∧ IsTerm 60 := by
  decide +kernel

/- The binary indices of 6, 18, 20, 100 as listed in the entry's example table:
6 ~ {2,3}, 18 ~ {2,5}, 20 ~ {3,5}, 100 ~ {3,6,7}. -/
example : binaryIndices 6 = {2, 3} ∧ binaryIndices 18 = {2, 5} ∧ binaryIndices 20 = {3, 5} ∧
    binaryIndices 100 = {3, 6, 7} := by
  decide +kernel

/- The terms up to 300 are exactly the first 13 data terms. -/
example : (Finset.range 301).filter IsTerm =
    {6, 18, 20, 54, 56, 60, 100, 162, 168, 176, 180, 280, 300} := by
  decide +kernel

/- 6 is a squarefree term (the "6" in the question); 1, 2, 3 and 30 are not terms. -/
example : Squarefree 6 ∧ IsTerm 6 ∧ ¬ IsTerm 1 ∧ ¬ IsTerm 2 ∧ ¬ IsTerm 3 ∧ ¬ IsTerm 30 := by
  refine ⟨Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/- `primeIndices` matches the comment "a prime index of n is a number m such that prime(m)
divides n", with `prime(m) = Nat.nth Nat.Prime (m - 1)` (so `prime(1) = 2`). -/
example (n m : ℕ) (hn : n ≠ 0) :
    m ∈ primeIndices n ↔ 0 < m ∧ Nat.nth Nat.Prime (m - 1) ∣ n := by
  have key : ∀ p, p.Prime → Nat.primeCounting p = Nat.primeCounting' p + 1 := by
    intro p hp
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨by rw [key p hpp]; omega, ?_⟩
    rw [key p hpp, Nat.add_sub_cancel, Nat.primeCounting', Nat.nth_count hpp]
    exact Nat.dvd_of_mem_primeFactors hp
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.2 ⟨Nat.nth Nat.Prime (m - 1),
      Nat.mem_primeFactors.2 ⟨Nat.prime_nth_prime _, hd, hn⟩, ?_⟩
    rw [key _ (Nat.prime_nth_prime _), Nat.primeCounting'_nth_eq]
    omega

end MathsFactory.OeisA372438
