import Mathlib

/-!
OEIS A316312, https://oeis.org/A316312 (entry by Debapriyay Mukhopadhyay, Jun 29 2018):
"Numbers k such that the sum of the digits of the numbers 1, 2, 3, ... up to (k - 1) is
divisible by k."
Offset 1. Data: 1, 3, 5, 7, 9, 12, 15, 20, 27, 40, 45, 60, 63, 80, 81, 100, 180, 181, 300, ...
Examples: "For n = 7, sum of the digits of the numbers 1 to 6 is 21, which is divisible by 7.",
"For n = 12, sum of the digits of the numbers 1 to 11 is 48, which is divisible by 12.",
"For n = 15, sum of the digits of the numbers 1 to 14 is 60, which is divisible by 15.",
"16 is not in the sequence because the sum of the digits of the numbers 1 to 15 is 66, which is
not divisible by 16."
Comment: "Is it true that if k is a term then 100 * k is a term?"

This file formalizes that question.

Formalization choices:
* The sum of the (decimal) digits of `n` is `(Nat.digits 10 n).sum` (`Nat.digits 10 n` lists the
  digits of `n`, least significant first; `Nat.digits 10 0 = []`).
* `digitTotal k` is the sum of the digits of all the numbers `1, 2, ..., k - 1`, i.e. the sum
  of `(Nat.digits 10 i).sum` over `i ∈ Finset.Icc 1 (k - 1)`. For `k = 0` and `k = 1` the range
  is empty and the total is `0`.
* The terms are the positive `k` (the data start at `1`; `0` is not listed) with
  `k ∣ digitTotal k`. `k = 1` is a term since `1 ∣ 0`.
* `Claim` is the comment's question with the answer "yes": for every `k`, if `k` is a term then
  `100 * k` is a term.
-/

namespace MathsFactory.OeisA316312

/-- The sum of the digits of the numbers `1, 2, ..., k - 1`. -/
def digitTotal (k : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (k - 1), (Nat.digits 10 i).sum

/-- `k` is a term of A316312: `k` is positive and divides the sum of the digits of the numbers
`1, 2, ..., k - 1`. -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ k ∣ digitTotal k

instance (k : ℕ) : Decidable (IsTerm k) := by
  unfold IsTerm; infer_instance

/-- The question in A316312: if `k` is a term, then `100 * k` is a term. -/
def Claim : Prop :=
  ∀ k : ℕ, IsTerm k → IsTerm (100 * k)

/-! ### Sanity checks against the entry -/

/- The entry's examples: the digit sums of 1..6, 1..11, 1..14, 1..15 total 21, 48, 60, 66. -/
example : digitTotal 7 = 21 ∧ digitTotal 12 = 48 ∧ digitTotal 15 = 60 ∧ digitTotal 16 = 66 := by
  decide +kernel

/- 7, 12, 15 are terms and 16 is not, as in the examples. -/
example : IsTerm 7 ∧ IsTerm 12 ∧ IsTerm 15 ∧ ¬ IsTerm 16 := by decide +kernel

/- The terms up to 200 are the first 18 data terms
1, 3, 5, 7, 9, 12, 15, 20, 27, 40, 45, 60, 63, 80, 81, 100, 180, 181. -/
example : (List.range 201).filter (fun k => decide (IsTerm k)) =
    [1, 3, 5, 7, 9, 12, 15, 20, 27, 40, 45, 60, 63, 80, 81, 100, 180, 181] := by
  decide +kernel

end MathsFactory.OeisA316312
