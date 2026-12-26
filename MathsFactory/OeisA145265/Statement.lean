import Mathlib

/-!
OEIS A145265 (offset 1; Leroy Quet, Oct 05 2008): https://oeis.org/A145265

Name: "A positive integer n is included if there exists a positive integer m such that
Sum_{k>=0} floor(n/(m+k)) = n."
Data: 1, 4, 5, 8, 15, 18, 19, 22, 23, 26, 33, 36, 37, 40, 41, 44, 51, 54, 55, 58, ...
Comment: "Does this sequence contain all of those and only those, positive integers that are
congruent to 0, 1, 4, 5, 8, 15 (mod 18)? - _Leroy Quet_, Oct 31 2008"
(Bryce Herdt, Nov 02 2008: "It appears that the terms are precisely those congruent to 0, 1, 4,
5, 8, or 15 modulo 18.")
Example on the page: "Checking n = 8: floor(8/3) + floor(8/4) + floor(8/5) + floor(8/6) +
floor(8/7) + floor(8/8) = 2 + 2 + 1 + 1 + 1 + 1 = 8. So 8 is included in the sequence. Checking
n = 6: floor(6/2) + floor(6/3) + floor(6/4) + floor(6/5) + floor(6/6) = 3 + 2 + 1 + 1 + 1 = 8,
which is > 6. But floor(6/3) + floor(6/4) + floor(6/5) + floor(6/6) = 2 + 1 + 1 + 1 = 5, which
is < 6. So 6 is not included in the sequence."

Formalization choices:
* `n / (m + k)` is natural-number division, i.e. `floor(n/(m+k))` for `m + k > 0`.
* The infinite sum `Sum_{k>=0}` is cut off at `k <= n` (`Finset.range (n + 1)`): for `m >= 1`
  and `k >= n` we have `m + k > n`, so every omitted term `floor(n/(m+k))` is `0`, and the
  finite sum equals the infinite one.
* "positive integer m" is `1 ≤ m`; "positive integer n" is `1 ≤ n` in the claim.
* Quet's question ("all of those and only those") is stated with the answer "yes": for every
  `n ≥ 1`, `n` is in the sequence if and only if `n % 18 ∈ {0, 1, 4, 5, 8, 15}`. (If it fails
  for some `n`, the claim is false, which is a disproof.)
-/

namespace MathsFactory.OeisA145265

/-- The tail sum `Sum_{k>=0} floor(n/(m+k))`, cut off at `k ≤ n` (all later terms are `0`
when `m ≥ 1`). -/
def S (n m : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n / (m + k)

/-- `n` is a term of A145265: some positive integer `m` has `Sum_{k>=0} floor(n/(m+k)) = n`. -/
def InSeq (n : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ S n m = n

/- The worked example on the OEIS page: `S 8 3 = 8`, `S 6 2 = 8`, `S 6 3 = 5`. -/
example : S 8 3 = 8 ∧ S 6 2 = 8 ∧ S 6 3 = 5 := by decide +kernel

/- Some terms from the data, with a witness `m`. -/
example : InSeq 1 ∧ InSeq 4 ∧ InSeq 5 ∧ InSeq 8 ∧ InSeq 15 ∧ InSeq 18 :=
  ⟨⟨1, le_refl _, by decide +kernel⟩, ⟨2, by decide, by decide +kernel⟩,
   ⟨2, by decide, by decide +kernel⟩, ⟨3, by decide, by decide +kernel⟩,
   ⟨5, by decide, by decide +kernel⟩, ⟨6, by decide, by decide +kernel⟩⟩

/- The terms up to 60 of the data (1, 4, ..., 59), computed with `m` searched over `1..n`
(for `m > n` every term of the sum is `0`, so no other `m` can give `n ≥ 1`). -/
example : (List.range' 1 60).filter (fun n => (List.range' 1 n).any fun m => S n m == n) =
    [1, 4, 5, 8, 15, 18, 19, 22, 23, 26, 33, 36, 37, 40, 41, 44, 51, 54, 55, 58, 59] := by
  decide +kernel

/-- Quet's question on A145265, with the answer "yes": a positive integer `n` is a term
exactly when `n` is congruent to 0, 1, 4, 5, 8 or 15 modulo 18. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (InSeq n ↔ n % 18 ∈ ({0, 1, 4, 5, 8, 15} : Finset ℕ))

end MathsFactory.OeisA145265
