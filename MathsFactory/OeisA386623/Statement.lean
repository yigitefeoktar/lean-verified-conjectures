import Mathlib

/-!
OEIS A386623, https://oeis.org/A386623 (offset 1; entry by Will Gosnell and Robert Israel,
Jul 27 2025): "Numbers k such that k - A224787(k) is a square."
Data: 1, 64, 630, 1225, 1296, 1750, 1925, 2079, 3125, 3402, 3888, 7150, ...
Comment: "a(1) = 1 and a(7) = 1925 have k - A224787(k) = 1.  Are there any others?
- _Will Gosnell_ and _Robert Israel_, Aug 01 2025"

OEIS A224787, https://oeis.org/A224787 (offset 1; Jiwon Lee, Apr 17 2013):
"Sum of cubes of prime factors of n (counted with multiplicity)."
Data: 0, 8, 27, 16, 125, 35, 343, 24, 54, 133, 1331, 43, 2197, 351, 152, 32, ...

Formalization choices:
* `A224787 n` is the sum of `p ^ 3` over `Nat.primeFactorsList n`, the list of prime factors of
  `n` with multiplicity (so `A224787 1 = 0`; `A224787 0 = 0` is outside the entry's range and
  irrelevant here).
* "k - A224787(k) = 1" is read in `ℤ`, so no natural-number subtraction is involved.
* `k` ranges over the positive integers (the entries' offset 1).
* The question "Are there any others?" is the proposition `Claim`: there is a positive `k`,
  different from `1` and `1925`, with `k - A224787(k) = 1`. A proof of `Claim` answers "yes",
  a proof of `¬ Claim` answers "no".
-/

namespace MathsFactory.OeisA386623

/-- A224787: sum of the cubes of the prime factors of `n`, counted with multiplicity. -/
def A224787 (n : ℕ) : ℕ := (n.primeFactorsList.map (· ^ 3)).sum

/-- The question in A386623: is there a positive `k` other than `1` and `1925` with
`k - A224787(k) = 1`? -/
def Claim : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≠ 1 ∧ k ≠ 1925 ∧ (k : ℤ) - (A224787 k : ℤ) = 1

/- The first 16 terms of A224787 (its data section), evaluated in the kernel. -/
example : (List.range' 1 16).map A224787 =
    [0, 8, 27, 16, 125, 35, 343, 24, 54, 133, 1331, 43, 2197, 351, 152, 32] := by
  decide +kernel

/- The two solutions named in the comment: 1 - 0 = 1 and 1925 - (2*5^3 + 7^3 + 11^3) = 1. -/
example : A224787 1 = 0 := by decide +kernel
example : (1925 : ℕ).primeFactorsList = [5, 5, 7, 11] ∧ A224787 1925 = 1924 := by
  decide +kernel

/- The worked example of A386623: 630 - A224787(630) = 630 - 530 = 100, a square. -/
example : A224787 630 = 530 := by decide +kernel

end MathsFactory.OeisA386623
