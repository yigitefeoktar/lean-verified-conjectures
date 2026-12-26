import Mathlib

/-!
OEIS A386245, https://oeis.org/A386245, and A386246, https://oeis.org/A386246 (entries by
Will Gosnell and Robert Israel, Jul 16 2025):
A386245: "Composite numbers k such that A075255(k) is a square."
  Comment: "Composite numbers k such that k - sopfr(k) is a square, where sopfr(k) is the sum of
  prime factors of k with multiplicity." Data: 4, 6, 22, 135, 166, 444, 454, 636, 650, ...
  Comment: "Is this sequence disjoint from A386246?"
A386246: "Composite numbers k such that A075254(k) is a square."
  Comment: "Composite numbers k such that k + sopfr(k) is a square, where sopfr(k) is the sum of
  prime factors of k with multiplicity." Data: 27, 108, 171, 240, 456, 603, 744, 936, ...
  Comment: "Is this sequence disjoint from A386245?"
A075255: "a(n) = n - (sum of prime factors of n (with repetition))."
A075254: "a(n) = n + (sum of prime factors of n taken with repetition)."

This file formalizes the question "Is A386245 disjoint from A386246?".

Formalization choices:
* `sopfr n` is the sum of the prime factors of `n` with multiplicity, the sum of the list
  `Nat.primeFactorsList n` (A001414; `sopfr 1 = 0`).
* "Composite" is `1 < k ∧ ¬ k.Prime`.
* "is a square" is Mathlib's `IsSquare` (`∃ r, a = r * r`), so 0 counts as a square
  (A386245 starts with 4, where 4 - (2 + 2) = 0).
* `k - sopfr k` is natural-number subtraction. For composite `k` it never truncates, since
  `sopfr k ≤ k` (a sum of factors >= 2 is at most their product); the examples include 4.
* `Claim` is "no number is in both sequences". A proof of `Claim` answers the question "yes, they
  are disjoint", a proof of `¬ Claim` answers it "no".
-/

namespace MathsFactory.OeisA386245

/-- Sum of the prime factors of `n`, with multiplicity (A001414). -/
def sopfr (n : ℕ) : ℕ := (Nat.primeFactorsList n).sum

/-- Membership in A386245: `k` is composite and `k - sopfr(k)` is a square. -/
def InA386245 (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime ∧ IsSquare (k - sopfr k)

/-- Membership in A386246: `k` is composite and `k + sopfr(k)` is a square. -/
def InA386246 (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime ∧ IsSquare (k + sopfr k)

/-- The question in A386245 and A386246: are the two sequences disjoint? -/
def Claim : Prop := ∀ k : ℕ, InA386245 k → ¬ InA386246 k

/- sopfr on small values: 22 = 2 * 11, 108 = 2^2 * 3^3, 171 = 3^2 * 19. -/
example : sopfr 22 = 13 ∧ sopfr 108 = 13 ∧ sopfr 171 = 25 ∧ sopfr 4 = 4 := by
  simp [sopfr, Nat.primeFactorsList_ofNat]

/- First terms of A386245: 4 (4 - 4 = 0 = 0^2), 6 (6 - 5 = 1), 22 (22 - 13 = 9). -/
example : InA386245 4 ∧ InA386245 6 ∧ InA386245 22 := by
  refine ⟨⟨by norm_num, by norm_num, 0, ?_⟩, ⟨by norm_num, by norm_num, 1, ?_⟩,
    ⟨by norm_num, by norm_num, 3, ?_⟩⟩ <;> simp [sopfr, Nat.primeFactorsList_ofNat]

/- First terms of A386246: 27 (27 + 9 = 36), 108 (108 + 13 = 121), 171 (171 + 25 = 196). -/
example : InA386246 27 ∧ InA386246 108 ∧ InA386246 171 := by
  refine ⟨⟨by norm_num, by norm_num, 6, ?_⟩, ⟨by norm_num, by norm_num, 11, ?_⟩,
    ⟨by norm_num, by norm_num, 14, ?_⟩⟩ <;> simp [sopfr, Nat.primeFactorsList_ofNat]

/- 5 and 7 are prime, so they are in neither sequence although 5 - 5 = 0 and 7 - 7 = 0. -/
example : ¬ InA386245 5 ∧ ¬ InA386245 7 := by
  simp [InA386245]
  norm_num

end MathsFactory.OeisA386245
