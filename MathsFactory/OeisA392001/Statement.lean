import Mathlib

/-!
OEIS A392001, https://oeis.org/A392001 (offset 1; entry by Peter Luschny, Dec 31 2025):
"Numbers k such that k + 1 is not a power of an odd prime and 2*k + 1 is not a prime power."
Data: 7, 17, 19, 25, 27, 31, 32, 34, 37, 38, 43, 45, 47, 49, 55, 57, 59, 61, 64, 67, ...
Example: "7 is a term because 8 is even and 15 is not a prime power. 13 is not a term because
27 is a prime power. 32 is a term because both 33 and 65 are not a prime power."
Formula section: "Apparently A045979 \ {1, 13} is a subsequence."

OEIS A045979, https://oeis.org/A045979 (offset 1):
"Numbers m such that the Bernoulli number B_{2m} has denominator 6."
Data: 1, 7, 13, 17, 19, 31, 37, 43, 47, 49, 59, 61, 67, 71, 73, 79, 91, 97, ...

This file formalizes the "Apparently" claim: every term of A045979 other than 1 and 13 is a
term of A392001.

Formalization choices:
* A392001 lists positive integers (the entry's program tests `range(1, 161)`), so
  `InA392001 k` includes `1 ≤ k`.
* "k + 1 is a power of an odd prime" is `Odd (k + 1) ∧ IsPrimePow (k + 1)`: Mathlib's
  `IsPrimePow n` means `n = p ^ j` with `p` prime and `j ≥ 1`, and such an `n` is odd exactly
  when `p` is odd. (`k + 1 ≥ 2`, so the power `p ^ 0 = 1` never matters.) "2*k + 1 is a prime
  power" is `IsPrimePow (2 * k + 1)`.
* A045979 also lists positive integers, so `InA045979 m` includes `1 ≤ m`. The Bernoulli
  number is Mathlib's `bernoulli`; its sign convention (B_1 = -1/2) does not affect `B_{2m}`,
  and `Rat.den` is the denominator of the reduced fraction.
* `Claim` says: for every `m` in A045979 with `m ≠ 1` and `m ≠ 13`, `m` is in A392001.
  A proof of `¬ Claim` shows the "Apparently" claim is false.
-/

namespace MathsFactory.OeisA392001

/-- `k` is a term of A392001. -/
def InA392001 (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ (Odd (k + 1) ∧ IsPrimePow (k + 1)) ∧ ¬ IsPrimePow (2 * k + 1)

instance : DecidablePred InA392001 := fun k => by unfold InA392001; infer_instance

/-- `m` is a term of A045979: the Bernoulli number B_{2m} has denominator 6. -/
def InA045979 (m : ℕ) : Prop :=
  1 ≤ m ∧ (bernoulli (2 * m)).den = 6

/-- The claim from the Formula section of A392001: A045979 \ {1, 13} is a subsequence of
A392001. -/
def Claim : Prop :=
  ∀ m : ℕ, InA045979 m → m ≠ 1 → m ≠ 13 → InA392001 m

/- The terms of A392001 below 68 match the data section, and 13 is not a term. -/
example : (List.range 68).filter (fun k => decide (InA392001 k)) =
    [7, 17, 19, 25, 27, 31, 32, 34, 37, 38, 43, 45, 47, 49, 55, 57, 59, 61, 64, 67] := by
  decide +kernel

/- The first terms of A045979: B_2 = 1/6, so 1 is a term; B_4 = -1/30 and B_6 = 1/42, so 2 and
3 are not. -/
example : InA045979 1 := ⟨le_rfl, by rw [bernoulli_two, Rat.inv_ofNat_den]⟩
example : ¬ InA045979 2 := fun h => by
  have h2 := h.2
  rw [bernoulli_four, Rat.neg_den, Rat.inv_ofNat_den] at h2
  omega
example : ¬ InA045979 3 := fun h => by
  have h2 := h.2
  rw [bernoulli_six, Rat.inv_ofNat_den] at h2
  omega

end MathsFactory.OeisA392001
