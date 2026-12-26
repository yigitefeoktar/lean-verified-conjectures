import Mathlib

/-!
OEIS A384488, https://oeis.org/A384488 (entry by Juri-Stepan Gerasimov, May 30 2025):
"Numbers k having a divisor d such that d - k/d is prime."
Offset 1. Data: 3, 4, 6, 8, 10, 12, 14, 15, 18, 20, 24, 26, 28, 30, 32, 35, 36, 38, 40, 42, ...
Comment: "Presumably, all odd terms are in A000466."
A000466 (https://oeis.org/A000466) is "a(n) = 4*n^2 - 1", offset 0
(data -1, 3, 15, 35, 63, 99, ...).

Formalization choices:
* "k has a divisor d" is `d ∈ k.divisors`. Mathlib's `Nat.divisors k` is the finset of the
  positive divisors of `k`, and `Nat.divisors 0 = ∅`, so `k = 0` is never a term. This matches the
  entry: it lists positive integers (the PARI/Magma programs range over `k ≥ 1`).
* "d - k/d is prime" is `Nat.Prime (d - k / d)`. For a divisor `d` of `k`, `k / d` is exact.
  The subtraction is natural-number subtraction, which truncates at 0. This is harmless: when
  `d ≤ k / d` the integer difference is `≤ 0`, which is not prime, and the truncated value `0`
  is not prime either. The `example` after `IsTerm` proves that `IsTerm` agrees with the
  integer reading ("the integer `d - k/d` equals some prime `p`").
* "in A000466" is `InA000466 k`: some `n ≥ 0` has `(k : ℤ) = 4 * n ^ 2 - 1`, computed in ℤ as
  in A000466 (whose first term is `-1`).
* `Claim` is the comment: every odd term `k` of A384488 is in A000466.
-/

namespace MathsFactory.OeisA384488

/-- `k` is a term of A384488: `k` has a (positive) divisor `d` such that `d - k/d` is prime. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ d ∈ k.divisors, Nat.Prime (d - k / d)

/-- `k` is a term of A000466, `a(n) = 4 n^2 - 1` (`n ≥ 0`), computed in ℤ. -/
def InA000466 (k : ℕ) : Prop :=
  ∃ n : ℕ, (k : ℤ) = 4 * (n : ℤ) ^ 2 - 1

/-- The comment in A384488: "Presumably, all odd terms are in A000466." -/
def Claim : Prop :=
  ∀ k : ℕ, IsTerm k → Odd k → InA000466 k

/- `IsTerm` agrees with the integer reading of the definition: `k ≥ 1` has a divisor `d` such
that the integer `d - k/d` is a prime number. -/
example (k : ℕ) : IsTerm k ↔
    0 < k ∧ ∃ d : ℕ, d ∣ k ∧ ∃ p : ℕ, p.Prime ∧ (d : ℤ) - ((k / d : ℕ) : ℤ) = p := by
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨hdk, hk⟩ := Nat.mem_divisors.mp hd
    refine ⟨Nat.pos_of_ne_zero hk, d, hdk, d - k / d, hp, ?_⟩
    have h2 : 2 ≤ d - k / d := hp.two_le
    omega
  · rintro ⟨hk, d, hdk, p, hp, hdp⟩
    refine ⟨d, Nat.mem_divisors.mpr ⟨hdk, hk.ne'⟩, ?_⟩
    have h2 : 2 ≤ p := hp.two_le
    have : d - k / d = p := by omega
    rwa [this]

/-- `IsTerm` is decidable (a bounded search over the divisors), used only by the data check. -/
instance : DecidablePred IsTerm := fun k =>
  inferInstanceAs (Decidable (∃ d ∈ k.divisors, Nat.Prime (d - k / d)))

/- The terms of A384488 up to 42 match the OEIS data. -/
example : (List.range 43).filter (fun k => decide (IsTerm k)) =
    [3, 4, 6, 8, 10, 12, 14, 15, 18, 20, 24, 26, 28, 30, 32, 35, 36, 38, 40, 42] := by
  decide +kernel

/- The first terms of A000466 are -1, 3, 15, 35, 63, 99. -/
example : (List.range 6).map (fun n : ℕ => 4 * (n : ℤ) ^ 2 - 1) = [-1, 3, 15, 35, 63, 99] := by
  decide +kernel

end MathsFactory.OeisA384488
