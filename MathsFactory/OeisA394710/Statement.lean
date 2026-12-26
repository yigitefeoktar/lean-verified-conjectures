import Mathlib

/-!
OEIS A394710, https://oeis.org/A394710 (Leo Hennig, May 02 2026). Name of the sequence:
"Numbers k such that the sum of the number of divisors of its proper divisors including 1,
each number of divisors to some power greater than zero, is equal to k itself."

The open observation is the entry's comment:
"12 seems to be the only number, for which the sum of d(divisors of n), number of divisors,
is equal to the number itself."

The entry's example fixes which divisors are summed (the proper ones, each with exponent 1):
"Divisors of 12 are 1,2,3,4,6, d(1) = 1, d(2) = 2, d(3) = 2, d(4) = 3, d(6) = 4, and summed
up, they give 1+2+2+3+4 = 12."

Formalization choices:
* `d(m)`, the number of divisors of `m`, is `m.divisors.card`.
* "Proper divisors" are the divisors of `n` other than `n` itself, including `1`: this is
  Mathlib's `Nat.properDivisors n` (for `n = 12`: `{1, 2, 3, 4, 6}`, as in the example).
* The comment is the special case of the sequence's definition where every exponent is `1`.
  It claims that `n = 12` is the only number whose proper divisors have divisor counts summing
  to `n`. The sequence is over positive integers (offset 1), so the claim is for `n ≥ 1`.
  (For `n = 0` Mathlib's `properDivisors 0` is empty and the sum is `0`.)
-/

namespace MathsFactory.OeisA394710

/-- The sum of `d(m)` over the proper divisors `m` of `n`, where `d(m)` is the number of
divisors of `m`. -/
def properTauSum (n : ℕ) : ℕ := ∑ m ∈ n.properDivisors, m.divisors.card

/- The example in the entry: the proper divisors of 12 are 1, 2, 3, 4, 6 and the sum is 12. -/
example : Nat.properDivisors 12 = {1, 2, 3, 4, 6} := by decide
example : properTauSum 12 = 1 + 2 + 2 + 3 + 4 := by decide +kernel

/- The first values, for n = 1, ..., 24: only n = 12 gives the value n. -/
example : (List.range' 1 24).map properTauSum =
    [0, 1, 1, 3, 1, 5, 1, 6, 3, 5, 1, 12, 1, 5, 5, 10, 1, 12, 1, 12, 5, 5, 1, 22] := by
  decide +kernel

/-- The comment of A394710: `12` is the only positive integer `n` for which the sum of the
numbers of divisors of the proper divisors of `n` equals `n`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (properTauSum n = n ↔ n = 12)

end MathsFactory.OeisA394710
