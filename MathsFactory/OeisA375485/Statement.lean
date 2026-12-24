import Mathlib

/-!
# OEIS A375485: reflected inputs give a constant sum of prime XOR counts

Source: https://oeis.org/A375485 (Rémy Sigrist, Aug 17 2024), offset 0.

Name, quoted: "a(n) is the number of integers k between 0 and n such that n XOR k is a prime
number (where XOR denotes the bitwise XOR operator)."
PARI program in the entry: `a(n) = sum(k = 0, n, isprime(bitxor(n, k)))`.

Formula section, quoted: "Empirically, if 2^k <= n < 2^(k+1) then a(n) + a(A054429(n)) only
depends on k."

A054429 (https://oeis.org/A054429, offset 1): "Simple self-inverse permutation of natural numbers:
list each block of 2^n numbers (from 2^n to 2^(n+1) - 1) in reverse order." Its formula section
gives "a(n) = 3*A053644(n) - n - 1", where A053644(n) is the most significant power of 2 that is
<= n, i.e. `2 ^ Nat.log 2 n`. For n >= 1 the natural-number subtractions below never truncate,
and the claim only evaluates A054429 at n >= 2^k >= 1.

`Claim` says: for every k >= 0 there is one value c such that every n with 2^k <= n < 2^(k+1)
has a(n) + a(A054429(n)) = c.
-/

namespace MathsFactory.OeisA375485

/-- A375485: the number of `j` with `0 ≤ j ≤ n` such that `n XOR j` is prime. -/
def a (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun j => (n ^^^ j).Prime)).card

/-- A054429 (for `n ≥ 1`): `3 * A053644(n) - n - 1`, which reverses each block
`2^m ≤ n < 2^(m+1)`. -/
def A054429 (n : ℕ) : ℕ := 3 * 2 ^ Nat.log 2 n - n - 1

/-- The OEIS formula: if `2^k ≤ n < 2^(k+1)` then `a(n) + a(A054429(n))` only depends on `k`. -/
def Claim : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → a n + a (A054429 n) = c

/-! First terms, checked against the OEIS data. -/

example : (List.range 16).map a = [0, 0, 2, 2, 2, 2, 4, 4, 2, 2, 4, 4, 4, 4, 6, 6] := by
  decide

example : (List.range' 1 15).map A054429 = [1, 3, 2, 7, 6, 5, 4, 15, 14, 13, 12, 11, 10, 9, 8] := by
  decide

end MathsFactory.OeisA375485
