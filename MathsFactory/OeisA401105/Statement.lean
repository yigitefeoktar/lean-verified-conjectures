import Mathlib

/-!
OEIS A401105, https://oeis.org/A401105 (offset 0; entry by Ali Sada, Oct 14 2026):
"Number of unordered representations of 2^n as a sum of two numbers, each an odd prime
multiplied by a power of 2."
Data: 0, 0, 0, 1, 3, 5, 10, 13, 21, 32, 54, 79, 132, 208, 359, ...
Comments:
"a(n) counts the unordered representations 2^n = p*2^k + q*2^k, where p and q are distinct odd
primes and 0 <= k <= n-3."
"Questions: 1) Does every odd prime appear in at least one pair in this sequence?
2) How many different partners can a particular prime have?"
Example: "a(5) = 5 because: 32 = 3 + 29, 32 = 2*3 + 2*13, 32 = 2^2*3 + 2^2*5, 32 = 2*5 + 2*11,
32 = 13 + 19."

This file formalizes question 1 only.

Formalization choices:
* `pairs n` is the finite set of representations counted by a(n): triples `((p, q), k)` with
  `p < q` (the two primes are distinct, and the representation is unordered), `p` and `q` odd
  primes, `k + 3 ≤ n` (the entry's `0 <= k <= n-3`, written without natural-number
  subtraction) and `2^n = p*2^k + q*2^k`. The bounds `p, q < 2^n` and `k ≤ n` from the ranges
  only make the set finite: the other conditions imply them.
* `a n` is the number of such representations; the examples below check it against the data
  and the worked example.
* "p appears in at least one pair" means: `p` is one of the two primes of a representation in
  some `pairs n`.
* `Claim` is "every odd prime appears in at least one pair". A proof of `Claim` answers
  question 1 "yes", a proof of `¬ Claim` answers "no".
-/

namespace MathsFactory.OeisA401105

open Finset

/-- The representations `2^n = p*2^k + q*2^k` counted by A401105(n), as triples `((p, q), k)`
with `p < q` odd primes and `0 ≤ k ≤ n - 3`. -/
def pairs (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((range (2 ^ n) ×ˢ range (2 ^ n)) ×ˢ range (n + 1)).filter fun x =>
    x.1.1 < x.1.2 ∧ x.1.1.Prime ∧ x.1.2.Prime ∧ x.1.1 ≠ 2 ∧ x.1.2 ≠ 2 ∧ x.2 + 3 ≤ n ∧
      2 ^ n = x.1.1 * 2 ^ x.2 + x.1.2 * 2 ^ x.2

/-- A401105(n). -/
def a (n : ℕ) : ℕ := (pairs n).card

/-- Question 1 of A401105: does every odd prime appear in at least one pair? -/
def Claim : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ n, ∃ x ∈ pairs n, x.1.1 = p ∨ x.1.2 = p

/- The first six terms of the data section, a(0..5) = 0, 0, 0, 1, 3, 5, evaluated in the kernel. -/
example : (List.range 6).map a = [0, 0, 0, 1, 3, 5] := by decide +kernel

/- The worked example a(5) = 5: 32 = 3 + 29 = 2*3 + 2*13 = 4*3 + 4*5 = 2*5 + 2*11 = 13 + 19. -/
example : pairs 5 = {((3, 29), 0), ((3, 13), 1), ((3, 5), 2), ((5, 11), 1), ((13, 19), 0)} := by
  decide +kernel

end MathsFactory.OeisA401105
