import Mathlib

/-!
OEIS A386776, https://oeis.org/A386776 (offset 1,2; entry by Juri-Stepan Gerasimov, Sep 05 2025):
"Number of divisors d of n such that d^d == d^n (mod n)."
Data: 1, 2, 2, 3, 2, 4, 2, 3, 3, 4, 2, 5, 2, 4, 4, 4, 2, 5, 2, 5, ... (86 terms).
Comment: "a(n) >= 2 for n > 1, as d = 1 and d = n always work.  a(n) = 2 if n is prime.  Are
there any composite n with a(n) = 2? - Robert Israel, Mar 12 2026"

Formalization choices:
* "divisors d of n" are the positive divisors, `Nat.divisors n` (as in every program on the
  entry: Maple `NumberTheory:-Divisors`, Mathematica `Divisors`, PARI `sumdiv`, sympy `divisors`).
* "d^d == d^n (mod n)" is `d ^ d ≡ d ^ n [MOD n]` (`Nat.ModEq`, i.e. `d ^ d % n = d ^ n % n`).
* `a n` is the number of such divisors.
* "composite" means `1 < n` and `n` is not prime.
* The question "Are there any composite n with a(n) = 2?" is stated as its negative answer:
  `Claim` says that there is no composite `n` with `a n = 2`. A proof of `Claim` answers "no",
  a proof of `¬ Claim` answers "yes".
-/

namespace MathsFactory.OeisA386776

/-- A386776: the number of divisors `d` of `n` with `d ^ d ≡ d ^ n (mod n)`. -/
def a (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter (fun d => d ^ d ≡ d ^ n [MOD n])).card

/-- Robert Israel's question, answered "no": there is no composite `n` with `a(n) = 2`. -/
def Claim : Prop :=
  ¬ ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧ a n = 2

/-! ### Sanity checks against the entry -/

/-- The entry's 86 data terms, `a(1), ..., a(86)`. -/
def data : List ℕ := [1, 2, 2, 3, 2, 4, 2, 3, 3, 4, 2, 5, 2, 4, 4, 4, 2, 5, 2, 5, 4, 4, 2, 6, 3,
  4, 4, 4, 2, 6, 2, 5, 4, 4, 4, 6, 2, 4, 4, 6, 2, 6, 2, 4, 4, 4, 2, 8, 3, 5, 4, 5, 2, 7, 4, 5, 4,
  4, 2, 8, 2, 4, 5, 6, 4, 5, 2, 5, 4, 5, 2, 9, 2, 4, 5, 4, 4, 7, 2, 8, 4, 4, 2, 8, 4, 4]

example : data.length = 86 := by decide

/- `a(n)` matches all 86 data terms. -/
example : ∀ i < 86, a (i + 1) = data.getD i 0 := by
  decide +kernel

/- Two hand-checkable terms: the divisors of 4 are 1, 2, 4, and 2^2 ≡ 2^4 ≡ 0 (mod 4), so
`a(4) = 3`; the divisors of 6 are 1, 2, 3, 6, and 2^2 ≡ 2^6 ≡ 4, 3^3 ≡ 3^6 ≡ 3 (mod 6), so
`a(6) = 4`. -/
example : a 4 = 3 ∧ a 6 = 4 := by decide

end MathsFactory.OeisA386776
