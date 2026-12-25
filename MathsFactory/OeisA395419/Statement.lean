import Mathlib

/-!
OEIS A395419, https://oeis.org/A395419 (offset 1, Leo Hennig, Apr 2026), and
OEIS A383268, https://oeis.org/A383268 (offset 1, Felix Huber, Apr 2025).

A395419 name: "Numbers k = x + y, such that sigma(x) + sigma(y) = 2*(x+y)."
A395419 comment: "It appears that the even terms are twice A383268. - Michel Marcus, Apr 23 2026"
A395419 data: 12, 17, 23, 26, 30, 34, 37, 43, 51, 55, 56, 61, 66, 67, 69, 75, ...
A395419 example: "12 can be split into two parts, 6 + 6, and sigma(6) and sigma(6) give
12 + 12 = 24, which is 2*(6 + 6)." and "467 can be split into two parts, 3 and 464, sigma(3) and
sigma(464) give 4 + 930 = 934, which is 2*(3 + 464)."
A395419 programs: Mathematica `AnyTrue[Range[1, k-1], s[#] + s[k-#] == 2*k &]`,
PARI `isok(k) = sum(x=1, k-1, sigma(x) + sigma(k-x) == 2*k) >= 1`.

A383268 name: "Numbers k for which sigma(k - x) + sigma(k + x) = 4*k has at least one nonnegative
solution."
A383268 data: 6, 13, 15, 17, 28, 33, 39, 42, 50, 51, 53, 54, 55, 57, 59, 61, ...
A383268 example: "15 is in the sequence because sigma(15 - x) + sigma(15 + x) = 4*15 has the
solution x = 5".
A383268 programs: Maple `for k ... for x from 0 to k-1 do if sigma(k-x)+sigma(k+x)=4*k`,
PARI `isok(k) = for (x=0, k-1, if (sigma(k - x) + sigma(k + x) == 4*k, return(1)))`.

Formalization choices:
* `sigma` is Mathlib's `ArithmeticFunction.sigma 1`, the sum of the divisors.
* `InA395419 k`: there are positive integers `x, y` with `x + y = k` and
  `sigma(x) + sigma(y) = 2*(x+y)`. Positivity of both parts follows the programs
  (`x` from 1 to `k-1`, `y = k - x`) and the examples; `x = y` is allowed (12 = 6 + 6).
* `InA383268 k`: `k ≥ 1` and some `x` with `0 ≤ x ≤ k - 1` (written `x < k`) solves
  `sigma(k - x) + sigma(k + x) = 4*k`. The range of `x` is the programs' range, which keeps
  `k - x ≥ 1`, where sigma is defined. (Mathlib sets `sigma 1 0 = 0`; allowing `x = k` would wrongly
  add `k = 3`, since `sigma 6 = 12`, and 3 is not in the data. The `example`s below check this.)
  Because `x < k`, the natural-number subtraction `k - x` is the honest value.
* "The even terms are twice A383268": the set of even terms of A395419 equals the set of
  doubles of the terms of A383268. Both sequences list their sets in increasing order and doubling
  preserves order, so this set equality says exactly that the n-th even term of A395419 is twice
  the n-th term of A383268 for every n.
-/

namespace MathsFactory.OeisA395419

/-- Membership in A395419: `k = x + y` with `x, y ≥ 1` and `sigma(x) + sigma(y) = 2*(x+y)`. -/
def InA395419 (k : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x + y = k ∧
    ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y = 2 * (x + y)

/-- Membership in A383268: `k ≥ 1` and `sigma(k - x) + sigma(k + x) = 4*k` for some
`0 ≤ x ≤ k - 1`. -/
def InA383268 (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ x : ℕ, x < k ∧
    ArithmeticFunction.sigma 1 (k - x) + ArithmeticFunction.sigma 1 (k + x) = 4 * k

/-- Michel Marcus's observation: the even terms of A395419 are exactly twice the terms of
A383268. -/
def Claim : Prop :=
  {k : ℕ | InA395419 k ∧ Even k} = (fun m : ℕ => 2 * m) '' {m : ℕ | InA383268 m}

-- Sanity checks against the data and examples.
-- A395419: 12 = 6 + 6 and 467 = 3 + 464 are terms; 2 = 1 + 1 is not.
example : InA395419 12 := ⟨6, 6, by norm_num, by norm_num, rfl, by decide⟩
example : InA395419 467 := ⟨3, 464, by norm_num, by norm_num, rfl, by decide⟩
example : ¬ InA395419 2 := by
  rintro ⟨x, y, hx, hy, hxy, h⟩
  obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by omega
  revert h
  decide
-- A383268: 6 (x = 0) and 15 (x = 5) are terms; 3 and 4 are not.
example : InA383268 6 := ⟨by norm_num, 0, by norm_num, by decide⟩
example : InA383268 15 := ⟨by norm_num, 5, by norm_num, by decide⟩
example : ¬ InA383268 3 := by
  rintro ⟨-, x, hx, h⟩
  interval_cases x <;> revert h <;> decide
example : ¬ InA383268 4 := by
  rintro ⟨-, x, hx, h⟩
  interval_cases x <;> revert h <;> decide

end MathsFactory.OeisA395419
