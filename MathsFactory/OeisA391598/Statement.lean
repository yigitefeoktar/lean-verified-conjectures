import Mathlib

/-!
OEIS A391598, https://oeis.org/A391598 (offset 1,1; entry by Will Gosnell and Robert Israel,
Jan 12 2026):
"Primes that are perimeter^2 + hypotenuse^2 of a Pythagorean triple."
Data: 1069, 1889, 3761, 5741, 9781, 27941, 58601, 79481, 114661, 118369, ... (37 terms).
Comments: "Primes of the form (2*x^2 + 2*x*y)^2 + (x^2+y^2)^2 where 0 < y < x."
"Are there any such primes that occur for more than one (x,y) pair?"
Example: "a(3) = 3761 is a term because with x = 4, y = 3 the Pythagorean triple
(x^2-y^2 = 7, 2*x*y = 24, x^2 + y^2 = 25) has perimeter 7 + 24 + 25 = 56 and
56^2 + 25^2 = 3761 which is prime."

Formalization choices:
* The question is about the pairs `(x, y)` of the first comment, so we use that comment's form:
  `f x y = (2 * x ^ 2 + 2 * x * y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2` over `ℕ`, for natural numbers
  `0 < y < x` (no subtraction or division occurs).
* "occur for more than one (x,y) pair" means: there are two different pairs `(x, y) ≠ (x', y')`,
  both with `0 < y < x` (resp. `0 < y' < x'`), giving the same prime `p`.
* The question is stated as its negative answer: `Claim` says that no prime `p` arises from two
  different pairs. A proof of `Claim` answers "no", a proof of `¬ Claim` answers "yes".
-/

namespace MathsFactory.OeisA391598

/-- The comment's form `(2*x^2 + 2*x*y)^2 + (x^2+y^2)^2`: perimeter squared plus hypotenuse
squared of the triple `(x^2 - y^2, 2xy, x^2 + y^2)`. -/
def f (x y : ℕ) : ℕ := (2 * x ^ 2 + 2 * x * y) ^ 2 + (x ^ 2 + y ^ 2) ^ 2

/-- The question of Gosnell and Israel, answered "no": no prime of the form `f x y` with
`0 < y < x` arises from two different pairs `(x, y)`. -/
def Claim : Prop :=
  ¬ ∃ p x y x' y' : ℕ, p.Prime ∧ 0 < y ∧ y < x ∧ 0 < y' ∧ y' < x' ∧ (x, y) ≠ (x', y') ∧
    f x y = p ∧ f x' y' = p

/-! ### Sanity checks against the entry -/

/- The entry's example: `x = 4`, `y = 3` gives `56^2 + 25^2 = 3761`, a prime. -/
example : f 4 3 = 56 ^ 2 + 25 ^ 2 ∧ f 4 3 = 3761 ∧ Nat.Prime 3761 := by
  refine ⟨by decide, by decide, by norm_num⟩

/- The pairs giving the first five terms, and the last data term `a(37) = 2743289 = f 26 3`. -/
example : f 3 2 = 1069 ∧ f 4 1 = 1889 ∧ f 4 3 = 3761 ∧ f 5 2 = 5741 ∧ f 5 4 = 9781 ∧
    f 26 3 = 2743289 := by decide

example : Nat.Prime 1069 ∧ Nat.Prime 1889 ∧ Nat.Prime 5741 ∧ Nat.Prime 9781 ∧
    Nat.Prime 2743289 := by norm_num

/- A pair with `x ≥ 7` gives a value `≥ 98^2 + 49^2 > 10^4` ... -/
example (x y : ℕ) (_hy : 0 < y) (hx : 7 ≤ x) : 10000 ≤ f x y := by
  have h1 : 49 ≤ x ^ 2 := by nlinarith
  have h2 : 98 ≤ 2 * x ^ 2 + 2 * x * y := by nlinarith
  have h3 : 49 ≤ x ^ 2 + y ^ 2 := by nlinarith
  exact le_trans (by norm_num) (Nat.add_le_add (Nat.pow_le_pow_left h2 2) (Nat.pow_le_pow_left h3 2))

/- ... and `f x y` grows with `y`, so below `10^4` the other pairs `0 < y < x < 7` give only
these values (`f 6 2` is already above `10^4`) ... -/
example : f 2 1 = 169 ∧ f 3 1 = 676 ∧ f 4 2 = 2704 ∧ f 5 1 = 4276 ∧ f 5 3 = 7556 ∧
    f 6 1 = 8425 ∧ f 6 2 = 10816 := by decide

/- ... none of which is prime: the primes of this form below `10^4` are exactly the first five
data terms `1069, 1889, 3761, 5741, 9781`. -/
example : ¬ Nat.Prime 169 ∧ ¬ Nat.Prime 676 ∧ ¬ Nat.Prime 2704 ∧ ¬ Nat.Prime 4276 ∧
    ¬ Nat.Prime 7556 ∧ ¬ Nat.Prime 8425 := by norm_num

end MathsFactory.OeisA391598
