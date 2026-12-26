import Mathlib

/-!
OEIS A230032, https://oeis.org/A230032 (entry by Farideh Firoozbakht, Oct 28 2013):
"Numbers n such that phi(sigma(n)) + sigma(phi(n)) < n."
Data: 138594, 249474, 277194, 471234, 554394, 665274, 900870, 1015554, ...
Comment (Farideh Firoozbakht):
"Let ps(n) be number of terms of the sequence up to n, it seems that ps(n) ~ n/100000.
Is it true that 6 divides each term of the sequence?"
PARI program in the entry (M. F. Hasler):
"is_A230032(n)={eulerphi(sigma(n))+sigma(eulerphi(n))<n}"

This file formalizes the question "Is it true that 6 divides each term of the sequence?".

Formalization choices:
* phi is Euler's totient `Nat.totient` (A000010) and sigma is the sum of divisors
  `ArithmeticFunction.sigma 1` (A000203; Mathlib's scoped notation for it is `σ 1`); the
  examples below check a few values.
* `InSeq n` is the defining property of A230032, `phi(sigma(n)) + sigma(phi(n)) < n`, exactly as
  in the PARI program. The terms are the positive integers `n` with `InSeq n` (for `n = 0` both
  functions give `0` and `InSeq 0` is false anyway).
* `Claim` is "every term is divisible by 6". A proof of `Claim` answers the question "yes", a
  proof of `¬ Claim` answers it "no".
-/

namespace MathsFactory.OeisA230032

open ArithmeticFunction

/-- The defining property of A230032: `phi(sigma(n)) + sigma(phi(n)) < n`. -/
def InSeq (n : ℕ) : Prop :=
  Nat.totient (ArithmeticFunction.sigma 1 n) + ArithmeticFunction.sigma 1 (Nat.totient n) < n

/-- The question in A230032: is every term of the sequence divisible by 6? -/
def Claim : Prop :=
  ∀ n : ℕ, 0 < n → InSeq n → 6 ∣ n

/- The two functions, checked on small values: sigma(12) = 28, phi(12) = 4, phi(28) = 12,
sigma(4) = 7, so phi(sigma(12)) + sigma(phi(12)) = 19 >= 12. -/
example : sigma 1 12 = 28 ∧ Nat.totient 12 = 4 ∧ Nat.totient 28 = 12 ∧ sigma 1 4 = 7 := by
  decide +kernel

/- The first term is 138594, so no smaller positive integer is a term; checked here below 60. -/
example : ∀ n < 60, ¬ InSeq n := by
  unfold InSeq
  decide +kernel

end MathsFactory.OeisA230032
