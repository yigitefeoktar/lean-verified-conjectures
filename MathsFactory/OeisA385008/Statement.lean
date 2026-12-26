import Mathlib

/-!
OEIS A385008, https://oeis.org/A385008 (entry by S. I. Dimitrov, Jun 15 2025):
"Integers k such that there exists an integer 0<m<k such that
sigma(m)^2 + sigma(k)^2 = 2*(m+k)^2."
Data: 4, 284, 1210, 2924, 4892, 5564, 6368, 9962, 10425, 10856, ...
Comment (David A. Corneth, Jun 29 2025):
"Terms <= 2500000 are 2, 3 or 4 (mod 6). Are there any terms from a different residue class?"

This file formalizes that question.

Formalization choices:
* sigma is the sum of divisors `ArithmeticFunction.sigma 1` (A000203); the examples below
  check a few values.
* `InSeq k` is the defining property of A385008, literally: some integer `m` with
  `0 < m < k` satisfies `sigma(m)^2 + sigma(k)^2 = 2*(m+k)^2`. (The bounded existential is
  written `∃ m, m < k ∧ 0 < m ∧ ...` so that it is decidable for the examples.)
* `Claim` is "every term is congruent to 2, 3 or 4 modulo 6", the pattern the question asks
  about. A proof of `Claim` answers "no, there are no terms in another residue class"; a proof
  of `¬ Claim` answers "yes".
-/

namespace MathsFactory.OeisA385008

/-- The defining property of A385008: some `0 < m < k` has
`sigma(m)^2 + sigma(k)^2 = 2*(m+k)^2`. -/
def InSeq (k : ℕ) : Prop :=
  ∃ m, m < k ∧ 0 < m ∧
    (ArithmeticFunction.sigma 1 m) ^ 2 + (ArithmeticFunction.sigma 1 k) ^ 2 = 2 * (m + k) ^ 2

/-- The question in A385008: are all terms congruent to 2, 3 or 4 modulo 6? -/
def Claim : Prop :=
  ∀ k : ℕ, InSeq k → k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4

/- sigma on small values: sigma(1) = 1, sigma(4) = 7, sigma(220) = sigma(284) = 504. -/
example : ArithmeticFunction.sigma 1 1 = 1 ∧ ArithmeticFunction.sigma 1 4 = 7 ∧
    ArithmeticFunction.sigma 1 220 = 504 ∧ ArithmeticFunction.sigma 1 284 = 504 := by
  decide +kernel

/- The first term is 4 (with m = 1), and the next term is 284 (with m = 220). -/
example : InSeq 4 := ⟨1, by decide +kernel⟩

example : InSeq 284 := ⟨220, by decide +kernel⟩

example : ∀ k < 4, ¬ InSeq k := by
  unfold InSeq
  decide +kernel

end MathsFactory.OeisA385008
