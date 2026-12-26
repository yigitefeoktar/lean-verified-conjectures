import Mathlib

/-!
OEIS A372966, https://oeis.org/A372966 (Seiichi Manyama, May 18 2024):
"a(n) = sigma_8(n^2)/sigma_4(n^2)."
Offset 1. Data: 1, 241, 6481, 61681, 390001, 1561921, 5762401, 15790321, 42521761, ...
PARI program in the entry: `a(n) = sigma(n^2, 8)/sigma(n^2, 4);`

The open observation, a comment in A372966:
"Apparently, a(n) == 1 (mod 240). - Hugo Pfoertner, May 20 2024"

Formalization choices:
* `ArithmeticFunction.sigma k m` is sigma_k(m), the sum of `d ^ k` over the divisors `d` of `m`.
* `a n = σ 8 (n ^ 2) / σ 4 (n ^ 2)`, with natural-number division. The OEIS entry is an
  integer sequence, so its definition says that this division is exact. Natural-number
  division would silently round a non-exact quotient down, so the claim states the exactness
  `σ 4 (n ^ 2) ∣ σ 8 (n ^ 2)` next to the congruence. Together the two parts say: the integer
  `a(n) = sigma_8(n^2)/sigma_4(n^2)` exists and is `1 (mod 240)`.
* Offset 1: the claim is for every `n ≥ 1`. (For `n = 0` both sigmas are `0` in Mathlib.)
-/

namespace MathsFactory.OeisA372966

/-- A372966: `a(n) = sigma_8(n^2) / sigma_4(n^2)`. -/
def a (n : ℕ) : ℕ := ArithmeticFunction.sigma 8 (n ^ 2) / ArithmeticFunction.sigma 4 (n ^ 2)

/- All 24 terms in the OEIS data, a(1) to a(24), match. -/
example : (List.range' 1 24).map a =
    [1, 241, 6481, 61681, 390001, 1561921, 5762401, 15790321, 42521761, 93990241, 214344241,
      399754561, 815702161, 1388738641, 2527596481, 4042322161, 6975673921, 10247744401,
      16983432721, 24055651681, 37346120881, 51656962081, 78310705441, 102337070401] := by
  decide +kernel

/-- For every `n ≥ 1`, `sigma_4(n^2)` divides `sigma_8(n^2)` and the quotient `a(n)` is
`1 (mod 240)`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ArithmeticFunction.sigma 4 (n ^ 2) ∣ ArithmeticFunction.sigma 8 (n ^ 2) ∧ a n % 240 = 1

end MathsFactory.OeisA372966
