import Mathlib

/-!
OEIS A401709, https://oeis.org/A401709 (offset 1; entry by Antti Karttunen, Nov 02 2026,
revision 8):
"a(n) = sigma(n)/d, where d is the largest divisor d of sigma(n) that is relatively prime
with n."
Data: 1, 1, 1, 1, 1, 12, 1, 1, 1, 2, 1, 4, 1, 8, 3, 1, 1, 3, 1, 2, 1, 4, 1, 12, 1, 2, 1, 56, ...
Formula section: "a(n) = A000203(n) / A401375(n)." and "Apparently, A306682(n)|a(n), for all n."

OEIS A306682, https://oeis.org/A306682 (offset 1):
"a(n) = gcd(sigma(n), pod(n)) where sigma(k) = the sum of the divisors of k (A000203) and
pod(k) = the product of the divisors of k (A007955)."
Data: 1, 1, 1, 1, 1, 12, 1, 1, 1, 2, 1, 4, 1, 4, 3, 1, 1, 3, 1, 2, 1, 4, 1, 12, 1, 2, 1, 56, ...

This file formalizes the "Apparently" claim: for every `n ≥ 1`, A306682(n) divides A401709(n).

Formalization choices:
* `sigma n = ∑ e ∈ n.divisors, e` is A000203 and `pod n = ∏ e ∈ n.divisors, e` is A007955
  (`Nat.divisors n` is the finset of positive divisors of `n`).
* `d n` is A401375(n), "the largest divisor d of sigma(n) that is relatively prime with n":
  the maximum (`Finset.sup id`) of the divisors `e` of `sigma n` with `Nat.Coprime e n`. For
  `n ≥ 1` this set contains `1`, so the `sup` is its largest element.
* `a n = sigma n / d n` is A401709 (`d n` divides `sigma n`, so the division is exact).
* `g n = Nat.gcd (sigma n) (pod n)` is A306682.
* `Claim` says: for every `n ≥ 1`, `g n ∣ a n`. A proof of `¬ Claim` would show the claim false.
-/

namespace MathsFactory.OeisA401709

/-- A000203: the sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ :=
  ∑ e ∈ n.divisors, e

/-- A007955: the product of the divisors of `n`. -/
def pod (n : ℕ) : ℕ :=
  ∏ e ∈ n.divisors, e

/-- A401375: the largest divisor of `sigma n` that is relatively prime with `n`. -/
def d (n : ℕ) : ℕ :=
  ((sigma n).divisors.filter (fun e => Nat.Coprime e n)).sup id

/-- A401709: `a(n) = sigma(n) / d(n)`. -/
def a (n : ℕ) : ℕ :=
  sigma n / d n

/-- A306682: `gcd(sigma(n), pod(n))`. -/
def g (n : ℕ) : ℕ :=
  Nat.gcd (sigma n) (pod n)

/-- The claim from the Formula section of A401709: `A306682(n) | a(n)` for all `n ≥ 1`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → g n ∣ a n

/-! ### Data checks -/

/- The first terms of A000203 (1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28). -/
example : (List.range' 1 12).map sigma = [1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28] := by
  decide

/- The first terms of A007955 (1, 2, 3, 8, 5, 36, 7, 64, 27, 100, 11, 1728). -/
example : (List.range' 1 12).map pod = [1, 2, 3, 8, 5, 36, 7, 64, 27, 100, 11, 1728] := by
  decide

/- The first terms of A401375 (1, 3, 4, 7, 6, 1, 8, 15, 13, 9, 12, 7). -/
example : (List.range' 1 12).map d = [1, 3, 4, 7, 6, 1, 8, 15, 13, 9, 12, 7] := by
  decide

/- The first 28 terms of A401709 match its data section. -/
example : (List.range' 1 28).map a =
    [1, 1, 1, 1, 1, 12, 1, 1, 1, 2, 1, 4, 1, 8, 3, 1, 1, 3, 1, 2, 1, 4, 1, 12, 1, 2, 1, 56] := by
  decide

/- The first 28 terms of A306682 match its data section. -/
example : (List.range' 1 28).map g =
    [1, 1, 1, 1, 1, 12, 1, 1, 1, 2, 1, 4, 1, 4, 3, 1, 1, 3, 1, 2, 1, 4, 1, 12, 1, 2, 1, 56] := by
  decide

end MathsFactory.OeisA401709
