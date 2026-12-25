import Mathlib

/-!
OEIS A391636 (offset 1; Gonzalo Martínez, Jan 25 2026): https://oeis.org/A391636

Name: "Integers k such that the sum of the products of each digit of k and the number obtained
by removing that digit is equal to k."
Data: 36, 360, 1314, 3600, 13140, 36000, 131400, 360000, 1314000, 3600000, 13140000, ...
Comments: "In other words, integers k such that A088116(k) = k."
"36*10^j and 1314*10^j are terms for all j >= 0, since: A088116(36*10^j) = 3*6*10^j +
6*3*10^j = 36*10^j and A088116(1314*10^j) = 1*314*10^j + 3*114*10^j + 1*134^j + 4*131*10^j =
1314*10^j."
"Are there any terms that are not of the form 36*10^j or 1314*10^j, with j >= 0?"
"There are no terms of other form below 10^25. - Max Alekseyev, Jul 27 2026"
Example: "1314 is a term since 1314 = 1*314 + 3*114 + 1*134 + 4*131."

A088116 (https://oeis.org/A088116, offset 0): "Let n = abc..., where a, b, c, are digits of n.
a(n) = a*bc...+b*ac...+c*ab...+..., i.e., a(n) = sum, over all the digits, of the product
(number obtained by deleting a digit multiplied by the deleted digit)."
Example: "a(1234) = 234 + 2*134 + 3*124 + 4*123 = 1366."

Formalization choices:
* The digits of `n` are `Nat.digits 10 n`, least significant first (`Nat.digits 10 1234 =
  [4, 3, 2, 1]`, and `Nat.digits 10 0 = []`). Deleting the digit at index `i` is
  `List.eraseIdx`, and the number obtained is `Nat.ofDigits 10` of the remaining list. A
  leading zero left behind is harmless (deleting the 1 of 102 gives 02 = 2), and deleting the
  only digit of a one-digit number gives the empty list, i.e. 0, which matches the data
  `a(1) = ... = a(9) = 0`.
* `a088116 n` is the sum over the digit indices `i` of (digit `i`) * (number with digit `i`
  deleted).
* The terms of A391636 are the positive `k` with `a088116 k = k` (offset 1, first term 36;
  `0` is not listed). The question asks whether every term is `36*10^j` or `1314*10^j` with
  `j >= 0`; together with the comment that all these numbers are terms, the claim is that the
  positive fixed points of A088116 are exactly these numbers.
-/

namespace MathsFactory.OeisA391636

/-- A088116: the sum, over the digits of `n`, of the digit times the number obtained by
deleting that digit. -/
def a088116 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Nat.digits 10 n).length,
    (Nat.digits 10 n).getD i 0 * Nat.ofDigits 10 ((Nat.digits 10 n).eraseIdx i)

/-- A391636: the positive fixed points of A088116 are exactly `36 * 10^j` and `1314 * 10^j`. -/
def Claim : Prop :=
  ∀ k : ℕ, 0 < k → (a088116 k = k ↔ ∃ j : ℕ, k = 36 * 10 ^ j ∨ k = 1314 * 10 ^ j)

/- The example in A088116: a(1234) = 1366. -/
example : a088116 1234 = 1366 := by decide +kernel

/- The first 78 terms of A088116 (offset 0), its data section. -/
example : (List.range 78).map a088116 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 8, 10, 12,
    14, 16, 18, 0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 0, 6, 12, 18, 24, 30, 36, 42, 48, 54, 0, 8,
    16, 24, 32, 40, 48, 56, 64, 72, 0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 0, 12, 24, 36, 48, 60,
    72, 84, 96, 108, 0, 14, 28, 42, 56, 70, 84, 98] := by
  decide +kernel

/- The example in A391636: 1314 = 1*314 + 3*114 + 1*134 + 4*131 is a term. -/
example : a088116 1314 = 1314 := by decide +kernel

/- The first three terms of A391636 are 36, 360, 1314: the only fixed points in 1..1999. -/
example : ∀ k < 2000, 0 < k → (a088116 k = k ↔ k = 36 ∨ k = 360 ∨ k = 1314) := by
  decide +kernel

end MathsFactory.OeisA391636
