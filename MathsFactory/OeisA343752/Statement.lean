import Mathlib

/-!
OEIS A343752 (offset 1; Harvey L. Devereux, Apr 2021): https://oeis.org/A343752

Name: "a(1) = 1; for n > 1, a(n) = n if a(n-1) is divisible by n, otherwise a(n) = a(n-1)+n."
Data: 1, 3, 3, 7, 12, 6, 13, 21, 30, 10, 21, 33, 46, 60, 15, 31, 48, 66, 85, 105, 21, ...
Formula: "Apparently, a(n) = n iff n belongs to A000217. - _Rémy Sigrist_, May 16 2021"

A000217 (offset 0): https://oeis.org/A000217
Name: "Triangular numbers: a(n) = binomial(n+1,2) = n*(n+1)/2 = 0 + 1 + 2 + ... + n."
Data: 0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, ...

Formalization choices:
* `a : ℕ → ℕ` follows the name literally: `a 1 = 1`, and for `n > 1` (written `n + 2`, so that
  `n - 1` is `n + 1`) `a n = n` if `n ∣ a (n - 1)`, otherwise `a (n - 1) + n`. The sequence
  starts at `n = 1`; the value `a 0 = 0` is a junk value that the claim never uses.
* `A000217 k = k * (k + 1) / 2`, the formula in its name, over `k ≥ 0` (offset 0). The
  natural-number division is exact because `k * (k + 1)` is even.
* "n belongs to A000217" is `∃ k, A000217 k = n`. The claim is for every `n ≥ 1`, the indices
  of A343752. (`0` is in A000217 but is not an index of A343752.)
-/

namespace MathsFactory.OeisA343752

/-- A343752: `a(1) = 1`; for `n > 1`, `a(n) = n` if `n ∣ a(n-1)`, otherwise `a(n-1) + n`.
`a 0 = 0` is a junk value. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if n + 2 ∣ a (n + 1) then n + 2 else a (n + 1) + (n + 2)

/-- A000217, the triangular numbers: `A000217 k = k * (k + 1) / 2`. -/
def A000217 (k : ℕ) : ℕ := k * (k + 1) / 2

/- The 58 terms in the data section of A343752 (n = 1, ..., 58). -/
example : (List.range' 1 58).map a =
    [1, 3, 3, 7, 12, 6, 13, 21, 30, 10, 21, 33, 46, 60, 15, 31, 48, 66, 85, 105, 21, 43, 66,
     90, 115, 141, 168, 28, 57, 87, 118, 150, 183, 217, 252, 36, 73, 111, 150, 190, 231, 273,
     316, 360, 45, 91, 138, 186, 235, 285, 336, 388, 441, 495, 55, 111, 168, 226] := by
  decide +kernel

/- The first 16 terms of A000217 (k = 0, ..., 15). -/
example : (List.range 16).map A000217 =
    [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120] := by
  decide +kernel

/-- Sigrist's formula in A343752: for every `n ≥ 1`, `a(n) = n` if and only if `n` is a
triangular number (a term of A000217). -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = n ↔ ∃ k : ℕ, A000217 k = n)

end MathsFactory.OeisA343752
