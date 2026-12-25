import Mathlib

/-!
OEIS A241807, https://oeis.org/A241807 (offset 0,3; entry by Jean-François Alcover and
Paul Curtz, Apr 29 2014):
"Numerators of c(n) = (n^2+n+2)/((n+1)*(n+2)*(n+3)) as defined in A241269."
Data: 1, 1, 2, 7, 11, 2, 11, 29, 37, 23, 28, 67, 79, 23, 53, 121, 137, 77, 86, 191, ...
Example section: "1/3, 1/6, 2/15, 7/60, 11/105, 2/21, 11/126, 29/360, 37/495, 23/330, ..."
Formula section: "a(n) = A014206(n)/period 16: repeat 2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2,
8, 4, 2 (conjectured)."
Comment: "The sequence A014206/A241807 is integral and consists of the 16-periodic sequence
(2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2, 8, 4, 2, ...)."

OEIS A014206, https://oeis.org/A014206 (offset 0): "a(n) = n^2 + n + 2."

Formalization choices:
* `a n` is the numerator (`Rat.num`, the numerator of the fraction in lowest terms) of the
  rational number `(n^2+n+2)/((n+1)(n+2)(n+3))`, for `n ≥ 0` (offset 0). The denominator is
  positive, so this is the usual reduced numerator.
* `period r` is the `r`-th entry (counting from `r = 0`) of the repeating block
  `2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2, 8, 4, 2`; the block starts at `n = 0`, so the
  divisor used for `a(n)` is `period (n % 16)`.
* "a(n) = A014206(n)/period" together with the comment that A014206/A241807 is integral is
  stated without integer division: `a(n) * period(n mod 16) = A014206(n)` for every `n ≥ 0`.
  (Since `period` is never `0`, this says exactly that the quotient is the integer `a(n)`.)
* The examples check the first 51 data terms and a few entries of the period.
-/

namespace MathsFactory.OeisA241807

/-- A241807 (offset 0): the numerator of `(n^2+n+2)/((n+1)(n+2)(n+3))` in lowest terms. -/
def a (n : ℕ) : ℤ :=
  (((n : ℚ) ^ 2 + n + 2) / ((n + 1) * (n + 2) * (n + 3))).num

/-- A014206 (offset 0): `n^2 + n + 2`. -/
def a014206 (n : ℕ) : ℕ := n ^ 2 + n + 2

/-- The conjectured period: entry `r` (from `r = 0`) of the block
`2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2, 8, 4, 2`. -/
def period (r : ℕ) : ℕ := [2, 4, 4, 2, 2, 16, 4, 2, 2, 4, 4, 2, 2, 8, 4, 2].getD r 0

/-- The conjecture in A241807: `a(n) = A014206(n) / period(n mod 16)` exactly, for all `n ≥ 0`. -/
def Claim : Prop :=
  ∀ n : ℕ, a n * (period (n % 16) : ℤ) = (a014206 n : ℤ)

/- The first 51 terms (the entry's data section). `decide +kernel` evaluates the rational
arithmetic in the kernel (the elaborator's `decide` cannot unfold `Rat` operations). -/
example : (List.range 51).map a = [1, 1, 2, 7, 11, 2, 11, 29, 37, 23, 28, 67, 79, 23, 53, 121,
    137, 77, 86, 191, 211, 29, 127, 277, 301, 163, 176, 379, 407, 109, 233, 497, 529, 281, 298,
    631, 667, 88, 371, 781, 821, 431, 452, 947, 991, 259, 541, 1129, 1177, 613, 638] := by
  decide +kernel

/- The example section: c(1) = 1/6 and c(5) = 2/21. -/
example : ((1 : ℚ) ^ 2 + 1 + 2) / ((1 + 1) * (1 + 2) * (1 + 3)) = 1 / 6 := by norm_num
example : ((5 : ℚ) ^ 2 + 5 + 2) / ((5 + 1) * (5 + 2) * (5 + 3)) = 2 / 21 := by norm_num

/- A014206 and the period block. -/
example : (List.range 6).map a014206 = [2, 4, 8, 14, 22, 32] := by decide
example : period 0 = 2 ∧ period 5 = 16 ∧ period 13 = 8 ∧ period 15 = 2 := by decide

end MathsFactory.OeisA241807
