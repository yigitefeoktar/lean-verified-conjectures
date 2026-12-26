import Mathlib

/-!
OEIS A328567 (offset 1; Rémy Sigrist, Oct 2019): https://oeis.org/A328567

Name: "a(n) is the smallest positive integer divisible by n such that it is possible to strike
out a digit from its binary expansion (apart from trailing zeros) so that the resulting number
is nonzero and divisible by n."
Data: 3, 6, 21, 12, 75, 42, 105, 24, 279, 150, 341, 84, 403, 210, 465, 48, ...
Example (n = 3), the multiples of 3 with "the possible values resulting from striking out a
non-trailing zero" (in binary): 3 = 11: 1; 6 = 110: 10; 9 = 1001: 1, 100, 101; 12 = 1100: 100;
15 = 1111: 111; 18 = 10010: 10, 1000, 1010; 21 = 10101: 101, 1001, 1010, 1011, 1101;
"21 is the least appropriate multiple, so a(3) = 21."
Formula: "Apparently, a(n)/n = 2^(1+A070940(n)) - 1."

A070940 (offset 1): https://oeis.org/A070940, "Number of digits that must be counted from left
to right to reach the last 1 in the binary representation of n." Data: 1, 1, 2, 1, 3, 2, 3, 1,
4, 3, 4, 2, 4, 3, 4, 1, ... Formula there: "a(n) = A070939(n) - A007814(n)" (A070939(n) is the
number of binary digits of n, A007814(n) the 2-adic valuation of n).

Formalization choices:
* `Nat.digits 2 x` is the binary expansion of `x`, least significant digit first (index `i`
  is the digit of `2 ^ i`); for `x > 0` its last entry is the leading `1`.
* Striking out the digit at index `i` is `List.eraseIdx`, and the resulting number is read
  back with `Nat.ofDigits 2` (`strike x i`). Leading zeros left behind (striking the leading
  `1` of `1001` leaves `001`) simply vanish, as in the entry's example (`9 = 1001` gives `1`).
* The digit at index `i` is a trailing zero iff it and every digit below it are `0`, i.e. all
  entries of `(Nat.digits 2 x).take (i + 1)` are `0` (`IsTrailingZero x i`).
* `Good n x`: `x` is positive, `n ∣ x`, and some index `i` of the expansion that is not a
  trailing zero gives `strike x i ≠ 0` with `n ∣ strike x i`. `a n` is the least `x` with
  `Good n x` (`sInf`; the set is nonempty for `n ≥ 1` by the entry's comment, and the claim
  forces this anyway, since the formula's value is positive).
* `A070940 n` follows its name: in the binary expansion of `n` (written from the left), count
  the digits up to and including the last `1`. Since `Nat.digits 2 n` starts from the right,
  this is the length of `(Nat.digits 2 n).dropWhile (· = 0)` (the trailing zeros removed).
  It agrees with the entry's data, checked below, and with its formula A070939(n) - A007814(n)
  (number of binary digits minus trailing zeros).
* The claim: for every `n ≥ 1`, `a n = n * (2 ^ (1 + A070940 n) - 1)` (equivalent to
  a(n)/n = 2^(1+A070940(n)) - 1, as `n ∣ a n`; the subtraction does not truncate since
  `2 ^ (1 + _) ≥ 2`).
-/

namespace MathsFactory.OeisA328567

/-- The number left after striking out the digit at index `i` (counted from the least
significant digit, starting at `0`) of the binary expansion of `x`. -/
def strike (x i : ℕ) : ℕ := Nat.ofDigits 2 ((Nat.digits 2 x).eraseIdx i)

/-- The binary digit of `x` at index `i` is a trailing zero: it and all lower digits are `0`. -/
def IsTrailingZero (x i : ℕ) : Prop := ∀ d ∈ (Nat.digits 2 x).take (i + 1), d = 0

instance (x i : ℕ) : Decidable (IsTrailingZero x i) := by
  unfold IsTrailingZero; infer_instance

/-- `x` is a positive multiple of `n` from whose binary expansion a digit other than a trailing
zero can be struck out, leaving a nonzero multiple of `n`. -/
def Good (n x : ℕ) : Prop :=
  0 < x ∧ n ∣ x ∧
    ∃ i < (Nat.digits 2 x).length, ¬ IsTrailingZero x i ∧ strike x i ≠ 0 ∧ n ∣ strike x i

instance (n x : ℕ) : Decidable (Good n x) := by
  unfold Good; infer_instance

/-- A328567: the smallest `x` with `Good n x`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {x | Good n x}

/-- A070940(n): the number of binary digits of `n` counted from the left up to its last `1`.
`Nat.digits 2 n` lists the digits from the right, so dropping its initial zeros removes exactly
the trailing zeros of `n`, and what is left is the digits from the leading one to the last `1`. -/
def A070940 (n : ℕ) : ℕ := ((Nat.digits 2 n).dropWhile (· = 0)).length

/- The entry's example for n = 3: striking each digit of 9 = 1001 (indices 0..3 from the
right) gives 100, 101, 101, 1; of 18 = 10010, index 0 is a trailing zero and indices 1..4 give
1000, 1010, 1010, 10. -/
example : strike 9 0 = 4 ∧ strike 9 1 = 5 ∧ strike 9 2 = 5 ∧ strike 9 3 = 1 := by
  decide +kernel

example : IsTrailingZero 18 0 ∧ ¬ IsTrailingZero 18 1 ∧ ¬ IsTrailingZero 18 2 ∧
    ¬ IsTrailingZero 18 3 ∧ ¬ IsTrailingZero 18 4 := by
  decide +kernel

example : strike 18 1 = 8 ∧ strike 18 2 = 10 ∧ strike 18 3 = 10 ∧ strike 18 4 = 2 := by
  decide +kernel

/- Of 6 = 110 and 12 = 1100 only the trailing zeros and the 1s can be struck, giving 10 and
100: so 6 and 12 are not good for 3 (2 and 4 are not multiples of 3), while 21 is
(striking index 1 of 10101 gives 1011 = 11, index 2 gives 1001 = 9). -/
example : ¬ Good 3 6 ∧ ¬ Good 3 12 ∧ Good 3 21 := by decide +kernel

/-- `a n = v` as soon as `v` is good and nothing below `v` is. -/
theorem a_eq_of {n v : ℕ} (hv : Good n v) (hlt : ∀ x < v, ¬ Good n x) : a n = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ fun x hx => not_lt.1 fun h => hlt x h hx)

/- The first terms of the data: a(1..8) = 3, 6, 21, 12, 75, 42, 105, 24. -/
example : a 1 = 3 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 2 = 6 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 3 = 21 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 4 = 12 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 5 = 75 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 6 = 42 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 7 = 105 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 8 = 24 := a_eq_of (by decide +kernel) (by decide +kernel)

/- a(9..16) = 279, 150, 341, 84, 403, 210, 465, 48. -/
example : a 9 = 279 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 10 = 150 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 11 = 341 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 12 = 84 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 13 = 403 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 14 = 210 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 15 = 465 := a_eq_of (by decide +kernel) (by decide +kernel)
example : a 16 = 48 := a_eq_of (by decide +kernel) (by decide +kernel)

/- A070940's data: 1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 4, 2, 4, 3, 4, 1, 5, 4, 5, 3, 5, 4, 5, 2. And
its example: a(10) = 3 (10 = 1010). -/
example : (List.range 24).map (fun k => A070940 (k + 1)) =
    [1, 1, 2, 1, 3, 2, 3, 1, 4, 3, 4, 2, 4, 3, 4, 1, 5, 4, 5, 3, 5, 4, 5, 2] := by
  decide +kernel

/- The formula reproduces all 50 terms of the entry's data. -/
example : (List.range 50).map (fun k => (k + 1) * (2 ^ (1 + A070940 (k + 1)) - 1)) =
    [3, 6, 21, 12, 75, 42, 105, 24, 279, 150, 341, 84, 403, 210, 465, 48, 1071, 558, 1197, 300,
      1323, 682, 1449, 168, 1575, 806, 1701, 420, 1827, 930, 1953, 96, 4191, 2142, 4445, 1116,
      4699, 2394, 4953, 600, 5207, 2646, 5461, 1364, 5715, 2898, 5969, 336, 6223, 3150] := by
  decide +kernel

/-- Sigrist's formula in A328567: a(n) = n * (2^(1 + A070940(n)) - 1) for every n ≥ 1. -/
def Claim : Prop := ∀ n : ℕ, 1 ≤ n → a n = n * (2 ^ (1 + A070940 n) - 1)

end MathsFactory.OeisA328567
