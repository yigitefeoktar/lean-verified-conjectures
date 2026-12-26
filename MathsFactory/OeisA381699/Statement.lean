import Mathlib

/-!
OEIS A381699, https://oeis.org/A381699 (entry by Ali Sada and M. F. Hasler, Mar 04 2025):
"a(n) is the least nontrivial multiple of 2*n with the least possible number of even digits."
Offset 1. Data: 4, 8, 12, 16, 30, 36, 56, 32, 36, 40, 110, 72, 52, 56, 90, 96, 136, 72, 76, 80, ...
Comments: "By nontrivial multiple, we mean a multiple strictly larger than the number."
"For even numbers, the last digit of any multiple will always be even. Also, for multiples of
10^k, all multiples will always have at least k even digits, namely k trailing '0's. Thus, if
the number is a multiple of 2*10^k, there will be at least k+1 trailing even digits."
"Question: if n is even, but not a multiple of 10, is there always a multiple k*n for which the
last digit is the only even digit? If not, what is the smallest counterexample?"
Example: "a(41) = 574 is the least positive multiple of 82 that has only one even digit."

This file formalizes that question with the answer "yes".

Formalization choices:
* `Nat.digits 10 N` lists the decimal digits of `N`, least significant first, so its head is
  the last digit (`Nat.digits 10 0 = []`). `OnlyLastEven N` says that this list is `d :: rest`
  with `d` even and every digit in `rest` odd: the last digit of `N` is even and all its other
  digits are odd, i.e. the last digit is the only even digit. (`0` has no digits in this
  encoding and does not qualify, which only excludes the zero multiple `0 * n`.)
* The question asks for "a multiple k*n" without the word "nontrivial" (that word is only used
  in the definition of `a(n)`), so `N = n` (k = 1) is allowed: the witness is any positive
  multiple `N` of `n`, written `n ∣ N` (positivity comes from `OnlyLastEven N`). The data
  checks below keep the strict inequality, because they check the sequence's own definition.
* `Claim`: every even `n` that is not a multiple of `10` has a multiple `N` whose last digit is
  its only even digit. (`n = 0` is a multiple of `10`, so it is excluded.)
-/

namespace MathsFactory.OeisA381699

/-- The last decimal digit of `N` is its only even digit: the digits of `N`, least significant
first, are `d :: rest` with `d` even and every digit in `rest` odd. -/
def OnlyLastEven (N : ℕ) : Prop :=
  match Nat.digits 10 N with
  | [] => False
  | d :: rest => Even d ∧ ∀ x ∈ rest, Odd x

instance : DecidablePred OnlyLastEven := fun N => by
  unfold OnlyLastEven
  split <;> infer_instance

/-- The question in A381699: if `n` is even but not a multiple of `10`, there is a multiple
`N` of `n` whose last digit is its only even digit. -/
def Claim : Prop :=
  ∀ n : ℕ, Even n → ¬ 10 ∣ n → ∃ N : ℕ, n ∣ N ∧ OnlyLastEven N

/-! ### Sanity checks against the entry -/

/- The entry's example a(41) = 574: 574 = 7 * 82 has only its last digit even, and the smaller
nontrivial multiples 2*82, ..., 6*82 (164, 246, 328, 410, 492) do not. -/
example : OnlyLastEven 574 ∧ ∀ k ∈ Finset.Icc 2 6, ¬ OnlyLastEven (k * 82) := by
  decide +kernel

/- `OnlyLastEven` on a few numbers: 110 and 3572 qualify; 120, 20 and 0 do not. -/
example : OnlyLastEven 110 ∧ OnlyLastEven 3572 ∧ ¬ OnlyLastEven 120 ∧ ¬ OnlyLastEven 20 ∧
    ¬ OnlyLastEven 0 := by
  decide +kernel

/- For each `n ≤ 19` not divisible by `5`, the least nontrivial multiple of `2n` with only its
last digit even is the data term a(n): a(1..4) = 4, 8, 12, 16; a(6..9) = 36, 56, 32, 36;
a(11..14) = 110, 72, 52, 56; a(16..19) = 96, 136, 72, 76. -/
example : [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19].map
      (fun n => (List.range 200).find? (fun N => decide (2 * n ∣ N ∧ 2 * n < N ∧ OnlyLastEven N))) =
    [4, 8, 12, 16, 36, 56, 32, 36, 110, 72, 52, 56, 96, 136, 72, 76].map some := by
  decide +kernel

end MathsFactory.OeisA381699
