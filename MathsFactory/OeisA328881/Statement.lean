import Mathlib

/-!
OEIS A328881, https://oeis.org/A328881 (offset 0):
"a(n+3) = 2^n - a(n), a(0)=a(2)=1, a(1)=0 for n >= 0."

Comment section, "From _Jean-François Alcover_, Nov 28 2019: (Start)
It appears that, when odd, a(n) is never a multiple of 5. ..."

Formalization choices:
* `a : ℕ → ℤ` follows the defining recurrence literally. The recurrence subtracts, so the values
  are taken in `ℤ` (the entry's keyword `nonn` says they are in fact nonnegative; that is not
  used here).
* "when odd, a(n) is never a multiple of 5" is `∀ n, Odd (a n) → ¬ 5 ∣ a n`.
-/

namespace MathsFactory.OeisA328881

/-- A328881: `a(0) = 1`, `a(1) = 0`, `a(2) = 1`, and `a(n+3) = 2^n - a(n)` for `n >= 0`. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => 2 ^ n - a n

/- Check against the OEIS data (the 36 listed terms, a(0), ..., a(35)). -/
example : (List.range 36).map a =
    [1, 0, 1, 0, 2, 3, 8, 14, 29, 56, 114, 227, 456, 910, 1821, 3640, 7282, 14563, 29128,
      58254, 116509, 233016, 466034, 932067, 1864136, 3728270, 7456541, 14913080, 29826162,
      59652323, 119304648, 238609294, 477218589, 954437176, 1908874354, 3817748707] := by
  decide

/-- Alcover's observation in A328881: whenever `a(n)` is odd, it is not a multiple of 5. -/
def Claim : Prop :=
  ∀ n : ℕ, Odd (a n) → ¬ (5 : ℤ) ∣ a n

end MathsFactory.OeisA328881
