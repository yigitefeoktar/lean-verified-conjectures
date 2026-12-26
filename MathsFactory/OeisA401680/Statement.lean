import Mathlib

/-!
OEIS A401680, https://oeis.org/A401680 (offset 1; entry by Sajid Khan Hussain, Nov 02 2026,
revision 17 of Nov 16 2026).

Name: "a(1) = 1; for n > 1, a(n) is the number of k < n such that a(k) < n - k <= 3*a(k)."

Comment, quoted exactly:
"Replacing the condition a(k) < n-k <= 3*a(k) by 0 < n-k <= 2*a(k) gives A006949(n) for
n >= 1 (checked for n <= 10^6; A006949 has offset 0 with a(0) = 1)."

A006949, https://oeis.org/A006949 (offset 0):
"A well-behaved cousin of the Hofstadter sequence: a(n) = a(n - 1 - a(n-1)) + a(n - 2 - a(n-2))
for n > 2 with a(0) = a(1) = a(2) = 1."
Data: 1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 10, 10, 11, 12, ...

This file formalizes that comment.

Formalization choices:
* The modified sequence (call it `b`) keeps everything of A401680 except the condition:
  `b(1) = 1` and, for `n > 1`, `b(n)` is the number of `k < n` with `0 < n - k ≤ 2*b(k)`.
  As in A401680 (offset 1), `k` ranges over the indices of the sequence, so `1 ≤ k < n`;
  the value at index `0` is not part of the sequence and is never used. The initial value
  `b(1) = 1` is imposed, as A401680's comments say for `a(1)` (the rule would give 0).
* `IsB b` says that a function `b : ℕ → ℕ` satisfies these defining rules at every index
  `n ≥ 1` (the value `b 0` is unconstrained). The rules determine `b(n)` for `n ≥ 1` by strong
  recursion, since `b(n)` only uses `b(k)` with `1 ≤ k < n`. Inside `Finset.Ico 1 n` we have
  `k < n`, so the natural-number subtraction `n - k` is the true difference.
* `A006949` is defined by its recurrence, literally. Natural-number subtraction is harmless
  there: `a(m) ≤ m` for `m ≥ 1`, so `n - 1 - a(n-1)` and `n - 2 - a(n-2)` are never negative
  for `n > 2` (for `n = 3` the second one is `3 - 2 - a(1) = 0`).
* `Claim`: a sequence following the modified rule exists, and every such sequence agrees with
  A006949 at every `n ≥ 1`. (The existence part keeps the second part from holding vacuously.)
  A proof of `¬ Claim` would show the comment false.
-/

namespace MathsFactory.OeisA401680

/-- A006949: `a(0) = a(1) = a(2) = 1` and `a(n) = a(n - 1 - a(n-1)) + a(n - 2 - a(n-2))`
for `n > 2`. -/
def A006949 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 =>
    A006949 (n + 3 - 1 - A006949 (n + 3 - 1)) + A006949 (n + 3 - 2 - A006949 (n + 3 - 2))
decreasing_by all_goals omega

/-- `b` follows the modified rule of A401680 at every index `n ≥ 1`: `b(1) = 1`, and for
`n > 1`, `b(n)` is the number of `k` with `1 ≤ k < n` and `0 < n - k ≤ 2*b(k)`. -/
def IsB (b : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧
    ∀ n : ℕ, 1 < n →
      b n = ((Finset.Ico 1 n).filter (fun k => 0 < n - k ∧ n - k ≤ 2 * b k)).card

/-- The comment of A401680: the sequence with condition `0 < n - k ≤ 2*b(k)` exists and equals
A006949 at every `n ≥ 1`. -/
def Claim : Prop :=
  (∃ b : ℕ → ℕ, IsB b) ∧ ∀ b : ℕ → ℕ, IsB b → ∀ n : ℕ, 1 ≤ n → b n = A006949 n

/-! ### Data checks -/

/-- The first terms of A006949, as listed in the OEIS (offset 0). -/
example : (List.range 25).map A006949 =
    [1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9, 10, 10, 11, 12] := by
  simp [List.range_succ, A006949]

/-- The rule gives `b(2) = 1` (only `k = 1`, with `0 < 1 ≤ 2`) and `b(3) = 2`
(`k = 1`: `0 < 2 ≤ 2`; `k = 2`: `0 < 1 ≤ 2`). -/
example (b : ℕ → ℕ) (hb : IsB b) : b 2 = 1 ∧ b 3 = 2 := by
  have h1 : b 1 = 1 := hb.1
  have h2 : b 2 = 1 := by
    rw [hb.2 2 (by norm_num), show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton, h1]
    decide
  refine ⟨h2, ?_⟩
  rw [hb.2 3 (by norm_num), show Finset.Ico 1 3 = {1, 2} by decide, Finset.filter_insert,
    Finset.filter_singleton, h1, h2]
  decide

end MathsFactory.OeisA401680
