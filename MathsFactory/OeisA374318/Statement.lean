import Mathlib

/-!
OEIS A374318, https://oeis.org/A374318 (Rémy Sigrist, Jul 2024):
"For any n > 0, let b_n(n+1) = 0, and for k = 1..n, if b_n(k+1) >= k then
b_n(k) = b_n(k+1) - k otherwise b_n(k) = b_n(k+1) + k; a(n) = b_n(1)."
Offset 0, with a(0) = 0. Data: 0, 1, 1, 0, 2, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 2, 1, 1, 0, ...
PARI program in the entry:
`a(n) = { my (b = 0); forstep (k = n, 1, -1, if (b >= k, b -= k, b += k);); return (b); }`

The two open observations in A374318, formalized together here:
* Comment: "Apparently, the sequence only contains 0's, 1's and 2's."
* Formula: "Empirically, a(n) = 1 iff n belongs to A042963."
  A042963 (https://oeis.org/A042963) is "Numbers congruent to 1 or 2 mod 4."
  (data 1, 2, 5, 6, 9, 10, ...).

Formalization choices:
* `step k x` is one step of the source's recursion, applied to `x = b_n(k+1)`: if `x ≥ k` then
  `x - k`, otherwise `x + k`. The natural-number subtraction `x - k` is only used when
  `k ≤ x`, so it never truncates.
* `b n k` is `b_n(k)`: start from `0` and apply `step j` for `j = n, n-1, ..., k`. This is the
  right fold of `step` over the list `[k, k+1, ..., n]` (`List.range' k (n + 1 - k)`), which
  applies `step n` first, as in the source. So `b n (n + 1) = 0`, and
  `b n k = step k (b n (k + 1))` for `1 ≤ k ≤ n` (proved in the `example` below).
* `a n = b n 1`. For `n = 0` the list is empty and `a 0 = 0`, matching the data and the PARI
  program (the name's construction is stated for `n > 0`).
* "Only contains 0's, 1's and 2's" is `a n = 0 ∨ a n = 1 ∨ a n = 2` for every `n`.
  "a(n) = 1 iff n belongs to A042963" is `a n = 1 ↔ n % 4 = 1 ∨ n % 4 = 2` for every `n ≥ 0`
  (0 is not in A042963, and a(0) = 0).
-/

namespace MathsFactory.OeisA374318

/-- One step of the recursion: from `x = b_n(k+1)` to `b_n(k)`. -/
def step (k x : ℕ) : ℕ := if x ≥ k then x - k else x + k

/-- `b n k = b_n(k)`: apply `step n`, `step (n-1)`, ..., `step k` to `0`. -/
def b (n k : ℕ) : ℕ := (List.range' k (n + 1 - k)).foldr step 0

/-- A374318: `a(n) = b_n(1)`. -/
def a (n : ℕ) : ℕ := b n 1

/- The definition of `b` satisfies the source's recursion. -/
example (n : ℕ) : b n (n + 1) = 0 := by simp [b]

/- (It holds for every `k ≤ n`, in particular for the source's range `1 ≤ k ≤ n`.) -/
example (n k : ℕ) (hkn : k ≤ n) :
    b n k = if b n (k + 1) ≥ k then b n (k + 1) - k else b n (k + 1) + k := by
  have h : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
  rw [b, h, List.range'_succ]
  rfl

/- The sequences b_n in the Example section of A374318, listed as b_n(1), ..., b_n(n+1). -/
example : (List.range' 1 11).map (b 10) = [1, 2, 4, 7, 3, 8, 2, 9, 1, 10, 0] := by decide
example : (List.range' 1 8).map (b 7) = [2, 3, 5, 2, 6, 1, 7, 0] := by decide
example : (List.range' 1 7).map (b 6) = [1, 0, 2, 5, 1, 6, 0] := by decide

/- All 87 terms in the OEIS data, a(0) to a(86), match. -/
example : (List.range 87).map a =
    [0, 1, 1, 0, 2, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 2, 1, 1, 0,
     2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0,
     2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2,
     0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2, 0, 1, 1, 2,
     0, 1, 1, 2, 0, 1, 1] := by
  decide +kernel

/-- The two observations in A374318: the sequence only takes the values 0, 1 and 2, and
`a(n) = 1` exactly when `n` is congruent to 1 or 2 mod 4 (A042963). -/
def Claim : Prop :=
  (∀ n : ℕ, a n = 0 ∨ a n = 1 ∨ a n = 2) ∧
  (∀ n : ℕ, a n = 1 ↔ n % 4 = 1 ∨ n % 4 = 2)

end MathsFactory.OeisA374318
