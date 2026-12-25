import Mathlib

/-!
OEIS A378277, https://oeis.org/A378277 (offset 1, Werner Schulte, Nov 21 2024)

Name: "Denominators in a harmonic triangle, based on products of Fibonacci numbers."

Formula: "T(n, k) = Fibonacci(n) * Fibonacci(n+1) if k = n, and Fibonacci(k) * Fibonacci(k+2)
if 1 <= k < n."

Comments: "The harmonic triangle uses the terms of this sequence as denominators,
numerators = 1." ... "Conjecture: Alt. row sums of the harmonic triangle are
Fibonacci(n-2) / Fibonacci(n+1), where Fibonacci(-1) = 1."

Data (rows 1 to 4): 1; 2, 2; 2, 3, 6; 2, 3, 10, 15.

Formalization choices:
* `T n k` follows the formula for `1 ≤ k ≤ n` (offset 1 for both `n` and `k`); outside that
  range its value is never used.
* The entry does not spell out "alt."; we use the standard alternating row sum
  `Sum_{k=1..n} (-1)^(k+1) / T(n,k)`, whose first term has sign `+`. (A computation with
  exact fractions shows this sign convention matches the conjecture for every `n ≤ 300`,
  while `(-1)^k` and `(-1)^(n-k)` do not, e.g. at `n = 3` and `n = 4`.)
* "Fibonacci(n-2), where Fibonacci(-1) = 1" is `fibExt (n - 2)` with the index in `ℤ`:
  `fibExt (-1) = 1` and `fibExt m = Nat.fib m` for `m ≥ 0`. Only `m ≥ -1` occurs.
* Everything is compared in `ℚ`, so there is no natural-number division or subtraction.
-/

namespace MathsFactory.OeisA378277

/-- A378277: `T(n, k) = F(n) F(n+1)` if `k = n`, and `F(k) F(k+2)` if `1 ≤ k < n`. -/
def T (n k : ℕ) : ℕ :=
  if k = n then Nat.fib n * Nat.fib (n + 1) else Nat.fib k * Nat.fib (k + 2)

/-- The alternating row sum of the harmonic triangle with entries `1 / T(n, k)`,
`1 ≤ k ≤ n`. -/
def altRowSum (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) / (T n k : ℚ)

/-- Fibonacci numbers with the extra value `Fibonacci(-1) = 1`, as in the conjecture. -/
def fibExt (m : ℤ) : ℚ :=
  if m = -1 then 1 else (Nat.fib m.toNat : ℚ)

/-- The conjecture in A378277: for `n ≥ 1`, the alternating row sum of the harmonic triangle
is `Fibonacci(n-2) / Fibonacci(n+1)`, where `Fibonacci(-1) = 1`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → altRowSum n = fibExt ((n : ℤ) - 2) / (Nat.fib (n + 1) : ℚ)

-- The definition of `T` reproduces the OEIS data (rows 1 to 4, and the end of row 11).
example : T 1 1 = 1 := by decide
example : [T 2 1, T 2 2] = [2, 2] := by decide
example : [T 3 1, T 3 2, T 3 3] = [2, 3, 6] := by decide
example : [T 4 1, T 4 2, T 4 3, T 4 4] = [2, 3, 10, 15] := by decide
example : [T 11 10, T 11 11] = [7920, 12816] := by decide

-- The extended Fibonacci values used by the claim.
example : fibExt (-1) = 1 := by simp [fibExt]
example : fibExt 0 = 0 := by simp [fibExt]
example : fibExt 3 = 2 := by norm_num [fibExt, Nat.fib_add_two]

-- The first alternating row sums: 1, 1/2 - 1/2 = 0, 1/2 - 1/3 + 1/6 = 1/3.
example : altRowSum 1 = 1 := by simp [altRowSum, T]
example : altRowSum 2 = 0 := by
  simp [altRowSum, T, Finset.sum_Icc_succ_top, Nat.fib_add_two]
  norm_num
example : altRowSum 3 = 1 / 3 := by
  simp [altRowSum, T, Finset.sum_Icc_succ_top, Nat.fib_add_two]
  norm_num

end MathsFactory.OeisA378277
