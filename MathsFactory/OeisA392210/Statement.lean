import Mathlib

/-!
OEIS A392210, https://oeis.org/A392210 (offset 1, Paul D. Hanna, Feb 02 2026)

Name: "G.f.: x + sq(x/(1-x) + sq(x/(1-2*x) + sq(x/(1-3*x) + sq(x/(1-4*x) + ...)))) where
sq(x) = x^2, an infinitely nested square."

Comment: "It appears that a(2*n-1) is even for n > 1."

Data (from a(1)): 1, 1, 4, 18, 96, 579, 3834, 27404, 209052, 1688389, ...

Formalization choices:
* Power series with integer coefficients. `term m` is `x/(1-m*x) = Sum_{i>=1} m^(i-1) x^i`,
  written as `X * Sum_{i>=0} m^i x^i`. For `m = 0` it is `X` (as `0^0 = 1`): the leading `x`
  of the g.f. is the `m = 0` instance of `x/(1-m*x)`.
* `nest k m = x/(1-m*x) + sq(x/(1-(m+1)*x) + sq( ... + sq(x/(1-(m+k)*x)) ... ))` is the nested
  square starting at `x/(1-m*x)` and cut off after `k` squarings. The g.f. is the limit of
  `nest k 0` as `k` grows.
* The cut-off does not affect low degrees: going from `k` to `k + 1` squarings changes `nest k m`
  by a multiple of `x^(k+2)` (the new innermost square is a multiple of `x^2`, and each of the
  `k` squares around it raises the order by at least one, since every level has zero constant
  term). So the coefficient of `x^n` is the same in `nest k 0` for every `k >= n - 1`, and
  `a n` takes it from `nest n 0`.
* `n > 1` makes `2 * n - 1 >= 3`, so there is no natural-number truncation.
-/

namespace MathsFactory.OeisA392210

open PowerSeries

/-- `x/(1-m*x) = x * Sum_{i>=0} (m*x)^i` as a power series over `ℤ`. -/
noncomputable def term (m : ℕ) : PowerSeries ℤ :=
  X * mk fun i => (m : ℤ) ^ i

/-- `nest k m = x/(1-m*x) + sq(nest (k-1) (m+1))`, ending with `nest 0 m = x/(1-m*x)`:
the nested square from `x/(1-m*x)` on, cut off after `k` squarings. -/
noncomputable def nest : ℕ → ℕ → PowerSeries ℤ
  | 0, m => term m
  | k + 1, m => term m + nest k (m + 1) ^ 2

/-- A392210: `a(n)` is the coefficient of `x^n` in the nested square (offset 1). -/
noncomputable def a (n : ℕ) : ℤ :=
  coeff n (nest n 0)

/-- The conjecture in A392210: `a(2*n-1)` is even for `n > 1`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 < n → Even (a (2 * n - 1))

/-- The coefficients of `term m = x/(1-m*x)`: `0` at `x^0`, and `m^(n-1)` at `x^n` for `n >= 1`.
(Used only by the checks below.) -/
theorem coeff_term (m n : ℕ) :
    coeff n (term m) = if n = 0 then 0 else (m : ℤ) ^ (n - 1) := by
  cases n with
  | zero => simp [term]
  | succ n => simp [term, coeff_succ_X_mul]

-- The definition reproduces the first terms of the OEIS data: 1, 1, 4, 18, 96.
example : a 1 = 1 := by
  simp [a, nest, coeff_term, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ]
example : a 2 = 1 := by
  simp [a, nest, coeff_term, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ]
example : a 3 = 4 := by
  simp [a, nest, coeff_term, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ]
example : a 4 = 18 := by
  simp [a, nest, coeff_term, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ]
example : a 5 = 96 := by
  simp (config := { maxSteps := 2000000 })
    [a, nest, coeff_term, pow_two, coeff_mul, Finset.Nat.antidiagonal_succ]

end MathsFactory.OeisA392210
