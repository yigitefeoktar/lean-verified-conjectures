import Mathlib

/-!
OEIS A378145, https://oeis.org/A378145 (offset 0,5; Werner Schulte, Nov 17 2024)

Name: "Riordan triangle (1 + x * C(x), x * C(x)), where C(x) is g.f. of A000108."

Formulas, quoted from the entry:
* "Conjecture: Sum_{i=0..n-k} binomial(i+m-1, i) * T(n, i+k) = T(n+m, m+k) for m > 0."
* "Conjecture: Sum_{k=0..n} (1 + floor(k/2)) * T(n, k) = A000108(n+1)."
* "G.f.: A(x, y) = (1 + x*C(x)) / (1 - y * x*C(x)), where C(x) is g.f. of A000108."

Data (rows n = 0, 1, 2, ..., columns 0 <= k <= n):
1; 1, 1; 1, 2, 1; 2, 4, 3, 1; 5, 10, 8, 4, 1; 14, 28, 23, 13, 5, 1; ...

A000108 (https://oeis.org/A000108, offset 0) is the Catalan numbers 1, 1, 2, 5, 14, 42, ...

Formalization choices:
* `catalanGF` is `C(x) = Sum_{j >= 0} catalan(j) x^j` as a formal power series over `ℕ`, using
  Mathlib's `catalan` (Mathlib's `catalan 0 = 1`, `catalan (n+1) = Sum catalan i * catalan (n-i)`;
  this is A000108 with offset 0). It is the same series as Mathlib's `PowerSeries.catalanSeries`.
* The Riordan triangle `(g(x), f(x))` has `T(n, k) = [x^n] g(x) * f(x)^k`; here
  `g = 1 + x C(x)` and `f = x C(x)`. This agrees with the bivariate g.f.
  `(1 + x C(x)) / (1 - y x C(x)) = Sum_k (1 + x C(x)) (x C(x))^k y^k`. For `k > n` the
  definition gives `T(n, k) = 0` (outside the triangle).
* The first conjecture is stated for all `n`, all `0 ≤ k ≤ n` (the triangle's range, so that
  `T(n, i+k)` with `i ≤ n - k` stays in the triangle) and all `m > 0`. In `ℕ`, `i + m - 1` is the
  exact value since `m ≥ 1`, and `range (n - k + 1)` is `i = 0..n-k` since `k ≤ n`.
* The second conjecture is stated for all `n ≥ 0`; `k / 2` is natural-number division, i.e.
  `floor(k/2)`.
* `Claim` is the conjunction of the two conjectures.
-/

namespace MathsFactory.OeisA378145

open Finset

/-- `C(x) = Sum_{j ≥ 0} catalan j * x^j`, the g.f. of A000108. -/
noncomputable def catalanGF : PowerSeries ℕ := PowerSeries.mk catalan

/-- A378145: `T(n, k) = [x^n] (1 + x C(x)) * (x C(x))^k`, the Riordan triangle
`(1 + x C(x), x C(x))`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  PowerSeries.coeff n ((1 + PowerSeries.X * catalanGF) * (PowerSeries.X * catalanGF) ^ k)

/-- The two conjectures of A378145. -/
def Claim : Prop :=
  (∀ n k m : ℕ, k ≤ n → 0 < m →
    ∑ i ∈ range (n - k + 1), (i + m - 1).choose i * T n (i + k) = T (n + m) (m + k)) ∧
  (∀ n : ℕ, ∑ k ∈ range (n + 1), (1 + k / 2) * T n k = catalan (n + 1))

-- `T` reproduces rows 0..4 of the OEIS data: 1; 1, 1; 1, 2, 1; 2, 4, 3, 1; 5, 10, 8, 4, 1.
set_option maxHeartbeats 400000 in
example : [T 0 0, T 1 0, T 1 1, T 2 0, T 2 1, T 2 2, T 3 0, T 3 1, T 3 2, T 3 3,
    T 4 0, T 4 1, T 4 2, T 4 3, T 4 4] = [1, 1, 1, 1, 2, 1, 2, 4, 3, 1, 5, 10, 8, 4, 1] := by
  simp [T, catalanGF, pow_succ, add_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    PowerSeries.coeff_X, catalan_succ', catalan_zero]

end MathsFactory.OeisA378145
