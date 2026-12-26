import Mathlib

/-!
OEIS A236532 (offset 1; Alex Ratushnyak, Jan 2014): https://oeis.org/A236532

Name: "Triangle T(n,k) read by rows: T(n,k) = floor(n*k/(n+k)), with 1 <= k <= n."
Data: 0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 0, 1, 1, 2, 2, 0, 1, 2, 2, 2, 3, ...
Comment: "It appears that the least m such that T(m, n) = n-1 is given by A103505(n) for
n>= 1. - _Michel Marcus_, Feb 25 2020"

A103505 (offset 0): https://oeis.org/A103505
Name: "Denominator in expansion of (1-x)*log(1-x)."
Data: 1, 1, 2, 6, 12, 20, 30, 42, 56, 72, 90, 110, 132, 156, 182, 210, 240, 272, ...

Formalization choices:
* `T n k = n * k / (n + k)` with natural-number division, which is the floor of the rational
  number `n*k/(n+k)` (for `n + k > 0`; the triangle only uses `1 <= k <= n`).
* `T(m, n)` is an entry of the triangle only when `1 <= n <= m`, so "the least m such that
  T(m, n) = n-1" ranges over `m >= n` (for `n >= 1` this also gives `m >= 1`). Without this
  range `m = 0` would give `0 * 1 / (0 + 1) = 0 = 1 - 1` for `n = 1`. For `1 <= m < n` the
  value is never `n - 1` (`floor(mn/(m+n)) < m <= n - 1`), so reading the range as `m >= 1`
  gives the same set.
* "least m" is `IsLeast` of the set of such `m`, i.e. A103505(n) is in the set and is a lower
  bound for it.
* `log(1-x)` is the formal power series `-(x + x^2/2 + x^3/3 + ...)` over `ℚ`, i.e. the
  coefficient of `x^j` is `0` for `j = 0` and `-1/j` for `j >= 1`. A103505(n) is the
  denominator (`Rat.den`, in lowest terms, always positive) of the coefficient of `x^n` in
  `(1 - x) * log(1 - x)`. A zero coefficient has denominator 1 (`(0 : ℚ).den = 1`), matching
  a(0) = 1 in the data.
* `n - 1` is natural-number subtraction, harmless since `n >= 1`.
-/

namespace MathsFactory.OeisA236532

/-- A236532: `T(n, k) = floor(n*k/(n+k))`. -/
def T (n k : ℕ) : ℕ := n * k / (n + k)

/-- The formal power series `log(1 - x) = -∑_{j ≥ 1} x^j / j` over `ℚ`. -/
noncomputable def logOneSubX : PowerSeries ℚ :=
  PowerSeries.mk fun j => if j = 0 then 0 else -(1 / (j : ℚ))

/-- A103505(n): the denominator of the coefficient of `x^n` in `(1 - x) * log(1 - x)`. -/
noncomputable def a103505 (n : ℕ) : ℕ :=
  (PowerSeries.coeff n ((1 - PowerSeries.X) * logOneSubX)).den

/-- Marcus's remark on A236532: for every `n >= 1`, the least `m` (with `T(m, n)` an entry of
the triangle, i.e. `n <= m`) such that `T(m, n) = n - 1` is A103505(n). -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | n ≤ m ∧ T m n = n - 1} (a103505 n)

/- The first 88 terms of A236532 (its data section), read by rows `n = 1, 2, ...`, `k = 1..n`. -/
example : ((List.range' 1 13).flatMap fun n => (List.range' 1 n).map fun k => T n k).take 88 =
    [0, 0, 1, 0, 1, 1, 0, 1, 1, 2, 0, 1, 1, 2, 2, 0, 1, 2, 2, 2, 3, 0, 1, 2, 2, 2, 3, 3, 0, 1, 2,
     2, 3, 3, 3, 4, 0, 1, 2, 2, 3, 3, 3, 4, 4, 0, 1, 2, 2, 3, 3, 4, 4, 4, 5, 0, 1, 2, 2, 3, 3, 4,
     4, 4, 5, 5, 0, 1, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 0, 1, 2, 3, 3, 4, 4, 4, 5, 5] := by
  decide +kernel

/- The first 51 terms of A103505 (its data section, offset 0). The coefficient of `x^n` in
`(1 - x) * log(1 - x)` is (coefficient `n` of `log(1-x)`) minus (coefficient `n - 1`, for
`n >= 1`); the denominators of these rationals are then computed by the kernel. -/
example : (List.range 51).map a103505 =
    [1, 1, 2, 6, 12, 20, 30, 42, 56, 72, 90, 110, 132, 156, 182, 210, 240, 272, 306, 342, 380,
     420, 462, 506, 552, 600, 650, 702, 756, 812, 870, 930, 992, 1056, 1122, 1190, 1260, 1332,
     1406, 1482, 1560, 1640, 1722, 1806, 1892, 1980, 2070, 2162, 2256, 2352, 2450] := by
  have h : a103505 = fun n : ℕ =>
      ((if n = 0 then (0 : ℚ) else -(1 / (n : ℚ))) -
        (if n = 0 then (0 : ℚ) else if n - 1 = 0 then 0 else -(1 / ((n - 1 : ℕ) : ℚ)))).den := by
    funext n
    unfold a103505 logOneSubX
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      simp
  rw [h]
  decide +kernel

end MathsFactory.OeisA236532
