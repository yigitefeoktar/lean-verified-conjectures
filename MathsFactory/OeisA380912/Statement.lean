import Mathlib

/-!
OEIS A380912, https://oeis.org/A380912 (offset 0, Michel Marcus, Feb 08 2025)

Name: "Two-Catalan Triangle read by rows, for n>=0 and k>=0."

Comment: "It appears that this triangle is made of the even rows of A089942."

PARI program:
```
t(n, k) = polcoef((1 + x + x^2)^n, k); \\ A027907
T(n, k) = t(2*n, 2*n+k) - t(2*n, 2*n+k+1);
row(n) = vector(2*n+1, k, T(n,k-1));
```
so row `n` is `T(n,0), ..., T(n,2n)`. Data: 1; 1, 1, 1; 3, 6, 6, 3, 1; 15, 36, 40, 29, 15, 5, 1;
91, 232, 280, 238, 154, 76, 28, 7, 1; ...

(The formula line "T(n,k) = A027907(2*n,k) - A027907(2*n,k+1)" uses a shifted column index:
read with A027907(n,k) = [x^k](1+x+x^2)^n, 0 <= k <= 2n, it would give T(1,0) = 1 - 2 = -1,
which is not the data. The PARI program reproduces the data, so we follow it.)

A089942, https://oeis.org/A089942 (offset 0, Paul Barry, Nov 16 2003), "Inverse binomial
matrix applied to A039599". Comment by Philippe Deléham, Feb 27 2007: "Triangle T(n,k),
0 <= k <= n, defined by: T(0,0)=1, T(n,k)=0 if k < 0 or if k > n, T(n,0) = T(n-1,1),
T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-1,k+1) for k >= 1." Data: 1; 0, 1; 1, 1, 1; 1, 3, 2, 1;
3, 6, 6, 3, 1; 6, 15, 15, 10, 4, 1; 15, 36, 40, 29, 15, 5, 1; ...

Formalization choices:
* `t n k` is the coefficient of `x^k` in `(1 + x + x^2)^n` over `ℤ` (PARI `polcoef`), and
  `A380912 n k = t (2n) (2n+k) - t (2n) (2n+k+1)` in `ℤ`, exactly as in the PARI program.
* `A089942` uses Deléham's recurrence, which defines the triangle and reproduces its data
  (checked below). Its values are natural numbers; the `if` encodes "T(n,k)=0 if k > n".
  (With `k ≥ 1` written as `k + 1`, the recurrence reads
  `T(n+1,k+1) = T(n,k) + T(n,k+1) + T(n,k+2)`.)
* "Made of the even rows": row `n` of A380912 (entries `k = 0, ..., 2n`) equals row `2n` of
  A089942 (entries `k = 0, ..., 2n`), entry by entry.
-/

namespace MathsFactory.OeisA380912

open Polynomial

/-- `t n k = polcoef((1 + x + x^2)^n, k)`, the trinomial coefficient A027907(n, k). -/
noncomputable def t (n k : ℕ) : ℤ :=
  ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff k

/-- A380912: `T(n, k) = t(2n, 2n+k) - t(2n, 2n+k+1)` (PARI program). -/
noncomputable def A380912 (n k : ℕ) : ℤ :=
  t (2 * n) (2 * n + k) - t (2 * n) (2 * n + k + 1)

/-- A089942 by Deléham's recurrence: `T(0,0) = 1`, `T(n,k) = 0` for `k > n`,
`T(n,0) = T(n-1,1)`, and `T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-1,k+1)` for `k ≥ 1`. -/
def A089942 : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => A089942 n 1
  | n + 1, k + 1 =>
    if n + 1 < k + 1 then 0 else A089942 n k + A089942 n (k + 1) + A089942 n (k + 2)

/-- The comment in A380912: row `n` of A380912 is row `2n` of A089942. -/
def Claim : Prop :=
  ∀ n k : ℕ, k ≤ 2 * n → (A089942 (2 * n) k : ℤ) = A380912 n k

/-! ### Data checks (the lemmas below are used only to compute `t` in the examples) -/

theorem t_zero (k : ℕ) : t 0 k = if k = 0 then 1 else 0 := by
  simp [t, coeff_one]

theorem t_succ_zero (n : ℕ) : t (n + 1) 0 = t n 0 := by
  rw [t, t, pow_succ]
  simp [mul_add]

theorem t_succ_one (n : ℕ) : t (n + 1) 1 = t n 1 + t n 0 := by
  rw [t, t, t, pow_succ]
  simp [mul_add, coeff_mul_X_pow', coeff_mul_X]

theorem t_succ_add_two (n k : ℕ) : t (n + 1) (k + 2) = t n (k + 2) + t n (k + 1) + t n k := by
  rw [t, t, t, t, pow_succ]
  simp [mul_add, coeff_mul_X_pow, coeff_mul_X]

-- A089942 reproduces its data (rows 0 to 6).
example : [A089942 0 0] = [1] := by decide
example : [A089942 1 0, A089942 1 1] = [0, 1] := by decide
example : [A089942 2 0, A089942 2 1, A089942 2 2] = [1, 1, 1] := by decide
example : [A089942 3 0, A089942 3 1, A089942 3 2, A089942 3 3] = [1, 3, 2, 1] := by decide
example : (List.range 5).map (A089942 4) = [3, 6, 6, 3, 1] := by decide
example : (List.range 6).map (A089942 5) = [6, 15, 15, 10, 4, 1] := by decide
example : (List.range 7).map (A089942 6) = [15, 36, 40, 29, 15, 5, 1] := by decide

-- A380912 reproduces its data (rows 0 to 2).
example : A380912 0 0 = 1 := by
  simp [A380912, t_zero]
example : [A380912 1 0, A380912 1 1, A380912 1 2] = [1, 1, 1] := by
  simp [A380912, t_succ_add_two, t_succ_one, t_succ_zero, t_zero]
example : [A380912 2 0, A380912 2 1, A380912 2 2, A380912 2 3, A380912 2 4] =
    [3, 6, 6, 3, 1] := by
  simp [A380912, t_succ_add_two, t_succ_one, t_succ_zero, t_zero]

end MathsFactory.OeisA380912
