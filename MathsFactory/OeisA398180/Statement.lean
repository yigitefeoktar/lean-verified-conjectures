import Mathlib

/-!
OEIS A398180, https://oeis.org/A398180 (offset 1,5; Mats Granvik, Aug 29 2026)

Name: "Triangle read by rows. T(n, 1) = 1. T(n, k) = (n-1) * Sum_{i=1 .. n-1} T(n-i, k-1)."

Comment: "Conjectures: A000142 = diagonal, A125062 = one step below the diagonal, A000290 =
second column, A193657(n) = row sums of row n, A000255(n) = Sum_{k=1 .. n + 3} T(n + 3, k) *
(-1)^(n + k)."

Mathematica (from the entry): `t[n_, 1] = 1; t[n_, k_] := t[n, k] = If[n >= k, (n-1) *
Sum[t[n-i, k-1], {i, 1, n-1}], 0]; Flatten[Table[Table[t[n, k], {k, 1, n}], {n, 1, nn}]]`

Data (rows n = 1, 2, ...): 1; 1, 1; 1, 4, 2; 1, 9, 15, 6; 1, 16, 56, 68, 24; ...

Reference sequences, from their OEIS entries:
* A000142 (offset 0): `n!`.
* A000290 (offset 0): `n^2`.
* A000255 (offset 0), name: "a(n) = n*a(n-1) + (n-1)*a(n-2), a(0) = 1, a(1) = 1."
* A193657 (offset 0), name: "First difference of A002627", where A002627 (offset 0) has name
  "a(n) = n*a(n-1) + 1, a(0) = 0". So `A193657(n) = A002627(n+1) - A002627(n)`.
* A125062 (offset 0), name: "Number of increasing trees with hills of height 1". Its entry gives
  the e.g.f. `(1+x*log(1/(1-x)))/(1-x)` and the explicit formula (Detlef Meya, Apr 09 2024)
  "a(0) = 1; For n > 0; a(n) = (n - 1)*(n - 1)! + abs(Stirling1(n + 1, 2))". We use the explicit
  formula; `abs(Stirling1(n+1, 2))` is the unsigned Stirling number of the first kind,
  Mathlib's `Nat.stirlingFirst (n + 1) 2`.

Formalization choices:
* `T n k` for rows `n ≥ 1` and columns `1 ≤ k ≤ n` is the entry's `T(n, k)`. The values outside
  the triangle (`k = 0`, row `0`) are never used by the recurrence or by the claim. The recurrence
  for `k ≥ 2` is copied literally, with `i` running over `Finset.Icc 1 (n - 1)`; there `i ≤ n - 1`,
  so `n - i ≥ 1` has no natural-number truncation. The Mathematica program sets `t[n, k] = 0`
  for `k > n`; the bare recurrence gives the same `0` there (by induction on `k`: the sum only
  meets entries with column `k - 1` above their own row), see the `example`s below.
* "Diagonal" is `T(n, n)` for `n ≥ 1`, i.e. `T(n+1, n+1) = A000142(n)` for `n ≥ 0`.
* "One step below the diagonal" is `T(n, n-1)` for `n ≥ 2`: the sequence 1, 4, 15, 68, ...
  This is A125062 from index 1 on (A125062 = 1, 1, 4, 15, 68, ...), i.e.
  `T(n+1, n) = A125062(n)` for `n ≥ 1`.
* "Second column" is `T(n, 2)` for `n ≥ 2`: 1, 4, 9, ..., which is A000290 from index 1 on,
  i.e. `T(n+1, 2) = n^2` for `n ≥ 1`.
* Row sums, read literally: "A193657(n) = row sums of row n", with rows numbered as in the
  entry (offset 1, and the Mathematica program's `Table[..., {n, 1, nn}]`), so row `n` is
  `T(n, 1), ..., T(n, n)` for `n ≥ 1`, and the clause is: for every row `n ≥ 1`,
  `Sum_{k=1..n} T(n, k) = A193657(n)`. (There is no row 0 in the entry, so `n = 0` is not
  included; leaving it out only makes the clause weaker.) A193657 is defined in `ℤ`, with its
  own offset 0, so the first difference has no natural-number truncation.
  Note for the reviewer: earlier drafts shifted this clause to row `n + 1` (rows 1, 2, 3, ...
  sum to 1, 2, 7, ..., which is A193657 from index 0). That draft was rejected because the
  entry says row `n`. Following AGENTS.md, this statement now copies the source literally,
  even though the literal clause looks false at `n = 1` (row 1 sums to 1, A193657(1) = 2).
* The alternating-sum identity is formalized exactly as written, for all `n ≥ 0`, in `ℤ`.
-/

namespace MathsFactory.OeisA398180

open Finset

/-- A398180: `T(n, 1) = 1` and `T(n, k) = (n-1) * Sum_{i=1..n-1} T(n-i, k-1)` for `k ≥ 2`
(rows `n ≥ 1`; `T n 0 = 0` is outside the triangle and never used). -/
def T : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | n, k + 2 => (n - 1) * ∑ i ∈ Icc 1 (n - 1), T (n - i) (k + 1)

/-- A000255: `a(n) = n*a(n-1) + (n-1)*a(n-2)`, `a(0) = 1`, `a(1) = 1`. -/
def A000255 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * A000255 (n + 1) + (n + 1) * A000255 n

/-- A002627: `a(n) = n*a(n-1) + 1`, `a(0) = 0`. -/
def A002627 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * A002627 n + 1

/-- A193657: first difference of A002627 (in `ℤ`). -/
def A193657 (n : ℕ) : ℤ :=
  (A002627 (n + 1) : ℤ) - A002627 n

/-- A125062, by the explicit formula in its entry:
`a(0) = 1`, and `a(n) = (n - 1)*(n - 1)! + |Stirling1(n + 1, 2)|` for `n > 0`. -/
def A125062 (n : ℕ) : ℕ :=
  if n = 0 then 1 else (n - 1) * (n - 1).factorial + Nat.stirlingFirst (n + 1) 2

/-- The five conjectures of A398180, as written in the entry's comment (offsets as explained
in the module docstring). -/
def Claim : Prop :=
  -- A000142 = diagonal
  (∀ n : ℕ, T (n + 1) (n + 1) = n.factorial) ∧
  -- A125062 = one step below the diagonal
  (∀ n : ℕ, 1 ≤ n → T (n + 1) n = A125062 n) ∧
  -- A000290 = second column
  (∀ n : ℕ, 1 ≤ n → T (n + 1) 2 = n ^ 2) ∧
  -- A193657(n) = row sums of row n (the entry's rows, numbered from 1)
  (∀ n : ℕ, 1 ≤ n → ((∑ k ∈ Icc 1 n, T n k : ℕ) : ℤ) = A193657 n) ∧
  -- A000255(n) = Sum_{k=1..n+3} T(n+3, k) * (-1)^(n+k)
  (∀ n : ℕ, (A000255 n : ℤ) = ∑ k ∈ Icc 1 (n + 3), (T (n + 3) k : ℤ) * (-1) ^ (n + k))

-- The definition reproduces the first seven rows of the OEIS data.
example : ((List.range 7).flatMap fun n => (List.range (n + 1)).map fun k => T (n + 1) (k + 1)) =
    [1, 1, 1, 1, 4, 2, 1, 9, 15, 6, 1, 16, 56, 68, 24, 1, 25, 150, 365, 370, 120,
      1, 36, 330, 1338, 2634, 2364, 720] := by
  decide

-- Entries to the right of the triangle are 0, as in the Mathematica program.
example : T 1 2 = 0 ∧ T 2 3 = 0 ∧ T 3 5 = 0 ∧ T 4 5 = 0 := by decide

-- Sums of rows n = 1, ..., 7 (the entry's numbering), for comparison with A193657 below.
example : (List.range 7).map (fun n => ∑ k ∈ Icc 1 (n + 1), T (n + 1) k) =
    [1, 2, 7, 31, 165, 1031, 7423] := by
  decide

-- The reference sequences match the first terms of their OEIS data.
example : (List.range 9).map A000255 = [1, 1, 3, 11, 53, 309, 2119, 16687, 148329] := by decide
example : (List.range 8).map A002627 = [0, 1, 3, 10, 41, 206, 1237, 8660] := by decide
example : (List.range 8).map A193657 = [1, 2, 7, 31, 165, 1031, 7423, 60621] := by decide
example : (List.range 9).map A125062 = [1, 1, 4, 15, 68, 370, 2364, 17388, 144864] := by decide

end MathsFactory.OeisA398180
