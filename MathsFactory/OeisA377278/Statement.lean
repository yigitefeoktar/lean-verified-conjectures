import Mathlib

/-!
OEIS A377278, https://oeis.org/A377278 (offset 1,2; Werner Schulte, Oct 22 2024)

Name: "Denominators in a harmonic triangle; q-analog of A126615, here q = 2."

Comments: "The harmonic triangle uses the terms of this sequence as denominators, numerators = 1.
..." and "Conjecture: Row sums of the harmonic triangle are A204243(n) / A005329(n)."

Formula: "T(n, k) = (2^k - 1) * (2^(k+1) - 1) for 1 <= k < n; T(n, n) = 2^n - 1."
PARI (from the entry): `T(n,k)=if(k<n,(2^k-1)*(2^(k+1)-1),2^n-1)`

Data (rows n = 1, 2, ...): 1; 3, 3; 3, 21, 7; 3, 21, 105, 15; 3, 21, 105, 465, 31; ...

Reference sequences, from their OEIS entries:
* A005329 (offset 0), https://oeis.org/A005329, name: "a(n) = Product_{i=1..n} (2^i - 1).
  Also called 2-factorial numbers." Data 1, 1, 3, 21, 315, ...
* A204243 (offset 1), https://oeis.org/A204243, name: "Determinant of the n-th principal
  submatrix of A204242." Data 1, 2, 11, 144, 4149, ...
  PARI (Colin Barker): `vector(20, n, matdet(matrix(n, n, i, j, if(i==1, 1, if(j==1, 1,
  if(i==j, 2^i-1))))))` (PARI's `if(c, a)` without an else branch gives 0).
* A204242, https://oeis.org/A204242, name: "Infinite symmetric matrix given by f(i,1)=1,
  f(1,j)=1, f(i,i)=2^i-1 and f(i,j)=0 otherwise, read by antidiagonals." (Indices start at 1;
  at `(1,1)` the rules agree, since `2^1 - 1 = 1`.)

Formalization choices:
* `T n k` is the entry's `T(n, k)` for rows `n ≥ 1` and columns `1 ≤ k ≤ n`, copied from the
  PARI program, in `ℕ`. The natural-number subtractions `2^k - 1` are exact, since `2^k ≥ 1`.
* "Row sums of the harmonic triangle": row `n` of the harmonic triangle has the entries
  `1 / T(n, k)` for `k = 1..n`, so its sum is `rowSum n = Sum_{k=1..n} 1 / T(n, k)`, computed in
  `ℚ`.
* `f i j` is the entry `f(i, j)` of A204242 with 1-based indices, copied from the PARI program
  of A204243, in `ℤ`. The n-th principal submatrix is the `n × n` matrix of the entries
  `f(i, j)` with `1 ≤ i, j ≤ n`; we index it by `Fin n`, row `i : Fin n` being row `i + 1`.
* `A005329 n` is the product over `i ∈ Icc 1 n`, in `ℕ` (exact subtraction as above).
* The claim is the conjecture for every row `n ≥ 1` (the triangle's offset), as an equation in
  `ℚ`. (At `n = 0` it would read `0 = 1 / 1`; row 0 is not part of the triangle.)
-/

namespace MathsFactory.OeisA377278

open Finset

/-- A377278: `T(n, k) = (2^k - 1) * (2^(k+1) - 1)` for `1 ≤ k < n`, and `T(n, n) = 2^n - 1`. -/
def T (n k : ℕ) : ℕ :=
  if k < n then (2 ^ k - 1) * (2 ^ (k + 1) - 1) else 2 ^ n - 1

/-- Row sum of row `n` of the harmonic triangle, whose entries are `1 / T(n, k)`, `1 ≤ k ≤ n`. -/
def rowSum (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, 1 / (T n k : ℚ)

/-- A005329: `a(n) = Product_{i=1..n} (2^i - 1)`. -/
def A005329 (n : ℕ) : ℕ :=
  ∏ i ∈ Icc 1 n, (2 ^ i - 1)

/-- A204242 as an infinite matrix with 1-based indices: `f(1, j) = 1`, `f(i, 1) = 1`,
`f(i, i) = 2^i - 1`, and `f(i, j) = 0` otherwise. -/
def f (i j : ℕ) : ℤ :=
  if i = 1 then 1 else if j = 1 then 1 else if i = j then 2 ^ i - 1 else 0

/-- A204243: the determinant of the `n`-th principal submatrix of A204242. -/
def A204243 (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin n => f (i.val + 1) (j.val + 1)).det

/-- The conjecture of A377278: for every row `n ≥ 1`, the row sum of the harmonic triangle is
`A204243(n) / A005329(n)`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → rowSum n = (A204243 n : ℚ) / (A005329 n : ℚ)

-- `T` reproduces the first seven rows of the OEIS data.
example : ((List.range 7).flatMap fun n => (List.range (n + 1)).map fun k => T (n + 1) (k + 1)) =
    [1, 3, 3, 3, 21, 7, 3, 21, 105, 15, 3, 21, 105, 465, 31, 3, 21, 105, 465, 1953, 63,
      3, 21, 105, 465, 1953, 8001, 127] := by
  decide

-- `A005329` reproduces the OEIS data 1, 1, 3, 21, 315, 9765 (offset 0).
example : (List.range 6).map A005329 = [1, 1, 3, 21, 315, 9765] := by
  decide

-- The upper-left corner of A204242 (rows 1..4): 1, 1, 1, 1; 1, 3, 0, 0; 1, 0, 7, 0; 1, 0, 0, 15.
example : (List.range 4).map (fun i => (List.range 4).map fun j => f (i + 1) (j + 1)) =
    [[1, 1, 1, 1], [1, 3, 0, 0], [1, 0, 7, 0], [1, 0, 0, 15]] := by
  decide

-- `A204243` reproduces the OEIS data 1, 2, 11, 144 for n = 1..4.
example : A204243 1 = 1 := by
  simp [A204243, f, Matrix.det_unique]

example : A204243 2 = 2 := by
  simp [A204243, f, Matrix.det_fin_two]

example : A204243 3 = 11 := by
  simp [A204243, f, Matrix.det_fin_three]

example : A204243 4 = 144 := by
  simp [A204243, f, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove]

-- The row sums of rows 1, 2, 3: 1, 1/3 + 1/3 = 2/3, and 1/3 + 1/21 + 1/7 = 11/21.
example : rowSum 1 = 1 ∧ rowSum 2 = 2 / 3 ∧ rowSum 3 = 11 / 21 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [rowSum, T, Finset.sum_Icc_succ_top] <;> norm_num

end MathsFactory.OeisA377278
