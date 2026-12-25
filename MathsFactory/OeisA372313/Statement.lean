import Mathlib

/-!
OEIS A372313, https://oeis.org/A372313 (offset 1,2; keyword tabl):
"Table read by antidiagonals: A(n,1) = 2n-1, and for k > 1, A(n,k) = A372289(A(n,k-1)+A(n,1))."

OEIS A372289, https://oeis.org/A372289 (offset 1):
"a(n) = n*2^e + (4^e - 1)/3, where e is the 2-adic valuation of n."

The comment in A372313 (entry by Ali Sada, Apr 26 2024):
"Conjecture: if A(n,1) is congruent to 33 (mod 100), then all terms on the n-th row are
congruent to 33 (mod 100)."

Formalization choices:
* `a372289 m = m * 2^e + (4^e - 1) / 3` with `e = padicValNat 2 m`, the 2-adic valuation.
  The subtraction and the division are exact in `ℕ` (`4^e ≥ 1` and `3 ∣ 4^e - 1`).
* `A n k` is the entry in row `n`, column `k`, both counted from 1 as in the source.
  `A n 0 = 0` is a junk value that the claim never uses. Column 1 is `2 * n - 1` (exact for
  `n ≥ 1`). Column `k + 2` (that is, column `k' = k + 2 > 1`) is
  `a372289 (A n (k + 1) + A n 1)`, with `A n 1` written out as `2 * n - 1` so that the
  recursion is structural.
* "read by antidiagonals": antidiagonal `d` lists `A(1,d), A(2,d-1), ..., A(d,1)`. The example
  below checks all 55 data terms of the entry (antidiagonals 1 to 10) and the first rows of the
  table shown in the entry's EXAMPLE section.
* The claim: for every row `n ≥ 1` with `A(n,1) ≡ 33 (mod 100)`, every term `A(n,k)`, `k ≥ 1`,
  of that row is `≡ 33 (mod 100)`.
-/

namespace MathsFactory.OeisA372313

/-- A372289: `a(m) = m * 2^e + (4^e - 1) / 3`, where `e` is the 2-adic valuation of `m`. -/
def a372289 (m : ℕ) : ℕ :=
  m * 2 ^ padicValNat 2 m + (4 ^ padicValNat 2 m - 1) / 3

/-- A372313 as a table: `A n k` is row `n`, column `k` (`n, k ≥ 1`); `A n 0` is junk.
`A(n,1) = 2n - 1`, and `A(n,k) = A372289(A(n,k-1) + A(n,1))` for `k > 1`. -/
def A (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 * n - 1
  | k + 2 => a372289 (A n (k + 1) + (2 * n - 1))

/- A372289 against its first OEIS data terms, a(1), ..., a(16). -/
example : (List.range 16).map (fun i => a372289 (i + 1)) =
    [1, 5, 3, 21, 5, 13, 7, 85, 9, 21, 11, 53, 13, 29, 15, 341] := by
  decide +kernel

/- A372313 against all 55 OEIS data terms, read by antidiagonals: antidiagonal `d + 1`
(`d = 0, ..., 9`) lists `A(1, d+1), A(2, d), ..., A(d+1, 1)`. -/
example : ((List.range 10).flatMap fun d => (List.range (d + 1)).map fun i => A (i + 1) (d + 1 - i)) =
    [1, 5, 3, 13, 13, 5, 29, 341, 21, 7, 61, 2773, 53, 29, 9, 125, 22229, 117, 149, 37, 11,
      253, 177877, 245, 629, 93, 45, 13, 509, 1423061, 501, 2549, 205, 469, 53, 15, 1021,
      11384533, 1013, 10229, 429, 15701, 133, 61, 17, 2045, 91076309, 2037, 40949, 877,
      503125, 293, 309, 69, 19] := by
  decide +kernel

/- Rows 3 and 6 of the table in the entry's EXAMPLE section, columns 1 to 8. -/
example : (List.range 8).map (fun k => A 3 (k + 1)) =
    [5, 21, 53, 117, 245, 501, 1013, 2037] := by
  decide +kernel

example : (List.range 8).map (fun k => A 6 (k + 1)) =
    [11, 45, 469, 15701, 503125, 16100693, 515222869, 16487132501] := by
  decide +kernel

/-- Ali Sada's conjecture in A372313: if `A(n,1) ≡ 33 (mod 100)`, then every term of row `n`
is `≡ 33 (mod 100)`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → A n 1 ≡ 33 [MOD 100] → ∀ k : ℕ, 1 ≤ k → A n k ≡ 33 [MOD 100]

end MathsFactory.OeisA372313
