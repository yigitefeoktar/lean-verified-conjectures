import Mathlib

/-!
OEIS A341691 (offset 0; Rémy Sigrist, Feb 17 2021): https://oeis.org/A341691

Name: "a(0) = 0, and for any n > 0, a(n) = n - a(k) where k is the greatest number < n such
that n AND a(k) = a(k) (where AND denotes the bitwise AND operator)."
Data: 0, 1, 2, 1, 4, 1, 2, 5, 8, 1, 2, 9, 4, 9, 10, 5, 16, 1, 2, 17, 4, 17, 18, 5, 8, ...
Formula: "Apparently, a(n) = n - a(n - A006519(n))."
Example on the page: the k chosen for n = 1, ..., 9 is 0, 0, 2, 0, 4, 4, 6, 0, 8.

A006519 (offset 1): https://oeis.org/A006519
Name: "Highest power of 2 dividing n."
Data: 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 16, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, ...

Formalization choices:
* Bitwise AND is `&&&` on `ℕ`, and "n AND a(k) = a(k)" is `n &&& a k = a k`.
* The recursion uses every earlier value, so it is computed as the list
  `vals n = [a 0, a 1, ..., a n]` (structural recursion on `n`), and `a n` is the entry at
  index `n` of `vals n`. To get `vals (n + 1)` from `l = vals n`, the index `k` is
  `Nat.findGreatest (fun k => (n + 1) &&& l[k] = l[k]) n`, the greatest `k ≤ n` (that is,
  `k < n + 1`) with `(n + 1) AND a(k) = a(k)`; then `a (n + 1) = (n + 1) - a k`.
  (`l.getD k 0` is `l[k] = a k` here, since `l` has length `n + 1`.)
* `k = 0` always qualifies, because `a(0) = 0` and `n AND 0 = 0`. So the greatest such `k`
  exists, and `Nat.findGreatest` (which returns `0` when nothing qualifies) never falls back.
* The subtraction `(n + 1) - a k` is exact: `(n + 1) AND a(k) = a(k)` gives `a k ≤ n + 1`.
* `A006519 n = 2 ^ e` with `e` the greatest `e ≤ n` such that `2 ^ e ∣ n`. For `n ≥ 1` this is
  the highest power of 2 dividing `n`, since `2 ^ e ∣ n` forces `e < 2 ^ e ≤ n`. (The junk
  value `A006519 0 = 1` is never used.)
* The claim is for every `n > 0`; `n - A006519 n` is exact because `A006519 n ∣ n`.
-/

namespace MathsFactory.OeisA341691

/-- `vals n` is the list `[a 0, a 1, ..., a n]` of the first `n + 1` terms of A341691. -/
def vals : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let l := vals n
    let k := Nat.findGreatest (fun k => (n + 1) &&& l.getD k 0 = l.getD k 0) n
    l ++ [(n + 1) - l.getD k 0]

/-- A341691: `a 0 = 0`, and for `n > 0`, `a n = n - a k` where `k` is the greatest number
`< n` such that `n &&& a k = a k`. -/
def a (n : ℕ) : ℕ := (vals n).getD n 0

/-- A006519: the highest power of 2 dividing `n` (for `n ≥ 1`). -/
def A006519 (n : ℕ) : ℕ := 2 ^ Nat.findGreatest (fun e => 2 ^ e ∣ n) n

/- The 74 terms in the data section of A341691 (n = 0, ..., 73). -/
example : (List.range 74).map a =
    [0, 1, 2, 1, 4, 1, 2, 5, 8, 1, 2, 9, 4, 9, 10, 5, 16, 1, 2, 17, 4, 17, 18, 5, 8, 17, 18, 9,
     20, 9, 10, 21, 32, 1, 2, 33, 4, 33, 34, 5, 8, 33, 34, 9, 36, 9, 10, 37, 16, 33, 34, 17, 36,
     17, 18, 37, 40, 17, 18, 41, 20, 41, 42, 21, 64, 1, 2, 65, 4, 65, 66, 5, 8, 65] := by
  decide +kernel

/- The example table on the page: the greatest `k < n` with `n &&& a k = a k`, for
n = 1, ..., 9. -/
example : (List.range' 1 9).map (fun n => Nat.findGreatest (fun k => n &&& a k = a k) (n - 1)) =
    [0, 0, 2, 0, 4, 4, 6, 0, 8] := by
  decide +kernel

/- The first 32 terms of A006519 (n = 1, ..., 32). -/
example : (List.range' 1 32).map A006519 =
    [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 16, 1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2,
     1, 32] := by
  decide +kernel

/-- Sigrist's formula in A341691: for every `n > 0`, `a(n) = n - a(n - A006519(n))`. -/
def Claim : Prop :=
  ∀ n : ℕ, 0 < n → a n = n - a (n - A006519 n)

end MathsFactory.OeisA341691
