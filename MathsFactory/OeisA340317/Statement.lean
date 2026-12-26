import Mathlib

/-!
OEIS A340317, https://oeis.org/A340317 (entry by Ctibor O. Zizka, Jan 04 2021):
"(Product of primes <= n) read modulo n."
Offset 1. Data: 0, 0, 0, 2, 0, 0, 0, 2, 3, 0, 0, 6, 0, 0, 0, 14, 0, 12, 0, 10, 0, 0, 0, 6, 20, ...
Formula: "For n >= 1, a(n) = A034386(n) mod n." (A034386 is the primorial n#.)
Comment: "It looks like the n's, where a(n) is nonzero, are in A013929 and the n's, where
a(n) = 0, are squarefree numbers (A005117)."
A013929 is "Numbers that are not squarefree", A005117 is "Squarefree numbers".

This file formalizes that comment. (The entry's other comment, "Empirically
Sum_{i=1..n} (a(i)) < n*sqrt(n)", is a different claim and is not formalized here.)

Formalization choices:
* `a n` is `primorial n % n`. Mathlib's `primorial n` is the product of the primes `p ≤ n`
  (A034386; `primorial 0 = primorial 1 = 1`), so this is the entry's formula. The sequence has
  offset 1, so only `n ≥ 1` is quantified.
* "in A013929" is `¬ Squarefree n` and "squarefree numbers (A005117)" is `Squarefree n`
  (Mathlib's `Squarefree`: every `x` with `x * x ∣ n` is a unit).
* `Claim` states both halves of the comment literally: for every `n ≥ 1`, if `a n ≠ 0` then `n`
  is not squarefree, and if `a n = 0` then `n` is squarefree.
-/

namespace MathsFactory.OeisA340317

/-- A340317: `a(n) = (product of primes ≤ n) mod n`. -/
def a (n : ℕ) : ℕ := primorial n % n

/-- The comment in A340317: for `n ≥ 1`, the `n` with `a(n) ≠ 0` are not squarefree (A013929)
and the `n` with `a(n) = 0` are squarefree (A005117). -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n ≠ 0 → ¬ Squarefree n) ∧ (a n = 0 → Squarefree n)

/- The primorial (A034386): 1, 2, 6, 6, 30, 30, 210 for n = 1, ..., 7. -/
example : (List.range' 1 7).map primorial = [1, 2, 6, 6, 30, 30, 210] := by
  decide +kernel

/- The first 25 terms a(1), ..., a(25) match the OEIS data. -/
example : (List.range' 1 25).map a =
    [0, 0, 0, 2, 0, 0, 0, 2, 3, 0, 0, 6, 0, 0, 0, 14, 0, 12, 0, 10, 0, 0, 0, 6, 20] := by
  decide +kernel

/- Squarefree numbers (A005117) start 1, 2, 3, 5, 6, 7, 10; non-squarefree (A013929) start
4, 8, 9, 12. -/
example : Squarefree 1 ∧ Squarefree 2 ∧ Squarefree 3 ∧ ¬ Squarefree 4 ∧ Squarefree 5 ∧
    Squarefree 6 ∧ Squarefree 7 ∧ ¬ Squarefree 8 ∧ ¬ Squarefree 9 ∧ Squarefree 10 ∧
    ¬ Squarefree 12 := by
  decide +kernel

end MathsFactory.OeisA340317
