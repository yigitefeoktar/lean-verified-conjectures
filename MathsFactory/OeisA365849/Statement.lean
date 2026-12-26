import Mathlib

/-!
OEIS A365849 (offset 1; Marius A. Burtea, Oct 2023): https://oeis.org/A365849

Name: "Triangular numbers that are the product of two distinct prime numbers of the form
4*k + 3."
Data: 21, 253, 1081, 13861, 34453, 64261, 73153, 114481, 126253, 258121, 351541, 371953, ...
Comment: "Apparently, a(n) == 1 (mod 36) for n >= 2. - _Hugo Pfoertner_, Nov 03 2023"

A000217 (triangular numbers, offset 0): https://oeis.org/A000217, "a(n) = binomial(n+1,2) =
n*(n+1)/2 = 0 + 1 + 2 + ... + n." Data: 0, 1, 3, 6, 10, 15, 21, 28, ...

Formalization choices:
* `IsTerm t` says, literally, that `t` is a triangular number `m * (m + 1) / 2` for some
  natural `m` (the `/ 2` is exact, since `m * (m + 1)` is even) and that `t = p * q` for two
  distinct primes `p`, `q` with `p % 4 = 3` and `q % 4 = 3` (the primes of the form `4 * k + 3`).
* The sequence lists these numbers in increasing order with offset 1, and `a(1) = 21` is the
  least of them (both facts are checked below). So "a(n) for n >= 2" means "every term other
  than 21", and the claim is stated in that form: every `t` with `IsTerm t` and `t ≠ 21` has
  `t % 36 = 1`.
* The claim is not stated with `Nat.nth`, because nobody knows whether the sequence is
  infinite (that would say infinitely many primes `p` have `2 * p + 1` prime too). With
  `Nat.nth`, a finite sequence would give junk values `0` past its end, and `0 % 36 ≠ 1`.
  The form above covers exactly the terms that exist.
-/

namespace MathsFactory.OeisA365849

/-- `t` is a term of A365849: a triangular number that is the product of two distinct primes
of the form `4 * k + 3`. -/
def IsTerm (t : ℕ) : Prop :=
  (∃ m : ℕ, t = m * (m + 1) / 2) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ t = p * q

/- The first five terms in the data are terms: 21 = T(6) = 3 * 7, 253 = T(22) = 11 * 23,
1081 = T(46) = 23 * 47, 13861 = T(166) = 83 * 167, 34453 = T(262) = 131 * 263. -/
example : IsTerm 21 :=
  ⟨⟨6, by norm_num⟩, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

example : IsTerm 253 :=
  ⟨⟨22, by norm_num⟩, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

example : IsTerm 1081 :=
  ⟨⟨46, by norm_num⟩, 23, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

example : IsTerm 13861 :=
  ⟨⟨166, by norm_num⟩, 83, 167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

example : IsTerm 34453 :=
  ⟨⟨262, by norm_num⟩, 131, 263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/- 21 is the least term, so it is a(1). -/
example : ∀ t, IsTerm t → 21 ≤ t := by
  rintro t ⟨-, p, q, -, -, hne, hp4, hq4, rfl⟩
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by omega
  rcases (by omega : 7 ≤ p ∨ 7 ≤ q) with h | h <;> nlinarith

/-- Pfoertner's remark in A365849: every term other than `a(1) = 21` is `≡ 1 (mod 36)`. -/
def Claim : Prop := ∀ t : ℕ, IsTerm t → t ≠ 21 → t % 36 = 1

end MathsFactory.OeisA365849
