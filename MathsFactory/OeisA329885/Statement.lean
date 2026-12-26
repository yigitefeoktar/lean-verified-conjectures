import Mathlib

/-!
OEIS A329885, https://oeis.org/A329885 (offset 1):
"a(n) = A051903(n) mod A002322(n), where A051903 gives the maximal prime exponent of n, and
A002322 is Carmichael's lambda (also known as psi)."

Its only comment (Antti Karttunen, Dec 2019):
"This differs from A051903 at n = 2, 4, 8, 12, 16, 24, 48, 80, 240. Are there any other such n?
(None other found <= 201326592.)"

The two ingredients:
* A051903, https://oeis.org/A051903 (offset 1): "Maximum exponent in the prime factorization
  of n." Data: 0, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, ...
* A002322, https://oeis.org/A002322 (offset 1): "Reduced totient function psi(n): least k such
  that x^k == 1 (mod n) for all x prime to n; also known as the Carmichael lambda function
  (exponent of unit group mod n); also called the universal exponent of n."
  Data: 1, 1, 2, 2, 4, 2, 6, 2, 6, 4, 10, 2, ...

Formalization choices:
* `A051903 n` is the largest exponent `n.factorization p` over the prime factors `p` of `n`
  (a `Finset.sup`, so `A051903 1 = 0`, matching the data).
* Carmichael's lambda is Mathlib's `ArithmeticFunction.carmichael` (tagged `@[oeis A002322]`),
  defined as the exponent of the unit group `(ZMod n)ˣ`, exactly the parenthetical
  "exponent of unit group mod n" in A002322's name.
* `a n = A051903 n % carmichael n`, as in A329885's name.
* The question "Are there any other such n?" is stated with the expected answer "no": for every
  `n ≥ 1`, `a n ≠ A051903 n` holds exactly when `n` is one of the nine listed values. This
  includes the comment's assertion that the two sequences do differ at each listed value. (If
  some other `n` existed, the claim would be false, which is a disproof.)
-/

namespace MathsFactory.OeisA329885

open ArithmeticFunction

/-- A051903: the maximum exponent in the prime factorization of `n` (`0` for `n = 1`). -/
def A051903 (n : ℕ) : ℕ := n.primeFactors.sup n.factorization

/- Check against the OEIS data of A051903 (the first 30 terms, n = 1, ..., 30). -/
example : (List.range' 1 30).map A051903 =
    [0, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1, 4, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 1, 1] := by
  simp [List.range'_succ, A051903, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
    Nat.primeFactorsList_ofNat]

/-- A329885: `a(n) = A051903(n) mod λ(n)`, with `λ` Carmichael's function (A002322). -/
noncomputable def a (n : ℕ) : ℕ := A051903 n % carmichael n

/-- Karttunen's question in A329885, with the answer "no other n": for `n ≥ 1`, `a(n)` differs
from `A051903(n)` exactly at `n = 2, 4, 8, 12, 16, 24, 48, 80, 240`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n ≠ A051903 n ↔ n ∈ ({2, 4, 8, 12, 16, 24, 48, 80, 240} : Finset ℕ))

end MathsFactory.OeisA329885
