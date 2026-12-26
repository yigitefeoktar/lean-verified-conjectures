import Mathlib

/-!
OEIS A337385, https://oeis.org/A337385 (offset 1; entry by Antti Karttunen, Aug 31 2020):
"Odd numbers k for which A003973(k) >= 2*A003961(k)."
Data: 334639305, 1003917915, 1265809545, 1353106755, 1673196525, 2109682575, ...
Comment: "Apparently, all terms are divisible by 255255 = 3*5*7*11*13*17. - Hugo Pfoertner,
Sep 24 2020"

A003961, https://oeis.org/A003961: "Completely multiplicative with a(prime(k)) = prime(k+1)."
Data: 1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 81, 19, 75, 23, 63, ...
A003973, https://oeis.org/A003973: "a(n) = sigma(A003961(n)), where A003961 shifts the prime
factorization of n one step towards the larger primes."
Data: 1, 4, 6, 13, 8, 24, 12, 40, 31, 32, 14, 78, 18, 48, 48, 121, 20, 124, 24, 104, ...

The PARI program on A337385:
`A003961(n) = { my(f = factor(n)); for (i=1, #f~, f[i, 1] = nextprime(f[i, 1]+1)); factorback(f); };`
`isA337385(n) = if(!(n%2),0,my(x=A003961(n)); (sigma(x)>=2*x));`

Formalization choices:
* `nextPrime p` is PARI's `nextprime(p+1)`: the least prime `q` with `p + 1 ≤ q`.
* `S n` is A003961(n): every prime factor of `n`, counted with multiplicity
  (`Nat.primeFactorsList`), is replaced by the next prime, and the results are multiplied. This
  is the completely multiplicative function with `S (prime k) = prime (k+1)` and `S 1 = 1`
  (it also gives `S 0 = 1`, outside the offset; `0` is even, so it never matters below).
* `A003973 n` is `sigma 1 (S n)`, the sum of the divisors of `S n`.
* `InA337385 k` is "k is odd and A003973(k) ≥ 2 * A003961(k)".
* `Claim` is Pfoertner's remark: every term is divisible by 255255. A proof of `¬ Claim`
  refutes it.

The examples check `S` and `A003973` against the first 20 terms of A003961 and A003973.
`decide` cannot evaluate `Nat.find` here, so the examples go through `nextPrime_eq_iff` and the
proved table `nextPrime_lt_30` of `nextPrime p` for `p < 30`.
-/

namespace MathsFactory.OeisA337385

/-- PARI's `nextprime(p+1)`: the least prime `q ≥ p + 1`. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- A003961: the prime shift, completely multiplicative with `S (prime k) = prime (k+1)`. -/
def S (n : ℕ) : ℕ := (n.primeFactorsList.map nextPrime).prod

/-- A003973(n) = sigma(A003961(n)). -/
def A003973 (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 (S n)

/-- Membership in A337385: odd `k` with `A003973 k ≥ 2 * A003961 k`. -/
def InA337385 (k : ℕ) : Prop := Odd k ∧ A003973 k ≥ 2 * S k

/-- Pfoertner's remark on A337385: all terms are divisible by 255255 = 3*5*7*11*13*17. -/
def Claim : Prop := ∀ k, InA337385 k → 255255 ∣ k

theorem nextPrime_eq_iff (p q : ℕ) :
    nextPrime p = q ↔ (p + 1 ≤ q ∧ q.Prime) ∧ ∀ n < q, ¬ (p + 1 ≤ n ∧ n.Prime) :=
  Nat.find_eq_iff _

/-- `nextPrime p` for `p < 30`. -/
theorem nextPrime_lt_30 : ∀ p < 30, nextPrime p =
    [2, 2, 3, 5, 5, 7, 7, 11, 11, 11, 11, 13, 13, 17, 17, 17, 17, 19, 19, 23, 23, 23, 23, 29,
      29, 29, 29, 29, 29, 31].getD p 0 := by
  intro p hp
  interval_cases p <;> rw [nextPrime_eq_iff] <;> decide

theorem S_eq_table (n : ℕ) (hn : n < 30) :
    S n = (n.primeFactorsList.map fun p => [2, 2, 3, 5, 5, 7, 7, 11, 11, 11, 11, 13, 13, 17,
      17, 17, 17, 19, 19, 23, 23, 23, 23, 29, 29, 29, 29, 29, 29, 31].getD p 0).prod := by
  unfold S
  congr 1
  refine List.map_congr_left fun p hp => nextPrime_lt_30 p ?_
  exact lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList hp) hn

/- A003961(1..20). -/
example : (List.range 20).map (fun i => S (i + 1)) =
    [1, 3, 5, 9, 7, 15, 11, 27, 25, 21, 13, 45, 17, 33, 35, 81, 19, 75, 23, 63] := by
  rw [List.map_congr_left fun i hi => S_eq_table (i + 1) (by simp at hi; omega)]
  decide +kernel

/- A003973(1..20). -/
example : (List.range 20).map (fun i => A003973 (i + 1)) =
    [1, 4, 6, 13, 8, 24, 12, 40, 31, 32, 14, 78, 18, 48, 48, 121, 20, 124, 24, 104] := by
  unfold A003973
  rw [List.map_congr_left fun i hi => by rw [S_eq_table (i + 1) (by simp at hi; omega)]]
  decide +kernel

end MathsFactory.OeisA337385
