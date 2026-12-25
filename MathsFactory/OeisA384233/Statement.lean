import Mathlib

/-!
OEIS A384233, https://oeis.org/A384233 (offset 1,2; entry by Omar E. Pol, May 22 2025):
"Square array read by upward antidiagonals: T(n,k) is the n-th number whose largest odd
noncomposite divisor is its k-th divisor, n >= 1, k >= 1."
Formula section: "Conjecture: T(n,2) = A061345(n)."

OEIS A061345, https://oeis.org/A061345 (offset 0,2):
"Powers of odd primes. Alternatively, 1 and the odd prime powers (p^k, p an odd prime,
k >= 1)." Data: 1, 3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, ...

Formalization choices:
* "number" means positive integer (the array is a permutation of the positive integers).
* "odd noncomposite" (A006005: the odd primes together with 1): `Odd d ∧ (d = 1 ∨ d.Prime)`.
  `largestOddNoncompositeDivisor m` is the largest such divisor of `m`, written as the `sup`
  of the finite set of such divisors; for `m ≥ 1` the set contains `1`, so the `sup` is its
  maximum.
* "its k-th divisor" (divisors listed in increasing order, `k ≥ 1`): `IsKthDivisor m k d`
  says that `d` is a divisor of `m` and exactly `k - 1` divisors of `m` are smaller than `d`,
  i.e. `d` sits at position `k` of the increasing list of divisors.
* `T n k` is the `n`-th (counting from `n = 1`) positive integer `m` whose largest odd
  noncomposite divisor is its `k`-th divisor: `Nat.nth` counts from `0`, hence `n - 1`.
* `a061345 n` is the `n`-th term (offset 0) of "1 and the odd prime powers", so
  `a061345 0 = 1`, `a061345 1 = 3`.
* The claim: `T(n,2) = A061345(n)` for every `n ≥ 1`.
* The examples check the example in the entry (the largest odd noncomposite divisor of 42 is
  7, its 5th divisor, so `T(1,5) = 42`), five more entries of the table and three terms of
  A061345.
-/

namespace MathsFactory.OeisA384233

/-- The largest odd noncomposite divisor of `m` (an odd prime or `1`). -/
def largestOddNoncompositeDivisor (m : ℕ) : ℕ :=
  (m.divisors.filter (fun d => Odd d ∧ (d = 1 ∨ d.Prime))).sup id

/-- `d` is the `k`-th divisor of `m`, divisors listed in increasing order (`k ≥ 1`):
`d` divides `m` and exactly `k - 1` divisors of `m` are smaller than `d`. -/
def IsKthDivisor (m k d : ℕ) : Prop :=
  d ∈ m.divisors ∧ (m.divisors.filter (· < d)).card + 1 = k

instance (m k d : ℕ) : Decidable (IsKthDivisor m k d) := by
  unfold IsKthDivisor; infer_instance

/-- A384233: `T n k` is the `n`-th number (`n ≥ 1`) whose largest odd noncomposite divisor is
its `k`-th divisor. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ IsKthDivisor m k (largestOddNoncompositeDivisor m)) (n - 1)

/-- A061345 (offset 0): 1 and the odd prime powers `p ^ k` (`p` an odd prime, `k ≥ 1`). -/
noncomputable def a061345 (n : ℕ) : ℕ :=
  Nat.nth (fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) n

/-- The conjecture in A384233: `T(n,2) = A061345(n)` for all `n ≥ 1`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → T n 2 = a061345 n

/- The entry's example: the divisors of 42 are 1, 2, 3, 6, 7, 14, 21, 42; the largest odd
noncomposite divisor is 7, the 5th divisor. -/
example : largestOddNoncompositeDivisor 42 = 7 := by decide
example : IsKthDivisor 42 5 7 := by decide

/- Table entries (rows n, columns k): T(1,5) = 42, T(1,4) = 20, T(2,3) = 10, T(1,2) = 3,
T(4,2) = 9, T(3,1) = 4. -/
example : T 1 5 = 42 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 5 (largestOddNoncompositeDivisor m)) (n := 42)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 5 (largestOddNoncompositeDivisor m)) 42 = 0 := by
    decide
  rw [hc] at h; exact h

example : T 1 4 = 20 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 4 (largestOddNoncompositeDivisor m)) (n := 20)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 4 (largestOddNoncompositeDivisor m)) 20 = 0 := by
    decide
  rw [hc] at h; exact h

example : T 2 3 = 10 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 3 (largestOddNoncompositeDivisor m)) (n := 10)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 3 (largestOddNoncompositeDivisor m)) 10 = 1 := by
    decide
  rw [hc] at h; exact h

example : T 1 2 = 3 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 2 (largestOddNoncompositeDivisor m)) (n := 3)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 2 (largestOddNoncompositeDivisor m)) 3 = 0 := by
    decide
  rw [hc] at h; exact h

example : T 4 2 = 9 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 2 (largestOddNoncompositeDivisor m)) (n := 9)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 2 (largestOddNoncompositeDivisor m)) 9 = 3 := by
    decide
  rw [hc] at h; exact h

example : T 3 1 = 4 := by
  have h := Nat.nth_count
    (p := fun m => 0 < m ∧ IsKthDivisor m 1 (largestOddNoncompositeDivisor m)) (n := 4)
    (by decide)
  have hc : Nat.count
      (fun m => 0 < m ∧ IsKthDivisor m 1 (largestOddNoncompositeDivisor m)) 4 = 2 := by
    decide
  rw [hc] at h; exact h

/- A061345(0) = 1, A061345(1) = 3, A061345(4) = 9. -/
example : a061345 0 = 1 := by
  have h := Nat.nth_count (p := fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) (n := 1) (Or.inl rfl)
  have hc : Nat.count (fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) 1 = 0 := by
    simp [Nat.count_succ, Nat.odd_iff]
  rw [hc] at h; exact h

example : a061345 1 = 3 := by
  have h := Nat.nth_count (p := fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) (n := 3)
    (Or.inr ⟨by decide, Nat.prime_three.isPrimePow⟩)
  have hc : Nat.count (fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) 3 = 1 := by
    simp [Nat.count_succ, Nat.odd_iff]
  rw [hc] at h; exact h

example : a061345 4 = 9 := by
  have h := Nat.nth_count (p := fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) (n := 9)
    (Or.inr ⟨by decide, ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩⟩)
  have hc : Nat.count (fun m => m = 1 ∨ (Odd m ∧ IsPrimePow m)) 9 = 4 := by
    simp [Nat.count_succ, Nat.prime_three.isPrimePow, Nat.prime_five.isPrimePow,
      (by norm_num : Nat.Prime 7).isPrimePow, Nat.odd_iff]
  rw [hc] at h; exact h

end MathsFactory.OeisA384233
