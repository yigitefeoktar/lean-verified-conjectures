import MathsFactory.OeisA394710.Statement

/-!
Proof that `12` is the only `n ≥ 1` whose proper divisors have divisor counts summing to `n`.

Idea. Let `G n = ∑_{d ∣ n} d(d)`, which is `σ₀ * ζ`, a multiplicative function with
`2 * G (p ^ k) = (k + 1) * (k + 2)`. Then `properTauSum n = G n - d(n) < G n`.
* For odd `m`: `G m ≤ m`, and even `3 * G m ≤ 2 * m` unless `m = 1` or `m = 3`
  (induction over coprime prime-power factors).
* For powers of two: `2 * G (2 ^ k) ≤ 3 * 2 ^ k` always, and `G (2 ^ k) ≤ 2 ^ k` for `k ≥ 4`.
Writing `n = 2 ^ k * m` with `m` odd gives `G n ≤ n` for every `n > 24`, so
`properTauSum n < n` there. The cases `n ≤ 24` are checked by `decide`.
-/

namespace MathsFactory.OeisA394710

open Finset

/-- `G n = ∑_{d ∣ n} d(d)`: the Dirichlet convolution of `σ₀` (the number of divisors)
with `ζ`. -/
def G : ArithmeticFunction ℕ := ArithmeticFunction.sigma 0 * ArithmeticFunction.zeta

lemma G_apply (n : ℕ) : G n = ∑ d ∈ n.divisors, d.divisors.card := by
  rw [G, ArithmeticFunction.mul_zeta_apply]
  exact Finset.sum_congr rfl fun d _ => ArithmeticFunction.sigma_zero_apply d

lemma G_mult : G.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_sigma.mul ArithmeticFunction.isMultiplicative_zeta

lemma G_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : 2 * G (p ^ k) = (k + 1) * (k + 2) := by
  rw [G, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [ArithmeticFunction.sigma_zero_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma bound_three (k : ℕ) (hk : 2 ≤ k) : 3 * ((k + 1) * (k + 2)) ≤ 4 * 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

lemma bound_five (k : ℕ) (hk : 1 ≤ k) : 3 * ((k + 1) * (k + 2)) ≤ 4 * 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

lemma bound_two (k : ℕ) (hk : 1 ≤ k) : (k + 1) * (k + 2) ≤ 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

lemma bound_two' (k : ℕ) (hk : 4 ≤ k) : (k + 1) * (k + 2) ≤ 2 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; nlinarith

/-- Odd part: `G m ≤ m`, and `3 * G m ≤ 2 * m` unless `m ∈ {1, 3}`. -/
lemma odd_bound (m : ℕ) : Odd m → G m ≤ m ∧ (m = 1 ∨ m = 3 ∨ 3 * G m ≤ 2 * m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) (Nat.even_pow.2 ⟨even_two, hk.ne'⟩)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 := G_prime_pow hp k
    by_cases h31 : p = 3 ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h31
      norm_num at h2 ⊢
      omega
    · have key : 3 * ((k + 1) * (k + 2)) ≤ 4 * p ^ k := by
        by_cases hp3' : p = 3
        · subst hp3'
          exact bound_three k (by omega)
        · have hp5 : 5 ≤ p := by
            have : p ≠ 4 := by rintro rfl; norm_num at hp
            omega
          exact (bound_five k hk).trans
            (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp5 k))
      have h3 : 3 * G (p ^ k) ≤ 2 * p ^ k := by linarith
      exact ⟨by linarith, Or.inr (Or.inr h3)⟩
  | zero => intro h; exact absurd h (by decide)
  | one => intro _; exact ⟨by rw [G_mult.map_one], Or.inl rfl⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    obtain ⟨hGa, ra⟩ := iha (Nat.odd_mul.1 hodd).1
    obtain ⟨hGb, rb⟩ := ihb (Nat.odd_mul.1 hodd).2
    rw [G_mult.map_mul_of_coprime hab]
    refine ⟨Nat.mul_le_mul hGa hGb, Or.inr (Or.inr ?_)⟩
    rcases ra with rfl | rfl | ra
    · omega
    · rcases rb with rfl | rfl | rb
      · omega
      · exact absurd hab (by norm_num)
      · calc 3 * (G 3 * G b) = G 3 * (3 * G b) := by ring
          _ ≤ 3 * (2 * b) := Nat.mul_le_mul hGa rb
          _ = 2 * (3 * b) := by ring
    · calc 3 * (G a * G b) = 3 * G a * G b := by ring
        _ ≤ 2 * a * b := Nat.mul_le_mul ra hGb
        _ = 2 * (a * b) := by ring

/-- `G n ≤ n` for every `n > 24`. -/
lemma G_le (n : ℕ) (hn : 24 < n) : G n ≤ n := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
  rw [G_mult.map_mul_of_coprime hcop]
  have h2 := G_prime_pow Nat.prime_two k
  obtain ⟨hGm, rm⟩ := odd_bound m hm
  rcases rm with rfl | rfl | rm
  · have hk : 4 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hn
    have := bound_two' k hk
    exact Nat.mul_le_mul (by linarith) hGm
  · have hk : 4 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hn
    have := bound_two' k hk
    exact Nat.mul_le_mul (by linarith) hGm
  · have h2' : 2 * G (2 ^ k) ≤ 3 * 2 ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num at h2 ⊢; omega
      · have := bound_two k hk
        linarith
    have := Nat.mul_le_mul h2' rm
    nlinarith

theorem proof : Claim := by
  intro n hn
  by_cases h24 : n ≤ 24
  · interval_cases n <;> decide +kernel
  · have hG := G_le n (by omega)
    have hsplit : G n = properTauSum n + n.divisors.card := by
      rw [G_apply, properTauSum]
      conv_lhs => rw [← Nat.cons_self_properDivisors (show n ≠ 0 by omega)]
      rw [Finset.sum_cons, add_comm]
    have hcard : 0 < n.divisors.card :=
      Finset.card_pos.2 ⟨n, Nat.mem_divisors_self n (by omega)⟩
    constructor
    · intro h; omega
    · intro h; omega

end MathsFactory.OeisA394710
