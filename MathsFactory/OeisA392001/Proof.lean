import MathsFactory.OeisA392001.Statement

/-!
The claim is false: m = 1093 is a term of A045979 (B_2186 has denominator 6) but not a term of
A392001, because 2 * 1093 + 1 = 2187 = 3^7 is a prime power.

Why B_2186 has denominator 6: by the von Staudt-Clausen theorem (`Bernoulli.vonStaudt_clausen`
in Mathlib), B_2186 + (sum of 1/p over the primes p with p - 1 ∣ 2186) is an integer. The
divisors of 2186 = 2 * 1093 are 1, 2, 1093 and 2186, so p ∈ {2, 3, 1094, 2187}, and only 2 and
3 are prime. Hence B_2186 = N - 5/6 = (6N - 5)/6 for an integer N, and 6N - 5 is coprime to 6.
Found by experiments/oeis-A392001/claude/probe.py (the exceptions below 20000 are 1, 13, 1093
and 9841, the m = (3^j - 1)/2 in A045979).
-/

namespace MathsFactory.OeisA392001

open Finset

/-- The only primes p with p - 1 ∣ 2186 are 2 and 3. -/
theorem vonStaudt_primes :
    (range (2 * 1093 + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * 1093) = {2, 3} := by
  ext p
  simp only [mem_filter, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨-, hp, hdvd⟩
    have h1093 : Nat.Prime 1093 := by norm_num
    have hp2 := hp.two_le
    -- p - 1 = y * z with y ∣ 2 and z ∣ 1093, so p - 1 ∈ {1, 1093, 2, 2186}.
    obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hy with rfl | rfl <;>
      rcases (Nat.dvd_prime h1093).mp hz with rfl | rfl
    all_goals first
      | (left; omega)
      | (right; omega)
      | (exfalso; have h : p = 1094 := (by omega); subst h; norm_num at hp)
      | (exfalso; have h : p = 2187 := (by omega); subst h; norm_num at hp)
  · rintro (rfl | rfl) <;> norm_num

theorem den_bernoulli_2186 : (bernoulli (2 * 1093)).den = 6 := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen 1093
  rw [vonStaudt_primes] at hN
  have hsum : (∑ p ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / p) = 5 / 6 := by
    rw [sum_pair (by norm_num)]
    norm_num
  rw [hsum] at hN
  generalize bernoulli (2 * 1093) = B at hN ⊢
  have hB : B = ((6 * N - 5 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) := by
    push_cast
    linarith [hN]
  have hcop : Nat.Coprime (6 * N - 5).natAbs (6 : ℤ).natAbs := by
    have hc : IsCoprime (-5 + 6 * N) 6 := by
      apply IsCoprime.add_mul_left_left
      exact ⟨1, 1, by norm_num⟩
    rw [show (6 * N - 5 : ℤ) = -5 + 6 * N by ring]
    exact Int.isCoprime_iff_gcd_eq_one.mp hc
  have h := Rat.den_div_eq_of_coprime (a := 6 * N - 5) (b := 6) (by norm_num) hcop
  rw [hB]
  exact_mod_cast h

theorem proof : ¬ Claim := by
  intro h
  have h1093 : InA392001 1093 := h 1093 ⟨by norm_num, den_bernoulli_2186⟩ (by norm_num) (by norm_num)
  apply h1093.2.2
  rw [show 2 * 1093 + 1 = 3 ^ 7 by norm_num]
  exact (Nat.prime_three.prime).isPrimePow.pow (by norm_num)

end MathsFactory.OeisA392001
