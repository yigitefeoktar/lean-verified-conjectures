import MathsFactory.OeisA230032.Statement

/-!
Answer to the question in A230032: no. The term n = 1202761558 = 2 * 601380779 is not
divisible by 3, hence not by 6.

Here p = 601380779 is a safe prime (q = (p - 1)/2 = 300690389 is prime) and
p + 1 = 2^2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 31. So
* sigma(n) = 3 (p + 1) = 1804142340 = 2^2 * 3^2 * 5 * 7 * 11 * 13 * 17 * 19 * 31 and
  phi(sigma(n)) = 298598400;
* phi(n) = p - 1 = 2 q = 601380778 and sigma(phi(n)) = 3 (q + 1) = 902071170;
* phi(sigma(n)) + sigma(phi(n)) = 1200669570 < 1202761558 = n.
Found by experiments/oeis-A230032/claude/probe.py (the construction follows M. F. Hasler's
analysis of the terms 6p in the entry, with 2p in place of 6p).
-/

namespace MathsFactory.OeisA230032

open ArithmeticFunction

theorem p_prime : Nat.Prime 601380779 := by primality

theorem q_prime : Nat.Prime 300690389 := by primality

/-- `sigma(2p) = 3 (p + 1)` for an odd prime `p`. -/
theorem sigma_two_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : sigma 1 (2 * p) = 3 * (p + 1) := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have h2' : sigma 1 2 = 3 := by
    have h := sigma_one_apply_prime_pow (i := 1) Nat.prime_two
    rw [pow_one] at h
    rw [h]
    decide
  have hp' : sigma 1 p = p + 1 := by
    have h := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  rw [h2', hp']

/-- `phi(2p) = p - 1` for an odd prime `p`. -/
theorem totient_two_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Nat.totient (2 * p) = p - 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  rw [Nat.totient_mul hcop, Nat.totient_two, Nat.totient_prime hp, one_mul]

theorem sigma_n : sigma 1 1202761558 = 1804142340 := by
  rw [show (1202761558 : ℕ) = 2 * 601380779 by norm_num, sigma_two_mul p_prime (by norm_num)]

theorem totient_n : Nat.totient 1202761558 = 601380778 := by
  rw [show (1202761558 : ℕ) = 2 * 601380779 by norm_num, totient_two_mul p_prime (by norm_num)]

theorem sigma_totient_n : sigma 1 601380778 = 902071170 := by
  rw [show (601380778 : ℕ) = 2 * 300690389 by norm_num, sigma_two_mul q_prime (by norm_num)]

theorem totient_sigma_n : Nat.totient 1804142340 = 298598400 := by
  have e0 : Nat.totient 36 = 12 := by decide +kernel
  have e1 : Nat.totient (5 * 36) = 48 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 5) (n := 36) (by norm_num) (by norm_num), e0]
  have e2 : Nat.totient (7 * (5 * 36)) = 288 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 7) (n := 5 * 36) (by norm_num) (by norm_num),
      e1]
  have e3 : Nat.totient (11 * (7 * (5 * 36))) = 2880 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 11) (n := 7 * (5 * 36)) (by norm_num)
      (by norm_num), e2]
  have e4 : Nat.totient (13 * (11 * (7 * (5 * 36)))) = 34560 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 13) (n := 11 * (7 * (5 * 36))) (by norm_num)
      (by norm_num), e3]
  have e5 : Nat.totient (17 * (13 * (11 * (7 * (5 * 36))))) = 552960 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 17) (n := 13 * (11 * (7 * (5 * 36))))
      (by norm_num) (by norm_num), e4]
  have e6 : Nat.totient (19 * (17 * (13 * (11 * (7 * (5 * 36)))))) = 9953280 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 19) (n := 17 * (13 * (11 * (7 * (5 * 36)))))
      (by norm_num) (by norm_num), e5]
  have e7 : Nat.totient (31 * (19 * (17 * (13 * (11 * (7 * (5 * 36))))))) = 298598400 := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (p := 31)
      (n := 19 * (17 * (13 * (11 * (7 * (5 * 36)))))) (by norm_num) (by norm_num), e6]
  rw [show (1804142340 : ℕ) = 31 * (19 * (17 * (13 * (11 * (7 * (5 * 36)))))) by norm_num]
  exact e7

/-- 1202761558 is a term of A230032. -/
theorem inSeq_witness : InSeq 1202761558 := by
  unfold InSeq
  rw [sigma_n, totient_n, sigma_totient_n, totient_sigma_n]
  norm_num

theorem proof : ¬ Claim := by
  intro h
  have h6 := h 1202761558 (by norm_num) inSeq_witness
  omega

end MathsFactory.OeisA230032
