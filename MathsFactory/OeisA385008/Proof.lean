import MathsFactory.OeisA385008.Statement

/-!
Answer to the question in A385008: yes. The term k = 5786392931193875 is congruent to 5
modulo 6.

The pair m = 5480828320492525 = 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 103 * 1319 and
k = 5786392931193875 = 5^3 * 7 * 11 * 13 * 19 * 31 * 37 * 43 * 61 * 809 is an amicable pair
coprime to 6 (from the list of amicable pairs in the OEIS b-file of A002046, index 155673):
sigma(m) = sigma(k) = m + k = 11267221251686400. So
sigma(m)^2 + sigma(k)^2 = 2 * (m + k)^2 with 0 < m < k, and k is a term of A385008.
Checked by experiments/oeis-A385008/claude/probe.py.
-/

namespace MathsFactory.OeisA385008

open ArithmeticFunction

/-- `sigma(p * n) = (p + 1) * sigma(n)` for a prime `p` not dividing `n`. -/
theorem sigma_prime_mul {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    sigma 1 (p * n) = (p + 1) * sigma 1 n := by
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hp' : sigma 1 p = p + 1 := by
    have h := sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  rw [hp']

/-- sigma(k) for k = 5^3 * 7 * 11 * 13 * 19 * 31 * 37 * 43 * 61 * 809. -/
theorem sigma_k : sigma 1 5786392931193875 = 11267221251686400 := by
  have e0 : sigma 1 125 = 156 := by decide +kernel
  have e1 : sigma 1 (7 * 125) = 1248 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e0]
  have e2 : sigma 1 (11 * (7 * 125)) = 14976 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e1]
  have e3 : sigma 1 (13 * (11 * (7 * 125))) = 209664 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e2]
  have e4 : sigma 1 (19 * (13 * (11 * (7 * 125)))) = 4193280 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e3]
  have e5 : sigma 1 (31 * (19 * (13 * (11 * (7 * 125))))) = 134184960 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e4]
  have e6 : sigma 1 (37 * (31 * (19 * (13 * (11 * (7 * 125)))))) = 5099028480 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e5]
  have e7 : sigma 1 (43 * (37 * (31 * (19 * (13 * (11 * (7 * 125))))))) = 224357253120 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e6]
  have e8 : sigma 1 (61 * (43 * (37 * (31 * (19 * (13 * (11 * (7 * 125)))))))) =
      13910149693440 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e7]
  have e9 : sigma 1 (809 * (61 * (43 * (37 * (31 * (19 * (13 * (11 * (7 * 125))))))))) =
      11267221251686400 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e8]
  rw [show (5786392931193875 : ℕ) =
    809 * (61 * (43 * (37 * (31 * (19 * (13 * (11 * (7 * 125)))))))) by norm_num]
  exact e9

/-- sigma(m) for m = 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 103 * 1319. -/
theorem sigma_m : sigma 1 5480828320492525 = 11267221251686400 := by
  have e0 : sigma 1 1225 = 1767 := by decide +kernel
  have e1 : sigma 1 (11 * 1225) = 21204 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e0]
  have e2 : sigma 1 (13 * (11 * 1225)) = 296856 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e1]
  have e3 : sigma 1 (17 * (13 * (11 * 1225))) = 5343408 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e2]
  have e4 : sigma 1 (19 * (17 * (13 * (11 * 1225)))) = 106868160 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e3]
  have e5 : sigma 1 (23 * (19 * (17 * (13 * (11 * 1225))))) = 2564835840 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e4]
  have e6 : sigma 1 (31 * (23 * (19 * (17 * (13 * (11 * 1225)))))) = 82074746880 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e5]
  have e7 : sigma 1 (103 * (31 * (23 * (19 * (17 * (13 * (11 * 1225))))))) =
      8535773675520 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e6]
  have e8 : sigma 1 (1319 * (103 * (31 * (23 * (19 * (17 * (13 * (11 * 1225)))))))) =
      11267221251686400 := by
    rw [sigma_prime_mul (by norm_num) (by norm_num), e7]
  rw [show (5480828320492525 : ℕ) =
    1319 * (103 * (31 * (23 * (19 * (17 * (13 * (11 * 1225))))))) by norm_num]
  exact e8

/-- 5786392931193875 is a term of A385008, with m = 5480828320492525. -/
theorem inSeq_witness : InSeq 5786392931193875 := by
  refine ⟨5480828320492525, by norm_num, by norm_num, ?_⟩
  rw [sigma_m, sigma_k]
  norm_num

theorem proof : ¬ Claim := by
  intro h
  have h6 := h 5786392931193875 inSeq_witness
  omega

end MathsFactory.OeisA385008
