import MathsFactory.OeisA401105.Statement

/-!
Answer to question 1 of A401105: no. The odd prime p = 509203 appears in no pair.

If 509203 appeared in a representation 2^n = p*2^k + q*2^k, then p + q = 2^j with j = n - k, so
the other prime would be 2^j - 509203. But 2^j - 509203 is never prime once it is positive:
each of the primes 3, 5, 7, 13, 17, 241 divides 2^24 - 1 = 16777215, so 2^j modulo each of
them depends only on j mod 24, and for every residue r mod 24 the prime `cov r` below divides
2^r - 509203 (this is the classical covering set of the Riesel number 509203). As
2^j - 509203 >= 2^19 - 509203 = 15085 > 241, it is a proper multiple, hence composite.
Found and checked by experiments/oeis-A401105/claude/probe.py.
-/

namespace MathsFactory.OeisA401105

/-- The covering prime for the residue `r = j % 24`. -/
def cov (r : ℕ) : ℕ :=
  if r % 2 = 0 then 3 else if r % 4 = 3 then 5 else if r = 1 ∨ r = 13 then 7
  else if r = 5 ∨ r = 17 then 13 else if r = 9 then 17 else 241

theorem cov_spec : ∀ r < 24, cov r ∣ 16777215 ∧ 1 < cov r ∧ cov r ≤ 241 ∧
    2 ^ r % cov r = 509203 % cov r := by
  decide +kernel

theorem two_pow_mod (j : ℕ) : 2 ^ j % 16777215 = 2 ^ (j % 24) % 16777215 := by
  conv_lhs => rw [← Nat.div_add_mod j 24, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem not_prime_sub (j : ℕ) (hj : 509203 < 2 ^ j) : ¬ (2 ^ j - 509203).Prime := by
  intro hp
  have h19 : 19 ≤ j := by
    by_contra h
    have : 2 ^ j ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have hbig : 2 ^ 19 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h19
  obtain ⟨hdvd, h1, h241, hmod⟩ := cov_spec (j % 24) (Nat.mod_lt _ (by norm_num))
  have key : 2 ^ j % cov (j % 24) = 509203 % cov (j % 24) := by
    rw [← Nat.mod_mod_of_dvd (2 ^ j) hdvd, two_pow_mod, Nat.mod_mod_of_dvd _ hdvd, hmod]
  have hs : cov (j % 24) ∣ 2 ^ j - 509203 := (Nat.modEq_iff_dvd' hj.le).mp key.symm
  rcases hp.eq_one_or_self_of_dvd _ hs with h | h
  · omega
  · norm_num at hbig
    omega

theorem proof : ¬ Claim := by
  intro h
  obtain ⟨n, x, hx, hpx⟩ := h 509203 (by norm_num) (by norm_num)
  rw [pairs, Finset.mem_filter] at hx
  obtain ⟨-, hlt, hp1, hp2, -, -, hk, heq⟩ := hx
  have hkn : x.2 ≤ n := by omega
  have hsum : x.1.1 + x.1.2 = 2 ^ (n - x.2) := by
    have h2 : 2 ^ n = 2 ^ (n - x.2) * 2 ^ x.2 := by rw [← pow_add, Nat.sub_add_cancel hkn]
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ x.2)
    rw [add_mul, ← heq, h2]
  have hq1 := hp1.two_le
  have hq2 := hp2.two_le
  rcases hpx with h | h
  · apply not_prime_sub (n - x.2) (by omega)
    rw [show 2 ^ (n - x.2) - 509203 = x.1.2 by omega]
    exact hp2
  · apply not_prime_sub (n - x.2) (by omega)
    rw [show 2 ^ (n - x.2) - 509203 = x.1.1 by omega]
    exact hp1

end MathsFactory.OeisA401105
