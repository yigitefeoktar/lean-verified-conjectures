import MathsFactory.OeisA386776.Statement

/-!
Proof that no composite `n` has `a(n) = 2`.

Let `n` be composite, `q` its smallest prime factor and `d = n / q`, so `n = q * d` and
`1 < d < n`. Then `d` is a divisor with `d ^ d ≡ d ^ n (mod n)`:

* If `q ∣ d`, then `n = q * d ∣ d * d = d ^ 2`, and `d ^ 2` divides both `d ^ d` and `d ^ n`
  (as `2 ≤ d ≤ n`), so both are `0 mod n`.
* If `q ∤ d`, then `q` and `d` are coprime. Fermat gives `d ^ (q - 1) ≡ 1 (mod q)`, hence
  `d ^ n = d ^ d * (d ^ (q - 1)) ^ d ≡ d ^ d (mod q)`; and `d ^ n ≡ 0 ≡ d ^ d (mod d)`. By the
  Chinese remainder theorem the congruence holds modulo `q * d = n`.

So `1`, `d` and `n` are three different divisors with the property, and `a(n) ≥ 3`.
-/

namespace MathsFactory.OeisA386776

/-- The key step: if `q` is prime and `1 < d`, then `d ^ d ≡ d ^ (q * d) (mod q * d)`. -/
lemma key (q d : ℕ) (hq : q.Prime) (hd : 1 < d) : d ^ d ≡ d ^ (q * d) [MOD q * d] := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  by_cases hqd : q ∣ d
  · -- both sides are divisible by `q * d`
    have h1 : q * d ∣ d ^ 2 := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_right hqd d
    have h2 : d ^ 2 ∣ d ^ d := pow_dvd_pow d hd
    have h3 : d ^ 2 ∣ d ^ (q * d) := pow_dvd_pow d (by nlinarith)
    have e1 : d ^ d ≡ 0 [MOD q * d] := Nat.modEq_zero_iff_dvd.2 (h1.trans h2)
    have e2 : d ^ (q * d) ≡ 0 [MOD q * d] := Nat.modEq_zero_iff_dvd.2 (h1.trans h3)
    exact e1.trans e2.symm
  · have hcop : q.Coprime d := (Nat.Prime.coprime_iff_not_dvd hq).2 hqd
    -- modulo `q`: Fermat's little theorem
    have hferm : d ^ (q - 1) ≡ 1 [MOD q] := by
      have := Nat.ModEq.pow_totient hcop.symm
      rwa [Nat.totient_prime hq] at this
    have hexp : q * d = d + (q - 1) * d := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hmodq : d ^ d ≡ d ^ (q * d) [MOD q] := by
      rw [hexp, pow_add, pow_mul]
      have h := (hferm.pow d).mul_left (d ^ d)
      rw [one_pow, mul_one] at h
      exact h.symm
    -- modulo `d`: both sides are `0`
    have hmodd : d ^ d ≡ d ^ (q * d) [MOD d] := by
      have e1 : d ^ d ≡ 0 [MOD d] :=
        Nat.modEq_zero_iff_dvd.2 (dvd_pow_self d (by omega))
      have e2 : d ^ (q * d) ≡ 0 [MOD d] :=
        Nat.modEq_zero_iff_dvd.2 (dvd_pow_self d (by nlinarith))
      exact e1.trans e2.symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hmodq, hmodd⟩

theorem proof : Claim := by
  rintro ⟨n, hn1, hnp, ha⟩
  have hn0 : n ≠ 0 := by omega
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q < n := (Nat.not_prime_iff_minFac_lt hn1).1 hnp
  set d := n / q with hddef
  have hqd : q * d = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hq2 : 2 ≤ q := hq.two_le
  have hd1 : 1 < d := by
    by_contra h
    push Not at h
    interval_cases hd : d
    · omega
    · omega
  have hdn : d < n := by nlinarith
  have hmem : ∀ x, x ∈ (Nat.divisors n).filter (fun d => d ^ d ≡ d ^ n [MOD n]) ↔
      x ∣ n ∧ x ^ x ≡ x ^ n [MOD n] := by
    intro x
    simp [Nat.mem_divisors, hn0]
  have hgt : 2 < a n := by
    unfold a
    rw [Finset.two_lt_card]
    refine ⟨1, (hmem 1).2 ⟨one_dvd n, by simp [Nat.ModEq]⟩,
      d, (hmem d).2 ⟨⟨q, by rw [← hqd, mul_comm]⟩, ?_⟩,
      n, (hmem n).2 ⟨dvd_rfl, Nat.ModEq.refl _⟩, by omega, by omega, by omega⟩
    have := key q d hq hd1
    rwa [hqd] at this
  omega

end MathsFactory.OeisA386776
