import MathsFactory.OeisA372438.Statement

/-!
Proof that the answer to the question in OEIS A372438 is "no": no squarefree term exceeds 6.

Let `n > 0` be squarefree with least binary index `k` equal to its greatest prime index.
* Since `4 ∤ n`, either bit 0 of `n` is set (`n` odd) or bit 1 is (`n ≡ 2 mod 4`), so the
  least binary index `k` is at most `2`.
* Every prime `p ∣ n` has prime index `π(p) ≤ k ≤ 2`; since `π(5) = 3` and `π` is monotone,
  `p ≤ 4`, and `4` is not prime. So the prime factors of `n` lie in `{2, 3}`.
* A squarefree `n` is the product of its prime factors, so `n ∣ 2 * 3 = 6` and `n ≤ 6`.
-/

namespace MathsFactory.OeisA372438

/-- The least binary index of a positive squarefree number is at most `2`. -/
lemma exists_binaryIndex_le_two {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) :
    ∃ b ∈ binaryIndices n, b ≤ 2 := by
  have h4 : ¬ 4 ∣ n := fun h => by
    have := Nat.isUnit_iff.1 (hsq 2 (by simpa using h))
    omega
  by_cases h0 : n % 2 = 1
  · refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num, ?_⟩, by norm_num⟩
    simp [Nat.testBit_zero, h0]
  · refine ⟨2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by norm_num, ?_⟩, le_rfl⟩
    show n.testBit 1 = true
    rw [Nat.testBit_succ, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega

theorem proof : Claim := by
  intro n hn hsq ⟨k, _, _, hmin, hmax⟩
  obtain ⟨b, hb, hb2⟩ := exists_binaryIndex_le_two hn hsq
  have hk2 : k ≤ 2 := (hmin b hb).trans hb2
  have hsub : n.primeFactors ⊆ {2, 3} := by
    intro p hp
    have hpk : Nat.primeCounting p ≤ k := hmax _ (Finset.mem_image_of_mem _ hp)
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp4 : p ≤ 4 := by
      by_contra h
      have h5 : Nat.primeCounting 5 ≤ Nat.primeCounting p :=
        Nat.monotone_primeCounting (by omega)
      have : Nat.primeCounting 5 = 3 := by decide
      omega
    have := hpp.two_le
    interval_cases p
    · simp
    · simp
    · exact absurd hpp (by norm_num)
  have hdvd : n ∣ 6 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (by decide)
  exact Nat.le_of_dvd (by norm_num) hdvd

end MathsFactory.OeisA372438
