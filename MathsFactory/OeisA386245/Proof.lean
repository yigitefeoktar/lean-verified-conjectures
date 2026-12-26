import MathsFactory.OeisA386245.Statement

/-!
Answer to the question in A386245 / A386246: no, the sequences are not disjoint.

k = 231868617012300315928939920850 = 2 * 5^2 * 173 * p with p = 26805620463849747506235829
prime, so sopfr(k) = 2 + 5 + 5 + 173 + p = p + 185 = 26805620463849747506236014 and
* k - sopfr(k) = 231841811391836466181433684836 = 481499544539594^2,
* k + sopfr(k) = 231895422632764165676446156864 = 481555212444808^2.
Found by experiments/oeis-A386245/claude/probe.py: for k = p * m with p prime, p ∤ m, the two
conditions are a Pell-type equation in (a, b) with unit (m, 1); here m = 8650 = 2 * 5^2 * 173.
-/

namespace MathsFactory.OeisA386245

/-- The 26-digit prime factor (Lucas certificate found by Mathlib's `primality` tactic;
p - 1 = 2^2 * 3 * 29 * 73 * 79 * 197 * 8167 * 17299 * 479895733). -/
theorem p_prime : Nat.Prime 26805620463849747506235829 := by primality

theorem sopfr_k : sopfr 231868617012300315928939920850 = 26805620463849747506236014 := by
  have hl : [2, 5, 5, 173, 26805620463849747506235829].prod =
      231868617012300315928939920850 := by norm_num
  have hp : ∀ q ∈ [2, 5, 5, 173, 26805620463849747506235829], q.Prime := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_prime
  unfold sopfr
  rw [← (Nat.primeFactorsList_unique hl hp).sum_eq]
  norm_num

theorem k_not_prime : ¬ Nat.Prime 231868617012300315928939920850 := by
  intro h
  have h2 : (2 : ℕ) ∣ 231868617012300315928939920850 := by norm_num
  rcases (Nat.dvd_prime h).1 h2 with h2' | h2'
  · norm_num at h2'
  · norm_num at h2'

theorem in245 : InA386245 231868617012300315928939920850 := by
  refine ⟨by norm_num, k_not_prime, 481499544539594, ?_⟩
  rw [sopfr_k]

theorem in246 : InA386246 231868617012300315928939920850 := by
  refine ⟨by norm_num, k_not_prime, 481555212444808, ?_⟩
  rw [sopfr_k]

theorem proof : ¬ Claim := fun h => h _ in245 in246

end MathsFactory.OeisA386245
