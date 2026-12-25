import MathsFactory.OeisA386623.Statement

/-!
Answer to the question in A386623: yes. The witness k = 8025266717 = 13 * 383 * 827 * 1949
satisfies 8025266717 - (13^3 + 383^3 + 827^3 + 1949^3) = 8025266717 - 8025266716 = 1.
It was found by the search in experiments/oeis-A386623/claude/search.py.
The factorization is computed by Mathlib's `Nat.primeFactorsList_ofNat` simproc, which checks
the primality of each factor with `norm_num`.
-/

namespace MathsFactory.OeisA386623

theorem primeFactorsList_witness :
    (8025266717 : ℕ).primeFactorsList = [13, 383, 827, 1949] := by
  simp [Nat.primeFactorsList_ofNat]

theorem A224787_witness : A224787 8025266717 = 8025266716 := by
  rw [A224787, primeFactorsList_witness]
  norm_num

theorem proof : Claim :=
  ⟨8025266717, by norm_num, by norm_num, by norm_num, by
    rw [A224787_witness]; norm_num⟩

end MathsFactory.OeisA386623
