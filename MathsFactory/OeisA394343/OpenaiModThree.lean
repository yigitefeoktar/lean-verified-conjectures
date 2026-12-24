import MathsFactory.OeisA394343.Statement

namespace MathsFactory.OeisA394343

/-- With first leg 3, the second legs 2t - 1 and 2t give sizes 3t and 3t + 1. -/
theorem term_mod_three (k : ℕ) (hk : 5 < k) (ht : IsTerm k) : k % 3 = 2 := by
  by_contra hn
  apply ht.2
  have cases : k % 3 = 0 ∨ k % 3 = 1 := by omega
  rcases cases with h | h
  · refine ⟨3, 2 * (k / 3) - 1, by decide, by omega, ?_⟩
    have hr : (2 * (k / 3) - 1 - 1) % 2 = 0 := by omega
    rw [show 3 - 1 = 2 by decide, Nat.gcd_rec, hr, show Nat.gcd 0 2 = 2 by decide]
    omega
  · refine ⟨3, 2 * (k / 3), by decide, by omega, ?_⟩
    have hr : (2 * (k / 3) - 1) % 2 = 1 := by omega
    rw [show 3 - 1 = 2 by decide, Nat.gcd_rec, hr, show Nat.gcd 1 2 = 1 by decide]
    omega

end MathsFactory.OeisA394343
