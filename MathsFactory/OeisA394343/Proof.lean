import MathsFactory.OeisA394343.OpenaiModThree

namespace MathsFactory.OeisA394343

theorem proof : Claim := by
  intro k hk ht
  have h3 := term_mod_three k hk ht
  by_contra hn
  -- Of the two residues 2 and 5 modulo 6, only 5 remains.
  have h6 : k % 6 = 5 := by omega
  -- For k = 6t + 5 with t ≥ 1, use legs 4 and 3t + 2.
  apply ht.2
  refine ⟨4, 3 * (k / 6) + 2, by decide, by omega, ?_⟩
  have hr : (3 * (k / 6) + 2 - 1) % 3 = 1 := by omega
  rw [show 4 - 1 = 3 by decide, Nat.gcd_rec, hr, show Nat.gcd 1 3 = 1 by decide]
  omega

end MathsFactory.OeisA394343
