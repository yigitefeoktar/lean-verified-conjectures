import MathsFactory.OeisA384488.Statement

/-!
Proof that every odd term of A384488 is in A000466.

If `k` is odd and `d ∣ k`, then `d` and `e = k / d` are both odd. A prime `d - e` is either 2 or
odd. It cannot be odd: if `d ≥ e` then `d - e` is even, and if `d < e` then `d - e = 0`. So
`d = e + 2`, and writing the odd number `e` as `2j + 1` gives
`k = (2j + 1)(2j + 3) = 4 (j + 1)^2 - 1`.
-/

namespace MathsFactory.OeisA384488

theorem proof : Claim := by
  rintro k ⟨d, hd, hp⟩ hodd
  obtain ⟨hdk, -⟩ := Nat.mem_divisors.mp hd
  have hk : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
  rw [hk] at hodd
  obtain ⟨hdo, heo⟩ := Nat.odd_mul.mp hodd
  obtain ⟨a, ha⟩ := hdo
  obtain ⟨j, hj⟩ := heo
  rcases hp.eq_two_or_odd' with h2 | ho
  · refine ⟨j + 1, ?_⟩
    have hd2 : d = 2 * j + 3 := by omega
    rw [hk, hj, hd2]
    push_cast
    ring
  · exfalso
    obtain ⟨c, hc⟩ := ho
    omega

end MathsFactory.OeisA384488
