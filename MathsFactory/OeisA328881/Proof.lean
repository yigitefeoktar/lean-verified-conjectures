import Mathlib
import MathsFactory.OeisA328881.Statement

/-!
Proof of Alcover's observation in OEIS A328881: an odd term `a(n)` is never a multiple of 5.

From the recurrence, `a(n+6) = a(n) + 7*2^n`, hence `a(n+12) = a(n) + 455*2^n`. For `n >= 1` the
difference `455*2^n` is a multiple of 10, so `a(n) mod 10` repeats with period 12 from `n = 1`
on. None of `a(0), ..., a(12)` is `5 (mod 10)`, so no term is; and an odd multiple of 5 is
exactly a number that is `5 (mod 10)`.
-/

namespace MathsFactory.OeisA328881

theorem a_add_three (n : ℕ) : a (n + 3) = 2 ^ n - a n := rfl

theorem a_add_six (n : ℕ) : a (n + 6) = a n + 7 * 2 ^ n := by
  rw [show n + 6 = (n + 3) + 3 from rfl, a_add_three, a_add_three]
  ring

theorem a_add_twelve (n : ℕ) : a (n + 12) = a n + 455 * 2 ^ n := by
  rw [show n + 12 = (n + 6) + 6 from rfl, a_add_six, a_add_six]
  ring

/-- No term is `5` modulo `10`. -/
theorem a_mod_ten_ne_five (n : ℕ) : a n % 10 ≠ 5 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 13 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = (m + 1) + 12 := ⟨n - 13, by omega⟩
      have hm := ih (m + 1) (by omega)
      rw [a_add_twelve, pow_succ]
      have : (455 : ℤ) * (2 ^ m * 2) = 10 * (91 * 2 ^ m) := by ring
      rw [this]
      omega

theorem proof : Claim := by
  intro n hodd hfive
  obtain ⟨k, hk⟩ := hodd
  have := a_mod_ten_ne_five n
  omega

end MathsFactory.OeisA328881
