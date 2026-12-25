import Mathlib
import MathsFactory.OeisA372313.Statement

/-!
Proof of Ali Sada's conjecture in OEIS A372313: if `A(n,1) ≡ 33 (mod 100)`, then every term of
row `n` is `≡ 33 (mod 100)`.

Write `c = A(n,1) = 2n - 1`. If `A(n,k) ≡ 33` and `c ≡ 33 (mod 100)`, then
`s = A(n,k) + c ≡ 66 (mod 100)`, so `s ≡ 2 (mod 4)` (as `4 ∣ 100`). Its 2-adic valuation is 1,
so `A(n,k+1) = A372289(s) = 2s + (4 - 1)/3 = 2s + 1 ≡ 133 ≡ 33 (mod 100)`. Induction on `k`.
-/

namespace MathsFactory.OeisA372313

/-- A number `≡ 2 (mod 4)` has 2-adic valuation exactly 1. -/
theorem padicValNat_two_of_mod_four {s : ℕ} (hs : s % 4 = 2) : padicValNat 2 s = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
  have ht0 : t ≠ 0 := by omega
  have ht : ¬ 2 ∣ t := by omega
  rw [Nat.padicValNat_def, multiplicity_base_mul (by norm_num) ht0]
  simp [Nat.multiplicity_eq_zero_iff, ht]

/-- On numbers `≡ 2 (mod 4)`, A372289 doubles and adds 1. -/
theorem a372289_of_mod_four {s : ℕ} (hs : s % 4 = 2) : a372289 s = 2 * s + 1 := by
  rw [a372289, padicValNat_two_of_mod_four hs]
  omega

/-- The row statement with `A(n,1) = 2n - 1` written out. -/
theorem row_mod (n : ℕ) (h1 : (2 * n - 1) % 100 = 33) :
    ∀ k : ℕ, 1 ≤ k → A n k % 100 = 33 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact h1
    · have ih' : A n (k + 1) % 100 = 33 := ih (by omega)
      show a372289 (A n (k + 1) + (2 * n - 1)) % 100 = 33
      rw [a372289_of_mod_four (by omega)]
      omega

theorem proof : Claim := by
  intro n _ h1 k hk
  have h1' : (2 * n - 1) % 100 = 33 := h1
  exact row_mod n h1' k hk

end MathsFactory.OeisA372313
