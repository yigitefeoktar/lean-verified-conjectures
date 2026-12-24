import Mathlib

/-!
OEIS A394343, https://oeis.org/A394343

"Numbers k >= 2 not expressible as (x*y + gcd(x-1,y-1) + 1)/2 with x, y >= 3."

"Empirically every term k > 5 also satisfies k == 2 (mod 6) (checked to 10000)."

The sequence starts at index 1. Here k is the term itself. Multiplying the
equation by two keeps the division exact, as in the source's PARI test.
-/

namespace MathsFactory.OeisA394343

def IsTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ ¬ ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    2 * k = x * y + Nat.gcd (x - 1) (y - 1) + 1

def Claim : Prop := ∀ k : ℕ, 5 < k → IsTerm k → k % 6 = 2

-- The first four terms are 2, 3, 4, 5.
example (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 5) : IsTerm k := by
  refine ⟨lo, ?_⟩
  rintro ⟨x, y, hx, hy, h⟩
  have hxy := Nat.mul_le_mul hx hy
  have hg : 0 < Nat.gcd (x - 1) (y - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  omega

example : ¬ IsTerm 6 := fun h => h.2 ⟨3, 3, by decide, by decide, by decide⟩
example : ¬ IsTerm 7 := fun h => h.2 ⟨4, 3, by decide, by decide, by decide⟩

example : IsTerm 8 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, y, hx, hy, h⟩
  have bx : x ≤ 5 := by have := Nat.mul_le_mul_left x hy; omega
  have by' : y ≤ 5 := by have := Nat.mul_le_mul_right y hx; omega
  interval_cases x <;> interval_cases y <;> exact absurd h (by decide)

example : ¬ IsTerm 10 := fun h => h.2 ⟨4, 4, by decide, by decide, by decide⟩

end MathsFactory.OeisA394343
