import MathsFactory.OeisA376082.Statement

/-!
Proof of the A376082 claim: the Leonardo numbers modulo `2k` and the Fibonacci numbers modulo
`k` have exactly the same periods, so they have the same least period.

The key identity is `leonardo n + 1 = 2 * fib (n + 1)`. So `leonardo (i + p) ≡ leonardo i`
(mod `2k`) iff `2 * fib (i + 1 + p) ≡ 2 * fib (i + 1)` (mod `2k`) iff
`fib (i + 1 + p) ≡ fib (i + 1)` (mod `k`). This covers every Fibonacci index `j ≥ 1`; the index
`j = 0` follows from `fib p = fib (p + 2) - fib (p + 1) ≡ fib 2 - fib 1 = 0`.
-/

namespace MathsFactory.OeisA376082

/-- `L(n) = 2 F(n+1) - 1`, written without subtraction. -/
theorem leonardo_add_one : ∀ n, leonardo n + 1 = 2 * Nat.fib (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h1 := leonardo_add_one (n + 1)
    have h0 := leonardo_add_one n
    have hf : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
    rw [leonardo, hf]
    omega

/-- One index at a time: a shift by `p` preserves the Leonardo number at `i` modulo `2k` iff
it preserves the Fibonacci number at `i + 1` modulo `k`. -/
theorem leonardo_shift_iff (k p i : ℕ) :
    leonardo (i + p) % (2 * k) = leonardo i % (2 * k) ↔
      Nat.fib (i + 1 + p) % k = Nat.fib (i + 1) % k := by
  have e1 := leonardo_add_one (i + p)
  have e2 := leonardo_add_one i
  rw [show i + p + 1 = i + 1 + p by omega] at e1
  constructor
  · intro h
    have h' : leonardo (i + p) + 1 ≡ leonardo i + 1 [MOD 2 * k] := Nat.ModEq.add_right 1 h
    rw [e1, e2] at h'
    exact Nat.ModEq.mul_left_cancel' (by norm_num) h'
  · intro h
    have h' : 2 * Nat.fib (i + 1 + p) ≡ 2 * Nat.fib (i + 1) [MOD 2 * k] :=
      Nat.ModEq.mul_left' 2 h
    rw [← e1, ← e2] at h'
    exact Nat.ModEq.add_right_cancel' 1 h'

/-- The Leonardo numbers modulo `2k` and the Fibonacci numbers modulo `k` have the same
periods. -/
theorem isPeriodMod_leonardo_two_mul_iff (k p : ℕ) :
    IsPeriodMod leonardo (2 * k) p ↔ IsPeriodMod Nat.fib k p := by
  constructor
  · rintro ⟨hp, h⟩
    have hF : ∀ i, Nat.fib (i + 1 + p) ≡ Nat.fib (i + 1) [MOD k] :=
      fun i => (leonardo_shift_iff k p i).1 (h i)
    refine ⟨hp, fun j => ?_⟩
    cases j with
    | succ j => exact hF j
    | zero =>
      have h1 : Nat.fib (p + 1) ≡ Nat.fib 1 [MOD k] := by
        simpa [Nat.add_comm] using hF 0
      have h2 : Nat.fib p + Nat.fib (p + 1) ≡ Nat.fib 2 [MOD k] := by
        have := hF 1
        rwa [show 1 + 1 + p = p + 2 by omega, Nat.fib_add_two] at this
      have h3 : Nat.fib p + Nat.fib (p + 1) ≡ 0 + Nat.fib (p + 1) [MOD k] := by
        rw [Nat.zero_add]
        exact h2.trans (by rw [Nat.fib_two, ← Nat.fib_one]; exact h1.symm)
      have h4 : Nat.fib p ≡ 0 [MOD k] := Nat.ModEq.add_right_cancel' _ h3
      rw [Nat.zero_add, Nat.fib_zero]
      exact h4
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i => (leonardo_shift_iff k p i).2 (h (i + 1))⟩

theorem proof : Claim := by
  intro k _
  unfold a pisano periodMod
  congr 1
  ext p
  exact isPeriodMod_leonardo_two_mul_iff k p

end MathsFactory.OeisA376082
