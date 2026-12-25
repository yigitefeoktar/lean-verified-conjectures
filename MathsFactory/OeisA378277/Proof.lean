import MathsFactory.OeisA378277.Statement

/-!
Proof of the A378277 conjecture.

Idea. Write `F = Nat.fib`. The first `n - 1` entries of row `n` do not depend on `n`, and
their alternating sum has the closed form
`Sum_{k=1..m} (-1)^(k+1) / (F(k) F(k+2)) = F(m)^2 / (F(m+1) F(m+2))`
(induction on `m`, using Cassini's identity). Adding the last entry of row `m + 1` gives
`(F(m)^2 + (-1)^m) / (F(m+1) F(m+2))`, and Cassini's identity once more turns this into
`F(m-1) / F(m+2)` (with `F(-1) = 1` when `m = 0`).
-/

namespace MathsFactory.OeisA378277

open Finset

/-- `F(m+2) = F(m) + F(m+1)`, cast to `ℚ`. -/
theorem fib_add_two_q (m : ℕ) :
    (Nat.fib (m + 2) : ℚ) = Nat.fib m + Nat.fib (m + 1) := by
  exact_mod_cast Nat.fib_add_two

/-- Fibonacci numbers with positive index are positive. -/
theorem fib_pos_q {m : ℕ} (hm : 0 < m) : (0 : ℚ) < Nat.fib m := by
  exact_mod_cast Nat.fib_pos.mpr hm

/-- Cassini's identity: `F(n+1)^2 - F(n) F(n+2) = (-1)^n`. -/
theorem cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℚ) ^ 2 - Nat.fib n * Nat.fib (n + 2) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    show (Nat.fib (n + 2) : ℚ) ^ 2 - Nat.fib (n + 1) * Nat.fib (n + 3) = (-1) ^ (n + 1)
    have h3 : (Nat.fib (n + 3) : ℚ) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      fib_add_two_q (n + 1)
    rw [h3, pow_succ]
    rw [fib_add_two_q n] at ih ⊢
    linear_combination -ih

/-- The alternating sum of the entries `1 / (F(k) F(k+2))`, `1 ≤ k ≤ m`. -/
theorem sub_sum (m : ℕ) :
    ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k + 1) / ((Nat.fib k : ℚ) * Nat.fib (k + 2)) =
      (Nat.fib m : ℚ) ^ 2 / (Nat.fib (m + 1) * Nat.fib (m + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    show (Nat.fib m : ℚ) ^ 2 / (Nat.fib (m + 1) * Nat.fib (m + 2)) +
        (-1) ^ (m + 2) / (Nat.fib (m + 1) * Nat.fib (m + 3)) =
      (Nat.fib (m + 1) : ℚ) ^ 2 / (Nat.fib (m + 2) * Nat.fib (m + 3))
    have p1 := fib_pos_q (m := m + 1) (by omega)
    have p2 := fib_pos_q (m := m + 2) (by omega)
    have p3 := fib_pos_q (m := m + 3) (by omega)
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    have hs : (-1 : ℚ) ^ (m + 2) = (-1) ^ m := by ring
    rw [hs, ← cassini m]
    have h3 : (Nat.fib (m + 3) : ℚ) = Nat.fib (m + 1) + Nat.fib (m + 2) :=
      fib_add_two_q (m + 1)
    rw [h3, fib_add_two_q m]
    ring

/-- The alternating sum of row `m + 1`. -/
theorem alt_formula (m : ℕ) :
    altRowSum (m + 1) =
      ((Nat.fib m : ℚ) ^ 2 + (-1) ^ m) / (Nat.fib (m + 1) * Nat.fib (m + 2)) := by
  unfold altRowSum
  rw [sum_Icc_succ_top (by omega)]
  have hsub : ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k + 1) / (T (m + 1) k : ℚ) =
      ∑ k ∈ Icc 1 m, (-1 : ℚ) ^ (k + 1) / ((Nat.fib k : ℚ) * Nat.fib (k + 2)) := by
    apply sum_congr rfl
    intro k hk
    have hk' : k ≠ m + 1 := by
      rw [mem_Icc] at hk
      omega
    simp [T, hk']
  rw [hsub, sub_sum]
  have hT : (T (m + 1) (m + 1) : ℚ) = Nat.fib (m + 1) * Nat.fib (m + 2) := by
    simp [T]
  rw [hT]
  have hs : (-1 : ℚ) ^ (m + 1 + 1) = (-1) ^ m := by ring
  rw [hs, add_div]

/-- The conjecture of A378277 holds. -/
theorem proof : Claim := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [alt_formula]
  rcases m with _ | j
  · norm_num [fibExt]
  · have he : (((j + 1 + 1 : ℕ) : ℤ) - 2) = (j : ℤ) := by push_cast; ring
    have hf : fibExt (j : ℤ) = Nat.fib j := by
      have hj : (j : ℤ) ≠ -1 := by omega
      simp [fibExt, hj]
    rw [he, hf]
    show ((Nat.fib (j + 1) : ℚ) ^ 2 + (-1) ^ (j + 1)) /
        (Nat.fib (j + 2) * Nat.fib (j + 3)) = Nat.fib j / Nat.fib (j + 3)
    have p2 := fib_pos_q (m := j + 2) (by omega)
    have p3 := fib_pos_q (m := j + 3) (by omega)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Nat.fib (j + 3) : ℚ) * cassini j

end MathsFactory.OeisA378277
