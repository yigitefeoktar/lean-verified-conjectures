import MathsFactory.OeisA303548.Statement

/-!
Proof of Sigrist's formula in A303548: `a(2n) = 2 a(n)`.

Idea: in fact `d h (2n) = 2 d h n` for every `h`.
* `≤`: if `m` has weight at most `h`, so does `2m`, and `|2n - 2m| = 2|n - m|`.
* `≥`: take `m` nearest to `2n` with weight at most `h`. If `m = 2j` is even, `j` has the same
  weight and `|2n - m| = 2|n - j|`. If `m = 2j + 1` is odd and `m < 2n`, then `j + 1 ≤ n`,
  `wt(j + 1) ≤ wt(j) + 1 = wt(m)`, and `|2n - m| = 2(n - (j + 1)) + 1`. If `m > 2n`, then
  `j ≥ n`, `wt(j) = wt(m) - 1`, and `|2n - m| = 2(j - n) + 1`. In every case
  `|2n - m| ≥ 2 d h n`.
Then sum over `h`: the terms of `a(2n)` with `n < h ≤ 2n` are `2 d h n = 0`.
-/

namespace MathsFactory.OeisA303548

theorem A000120_two_mul (m : ℕ) : A000120 (2 * m) = A000120 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · unfold A000120
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * m % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    rw [h1, h2, List.sum_cons, Nat.zero_add]

theorem A000120_two_mul_add_one (m : ℕ) : A000120 (2 * m + 1) = A000120 m + 1 := by
  unfold A000120
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.sum_cons]
  omega

theorem A000120_succ_le (m : ℕ) : A000120 (m + 1) ≤ A000120 m + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [A000120_two_mul_add_one, A000120_two_mul]
    · have e : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      rw [e, A000120_two_mul, A000120_two_mul_add_one]
      have := ih j (by omega)
      omega

theorem d_mem (h n : ℕ) : ∃ m, A000120 m ≤ h ∧ Nat.dist n m = d h n := by
  have hne : (Nat.dist n '' {m | A000120 m ≤ h}).Nonempty :=
    ⟨Nat.dist n 0, 0, by simp [A000120], rfl⟩
  obtain ⟨m, hm, he⟩ := Nat.sInf_mem hne
  exact ⟨m, hm, he⟩

theorem d_le {h m : ℕ} (n : ℕ) (hm : A000120 m ≤ h) : d h n ≤ Nat.dist n m :=
  Nat.sInf_le ⟨m, hm, rfl⟩

theorem d_two_mul (h n : ℕ) : d h (2 * n) = 2 * d h n := by
  apply le_antisymm
  · obtain ⟨m, hm, he⟩ := d_mem h n
    have h1 := d_le (2 * n) (show A000120 (2 * m) ≤ h by rw [A000120_two_mul]; exact hm)
    have h2 : Nat.dist (2 * n) (2 * m) = 2 * Nat.dist n m := by unfold Nat.dist; omega
    omega
  · obtain ⟨m, hm, he⟩ := d_mem h (2 * n)
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [A000120_two_mul] at hm
      have h1 := d_le n hm
      unfold Nat.dist at he h1
      omega
    · rw [A000120_two_mul_add_one] at hm
      rcases Nat.lt_or_ge (2 * j + 1) (2 * n) with hlt | hge
      · have h1 := d_le n (show A000120 (j + 1) ≤ h by have := A000120_succ_le j; omega)
        unfold Nat.dist at he h1
        omega
      · have h1 := d_le n (show A000120 j ≤ h by omega)
        unfold Nat.dist at he h1
        omega

theorem proof : Claim := by
  intro n _
  unfold a
  simp_rw [d_two_mul]
  rw [← Finset.mul_sum]
  congr 1
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi hni
    simp only [Finset.mem_Icc] at hi hni
    apply d_eq_zero_of_le
    have := Nat.digit_sum_le 2 n
    unfold A000120
    omega

end MathsFactory.OeisA303548
