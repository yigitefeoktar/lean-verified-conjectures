import MathsFactory.OeisA343752.Statement

/-!
Proof of Sigrist's formula in A343752: `a(n) = n` exactly at the triangular numbers.

Idea (with `m = T(k) = k(k+1)/2`): if `a(m) = m`, then for `0 ≤ j ≤ k` no reset happens at
`m + j`, and `2 * a(m + j) = (j + 1) * (2m + j)`. The reason: `a(m + j) + t = (j + 1)(m + j + 1)`
with `t = (j+1)(j+2)/2`, and `0 < t ≤ m < m + j + 1` when `j + 1 ≤ k`, so `m + j + 1` does not
divide `a(m + j)`. At `j = k`, `a(m + k) = k * (m + k + 1)`, so `T(k+1) = m + k + 1` resets.
-/

namespace MathsFactory.OeisA343752

/-- The recursion of `a` for `n ≥ 1`. -/
theorem a_succ {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) = if n + 1 ∣ a n then n + 1 else a n + (n + 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rfl

theorem two_mul_A000217 (k : ℕ) : 2 * A000217 k = k * (k + 1) := by
  unfold A000217
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

theorem A000217_succ (k : ℕ) : A000217 (k + 1) = A000217 k + (k + 1) := by
  have h1 := two_mul_A000217 k
  have h2 := two_mul_A000217 (k + 1)
  have h3 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  omega

theorem A000217_strictMono : StrictMono A000217 :=
  strictMono_nat_of_lt_succ fun k => by rw [A000217_succ]; omega

/-- Closed form after a fixed point: if `a m = m` with `2 * m = k * (k + 1)`, then
`2 * a (m + j) = (j + 1) * (2 * m + j)` for every `j ≤ k`. -/
theorem closed_form {m k : ℕ} (hm1 : 1 ≤ m) (hmk : 2 * m = k * (k + 1)) (ham : a m = m) :
    ∀ j, j ≤ k → 2 * a (m + j) = (j + 1) * (2 * m + j) := by
  intro j
  induction j with
  | zero => intro _; simp [ham]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (j + 1)
    have key : a (m + j) + t = (j + 1) * (m + j + 1) := by nlinarith
    have ht_pos : 0 < t := by nlinarith
    have hprod : (j + 1) * (j + 1 + 1) ≤ k * (k + 1) :=
      Nat.mul_le_mul hj (by omega)
    have ht_le : t ≤ m := by omega
    have hnd : ¬ (m + j + 1 ∣ a (m + j)) := by
      intro hd
      have h2 : m + j + 1 ∣ a (m + j) + t := ⟨j + 1, by rw [key]; ring⟩
      have h3 : m + j + 1 ∣ t := (Nat.dvd_add_right hd).mp h2
      have h4 := Nat.le_of_dvd ht_pos h3
      omega
    show 2 * a (m + j + 1) = (j + 1 + 1) * (2 * m + (j + 1))
    rw [a_succ (by omega : 1 ≤ m + j), ite_eq_right hnd]
    nlinarith

/-- `a(T(k)) = T(k)` for every `k ≥ 1`. -/
theorem a_A000217_succ (k : ℕ) : a (A000217 (k + 1)) = A000217 (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨m, hm⟩ : ∃ m, A000217 (k + 1) = m := ⟨_, rfl⟩
    have hmk : 2 * m = (k + 1) * (k + 1 + 1) := by rw [← hm]; exact two_mul_A000217 _
    rw [hm] at ih
    have hm1 : 1 ≤ m := by nlinarith
    have hc := closed_form hm1 hmk ih (k + 1) le_rfl
    have hak : a (m + (k + 1)) = (k + 1) * (m + (k + 1) + 1) := by nlinarith
    rw [A000217_succ (k + 1), hm]
    show a (m + (k + 1) + 1) = m + (k + 1) + 1
    rw [a_succ (by omega), ite_eq_left ⟨k + 1, by rw [hak]; ring⟩]

/-- Strictly between `T(k+1)` and `T(k+2)`, `a(n) ≠ n`. -/
theorem a_ne (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) :
    a (A000217 (k + 1) + j) ≠ A000217 (k + 1) + j := by
  obtain ⟨m, hm⟩ : ∃ m, A000217 (k + 1) = m := ⟨_, rfl⟩
  have hmk : 2 * m = (k + 1) * (k + 1 + 1) := by rw [← hm]; exact two_mul_A000217 _
  have hm1 : 1 ≤ m := by nlinarith
  have ham : a m = m := by rw [← hm]; exact a_A000217_succ k
  have hc := closed_form hm1 hmk ham j hjk
  rw [hm]
  intro h
  rw [h] at hc
  have hle : 2 * (2 * m + j) ≤ (j + 1) * (2 * m + j) :=
    Nat.mul_le_mul_right (2 * m + j) (by omega)
  omega

/-- Every `n ≥ 1` is `T(k+1) + j` with `j ≤ k + 1`, i.e. `T(k+1) ≤ n < T(k+2)`. -/
theorem exists_decomp (n : ℕ) (hn : 1 ≤ n) :
    ∃ k j, j ≤ k + 1 ∧ n = A000217 (k + 1) + j := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, 0, by decide⟩
  | succ n hn ih =>
    obtain ⟨k, j, hj, rfl⟩ := ih
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact ⟨k, j + 1, by omega, by omega⟩
    · refine ⟨k + 1, 0, by omega, ?_⟩
      rw [A000217_succ (k + 1)]
      omega

theorem proof : Claim := by
  unfold Claim
  intro n hn
  obtain ⟨k, j, hj, rfl⟩ := exists_decomp n hn
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [Nat.add_zero]
    exact ⟨fun _ => ⟨k + 1, rfl⟩, fun _ => a_A000217_succ k⟩
  · constructor
    · intro h
      exact absurd h (a_ne k j hj0 hj)
    · rintro ⟨i, hi⟩
      exfalso
      have h1 : A000217 (k + 1) < A000217 i := by rw [hi]; omega
      have h2 : A000217 i < A000217 (k + 1 + 1) := by rw [hi, A000217_succ (k + 1)]; omega
      rw [A000217_strictMono.lt_iff_lt] at h1 h2
      omega

end MathsFactory.OeisA343752
