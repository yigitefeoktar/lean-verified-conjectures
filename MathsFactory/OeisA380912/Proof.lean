import MathsFactory.OeisA380912.Statement

/-!
Proof of the comment in OEIS A380912: row `n` of A380912 is row `2n` of A089942.

Idea. Put `D(n,k) = t(n, n+k) - t(n, n+k+1)`, where `t(n,j)` is the coefficient of `x^j` in
`(1 + x + x^2)^n`. We show `A089942(n,k) = D(n,k)` for all `n, k` by induction on `n`:
* the trinomial recurrence `t(n+1,j) = t(n,j) + t(n,j-1) + t(n,j-2)` gives
  `D(n+1,k+1) = D(n,k) + D(n,k+1) + D(n,k+2)`, which is Deléham's recurrence;
* the symmetry `t(n,j) = t(n,2n-j)` (from the same recurrence) gives `D(n+1,0) = D(n,1)`;
* for `k > n` both sides are `0`, since `t(n,j) = 0` for `j > 2n`.
Taking `2n` for `n` gives exactly `A380912(n,k) = t(2n, 2n+k) - t(2n, 2n+k+1)`.
-/

namespace MathsFactory.OeisA380912

theorem t_eq_zero : ∀ n j : ℕ, 2 * n < j → t n j = 0
  | 0, j, h => by simp [t_zero, show j ≠ 0 by omega]
  | n + 1, j, h => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rw [t_succ_add_two, t_eq_zero n (m + 2) (by omega), t_eq_zero n (m + 1) (by omega),
      t_eq_zero n m (by omega)]
    simp

theorem t_symm : ∀ n a b : ℕ, a + b = 2 * n → t n a = t n b
  | 0, a, b, h => by
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rfl
  | n + 1, a, b, h => by
    have low : ∀ a b, a + b = 2 * (n + 1) → a ≤ 1 → t (n + 1) a = t (n + 1) b := by
      intro a b h ha
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · obtain rfl : b = 2 * n + 2 := by omega
        rw [t_succ_zero, t_succ_add_two, t_eq_zero n (2 * n + 2) (by omega),
          t_eq_zero n (2 * n + 1) (by omega), t_symm n 0 (2 * n) (by omega)]
        ring
      · obtain rfl : b = 2 * n + 1 := by omega
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; rfl
        · obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = m + 2 := ⟨2 * n - 1, by omega⟩
          rw [hm, t_succ_one, t_succ_add_two, t_eq_zero n (m + 2) (by omega),
            t_symm n 0 (m + 1) (by omega), t_symm n 1 m (by omega)]
          ring
    by_cases ha : a ≤ 1
    · exact low a b h ha
    by_cases hb : b ≤ 1
    · exact (low b a (by omega) hb).symm
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    rw [t_succ_add_two, t_succ_add_two, t_symm n (a' + 2) b' (by omega),
      t_symm n (a' + 1) (b' + 1) (by omega), t_symm n a' (b' + 2) (by omega)]
    ring

/-- The ballot-type difference `D(n,k) = t(n, n+k) - t(n, n+k+1)`. -/
noncomputable def D (n k : ℕ) : ℤ := t n (n + k) - t n (n + k + 1)

theorem D_succ_succ (n k : ℕ) : D (n + 1) (k + 1) = D n k + D n (k + 1) + D n (k + 2) := by
  have h1 : t (n + 1) (n + 1 + (k + 1)) = t n (n + k + 2) + t n (n + k + 1) + t n (n + k) := by
    rw [show n + 1 + (k + 1) = n + k + 2 by omega, t_succ_add_two]
  have h2 : t (n + 1) (n + 1 + (k + 1) + 1)
      = t n (n + k + 3) + t n (n + k + 2) + t n (n + k + 1) := by
    rw [show n + 1 + (k + 1) + 1 = (n + k + 1) + 2 by omega, t_succ_add_two]
  simp only [D, h1, h2, show n + (k + 1) = n + k + 1 by omega,
    show n + (k + 2) = n + k + 2 by omega, show n + k + 1 + 1 = n + k + 2 by omega,
    show n + k + 2 + 1 = n + k + 3 by omega]
  ring

theorem D_succ_zero (n : ℕ) : D (n + 1) 0 = D n 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [D, t_succ_add_two, t_succ_one, t_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : t (m + 1 + 1) (m + 1 + 1 + 0)
        = t (m + 1) (m + 2) + t (m + 1) (m + 1) + t (m + 1) m := by
      rw [show m + 1 + 1 + 0 = m + 2 by omega, t_succ_add_two]
    have h2 : t (m + 1 + 1) (m + 1 + 1 + 0 + 1)
        = t (m + 1) (m + 3) + t (m + 1) (m + 2) + t (m + 1) (m + 1) := by
      rw [show m + 1 + 1 + 0 + 1 = (m + 1) + 2 by omega, t_succ_add_two]
    have hs : t (m + 1) m = t (m + 1) (m + 2) := t_symm (m + 1) m (m + 2) (by omega)
    simp only [D, h1, h2, hs, show m + 1 + 1 = m + 2 by omega,
      show m + 2 + 1 = m + 3 by omega]
    ring

theorem A089942_eq_D : ∀ n k : ℕ, (A089942 n k : ℤ) = D n k
  | 0, k => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [A089942, D, t_zero]
    · simp [A089942, D, t_zero, show k ≠ 0 by omega]
  | n + 1, 0 => by
    rw [A089942, A089942_eq_D n 1, D_succ_zero]
  | n + 1, k + 1 => by
    rw [A089942]
    split_ifs with h
    · simp only [Nat.cast_zero, D]
      rw [t_eq_zero _ _ (by omega), t_eq_zero _ _ (by omega)]
      simp
    · push_cast
      rw [A089942_eq_D n k, A089942_eq_D n (k + 1), A089942_eq_D n (k + 2), D_succ_succ]

theorem proof : Claim := by
  intro n k _
  rw [A089942_eq_D]
  rfl

end MathsFactory.OeisA380912
