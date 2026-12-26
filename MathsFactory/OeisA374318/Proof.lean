import MathsFactory.OeisA374318.Statement

/-!
Proof of both observations in A374318.

Write `g k m` for the fold of `step` over `[k, k+1, ..., k+m-1]` starting from `0`, so that
`a n = g 1 n` and `b_n(k) = g k (n + 1 - k)`.

* Bound: `g k m ≤ 2k - 1` for `k ≥ 2` (induction on `m`). Then `a (m+1) = step 1 (g 2 m)` with
  `g 2 m ≤ 3`, so `a n ≤ 2`.
* Parity: `step k x ≡ x + k (mod 2)`, so `a n ≡ 1 + 2 + ... + n (mod 2)`, and that sum is odd
  exactly when `n % 4 = 1` or `2`.
-/

namespace MathsFactory.OeisA374318

/-- The fold of `step` over `[k, ..., k + m - 1]`, starting from `0`. -/
def g (k m : ℕ) : ℕ := (List.range' k m).foldr step 0

lemma g_zero (k : ℕ) : g k 0 = 0 := rfl

lemma g_succ (k m : ℕ) : g k (m + 1) = step k (g (k + 1) m) := by
  rw [g, List.range'_succ]
  rfl

lemma a_eq_g (n : ℕ) : a n = g 1 n := by
  simp [a, b, g]

/-- The invariant `b_n(k) ≤ 2k - 1` for `k ≥ 2`. -/
lemma g_le (m : ℕ) : ∀ k, 2 ≤ k → g k m ≤ 2 * k - 1 := by
  induction m with
  | zero => intro k _; simp [g_zero]
  | succ m ih =>
    intro k hk
    rw [g_succ]
    have h := ih (k + 1) (by omega)
    unfold step
    split_ifs <;> omega

lemma a_le_two (n : ℕ) : a n ≤ 2 := by
  rw [a_eq_g]
  cases n with
  | zero => simp [g_zero]
  | succ m =>
    rw [g_succ]
    have h : g (1 + 1) m ≤ 3 := g_le m 2 le_rfl
    unfold step
    split_ifs <;> omega

lemma step_mod_two (k x : ℕ) : step k x % 2 = (x + k) % 2 := by
  unfold step
  split_ifs <;> omega

lemma g_mod_two (m : ℕ) : ∀ k, g k m % 2 = (List.range' k m).sum % 2 := by
  induction m with
  | zero => intro k; simp [g_zero]
  | succ m ih =>
    intro k
    rw [g_succ, List.range'_succ, List.sum_cons]
    have h1 := step_mod_two k (g (k + 1) m)
    have h2 := ih (k + 1)
    omega

lemma sum_range'_one_mod_two (n : ℕ) :
    (List.range' 1 n).sum % 2 = 1 ↔ n % 4 = 1 ∨ n % 4 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.sum_append, List.sum_singleton]
    omega

theorem proof : Claim := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h := a_le_two n
    omega
  · have h1 := a_le_two n
    have h2 : a n % 2 = (List.range' 1 n).sum % 2 := by
      rw [a_eq_g]
      exact g_mod_two n 1
    have h3 := sum_range'_one_mod_two n
    omega

end MathsFactory.OeisA374318
