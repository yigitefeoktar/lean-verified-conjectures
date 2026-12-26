import MathsFactory.OeisA145265.Statement

/-!
Proof of Quet's question on A145265 (answer: yes).

`S n m` satisfies `S n m = S n (m + 1) + n / m` and vanishes for `m > n`, so it is a
decreasing step function of `m`. On the block `n/2 < j ≤ n` every term is `1`, on
`n/3 < j ≤ n/2` every term is `2` and on `n/4 < j ≤ n/3` every term is `3`. Hence
`S n (n/3 + 1) = n - D` with `D = 2 * (n/3) - n/2`, and going down through the block of `3`s
the value of `S` grows by `3` at each step. For `n ≥ 24`, `1 ≤ D ≤ 3 * (n/3 - n/4)`, so the
value `n` is crossed inside that block, and it is hit exactly when `3 ∣ D`, which `omega`
turns into the mod-18 condition. The cases `n < 24` are checked directly.
-/

namespace MathsFactory.OeisA145265

/-- One step of the tail sum: `S n m = S n (m + 1) + n / m`. -/
theorem S_succ (n m : ℕ) : S n m = S n (m + 1) + n / m := by
  unfold S
  rw [Finset.sum_range_succ' (fun k => n / (m + k)),
    Finset.sum_range_succ (fun k => n / (m + 1 + k))]
  have h0 : n / (m + 1 + n) = 0 := Nat.div_eq_of_lt (by omega)
  have hs : ∑ k ∈ Finset.range n, n / (m + (k + 1)) =
      ∑ k ∈ Finset.range n, n / (m + 1 + k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show m + (k + 1) = m + 1 + k by omega]
  simp only [hs, h0, Nat.add_zero]

/-- The tail sum vanishes once `m > n`. -/
theorem S_eq_zero {n m : ℕ} (h : n < m) : S n m = 0 := by
  unfold S
  exact Finset.sum_eq_zero fun k _ => Nat.div_eq_of_lt (by omega)

/-- On a block where every term `n / j` equals `v`, the tail sum grows linearly. -/
theorem S_block (n v : ℕ) : ∀ d a : ℕ, (∀ j, a ≤ j → j < a + d → n / j = v) →
    S n a = S n (a + d) + v * d := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a h
    rw [S_succ n a, ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega)),
      h a le_rfl (by omega), show a + 1 + d = a + (d + 1) by omega]
    ring

/-- `S n` is antitone. -/
theorem S_antitone (n : ℕ) : ∀ d m : ℕ, S n (m + d) ≤ S n m := by
  intro d
  induction d with
  | zero => intro m; simp
  | succ d ih =>
    intro m
    have h1 := S_succ n (m + d)
    have h2 := ih m
    rw [show m + (d + 1) = m + d + 1 by omega]
    generalize n / (m + d) = x at h1
    omega

/-- `S n` strictly decreases at each `1 ≤ m ≤ n`. -/
theorem S_strict {n m m' : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ n) (h3 : m < m') :
    S n m' + 1 ≤ S n m := by
  have hpos : 0 < n / m := Nat.div_pos h2 h1
  have hs := S_succ n m
  have ha := S_antitone n (m' - (m + 1)) (m + 1)
  rw [show m + 1 + (m' - (m + 1)) = m' by omega] at ha
  omega

/-- The block of `1`s: `S n (n/2 + 1) = n - n/2`. -/
theorem S_half (n : ℕ) : S n (n / 2 + 1) = n - n / 2 := by
  have h := S_block n 1 (n - n / 2) (n / 2 + 1) fun j h1 h2 =>
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [show n / 2 + 1 + (n - n / 2) = n + 1 by omega, S_eq_zero (show n < n + 1 by omega)] at h
  omega

/-- The block of `2`s: `S n (n/3 + 1) = S n (n/2 + 1) + 2 * (n/2 - n/3)`. -/
theorem S_third (n : ℕ) : S n (n / 3 + 1) = S n (n / 2 + 1) + 2 * (n / 2 - n / 3) := by
  have h := S_block n 2 (n / 2 - n / 3) (n / 3 + 1) fun j h1 h2 =>
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rwa [show n / 3 + 1 + (n / 2 - n / 3) = n / 2 + 1 by omega] at h

/-- The block of `3`s: for `n/4 < m ≤ n/3 + 1`, `S n m = S n (n/3 + 1) + 3 * (n/3 + 1 - m)`. -/
theorem S_quarter (n m : ℕ) (h1 : n / 4 + 1 ≤ m) (h2 : m ≤ n / 3 + 1) :
    S n m = S n (n / 3 + 1) + 3 * (n / 3 + 1 - m) := by
  have h := S_block n 3 (n / 3 + 1 - m) m fun j hj1 hj2 =>
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rwa [show m + (n / 3 + 1 - m) = n / 3 + 1 by omega] at h

/-- The arithmetic heart: `3 ∣ 2 * (n/3) - n/2` exactly for `n ≡ 0, 1, 4, 5, 8, 15 (mod 18)`
(for `n ≥ 12`; checked residue by residue). -/
theorem key (n : ℕ) (hn : 12 ≤ n) : (2 * (n / 3) - n / 2) % 3 = 0 ↔
    (n % 18 = 0 ∨ n % 18 = 1 ∨ n % 18 = 4 ∨ n % 18 = 5 ∨ n % 18 = 8 ∨ n % 18 = 15) := by
  have hs : n % 18 < 18 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 18 <;> omega

/-- The claim for `n ≥ 24`. -/
theorem large (n : ℕ) (hn : 24 ≤ n) :
    InSeq n ↔ n % 18 ∈ ({0, 1, 4, 5, 8, 15} : Finset ℕ) := by
  have hb1 := S_half n
  have hb2 := S_third n
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [← key n (by omega)]
  constructor
  · rintro ⟨m, hm1, hm⟩
    by_cases ha : n / 3 + 1 ≤ m
    · have h := S_antitone n (m - (n / 3 + 1)) (n / 3 + 1)
      rw [show n / 3 + 1 + (m - (n / 3 + 1)) = m by omega] at h
      omega
    by_cases he : m < n / 4 + 1
    · have h := S_strict (n := n) hm1 (by omega) he
      have h4 := S_quarter n (n / 4 + 1) le_rfl (by omega)
      omega
    · have h := S_quarter n m (by omega) (by omega)
      have hD : 2 * (n / 3) - n / 2 = 3 * (n / 3 + 1 - m) := by omega
      rw [hD]
      omega
  · intro h
    have hm := S_quarter n (n / 3 + 1 - (2 * (n / 3) - n / 2) / 3) (by omega) (by omega)
    refine ⟨n / 3 + 1 - (2 * (n / 3) - n / 2) / 3, by omega, ?_⟩
    omega

/-- For `n ≥ 1`, only `m ≤ n` can give `S n m = n`. -/
theorem inSeq_iff_bounded {n : ℕ} (hn : 1 ≤ n) :
    InSeq n ↔ ∃ m ∈ Finset.Icc 1 n, S n m = n := by
  constructor
  · rintro ⟨m, hm1, hm⟩
    refine ⟨m, Finset.mem_Icc.2 ⟨hm1, ?_⟩, hm⟩
    by_contra h
    rw [S_eq_zero (show n < m by omega)] at hm
    omega
  · rintro ⟨m, hm, h⟩
    exact ⟨m, (Finset.mem_Icc.1 hm).1, h⟩

/-- The claim for `n < 24`, by direct computation. -/
theorem small_check : ∀ n < 24, 1 ≤ n →
    ((∃ m ∈ Finset.Icc 1 n, S n m = n) ↔ n % 18 ∈ ({0, 1, 4, 5, 8, 15} : Finset ℕ)) := by
  decide +kernel

theorem proof : Claim := by
  intro n hn
  by_cases h : 24 ≤ n
  · exact large n h
  · rw [inSeq_iff_bounded hn]
    exact small_check n (by omega) hn

end MathsFactory.OeisA145265
