import MathsFactory.OeisA236532.Statement

/-!
Proof of Marcus's remark on A236532 (claude-opus-5-5).

* The coefficient of `x^n` in `(1 - x) * log(1 - x)` is `-1/n + 1/(n-1) = 1/(n(n-1))` for
  `n >= 2` and `-1` for `n = 1`, so A103505(1) = 1 and A103505(n) = n(n-1) for `n >= 2`.
* For `m >= 0` and `n = k + 1 >= 1`: `m*n/(m+n) < n` always, so `floor(mn/(m+n)) = n - 1`
  iff `(n-1)(m+n) <= mn` iff `n(n-1) <= m`.
-/

namespace MathsFactory.OeisA236532

/-- The coefficient of `x^n` in `(1 - x) * log(1 - x)`. -/
theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * logOneSubX) =
      (if n = 0 then (0 : ℚ) else -(1 / (n : ℚ))) -
        (if n = 0 then (0 : ℚ) else if n - 1 = 0 then 0 else -(1 / ((n - 1 : ℕ) : ℚ))) := by
  unfold logOneSubX
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp

theorem a103505_one : a103505 1 = 1 := by
  unfold a103505
  rw [coeff_eq]
  norm_num

theorem a103505_add_two (k : ℕ) : a103505 (k + 1 + 1) = (k + 1 + 1) * (k + 1) := by
  unfold a103505
  rw [coeff_eq]
  have e : (k + 1 + 1 - 1 : ℕ) = k + 1 := by omega
  simp only [e, show k + 1 + 1 ≠ 0 by omega, show k + 1 ≠ 0 by omega, ite_false]
  have h : -(1 / ((k + 1 + 1 : ℕ) : ℚ)) - -(1 / ((k + 1 : ℕ) : ℚ)) =
      (((k + 1 + 1) * (k + 1) : ℕ) : ℚ)⁻¹ := by
    push_cast
    field_simp
    ring
  rw [h, Rat.inv_natCast_den_of_pos (by positivity)]

/-- `T(m, k+1) = k` iff `k(k+1) <= m`. -/
theorem T_eq_iff (m k : ℕ) : T m (k + 1) = k ↔ k * (k + 1) ≤ m := by
  unfold T
  have hpos : 0 < m + (k + 1) := by omega
  have hlt : m * (k + 1) / (m + (k + 1)) < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    nlinarith
  rw [le_antisymm_iff, Nat.le_div_iff_mul_le hpos]
  constructor
  · rintro ⟨_, h⟩
    nlinarith
  · intro h
    exact ⟨by omega, by nlinarith⟩

theorem proof : Claim := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases k with _ | j
  · rw [a103505_one]
    refine ⟨⟨le_refl _, (T_eq_iff 1 0).2 (by norm_num)⟩, ?_⟩
    rintro m ⟨hm, -⟩
    exact hm
  · rw [a103505_add_two]
    refine ⟨⟨by nlinarith, (T_eq_iff _ _).2 (by rw [mul_comm])⟩, ?_⟩
    rintro m ⟨-, hm⟩
    rw [T_eq_iff] at hm
    rw [mul_comm]
    exact hm

end MathsFactory.OeisA236532
