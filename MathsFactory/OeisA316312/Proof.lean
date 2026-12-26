import MathsFactory.OeisA316312.Statement

/-!
Proof that A316312 is closed under `k ↦ 100 * k` (in fact `k` is a term iff `100 * k` is).

Write `ds n` for the decimal digit sum of `n` and `T k = ∑_{i < k} ds i` (so `digitTotal k = T k`,
since `ds 0 = 0`). The numbers below `100 * k` are exactly `100 * q + r` with `q < k`, `r < 100`,
and `ds (100 * q + r) = ds q + ds r`. With `∑_{r < 100} ds r = 900` this gives
`T (100 * k) = 100 * T k + 900 * k = 100 * (T k + 9 * k)`, so `100 * k ∣ T (100 * k)` iff
`k ∣ T k + 9 * k` iff `k ∣ T k`.
-/

namespace MathsFactory.OeisA316312

/-- The decimal digit sum. -/
def ds (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- The sum of the digit sums of `0, 1, ..., k - 1`. -/
def T (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, ds i

theorem ds_eq (n : ℕ) : ds n = n % 10 + ds (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ds]
  · simp [ds, Nat.digits_def' (by norm_num : 1 < 10) hn]

theorem ds_ten_mul_add (q r : ℕ) (hr : r < 10) : ds (10 * q + r) = r + ds q := by
  rw [ds_eq (10 * q + r)]
  have h1 : (10 * q + r) % 10 = r := by omega
  have h2 : (10 * q + r) / 10 = q := by omega
  rw [h1, h2]

theorem ds_hundred_mul_add (q r : ℕ) (hr : r < 100) : ds (100 * q + r) = ds q + ds r := by
  have e : 100 * q + r = 10 * (10 * q + r / 10) + r % 10 := by omega
  rw [e, ds_ten_mul_add _ _ (Nat.mod_lt _ (by norm_num)),
    ds_ten_mul_add _ _ (by omega : r / 10 < 10)]
  have hr' : ds r = r % 10 + r / 10 := by
    rw [ds_eq r, ds_eq (r / 10)]
    have h0 : r / 10 / 10 = 0 := by omega
    have h3 : r / 10 % 10 = r / 10 := by omega
    rw [h0, h3]
    simp [ds]
  rw [hr']
  omega

theorem sum_ds_hundred : ∑ r ∈ Finset.range 100, ds r = 900 := by
  decide +kernel

theorem T_hundred_mul (k : ℕ) : T (100 * k) = 100 * T k + 900 * k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    have e : 100 * (k + 1) = 100 * k + 100 := by ring
    have hsplit : T (100 * k + 100) = T (100 * k) + ∑ x ∈ Finset.range 100, ds (100 * k + x) :=
      Finset.sum_range_add _ _ _
    have hs : ∑ x ∈ Finset.range 100, ds (100 * k + x) = 100 * ds k + 900 := by
      rw [Finset.sum_congr rfl (fun x hx => ds_hundred_mul_add k x (Finset.mem_range.mp hx)),
        Finset.sum_add_distrib, sum_ds_hundred]
      simp
    have hT : T (k + 1) = T k + ds k := Finset.sum_range_succ _ _
    rw [e, hsplit, ih, hs, hT]
    ring

theorem digitTotal_eq_T (k : ℕ) : digitTotal k = T k := by
  unfold digitTotal T
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ds]
    · have : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [this, Finset.sum_Icc_succ_top (by omega)]
      have : n - 1 + 1 = n := by omega
      rw [this]
      rfl

/-- The stronger statement: `k` is a term of A316312 iff `100 * k` is. -/
theorem isTerm_hundred_mul_iff (k : ℕ) : IsTerm (100 * k) ↔ IsTerm k := by
  unfold IsTerm
  rw [digitTotal_eq_T, digitTotal_eq_T, T_hundred_mul]
  have e : 100 * T k + 900 * k = 100 * (T k + 9 * k) := by ring
  rw [e, Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 100),
    Nat.dvd_add_left (Nat.dvd_mul_left k 9)]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

theorem proof : Claim := fun k hk => (isTerm_hundred_mul_iff k).mpr hk

end MathsFactory.OeisA316312
