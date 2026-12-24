import MathsFactory.OeisA387911.Statement

/-!
# A387911: Claude's blind proof of the n-digit count (claude-opus-5-5)

A split of `x = 10^j * L + R` works iff `R ≠ 0` and `2 * L ≡ x (mod 9)`.

* A number `10 * y` ending in `0` is a miss (no split works) iff `y` is a miss.
* A number `10 * y + d` with `d ≠ 0` is a miss iff no prefix `p` of `y` has `2 * p ≡ y + d`.
  As `d` runs over `1..9`, `y + d` runs over all residues once, so these misses number
  `∑ r < 9, Q m r`, where `Q m r` counts the `(m+1)`-digit `y` with no prefix `p`
  having `2 * p ≡ r`.
* `Q m r = 8 * 9^m`: each good `z` has exactly nine good one-digit extensions `10 * z + e`.

So the misses of length `m + 1` number `9^(m+1)`, and the count is `9 * 10^m - 9^(m+1)`.
-/

namespace MathsFactory.OeisA387911

open Finset

/-! ### Counting by the last digit -/

theorem claude_card_filter_Ico_mul_ten (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    ((Ico (10 * a) (10 * b)).filter P).card =
      ∑ y ∈ Ico a b, ((range 10).filter (fun d => P (10 * y + d))).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x / 10) (t := Ico a b)]
  · apply sum_congr rfl
    intro y hy
    rw [mem_Ico] at hy
    apply card_nbij' (fun x => x % 10) (fun d => 10 * y + d)
    · intro x hx
      simp only [mem_coe, mem_filter, mem_Ico] at hx
      simp only [mem_coe, mem_filter, mem_range]
      obtain ⟨⟨⟨_, _⟩, hP⟩, hxy⟩ := hx
      have h : 10 * y + x % 10 = x := by omega
      refine ⟨by omega, ?_⟩
      rw [h]
      exact hP
    · intro d hd
      simp only [mem_coe, mem_filter, mem_range] at hd
      simp only [mem_coe, mem_filter, mem_Ico]
      obtain ⟨hd, hP⟩ := hd
      exact ⟨⟨⟨by omega, by omega⟩, hP⟩, by omega⟩
    · intro x hx
      simp only [mem_coe, mem_filter, mem_Ico] at hx
      show 10 * y + x % 10 = x
      omega
    · intro d hd
      simp only [mem_coe, mem_filter, mem_range] at hd
      show (10 * y + d) % 10 = d
      omega
  · intro x hx
    simp only [mem_coe, mem_filter, mem_Ico] at hx
    simp only [mem_coe, mem_Ico]
    omega

theorem claude_sum_card_swap (S T : Finset ℕ) (G : ℕ → ℕ → Prop) [∀ y r, Decidable (G y r)] :
    ∑ y ∈ S, (T.filter (fun r => G y r)).card = ∑ r ∈ T, (S.filter (fun y => G y r)).card := by
  simp only [card_filter]
  exact sum_comm

/-- As `d` runs over `0..8`, `(y + (d + 1)) % 9` runs over all residues once. -/
theorem claude_card_shift (Q : ℕ → Prop) [DecidablePred Q] (y : ℕ) :
    ((range 9).filter (fun d => Q ((y + (d + 1)) % 9))).card = ((range 9).filter Q).card := by
  apply card_nbij' (fun d => (y + (d + 1)) % 9) (fun r => (r + 8 * (y % 9) + 8) % 9)
  · intro d hd
    simp only [mem_coe, mem_filter, mem_range] at hd ⊢
    exact ⟨by omega, hd.2⟩
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range] at hr ⊢
    have h : (y + ((r + 8 * (y % 9) + 8) % 9 + 1)) % 9 = r := by omega
    refine ⟨by omega, ?_⟩
    rw [h]
    exact hr.2
  · intro d hd
    simp only [mem_coe, mem_filter, mem_range] at hd
    show ((y + (d + 1)) % 9 + 8 * (y % 9) + 8) % 9 = d
    omega
  · intro r hr
    simp only [mem_coe, mem_filter, mem_range] at hr
    show (y + ((r + 8 * (y % 9) + 8) % 9 + 1)) % 9 = r
    omega

/-! ### Digital roots and splits -/

theorem claude_dr_zero : digitalRoot 0 = 0 := by
  unfold digitalRoot
  simp

theorem claude_dr_ne_zero {x : ℕ} (hx : x ≠ 0) : digitalRoot x ≠ 0 := by
  unfold digitalRoot
  simp only [hx, ↓reduceIte]
  omega

theorem claude_dr_ten_mul (r : ℕ) : digitalRoot (10 * r) = digitalRoot r := by
  unfold digitalRoot
  split_ifs <;> omega

theorem claude_ten_pow_mod_nine (j : ℕ) : 10 ^ j % 9 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem claude_mod_nine_split (x j : ℕ) : x % 9 = (x / 10 ^ j + x % 10 ^ j) % 9 := by
  have h1 := Nat.div_add_mod x (10 ^ j)
  have h2 := claude_ten_pow_mod_nine j
  generalize x / 10 ^ j = L at h1 ⊢
  generalize x % 10 ^ j = R at h1 ⊢
  generalize 10 ^ j = T at h1 h2
  subst h1
  rw [Nat.add_mod, Nat.mul_mod, h2, one_mul]
  omega

/-- With both blocks nonzero, a split works iff `2 * L ≡ x (mod 9)`. -/
theorem claude_split_iff (x j : ℕ) (hL : x / 10 ^ j ≠ 0) (hR : x % 10 ^ j ≠ 0) :
    digitalRoot (x / 10 ^ j) = digitalRoot (x % 10 ^ j) ↔ (2 * (x / 10 ^ j)) % 9 = x % 9 := by
  have h := claude_mod_nine_split x j
  unfold digitalRoot
  simp only [hL, hR, ↓reduceIte]
  generalize x / 10 ^ j = L at *
  generalize x % 10 ^ j = R at *
  omega

/-- A number ending in `0` is a miss iff the number without that `0` is. -/
theorem claude_hasSplit_ten_mul (m y : ℕ) (hy : y ≠ 0) :
    hasSplit (m + 2) (10 * y) ↔ hasSplit (m + 1) y := by
  unfold hasSplit
  constructor
  · rintro ⟨j, hj, h⟩
    rw [mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num : 0 < 10), Nat.mul_mod_mul_left,
      claude_dr_ten_mul] at h
    have hk : k ≠ 0 := by
      rintro rfl
      simp only [pow_zero, Nat.div_one, Nat.mod_one] at h
      exact claude_dr_ne_zero hy (h.trans claude_dr_zero)
    exact ⟨k, mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
  · rintro ⟨k, hk, h⟩
    rw [mem_Ico] at hk
    refine ⟨k + 1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num : 0 < 10), Nat.mul_mod_mul_left,
      claude_dr_ten_mul]
    exact h

/-- A number ending in a nonzero digit `d` is a miss iff no prefix `p` of `y` has
`2 * p ≡ y + d (mod 9)`. -/
theorem claude_hasSplit_digit (m y d : ℕ) (hy : 10 ^ m ≤ y) (hd0 : d ≠ 0) (hd : d < 10) :
    hasSplit (m + 2) (10 * y + d) ↔
      ∃ i ∈ range (m + 1), (2 * (y / 10 ^ i)) % 9 = (y + d) % 9 := by
  have hdiv : ∀ i, (10 * y + d) / 10 ^ (i + 1) = y / 10 ^ i := by
    intro i
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  have hmod : ∀ i, (10 * y + d) % 10 ^ (i + 1) ≠ 0 := by
    intro i h
    have := Nat.mod_mod_of_dvd (10 * y + d) (dvd_pow_self 10 (Nat.succ_ne_zero i))
    rw [h] at this
    omega
  have hpos : ∀ i ≤ m, y / 10 ^ i ≠ 0 := by
    intro i hi
    have h1 : 10 ^ i ≤ 10 ^ m := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 0 < 10 ^ i := by positivity
    exact (Nat.div_pos (le_trans h1 hy) h2).ne'
  have h9 : (10 * y + d) % 9 = (y + d) % 9 := by omega
  unfold hasSplit
  constructor
  · rintro ⟨j, hj, h⟩
    rw [mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hL : (10 * y + d) / 10 ^ (i + 1) ≠ 0 := by
      rw [hdiv]
      exact hpos i (by omega)
    rw [claude_split_iff _ _ hL (hmod i), hdiv, h9] at h
    exact ⟨i, mem_range.mpr (by omega), h⟩
  · rintro ⟨i, hi, h⟩
    rw [mem_range] at hi
    refine ⟨i + 1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hL : (10 * y + d) / 10 ^ (i + 1) ≠ 0 := by
      rw [hdiv]
      exact hpos i (by omega)
    rw [claude_split_iff _ _ hL (hmod i), hdiv, h9]
    exact h

/-! ### Numbers whose prefixes avoid a residue -/

/-- No prefix `p` of `y` (of length `1..m+1`) has `2 * p ≡ r (mod 9)`. -/
def claudeGood (m y r : ℕ) : Prop :=
  ∀ i ∈ range (m + 1), (2 * (y / 10 ^ i)) % 9 ≠ r

instance (m y r : ℕ) : Decidable (claudeGood m y r) :=
  inferInstanceAs (Decidable (∀ i ∈ range (m + 1), (2 * (y / 10 ^ i)) % 9 ≠ r))

/-- The `(m+1)`-digit numbers whose prefixes avoid `r`. -/
def claudeQ (m r : ℕ) : ℕ :=
  ((Ico (10 ^ m) (10 ^ (m + 1))).filter (fun y => claudeGood m y r)).card

theorem claude_good_step (m r z e : ℕ) (he : e < 10) :
    claudeGood (m + 1) (10 * z + e) r ↔ (2 * (10 * z + e)) % 9 ≠ r ∧ claudeGood m z r := by
  unfold claudeGood
  have hdiv : ∀ i, (10 * z + e) / 10 ^ (i + 1) = z / 10 ^ i := by
    intro i
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    omega
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa using h 0 (by simp)
    · have := h (i + 1) (by rw [mem_range] at hi ⊢; omega)
      rwa [hdiv] at this
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · simpa using h0
    · rw [hdiv]
      exact h i (by rw [mem_range] at hi ⊢; omega)

/-- If `2 * s ≢ r`, exactly one digit `e` gives `2 * s + 2 * e ≡ r (mod 9)`. -/
theorem claude_nine_digits :
    ∀ s < 9, ∀ r < 9, (2 * s) % 9 ≠ r →
      ((range 10).filter (fun e => (2 * s + 2 * e) % 9 ≠ r)).card = 9 := by
  decide

theorem claude_card_ext (m r z : ℕ) (hr : r < 9) :
    ((range 10).filter (fun e => claudeGood (m + 1) (10 * z + e) r)).card =
      if claudeGood m z r then 9 else 0 := by
  rw [filter_congr (fun e he => claude_good_step m r z e (mem_range.mp he))]
  split_ifs with hz
  · have h0 : (2 * z) % 9 ≠ r := by
      have := hz 0 (by simp)
      simpa using this
    have key := claude_nine_digits (z % 9) (Nat.mod_lt _ (by norm_num)) r hr (by omega)
    refine (congrArg card ?_).trans key
    apply filter_congr
    intro e _
    simp only [hz, and_true]
    constructor <;> intro h <;> omega
  · simp [hz]

theorem claude_Q_zero : ∀ r < 9, claudeQ 0 r = 8 := by
  decide

theorem claude_Q_succ (m r : ℕ) (hr : r < 9) : claudeQ (m + 1) r = 9 * claudeQ m r := by
  unfold claudeQ
  rw [show 10 ^ (m + 1) = 10 * 10 ^ m by ring, show 10 ^ (m + 1 + 1) = 10 * 10 ^ (m + 1) by ring,
    claude_card_filter_Ico_mul_ten]
  rw [sum_congr rfl (fun z _ => claude_card_ext m r z hr)]
  rw [show 10 * 10 ^ m = 10 ^ (m + 1) by ring]
  calc ∑ z ∈ Ico (10 ^ m) (10 ^ (m + 1)), (if claudeGood m z r then 9 else 0)
      = ∑ z ∈ Ico (10 ^ m) (10 ^ (m + 1)), 9 * (if claudeGood m z r then 1 else 0) := by
        apply sum_congr rfl
        intro z _
        split_ifs <;> rfl
    _ = 9 * ((Ico (10 ^ m) (10 ^ (m + 1))).filter (fun y => claudeGood m y r)).card := by
        rw [← mul_sum, card_filter]

theorem claude_Q (m r : ℕ) (hr : r < 9) : claudeQ m r = 8 * 9 ^ m := by
  induction m with
  | zero => simpa using claude_Q_zero r hr
  | succ m ih =>
    rw [claude_Q_succ m r hr, ih]
    ring

/-! ### Counting the misses -/

/-- The `(m+1)`-digit numbers with no working split. -/
def claudeMiss (m : ℕ) : ℕ :=
  ((Ico (10 ^ m) (10 ^ (m + 1))).filter (fun x => ¬ hasSplit (m + 1) x)).card

theorem claude_card_digits (m y : ℕ) (hy : 10 ^ m ≤ y) :
    ((range 10).filter (fun d => ¬ hasSplit (m + 2) (10 * y + d))).card =
      (if ¬ hasSplit (m + 1) y then 1 else 0) +
        ((range 9).filter (fun r => claudeGood m y r)).card := by
  have hy0 : y ≠ 0 := by
    have : 0 < 10 ^ m := by positivity
    omega
  rw [card_filter, sum_range_succ', add_comm]
  congr 1
  · simp only [add_zero]
    exact if_congr (not_congr (claude_hasSplit_ten_mul m y hy0)) rfl rfl
  · rw [← claude_card_shift (fun r => claudeGood m y r) y, card_filter]
    apply sum_congr rfl
    intro d hd
    have key : ¬ hasSplit (m + 2) (10 * y + (d + 1)) ↔ claudeGood m y ((y + (d + 1)) % 9) := by
      rw [claude_hasSplit_digit m y (d + 1) hy (by omega) (by rw [mem_range] at hd; omega)]
      unfold claudeGood
      constructor
      · intro h i hi heq
        exact h ⟨i, hi, heq⟩
      · rintro h ⟨i, hi, heq⟩
        exact h i hi heq
    exact if_congr key rfl rfl

theorem claude_miss_succ (m : ℕ) : claudeMiss (m + 1) = claudeMiss m + 8 * 9 ^ (m + 1) := by
  unfold claudeMiss
  rw [show 10 ^ (m + 1) = 10 * 10 ^ m by ring, show 10 ^ (m + 1 + 1) = 10 * 10 ^ (m + 1) by ring,
    claude_card_filter_Ico_mul_ten]
  rw [sum_congr rfl (fun y hy => claude_card_digits m y (mem_Ico.mp hy).1)]
  rw [sum_add_distrib, show 10 * 10 ^ m = 10 ^ (m + 1) by ring, ← card_filter,
    claude_sum_card_swap]
  congr 1
  change ∑ r ∈ range 9, claudeQ m r = _
  rw [sum_congr rfl (fun r hr => claude_Q m r (mem_range.mp hr)), sum_const, card_range,
    smul_eq_mul]
  ring

theorem claude_miss (m : ℕ) : claudeMiss m = 9 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [claude_miss_succ, ih]
    ring

/-- Claude's proof of the claim. -/
theorem claude_claim : Claim := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htot := card_filter_add_card_filter_not (s := Ico (10 ^ m) (10 ^ (m + 1)))
    (hasSplit (m + 1))
  have hmiss := claude_miss m
  unfold claudeMiss at hmiss
  rw [hmiss, Nat.card_Ico] at htot
  have hc : count (m + 1) = ((Ico (10 ^ m) (10 ^ (m + 1))).filter (hasSplit (m + 1))).card := by
    simp [count]
  rw [hc, Nat.add_sub_cancel]
  have h10 : 10 ^ (m + 1) = 10 * 10 ^ m := by ring
  generalize ((Ico (10 ^ m) (10 ^ (m + 1))).filter (hasSplit (m + 1))).card = A at htot ⊢
  rw [h10] at htot
  omega

end MathsFactory.OeisA387911
