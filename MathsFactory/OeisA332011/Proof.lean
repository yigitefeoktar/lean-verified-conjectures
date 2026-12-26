import MathsFactory.OeisA332011.Statement

/-!
Proof of Sigrist's formula in A332011: `a(n) = 0` iff `n = 0` or `n` is in A112714.

Write `n + 1 = c * 2 ^ m` with `c` odd, so the binary expansion of `n` ends in exactly `m` ones
and bit `m` of `n` is `0`.
* If `c < 2 ^ m`: any quotient `q = n / k ≥ 1` with `n AND q = 0` has no bit among the low `m`,
  so `q = 2 ^ m * t` with `t ≥ 1`. From `q * k ≤ n < (q + 1) * k` one gets `t * k < c` and then
  `2 ^ m ≤ k`, so `2 ^ m * 2 ^ m ≤ q * k ≤ n < c * 2 ^ m < 2 ^ m * 2 ^ m`, a contradiction.
* If `c > 2 ^ m` (the only other case once `n ≥ 1`): `k = c - 1` gives `n / k = 2 ^ m`, and
  `n AND 2 ^ m = 0`.
-/

namespace MathsFactory.OeisA332011

theorem leastK_pos (n : ℕ) : 0 < leastK n := (Nat.find_spec (exists_k n)).1

/-- `a n = 0` iff no `k` with `1 ≤ k ≤ n` has `n AND floor(n/k) = 0`. -/
theorem a_eq_zero_iff (n : ℕ) :
    a n = 0 ↔ ∀ k, 0 < k → k ≤ n → n &&& (n / k) ≠ 0 := by
  unfold a
  rw [Nat.div_eq_zero_iff]
  have hpos := leastK_pos n
  constructor
  · rintro (h | h) k hk hkn heq
    · omega
    · have : leastK n ≤ k := Nat.find_min' (exists_k n) ⟨hk, heq⟩
      omega
  · intro h
    right
    unfold leastK
    rw [Nat.lt_find_iff]
    rintro j hj ⟨hj0, hjeq⟩
    exact h j hj0 hj hjeq

/-- If the low `m` bits of `n` are all ones and `n AND q = 0`, the low `m` bits of `q` are zero. -/
theorem mod_eq_zero_of_and {n q m : ℕ} (hn : n % 2 ^ m = 2 ^ m - 1) (h : n &&& q = 0) :
    q % 2 ^ m = 0 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod] at hn ⊢
  rw [← hn, ← Nat.land_assoc, Nat.land_comm q n, h, Nat.zero_and]

/-- Members of A112714 have `n AND floor(n/k) ≠ 0` for every `1 ≤ k ≤ n`. -/
theorem and_ne_zero_of_mem {c m n : ℕ} (hc : c < 2 ^ m) (hodd : Odd c)
    (hn : n = c * 2 ^ m - 1) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : n &&& (n / k) ≠ 0 := by
  intro h
  have hP0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have hc1 : 1 ≤ c := hodd.pos
  have hcP1 : 1 ≤ c * 2 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcP : n + 1 = c * 2 ^ m := by omega
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  have hmod : n % 2 ^ m = 2 ^ m - 1 := by
    have hne : n = (2 ^ m - 1) + 2 ^ m * e := by
      have : (e + 1) * 2 ^ m = 2 ^ m * e + 2 ^ m := by ring
      omega
    rw [hne, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hq0 : (n / k) % 2 ^ m = 0 := mod_eq_zero_of_and hmod h
  have hq1 : 0 < n / k := Nat.div_pos hkn hk
  have h1 : n / k * k ≤ n := Nat.div_mul_le_self n k
  have h2 : n < (n / k + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hk
  obtain ⟨t, ht⟩ : ∃ t, n / k = 2 ^ m * t :=
    ⟨n / k / 2 ^ m, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hq0)).symm⟩
  rw [ht] at h1 h2 hq1
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · simp [h0] at hq1
    · exact h0
  have htk : t * k < e + 1 := by
    have : 2 ^ m * (t * k) < 2 ^ m * (e + 1) := by
      have e1 : 2 ^ m * (t * k) = 2 ^ m * t * k := by ring
      have e2 : 2 ^ m * (e + 1) = (e + 1) * 2 ^ m := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨d, hd⟩ : ∃ d, e + 1 = t * k + d + 1 := ⟨e - t * k, by omega⟩
  have hPk : 2 ^ m ≤ k := by
    have : (t * k + d + 1) * 2 ^ m ≤ 2 ^ m * t * k + k := by
      have e1 : (2 ^ m * t + 1) * k = 2 ^ m * t * k + k := by ring
      rw [← hd]; omega
    have e2 : (t * k + d + 1) * 2 ^ m = 2 ^ m * t * k + d * 2 ^ m + 2 ^ m := by ring
    omega
  have hqP : 2 ^ m ≤ 2 ^ m * t := Nat.le_mul_of_pos_right _ ht1
  have h3 : 2 ^ m * 2 ^ m ≤ 2 ^ m * t * k := Nat.mul_le_mul hqP hPk
  have h4 : (e + 1) * 2 ^ m < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hc hP0
  omega

/-- Numbers `n ≥ 1` outside A112714 have some `1 ≤ k ≤ n` with `n AND floor(n/k) = 0`. -/
theorem exists_and_eq_zero {n : ℕ} (hn0 : n ≠ 0) (hnot : ¬ InA112714 n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ n &&& (n / k) = 0 := by
  obtain ⟨m, c, hodd, hc⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  have hP0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have hcP : 2 ^ m < c := by
    rcases lt_trichotomy c (2 ^ m) with hlt | heq | hgt
    · exact absurd ⟨c, m, hlt, hodd, by rw [mul_comm]; omega⟩ hnot
    · exfalso
      have hm : m = 0 := by
        by_contra hm
        rw [heq] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) ((Nat.even_pow' hm).mpr even_two)
      subst hm
      simp at heq
      omega
    · exact hgt
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  have hc' : n + 1 = 2 ^ m * (e + 1) := hc
  have hn : n + 1 = 2 ^ m * e + 2 ^ m := by rw [hc']; ring
  have hodd' : e % 2 = 0 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hdiv : n / e = 2 ^ m := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (2 ^ m + 1) * e = 2 ^ m * e + e := by ring
      omega
  have hdivP : n / 2 ^ m = e := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · have : (e + 1) * 2 ^ m = 2 ^ m * e + 2 ^ m := by ring
      omega
  have hle : e ≤ 2 ^ m * e := Nat.le_mul_of_pos_left _ hP0
  refine ⟨e, by omega, by omega, ?_⟩
  rw [hdiv, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, hdivP, hodd']
  simp

theorem proof : Claim := by
  intro n
  rw [a_eq_zero_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨k, hk, hkn, heq⟩ := exists_and_eq_zero hc.1 hc.2
    exact h k hk hkn heq
  · rintro (rfl | ⟨c, m, hc, hodd, hn⟩)
    · intro k hk hkn; omega
    · exact and_ne_zero_of_mem hc hodd hn

end MathsFactory.OeisA332011
