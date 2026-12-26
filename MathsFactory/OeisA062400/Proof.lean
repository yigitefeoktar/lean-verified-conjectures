import MathsFactory.OeisA062400.Statement

/-!
Proof of the A062400 conjecture (claude-opus-5-5).

* A run is never divisible by 25 (its last two digits are `e - 2, e (mod 10)` with `e` even), and
  the only run divisible by 16 is 80 (a run with at least 4 digits ends in 0246, 2468, 4680,
  6802 or 8024, none divisible by 16; the shorter runs are checked directly).
* Conversely, if `16 ∤ n` and `25 ∤ n`, then `n ∣ 40 m` with `gcd(m, 10) = 1`, and "24680"
  written `k = φ(99999 m)` times is a run equal to `24680 (10^(5k) - 1) / 99999`, which is
  divisible by `40 m`. If `16 ∣ n` and `n ∣ 80`, then 80 is a run divisible by `n`.
-/

namespace MathsFactory.OeisA062400

/-! ### Runs are never divisible by 25, and 80 is the only run divisible by 16 -/

/-- The digit conditions of a run, least significant digit first. -/
lemma run_digits {x : ℕ} (hx : IsRun x) :
    0 < x ∧ (∀ d ∈ Nat.digits 10 x, d % 2 = 0 ∧ d < 10) ∧
      (Nat.digits 10 x).IsChain (fun p q => p = (q + 2) % 10) := by
  obtain ⟨h0, he, hc⟩ := hx
  refine ⟨h0, fun d hd => ⟨Nat.even_iff.mp (he d hd), Nat.digits_lt_base (by norm_num) hd⟩, ?_⟩
  exact List.isChain_reverse.mp hc

lemma run_mod {x : ℕ} (hx : IsRun x) : ¬ 25 ∣ x ∧ (16 ∣ x → x = 80) := by
  obtain ⟨h0, hd, hc⟩ := run_digits hx
  have hlast : ∀ hne : Nat.digits 10 x ≠ [], (Nat.digits 10 x).getLast hne ≠ 0 :=
    fun _ => Nat.getLast_digit_ne_zero 10 h0.ne'
  have hx' : x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
  generalize Nat.digits 10 x = l at hd hc hlast hx'
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨s, t⟩⟩⟩⟩
  · simp [Nat.ofDigits] at hx'
    omega
  · simp [Nat.ofDigits] at hx' hd hlast
    omega
  · -- two digits `q p`
    obtain ⟨hq2, hq10⟩ := hd q (by simp)
    have hq0 : q ≠ 0 := by simpa using hlast (by simp)
    simp only [List.isChain_cons_cons] at hc
    obtain ⟨hpq, -⟩ := hc
    simp [Nat.ofDigits] at hx'
    interval_cases q <;> omega
  · -- three digits `r q p`
    obtain ⟨hr2, hr10⟩ := hd r (by simp)
    have hr0 : r ≠ 0 := by simpa using hlast (by simp)
    simp only [List.isChain_cons_cons] at hc
    obtain ⟨hpq, hqr, -⟩ := hc
    simp [Nat.ofDigits] at hx'
    interval_cases r <;> omega
  · -- at least four digits `... s r q p`: `x = p + 10 q + 100 r + 1000 s + 10000 T`
    obtain ⟨hs2, hs10⟩ := hd s (by simp)
    simp only [List.isChain_cons_cons] at hc
    obtain ⟨hpq, hqr, hrs, -⟩ := hc
    simp [Nat.ofDigits] at hx'
    interval_cases s <;> omega

/-! ### The run "24680" repeated `k` times -/

/-- The digits of `24680`, least significant first. -/
def B : List ℕ := [0, 8, 6, 4, 2]

/-- The digits of "24680" written `k` times, least significant first. -/
def L (k : ℕ) : List ℕ := (List.replicate k B).flatten

/-- `S k = 1 + 10^5 + 10^10 + ... + 10^(5(k-1))`. -/
def S : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 100000 * S k

lemma L_succ (k : ℕ) : L (k + 1) = B ++ L k := by
  simp [L, List.replicate_succ]

lemma L_succ' (k : ℕ) : L (k + 1) = L k ++ B := by
  simp [L, List.replicate_succ']

lemma S_spec (k : ℕ) : 99999 * S k + 1 = 100000 ^ k := by
  induction k with
  | zero => simp [S]
  | succ k ih => rw [S, pow_succ, ← ih]; ring

lemma S_pos {k : ℕ} (hk : k ≠ 0) : 0 < S k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp [S]

lemma ofDigits_L (k : ℕ) : Nat.ofDigits 10 (L k) = 24680 * S k := by
  induction k with
  | zero => simp [L, S]
  | succ k ih =>
    rw [L_succ, Nat.ofDigits_append, ih, S]
    simp [B, Nat.ofDigits]
    ring

lemma mem_L {k d : ℕ} (hd : d ∈ L k) : d ∈ B := by
  simp only [L, List.mem_flatten, List.mem_replicate] at hd
  obtain ⟨l, ⟨_, rfl⟩, hl⟩ := hd
  exact hl

lemma L_chain (k : ℕ) :
    (L k).IsChain (fun p q => p = (q + 2) % 10) ∧ ∀ y ∈ (L k).head?, y = 0 := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    rw [L_succ]
    refine ⟨List.isChain_append.mpr ⟨by decide, ih.1, ?_⟩, ?_⟩
    · intro x hx y hy
      simp [B] at hx
      subst hx
      have := ih.2 y hy
      omega
    · intro y hy
      simp [B] at hy
      exact hy.symm

lemma digits_L {k : ℕ} (hk : k ≠ 0) : Nat.digits 10 (Nat.ofDigits 10 (L k)) = L k := by
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro d hd
    have := mem_L hd
    simp [B] at this
    omega
  · intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [L_succ', B]

lemma isRun_L {k : ℕ} (hk : k ≠ 0) : IsRun (Nat.ofDigits 10 (L k)) := by
  unfold IsRun
  rw [digits_L hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [ofDigits_L]
    have := S_pos hk
    omega
  · intro d hd
    have := mem_L hd
    simp [B] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · exact List.isChain_reverse.mpr (L_chain k).1

/-! ### Existence of a run divisible by `n` when `16 ∤ n` and `25 ∤ n` -/

lemma exists_run {n : ℕ} (hn : 1 ≤ n) (h16 : ¬ 16 ∣ n) (h25 : ¬ 25 ∣ n) :
    ∃ x, IsRun x ∧ n ∣ x := by
  obtain ⟨e, n', h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by norm_num)
  have hn' : n' ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨f, m, h5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn' 5 (by norm_num)
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hn'
  have h2m : ¬ 2 ∣ m := fun h => h2 (dvd_mul_of_dvd_right h _)
  have he : e ≤ 3 := by
    by_contra hc
    exact h16 (dvd_mul_of_dvd_left (by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this]
      exact Nat.pow_dvd_pow 2 (by omega)) _)
  have hf : f ≤ 1 := by
    by_contra hc
    exact h25 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by
      have : (25 : ℕ) = 5 ^ 2 := by norm_num
      rw [this]
      exact Nat.pow_dvd_pow 5 (by omega)) _) _)
  have hdiv : 2 ^ e * (5 ^ f * m) ∣ 40 * m := by
    have h8 : 2 ^ e ∣ 8 := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this]
      exact Nat.pow_dvd_pow 2 he
    have h5' : 5 ^ f ∣ 5 := by
      have : (5 : ℕ) = 5 ^ 1 := by norm_num
      conv_rhs => rw [this]
      exact Nat.pow_dvd_pow 5 hf
    have : (40 : ℕ) * m = 8 * (5 * m) := by ring
    rw [this]
    exact mul_dvd_mul h8 (mul_dvd_mul h5' dvd_rfl)
  -- `100000` is coprime to `99999 m`.
  have hcop2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2m
  have hcop5 : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5
  have hcop10 : Nat.Coprime 100000 m := by
    have : (100000 : ℕ) = 2 ^ 5 * 5 ^ 5 := by norm_num
    rw [this]
    exact Nat.coprime_mul_iff_left.2 ⟨hcop2.pow_left 5, hcop5.pow_left 5⟩
  have hcop : Nat.Coprime 100000 (99999 * m) := Nat.Coprime.mul_right (by norm_num) hcop10
  set k := Nat.totient (99999 * m) with hk
  have hk0 : k ≠ 0 := by
    rw [hk]
    exact (Nat.totient_pos.2 (by omega)).ne'
  -- Euler: `100000 ^ k ≡ 1 (mod 99999 m)`, so `m ∣ S k`.
  have h1 : 100000 ^ k ≡ 1 [MOD 99999 * m] := Nat.ModEq.pow_totient hcop
  rw [← S_spec] at h1
  have h1' : 99999 * S k + 1 ≡ 0 + 1 [MOD 99999 * m] := by simpa using h1
  have h3 : 99999 * m ∣ 99999 * S k :=
    (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' 1 h1')
  have h4 : m ∣ S k := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  refine ⟨Nat.ofDigits 10 (L k), isRun_L hk0, ?_⟩
  rw [ofDigits_L]
  refine hdiv.trans ?_
  have : (24680 : ℕ) * S k = 40 * (617 * S k) := by ring
  rw [this]
  exact mul_dvd_mul_left 40 (dvd_mul_of_dvd_right h4 617)

/-! ### The claim -/

lemma a_eq_zero {n : ℕ} (h : ¬ ∃ x, IsRun x ∧ n ∣ x) : a n = 0 := by
  unfold a
  split_ifs
  rfl

lemma a_ne_zero {n : ℕ} (h : ∃ x, IsRun x ∧ n ∣ x) : a n ≠ 0 := by
  unfold a
  split_ifs
  exact (Nat.find_spec h).1.1.ne'

theorem proof : Claim := by
  intro n hn
  constructor
  · intro ha
    by_contra hcon
    simp only [not_or, not_and, not_not] at hcon
    obtain ⟨h25, h16⟩ := hcon
    have hex : ∃ x, IsRun x ∧ n ∣ x := by
      by_cases h : 16 ∣ n
      · exact ⟨80, by decide +kernel, h16 h⟩
      · exact exists_run hn h h25
    exact a_ne_zero hex ha
  · rintro (h25 | ⟨h16, h80⟩)
    · apply a_eq_zero
      rintro ⟨x, hx, hnx⟩
      exact (run_mod hx).1 (dvd_trans h25 hnx)
    · apply a_eq_zero
      rintro ⟨x, hx, hnx⟩
      have h := (run_mod hx).2 (dvd_trans h16 hnx)
      subst h
      exact h80 hnx

end MathsFactory.OeisA062400
