import MathsFactory.OeisA329885.Statement

/-!
Proof of the A329885 claim: for `n ≥ 1`, `A051903 n mod λ n ≠ A051903 n` exactly for
`n = 2, 4, 8, 12, 16, 24, 48, 80, 240`.

Write `E = A051903 n`. The two differ iff `λ n ≤ E`. Every prime power part `p ^ v_p(n)` of `n`
has `λ (p ^ v_p(n)) ∣ λ n`, so `λ (p ^ v_p(n)) ≤ E`.
* The maximum exponent `E` is attained at some prime `p`. For odd `p`,
  `λ (p ^ E) = φ (p ^ E) ≥ 2 ^ E > E`, so `p = 2`, and `λ (2 ^ E) = 2 ^ (E - 2) > E` for
  `E ≥ 5`, so `1 ≤ E ≤ 4`.
* An odd prime `q` with `v_q(n) = f ≥ 1` has `φ (q ^ f) ≤ 4`, so `f = 1` and `q ∈ {3, 5}`.
  Also `3 ∣ n` forces `2 = λ 3 ≤ E` and `5 ∣ n` forces `4 = λ 5 ≤ E`.
* So `n = 2 ^ E * m` with `m ∣ 15`, and the conditions leave exactly the nine values.
Conversely, `λ n ∣ λ 24 = 2` for `n ∣ 24`, `λ n ∣ λ 240 = 4` for `n ∣ 240`, and `2 ^ k ∣ n`
gives `k ≤ E`.
-/

namespace MathsFactory.OeisA329885

open ArithmeticFunction

lemma carmichael_pos' {n : ℕ} (hn : n ≠ 0) : 0 < carmichael n :=
  Nat.pos_of_dvd_of_pos (carmichael_dvd_totient n) (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))

lemma factorization_le_A051903 (n p : ℕ) : n.factorization p ≤ A051903 n := by
  by_cases hp : p ∈ n.primeFactors
  · exact Finset.le_sup (f := n.factorization) hp
  · have : n.factorization p = 0 := by
      by_contra h
      exact hp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h)
    omega

lemma exists_factorization_eq {n : ℕ} (h : 0 < A051903 n) :
    ∃ p ∈ n.primeFactors, n.factorization p = A051903 n := by
  have hne : n.primeFactors.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    simp [A051903, he] at h
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne n.factorization
  exact ⟨p, hp, hpe.symm⟩

lemma le_A051903_of_two_pow_dvd {n k : ℕ} (hn : n ≠ 0) (h : 2 ^ k ∣ n) : k ≤ A051903 n :=
  ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h).trans (factorization_le_A051903 n 2)

lemma lt_two_pow_self' (E : ℕ) : E < 2 ^ E := by
  induction E with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

lemma lt_two_pow_sub_two {E : ℕ} (h : 5 ≤ E) : E < 2 ^ (E - 2) := by
  induction E, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have : m + 1 - 2 = (m - 2) + 1 := by omega
    rw [this, pow_succ]
    omega

lemma two_pow_le_carmichael_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ^ k ≤ carmichael (p ^ k) := by
  rw [carmichael_pow_of_prime_ne_two k hp hp2]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [Nat.totient_prime_pow hp hk]
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  calc 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    _ ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

lemma odd_prime_power_small {q f : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hf : 1 ≤ f)
    (h : carmichael (q ^ f) ≤ 4) : f = 1 ∧ (q = 3 ∨ q = 5) := by
  rw [carmichael_pow_of_prime_ne_two f hq hq2, Nat.totient_prime_pow hq hf] at h
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  have hf1 : f = 1 := by
    by_contra hf1
    have h1 : q ^ 1 ≤ q ^ (f - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * 2 ≤ q ^ (f - 1) * (q - 1) := Nat.mul_le_mul (by simp at h1; omega) (by omega)
    omega
  subst hf1
  simp only [Nat.sub_self, pow_zero, one_mul] at h
  refine ⟨rfl, ?_⟩
  have hq5 : q ≤ 5 := by omega
  interval_cases q
  · left; rfl
  · norm_num at hq
  · right; rfl

lemma carmichael_24 : carmichael 24 = 2 := by
  rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, carmichael_mul (a := 2 ^ 3) (b := 3) (by norm_num),
    carmichael_two_pow_of_ne_two (n := 3) (by norm_num), carmichael_of_prime Nat.prime_three]
  norm_num

lemma carmichael_240 : carmichael 240 = 4 := by
  rw [show (240 : ℕ) = 2 ^ 4 * (3 * 5) by norm_num,
    carmichael_mul (a := 2 ^ 4) (b := 3 * 5) (by norm_num),
    carmichael_mul (a := 3) (b := 5) (by norm_num),
    carmichael_two_pow_of_ne_two (n := 4) (by norm_num), carmichael_of_prime Nat.prime_three,
    carmichael_of_prime (n := 5) (by norm_num)]
  norm_num

/-- The final finite check: `n = 2 ^ E * m` with `1 ≤ E ≤ 4`, `m ∣ 15`, and the conditions
coming from `λ 3 = 2` and `λ 5 = 4`. -/
lemma final_cases (E m : ℕ) (hE1 : 1 ≤ E) (hE4 : E ≤ 4) (hm : m ∣ 15)
    (h3 : 3 ∣ 2 ^ E * m → 2 ≤ E) (h5 : 5 ∣ 2 ^ E * m → 4 ≤ E) :
    2 ^ E * m ∈ ({2, 4, 8, 12, 16, 24, 48, 80, 240} : Finset ℕ) := by
  have hm' : m ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hm, by norm_num⟩
  rw [show Nat.divisors 15 = {1, 3, 5, 15} by decide] at hm'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
  interval_cases E <;> rcases hm' with rfl | rfl | rfl | rfl <;> revert h3 h5 <;> decide

lemma forward {n : ℕ} (hn : n ≠ 0) (h : carmichael n ≤ A051903 n) :
    n ∈ ({2, 4, 8, 12, 16, 24, 48, 80, 240} : Finset ℕ) := by
  obtain ⟨E, hE⟩ : ∃ E, A051903 n = E := ⟨_, rfl⟩
  rw [hE] at h
  have hL : 0 < carmichael n := carmichael_pos' hn
  have hpp : ∀ p, carmichael (p ^ n.factorization p) ≤ E := fun p =>
    (Nat.le_of_dvd hL (carmichael_dvd (Nat.ordProj_dvd n p))).trans h
  obtain ⟨p, hp, hpE⟩ := exists_factorization_eq (n := n) (by omega)
  rw [hE] at hpE
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  -- the maximum exponent is attained at `p = 2`
  have hp2 : p = 2 := by
    by_contra hp2
    have h1 := two_pow_le_carmichael_odd (k := E) hpprime hp2
    have h2 := hpp p
    rw [hpE] at h2
    have h3 := lt_two_pow_self' E
    omega
  subst hp2
  -- `E ≤ 4`
  have hE4 : E ≤ 4 := by
    by_contra hE4
    have h2 := hpp 2
    rw [hpE, carmichael_two_pow_of_ne_two (by omega)] at h2
    have := lt_two_pow_sub_two (E := E) (by omega)
    omega
  have hE1 : 1 ≤ E := by omega
  -- odd prime factors are `3` or `5`, to the first power
  have hodd : ∀ q, q.Prime → q ≠ 2 → 1 ≤ n.factorization q →
      n.factorization q = 1 ∧ (q = 3 ∨ q = 5) :=
    fun q hq hq2 hf => odd_prime_power_small hq hq2 hf ((hpp q).trans hE4)
  have h3 : 3 ∣ n → 2 ≤ E := fun hd => by
    have := Nat.le_of_dvd hL (carmichael_dvd hd)
    rw [carmichael_of_prime Nat.prime_three] at this
    omega
  have h5 : 5 ∣ n → 4 ≤ E := fun hd => by
    have := Nat.le_of_dvd hL (carmichael_dvd hd)
    rw [carmichael_of_prime (n := 5) (by norm_num)] at this
    omega
  -- `n = 2 ^ E * m` with `m` odd
  set m := n / 2 ^ n.factorization 2 with hmdef
  have hnm : n = 2 ^ E * m := by
    rw [← hpE]
    exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hm2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn
  -- `m ∣ 15`
  have hm15 : m ∣ 15 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact hm2 ((dvd_pow_self 2 (by omega)).trans hqk)
    have hqn : q ^ k ∣ n := hqk.trans (hnm ▸ Dvd.intro_left _ rfl)
    have hkle : k ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn).mp hqn
    obtain ⟨hf1, hq35⟩ := hodd q hq hq2 (by omega)
    have hk1 : k = 1 := by omega
    subst hk1
    rcases hq35 with rfl | rfl <;> norm_num
  rw [hnm] at h3 h5 ⊢
  exact final_cases E m hE1 hE4 hm15 h3 h5

lemma backward {n : ℕ} (h : n ∈ ({2, 4, 8, 12, 16, 24, 48, 80, 240} : Finset ℕ)) :
    carmichael n ≤ A051903 n := by
  have h24 : ∀ n, n ∣ 24 → 2 ^ 2 ∣ n → carmichael n ≤ A051903 n := fun n h1 h2 => by
    have hn : n ≠ 0 := by rintro rfl; norm_num at h1
    have hd := carmichael_dvd h1
    rw [carmichael_24] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    have := le_A051903_of_two_pow_dvd hn h2
    omega
  have h240 : ∀ n, n ∣ 240 → 2 ^ 4 ∣ n → carmichael n ≤ A051903 n := fun n h1 h2 => by
    have hn : n ≠ 0 := by rintro rfl; norm_num at h1
    have hd := carmichael_dvd h1
    rw [carmichael_240] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    have := le_A051903_of_two_pow_dvd hn h2
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [carmichael_two]
    exact le_A051903_of_two_pow_dvd (k := 1) (by norm_num) (by norm_num)
  · exact h24 4 (by norm_num) (by norm_num)
  · exact h24 8 (by norm_num) (by norm_num)
  · exact h24 12 (by norm_num) (by norm_num)
  · exact h240 16 (by norm_num) (by norm_num)
  · exact h24 24 (by norm_num) (by norm_num)
  · exact h240 48 (by norm_num) (by norm_num)
  · exact h240 80 (by norm_num) (by norm_num)
  · exact h240 240 (by norm_num) (by norm_num)

theorem proof : Claim := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hL := carmichael_pos' hn0
  have key : a n ≠ A051903 n ↔ carmichael n ≤ A051903 n := by
    unfold a
    constructor
    · intro h
      by_contra h'
      exact h (Nat.mod_eq_of_lt (by omega))
    · intro h h'
      have := Nat.mod_lt (A051903 n) hL
      omega
  rw [key]
  exact ⟨forward hn0, backward⟩

end MathsFactory.OeisA329885
