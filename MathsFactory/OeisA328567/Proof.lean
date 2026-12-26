import MathsFactory.OeisA328567.Statement

/-!
Proof of Sigrist's formula for A328567: a(n) = n * (2^(1 + A070940(n)) - 1).

Plan (see `problems/oeis-A328567/notes/claude.md`):
1. Translate the digit-list wording into arithmetic: striking index `i` of `x` gives
   `s x i = x / 2^(i+1) * 2^i + x % 2^i`, index `i` is a trailing zero iff `x % 2^(i+1) = 0`,
   and `i` is an index of the expansion iff `2^i ≤ x` (`good_iff`).
2. Doubling: if `x` is good for `k`, then `2x` is good for `2k` (append a zero). Halving: if
   `2u` is good for `n`, the struck index is not `0`, and striking one index lower in `u`
   gives half the result. So `2u` good for `2k` gives `u` good for `k`, and for odd `m`,
   `2u` good for `m` gives `u` good for `m`.
3. Core: for odd `m` and odd `x` good for `m`, `x ≥ m (2P - 1)` where `P = 2^L`, `L` the bit
   length of `m` (so `m < P ≤ 2m`).
4. Witness: `m (2P - 1)` is good for odd `m` (strike index `L`).
5. Strong induction on `n` (halving `n` while it is even) and on `x` (for odd `m`).
-/

namespace MathsFactory.OeisA328567

/-! ### Step 1: arithmetic form -/

lemma digits_two_pos {x : ℕ} (hx : 0 < x) : Nat.digits 2 x = x % 2 :: Nat.digits 2 (x / 2) :=
  Nat.digits_def' (by norm_num) hx

/-- Striking out index `i` of `x`, in arithmetic form. -/
def s (x i : ℕ) : ℕ := x / 2 ^ (i + 1) * 2 ^ i + x % 2 ^ i

lemma strike_eq (i : ℕ) : ∀ x, strike x i = s x i := by
  induction i with
  | zero =>
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [strike, s]
    · rw [strike, digits_two_pos hx, List.eraseIdx_cons_zero, Nat.ofDigits_digits]
      simp [s, Nat.mod_one]
  | succ i ih =>
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [strike, s]
    · have h := ih (x / 2)
      rw [strike] at h
      rw [strike, digits_two_pos hx, List.eraseIdx_cons_succ, Nat.ofDigits_cons, h]
      have h1 : x / 2 / 2 ^ (i + 1) = x / 2 ^ (i + 1 + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have h2 : x % 2 ^ (i + 1) = x % 2 + 2 * (x / 2 % 2 ^ i) := by
        rw [pow_succ', Nat.mod_mul]
      rw [s, s, h1, h2]
      ring

lemma take_zero_iff (k : ℕ) : ∀ x, (∀ d ∈ (Nat.digits 2 x).take k, d = 0) ↔ x % 2 ^ k = 0 := by
  induction k with
  | zero => intro x; simp [Nat.mod_one]
  | succ k ih =>
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [digits_two_pos hx, List.take_succ_cons, List.forall_mem_cons, ih, pow_succ',
        Nat.mod_mul]
      generalize x / 2 % 2 ^ k = u
      omega

/-- `Good`, in arithmetic form. -/
def G (n x : ℕ) : Prop :=
  0 < x ∧ n ∣ x ∧ ∃ i, 2 ^ i ≤ x ∧ x % 2 ^ (i + 1) ≠ 0 ∧ s x i ≠ 0 ∧ n ∣ s x i

lemma good_iff (n x : ℕ) : Good n x ↔ G n x := by
  unfold Good G IsTrailingZero
  simp only [Nat.lt_digits_length_iff (by norm_num : 1 < 2), take_zero_iff, strike_eq]

/-! ### Step 2: doubling and halving -/

lemma s_double (u i : ℕ) : s (2 * u) (i + 1) = 2 * s u i := by
  have h1 : 2 * u / 2 ^ (i + 1 + 1) = u / 2 ^ (i + 1) := by
    rw [pow_succ' 2 (i + 1), Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have h2 : 2 * u % 2 ^ (i + 1) = 2 * (u % 2 ^ i) := by
    rw [pow_succ', Nat.mul_mod_mul_left]
  rw [s, s, h1, h2, pow_succ]
  ring

lemma mod_double (u i : ℕ) : 2 * u % 2 ^ (i + 1 + 1) = 2 * (u % 2 ^ (i + 1)) := by
  rw [pow_succ' 2 (i + 1), Nat.mul_mod_mul_left]

lemma G_double {k x : ℕ} (h : G k x) : G (2 * k) (2 * x) := by
  obtain ⟨hx, hd, i, hi, ht, hs0, hsd⟩ := h
  refine ⟨by omega, Nat.mul_dvd_mul_left 2 hd, i + 1, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ']; omega
  · rw [mod_double]; omega
  · rw [s_double]; omega
  · rw [s_double]; exact Nat.mul_dvd_mul_left 2 hsd

lemma half {n u : ℕ} (h : G n (2 * u)) :
    0 < u ∧ n ∣ 2 * u ∧ ∃ i, 2 ^ i ≤ u ∧ u % 2 ^ (i + 1) ≠ 0 ∧ s u i ≠ 0 ∧ n ∣ 2 * s u i := by
  obtain ⟨hx, hd, i, hi, ht, hs0, hsd⟩ := h
  refine ⟨by omega, hd, ?_⟩
  cases i with
  | zero => simp at ht
  | succ j =>
    refine ⟨j, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ'] at hi; omega
    · rw [mod_double] at ht; omega
    · rw [s_double] at hs0; omega
    · rwa [s_double] at hsd

lemma half_even {k u : ℕ} (h : G (2 * k) (2 * u)) : G k u := by
  obtain ⟨hu, hd, i, hi, ht, hs0, hsd⟩ := half h
  exact ⟨hu, Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, i, hi, ht, hs0,
    Nat.dvd_of_mul_dvd_mul_left (by norm_num) hsd⟩

lemma half_odd {m u : ℕ} (hm : Odd m) (h : G m (2 * u)) : G m u := by
  obtain ⟨hu, hd, i, hi, ht, hs0, hsd⟩ := half h
  have hc : m.Coprime 2 := Nat.coprime_two_right.mpr hm
  exact ⟨hu, (hc.dvd_mul_left).mp hd, i, hi, ht, hs0, (hc.dvd_mul_left).mp hsd⟩

/-! ### Step 3: the core inequality for odd `m` and odd `x` -/

/-- Powers of two: if `m < 2^i` and `2^L ≤ 2m`, then `2^L ≤ 2^i`. -/
lemma pow_le_of {m i L : ℕ} (h1 : m < 2 ^ i) (h2 : 2 ^ L ≤ 2 * m) : L ≤ i := by
  by_contra hc
  have : 2 ^ (i + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at this
  omega

theorem core {m x : ℕ} (hm : Odd m) (hx : Odd x) (h : G m x) :
    m * (2 ^ (1 + (Nat.digits 2 m).length) - 1) ≤ x := by
  obtain ⟨-, hdx, i, hi, -, hs0, hds⟩ := h
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hmP : m < 2 ^ (Nat.digits 2 m).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hPm : 2 ^ (Nat.digits 2 m).length ≤ 2 * m :=
    Nat.base_pow_length_digits_le 2 m (by norm_num) hm0
  have hgoal : 2 ^ (1 + (Nat.digits 2 m).length) = 2 * 2 ^ (Nat.digits 2 m).length := by
    rw [pow_add, pow_one]
  rw [hgoal]
  generalize hL : (Nat.digits 2 m).length = L at hmP hPm
  have hP1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  -- if m < 2^i then 2^L ≤ 2^i, and either 2^L = 2^i or 2 * 2^L ≤ 2^i
  have hPQ : m < 2 ^ i → 2 ^ L ≤ 2 ^ i ∧ (2 ^ L = 2 ^ i ∨ 2 * 2 ^ L ≤ 2 ^ i) := by
    intro hmQ
    have hLi : L ≤ i := pow_le_of hmQ hPm
    rcases Nat.eq_or_lt_of_le hLi with hLe | hLt
    · subst hLe; exact ⟨le_rfl, Or.inl rfl⟩
    · have : 2 ^ (L + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hLt
      rw [pow_succ] at this
      exact ⟨by omega, Or.inr (by omega)⟩
  generalize hP : 2 ^ L = P at hmP hPm hP1 hPQ ⊢
  -- decompose x around index i: x = 2Q * A + (B + Q * b), y = A * Q + B
  have e1 : x = 2 ^ (i + 1) * (x / 2 ^ (i + 1)) + x % 2 ^ (i + 1) := (Nat.div_add_mod x _).symm
  have e2 : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) := by
    rw [pow_succ, Nat.mod_mul]
  rw [e2] at e1
  have hB : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  have hb : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  unfold s at hs0 hds
  have hcop : m.Coprime (2 ^ i) := Nat.Coprime.pow_right i (Nat.coprime_two_right.mpr hm)
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
  generalize x / 2 ^ (i + 1) = A at e1 hs0 hds
  generalize x % 2 ^ i = B at e1 hB hs0 hds
  generalize x / 2 ^ i % 2 = b at e1 hb
  rw [hpow] at e1
  clear e2 hpow
  have hi01 : i = 0 ∨ 1 ≤ i := by omega
  generalize hQ : 2 ^ i = Q at e1 hB hs0 hds hi hcop hPQ
  -- x = y + Q (A + b), so m ∣ A + b
  have hQAb : m ∣ Q * (A + b) := by
    have : x = (A * Q + B) + Q * (A + b) := by rw [e1]; ring
    rw [this] at hdx
    exact (Nat.dvd_add_right hds).mp hdx
  have hAb : m ∣ A + b := (hcop.dvd_mul_left).mp hQAb
  rcases hi01 with hi0 | hi1
  · -- i = 0: then m = 1
    have hQ1 : Q = 1 := by rw [← hQ, hi0, pow_zero]
    subst hQ1
    have hB0 : B = 0 := by omega
    subst hB0
    have hb1 : b = 1 := by
      obtain ⟨r, hr⟩ := hx
      omega
    subst hb1
    have hds' : m ∣ A := by simpa using hds
    have : m ∣ 1 := (Nat.dvd_add_right hds').mp hAb
    have hm1 : m = 1 := Nat.dvd_one.mp this
    subst hm1
    have hA : A ≠ 0 := by simpa using hs0
    omega
  · -- i ≥ 1: Q is even, so B is odd
    have hQ2 : Q = 2 * 2 ^ (i - 1) := by
      rw [← hQ, ← pow_succ']; congr 1; omega
    have hBodd : B % 2 = 1 := by
      obtain ⟨r, hr⟩ := hx
      rw [hQ2] at e1
      have : x = 2 * (2 ^ (i - 1) * A * 2 + 2 ^ (i - 1) * b) + B := by rw [e1]; ring
      omega
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · -- b = 0: m ∣ A and m ∣ B
      simp only [add_zero, mul_zero] at e1 hAb
      have hmB : m ∣ B := (Nat.dvd_add_right (Dvd.dvd.mul_right hAb _)).mp hds
      have hmB' : m ≤ B := Nat.le_of_dvd (by omega) hmB
      have hA0 : A ≠ 0 := by
        rintro rfl
        simp only [mul_zero, zero_add] at e1
        omega
      have hmA : m ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hAb
      obtain ⟨hPQ', -⟩ := hPQ (by omega)
      have h1 : m * (2 * P - 1) ≤ m * (2 * P) := Nat.mul_le_mul_left _ (by omega)
      have h2 : m * (2 * P) ≤ A * (2 * Q) := Nat.mul_le_mul hmA (Nat.mul_le_mul_left _ hPQ')
      rw [e1]
      nlinarith
    · -- b = 1: m ∣ A + 1 and m ∣ Q - B
      have hQB : m ∣ Q - B := by
        have : Q * (A + 1) = (A * Q + B) + (Q - B) := by
          zify [hB.le]; ring
        rw [this] at hQAb
        exact (Nat.dvd_add_right hds).mp hQAb
      have hmQB : m ≤ Q - B := Nat.le_of_dvd (by omega) hQB
      have hmA : m ≤ A + 1 := Nat.le_of_dvd (by omega) hAb
      obtain ⟨hPQ', hcase⟩ := hPQ (by omega)
      have hsub : m * (2 * P - 1) + m = m * (2 * P) := by
        rw [← Nat.mul_succ]; congr 1; omega
      suffices m * (2 * P) ≤ x + m by omega
      have ha : Q * m ≤ Q * (A + 1) := Nat.mul_le_mul_left Q hmA
      rcases hcase with hPe | hP2
      · -- Q = P: then Q - B = m, so x = 2Q(A + 1) - m
        obtain ⟨t, ht⟩ := hQB
        have ht1 : t = 1 := by
          rcases Nat.lt_or_ge t 2 with h | h
          · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
            · rw [mul_zero] at ht; omega
            · rfl
          · have : m * 2 ≤ m * t := Nat.mul_le_mul_left _ h
            omega
        subst ht1
        subst hPe
        have hBm : B + m = P := by omega
        rw [e1]
        nlinarith
      · -- 2P ≤ Q
        have hc : 2 * P * m ≤ Q * m := Nat.mul_le_mul_right m hP2
        have he : Q * 1 ≤ Q * m := Nat.mul_le_mul_left Q hm1
        rw [e1]
        nlinarith

/-! ### Step 4: the witness for odd `m` -/

lemma divmod_eq {r q d : ℕ} (hr : r < d) : (r + q * d) / d = q ∧ (r + q * d) % d = r := by
  constructor
  · rw [Nat.add_mul_div_right _ _ (by omega : 0 < d), Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem witness {m : ℕ} (hm : Odd m) :
    G m (m * (2 ^ (1 + (Nat.digits 2 m).length) - 1)) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hmP : m < 2 ^ (Nat.digits 2 m).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hgoal : 2 ^ (1 + (Nat.digits 2 m).length) = 2 * 2 ^ (Nat.digits 2 m).length := by
    rw [pow_add, pow_one]
  rw [hgoal]
  generalize hL : (Nat.digits 2 m).length = L at hmP
  have hP1 : m + 1 ≤ 2 ^ L := hmP
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  -- x = (2P - m) + (m - 1) * 2P = (P - m) + (2m - 1) * P
  have ex1 : m * (2 * 2 ^ L - 1) = (2 * 2 ^ L - m) + (m - 1) * (2 * 2 ^ L) := by
    zify [hm1, hP1, (by omega : 1 ≤ 2 * 2 ^ L), (by omega : m ≤ 2 * 2 ^ L)]
    ring
  have ex2 : m * (2 * 2 ^ L - 1) = (2 ^ L - m) + (2 * m - 1) * 2 ^ L := by
    zify [hm1, hP1, (by omega : 1 ≤ 2 * 2 ^ L), (by omega : m ≤ 2 ^ L),
      (by omega : 1 ≤ 2 * m)]
    ring
  obtain ⟨hdiv, hmod⟩ := divmod_eq (q := m - 1) (by omega : 2 * 2 ^ L - m < 2 * 2 ^ L)
  obtain ⟨-, hmod'⟩ := divmod_eq (q := 2 * m - 1) (by omega : 2 ^ L - m < 2 ^ L)
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
  have hq : m * (2 * 2 ^ L - 1) / (2 * 2 ^ L) = m - 1 := by rw [ex1]; exact hdiv
  have hr : m * (2 * 2 ^ L - 1) % 2 ^ L = 2 ^ L - m := by rw [ex2]; exact hmod'
  have hsval : s (m * (2 * 2 ^ L - 1)) L = m * (2 ^ L - 1) := by
    unfold s
    rw [hpow, hq, hr]
    zify [hm1, hP1, (by omega : 1 ≤ 2 ^ L), (by omega : m ≤ 2 ^ L)]
    ring
  refine ⟨?_, Dvd.intro _ rfl, L, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) (by omega)
  · have : 1 * 2 ^ L ≤ m * (2 * 2 ^ L - 1) := Nat.mul_le_mul hm1 (by omega)
    omega
  · rw [hpow, ex1, hmod]; omega
  · rw [hsval]; exact Nat.mul_ne_zero hm0 (by omega)
  · rw [hsval]; exact Dvd.intro _ rfl

/-! ### Step 5: assembling -/

/-- The value of the formula. -/
def F (n : ℕ) : ℕ := n * (2 ^ (1 + A070940 n) - 1)

lemma A070940_double {k : ℕ} (hk : 0 < k) : A070940 (2 * k) = A070940 k := by
  unfold A070940
  rw [digits_two_pos (by omega : 0 < 2 * k)]
  simp [Nat.mul_mod_right]

lemma A070940_odd {m : ℕ} (hm : Odd m) : A070940 m = (Nat.digits 2 m).length := by
  unfold A070940
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [digits_two_pos hm.pos, hm2]
  simp

lemma F_double {k : ℕ} (hk : 0 < k) : F (2 * k) = 2 * F k := by
  unfold F
  rw [A070940_double hk]
  ring

theorem lower_odd {m : ℕ} (hm : Odd m) :
    ∀ x, G m x → m * (2 ^ (1 + (Nat.digits 2 m).length) - 1) ≤ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h
    rcases Nat.even_or_odd x with ⟨u, rfl⟩ | hx
    · have h' : G m (2 * u) := by rwa [two_mul]
      have hu := half_odd hm h'
      have hu0 : 0 < u := hu.1
      exact le_trans (ih u (by omega) hu) (by omega)
    · exact core hm hx h

theorem lower (n : ℕ) : 0 < n → ∀ x, G n x → F n ≤ x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn x h
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn'
    · have hk : 0 < k := by omega
      have h2x : 2 ∣ x := dvd_trans ⟨k, by ring⟩ h.2.1
      obtain ⟨u, rfl⟩ := h2x
      have h' : G (2 * k) (2 * u) := by rwa [two_mul k]
      have hu := ih k (by omega) hk u (half_even h')
      rw [← two_mul, F_double hk]
      omega
    · unfold F
      rw [A070940_odd hn']
      exact lower_odd hn' x h

theorem upper (n : ℕ) : 0 < n → G n (F n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hn'
    · have hk : 0 < k := by omega
      rw [← two_mul, F_double hk]
      exact G_double (ih k (by omega) hk)
    · unfold F
      rw [A070940_odd hn']
      exact witness hn'

theorem proof : Claim := by
  intro n hn
  have hup : Good n (F n) := (good_iff n _).mpr (upper n hn)
  apply le_antisymm
  · exact Nat.sInf_le hup
  · exact le_csInf ⟨_, hup⟩ (fun x hx => lower n hn x ((good_iff n x).mp hx))

end MathsFactory.OeisA328567
