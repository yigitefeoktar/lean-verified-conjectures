import MathsFactory.OeisA381699.Statement

/-!
Proof that the answer to the question in OEIS A381699 is "yes".

Write `n = 2^a * m` with `m` odd; since `10 ∤ n` and `n` is even, `5 ∤ m`, so `gcd(m, 10) = 1`.
We build `N = 2 + 10 * (Y + 10^(j+1) * P)`, whose digits (least significant first) are `2`,
then the `j + 1` digits of `Y`, then the digits of `P`, where `Y` and `P` only use the digits
`1` and `3`:
* `Y` (lemma `two_adic`) makes `2^(j+2) ∣ 5 * Y + 1`, so `2^(j+2) ∣ N`;
* `P` (lemma `mod_m`) is chosen modulo `m` so that `m ∣ N`; here `j + 2` is a multiple of the
  order-like exponent `φ(m)`, so `10^(j+2) ≡ 1 (mod m)`.
Taking `j` large makes `2^a ∣ 2^(j+2)` and `N > n`. This gives `strong` (a multiple `N > n`),
and `proof : Claim` (any positive multiple, `N = n` allowed) follows by dropping `N > n`.
-/

namespace MathsFactory.OeisA381699

/-- All decimal digits of `x` are `1` or `3`. -/
def OT (x : ℕ) : Prop := ∀ d ∈ Nat.digits 10 x, d = 1 ∨ d = 3

lemma OT_append {x y : ℕ} (hx : OT x) (hy : OT y) :
    OT (x + 10 ^ (Nat.digits 10 x).length * y) := by
  intro d hd
  rw [← Nat.digits_append_digits (by norm_num)] at hd
  rcases List.mem_append.1 hd with h | h
  exacts [hx d h, hy d h]

lemma OT_zero : OT 0 := by
  intro d hd
  simp at hd

lemma digits_ten_one : Nat.digits 10 1 = [1] := by norm_num

lemma digits_ten_three : Nat.digits 10 3 = [3] := by norm_num

lemma OT_one : OT 1 := by
  intro d hd
  rw [digits_ten_one, List.mem_singleton] at hd
  omega

lemma OT_three : OT 3 := by
  intro d hd
  rw [digits_ten_three, List.mem_singleton] at hd
  omega

/-- For every odd `t`, some `(j+1)`-digit number with digits `1` and `3` is congruent to `t`
modulo `2^(j+2)`. -/
lemma two_adic (j : ℕ) : ∀ t : ℤ, Odd t → ∃ Y : ℕ, (Nat.digits 10 Y).length = j + 1 ∧ OT Y ∧
    (2 : ℤ) ^ (j + 2) ∣ (Y : ℤ) - t := by
  induction j with
  | zero =>
    intro t ht
    obtain ⟨k, hk⟩ := ht
    by_cases h : (4 : ℤ) ∣ 1 - t
    · refine ⟨1, by rw [digits_ten_one]; rfl, OT_one, ?_⟩
      norm_num
      exact h
    · refine ⟨3, by rw [digits_ten_three]; rfl, OT_three, ?_⟩
      norm_num
      omega
  | succ j ih =>
    intro t ht
    have hev : Even ((10 : ℤ) ^ (j + 1)) := (Int.even_pow.2 ⟨⟨5, by norm_num⟩, by omega⟩)
    obtain ⟨Y, hlen, hOT, q, hq⟩ := ih _ (ht.sub_even hev)
    obtain ⟨w, hw⟩ : Odd ((5 : ℤ) ^ (j + 1)) := Odd.pow ⟨2, by norm_num⟩
    have h10 : (10 : ℤ) ^ (j + 1) = 2 ^ (j + 1) * 5 ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    rcases Int.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨Y + 10 ^ (Nat.digits 10 Y).length * 1, ?_, OT_append hOT OT_one, r, ?_⟩
      · rw [← Nat.digits_append_digits (by norm_num), digits_ten_one, List.length_append, hlen]
        rfl
      · rw [hlen]
        push_cast
        linear_combination hq + 2 ^ (j + 2) * hr
    · refine ⟨Y + 10 ^ (Nat.digits 10 Y).length * 3, ?_, OT_append hOT OT_three, r + w + 1, ?_⟩
      · rw [← Nat.digits_append_digits (by norm_num), digits_ten_three, List.length_append, hlen]
        rfl
      · rw [hlen]
        push_cast
        linear_combination hq + 2 ^ (j + 2) * hr + 2 * h10 + 2 ^ (j + 2) * hw

/-- Concatenating `k` blocks, each `A` or `A + 2` (both with `e` digits `1`/`3`), gives every
value `k * A + 2 * c` with `c ≤ k` modulo `m`, when `10^e ≡ 1 (mod m)`. -/
lemma mod_m_aux (m e A : ℕ) (hA0 : 0 < A) (hA : OT A) (hA2 : OT (A + 2))
    (hlA : (Nat.digits 10 A).length = e) (hlA2 : (Nat.digits 10 (A + 2)).length = e)
    (h10 : (10 : ZMod m) ^ e = 1) :
    ∀ k c : ℕ, c ≤ k → ∃ P : ℕ, OT P ∧ (P : ZMod m) = k * A + 2 * c ∧ (0 < k → 0 < P) := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    exact ⟨0, OT_zero, by simp, fun h => absurd h (lt_irrefl 0)⟩
  | succ k ih =>
    intro c hc
    rcases Nat.lt_or_ge c (k + 1) with h | h
    · obtain ⟨P, hP, hPc, -⟩ := ih c (by omega)
      refine ⟨A + 10 ^ (Nat.digits 10 A).length * P, OT_append hA hP, ?_,
        fun _ => lt_of_lt_of_le hA0 (Nat.le_add_right _ _)⟩
      rw [hlA]
      push_cast
      rw [h10, hPc]
      ring
    · obtain ⟨P, hP, hPc, -⟩ := ih k le_rfl
      have hc' : c = k + 1 := by omega
      subst hc'
      refine ⟨(A + 2) + 10 ^ (Nat.digits 10 (A + 2)).length * P, OT_append hA2 hP, ?_,
        fun _ => by positivity⟩
      rw [hlA2]
      push_cast
      rw [h10, hPc]
      ring

/-- A block: an `e`-digit number `A` with digits `1`/`3` such that `A + 2` is one too
(`A = 11...1`, `A + 2 = 11...13`). -/
lemma block (e : ℕ) (he : 0 < e) : ∃ A : ℕ, 0 < A ∧ OT A ∧ OT (A + 2) ∧
    (Nat.digits 10 A).length = e ∧ (Nat.digits 10 (A + 2)).length = e := by
  set Q := Nat.ofDigits 10 (List.replicate (e - 1) 1) with hQdef
  have hQ : Nat.digits 10 Q = List.replicate (e - 1) 1 := by
    apply Nat.digits_ofDigits _ (by norm_num)
    · intro l hl
      rw [List.eq_of_mem_replicate hl]
      norm_num
    · intro h
      have := List.eq_of_mem_replicate (List.getLast_mem h)
      omega
  have h1 : Nat.digits 10 (1 + 10 * Q) = 1 :: List.replicate (e - 1) 1 := by
    rw [Nat.digits_add 10 (by norm_num) 1 Q (by norm_num) (Or.inl one_ne_zero), hQ]
  have h3 : Nat.digits 10 (1 + 10 * Q + 2) = 3 :: List.replicate (e - 1) 1 := by
    rw [show 1 + 10 * Q + 2 = 3 + 10 * Q by omega,
      Nat.digits_add 10 (by norm_num) 3 Q (by norm_num) (Or.inl (by norm_num)), hQ]
  refine ⟨1 + 10 * Q, by omega, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [h1] at hd
    simp only [List.mem_cons, List.mem_replicate] at hd
    omega
  · intro d hd
    rw [h3] at hd
    simp only [List.mem_cons, List.mem_replicate] at hd
    omega
  · rw [h1, List.length_cons, List.length_replicate]
    omega
  · rw [h3, List.length_cons, List.length_replicate]
    omega

/-- Every residue modulo an odd `m` with `10^e ≡ 1 (mod m)`, `e > 0`, is the residue of a
positive number whose digits are all `1` or `3`. -/
lemma mod_m (m e : ℕ) (hm : Odd m) (he : 0 < e) (h10 : (10 : ZMod m) ^ e = 1) (r : ZMod m) :
    ∃ P : ℕ, OT P ∧ (P : ZMod m) = r ∧ 0 < P := by
  have hm0 : 0 < m := hm.pos
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨A, hA0, hA, hA2, hlA, hlA2⟩ := block e he
  obtain ⟨P, hPOT, hPc, hPpos⟩ :=
    mod_m_aux m e A hA0 hA hA2 hlA hlA2 h10 m (r * (2 : ZMod m)⁻¹).val (ZMod.val_lt _).le
  refine ⟨P, hPOT, ?_, hPpos hm0⟩
  have h2inv : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.2 hm)
    exact_mod_cast this
  rw [hPc, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  calc 2 * (r * 2⁻¹) = r * (2 * 2⁻¹) := by ring
    _ = r := by rw [h2inv, mul_one]

/-- The stronger, nontrivial form: the multiple can also be taken strictly larger than `n`
(the convention the entry uses for `a(n)`). -/
theorem strong : ∀ n : ℕ, Even n → ¬ 10 ∣ n → ∃ N : ℕ, n ∣ N ∧ n < N ∧ OnlyLastEven N := by
  intro n hn h10n
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact h10n (dvd_zero 10)
  have h5n : ¬ 5 ∣ n := by
    obtain ⟨r, hr⟩ := hn
    omega
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hm0 : 0 < m := hm.pos
  have : NeZero m := ⟨hm0.ne'⟩
  have hm5 : ¬ 5 ∣ m := fun h => h5n (Dvd.dvd.mul_left h _)
  have hcop : Nat.Coprime 10 m := by
    have h2 : Nat.Coprime 2 m := Nat.coprime_two_left.2 hm
    have h5 : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 hm5
    exact Nat.Coprime.mul_left h2 h5
  set n := 2 ^ a * m with hn_def
  set e := Nat.totient m with he_def
  have he : 0 < e := Nat.totient_pos.2 hm0
  have h10e : (10 : ZMod m) ^ e = 1 := by
    have := Nat.ModEq.pow_totient hcop
    rw [← ZMod.natCast_eq_natCast_iff] at this
    push_cast at this
    exact this
  -- the exponent `j + 2 = e * (n + 2)`
  set S := e * (n + 2) with hS_def
  have hnS : n + 2 ≤ S := Nat.le_mul_of_pos_left _ he
  set j := S - 2 with hj_def
  have hj : j + 2 = S := by omega
  have han : 2 ^ a ≤ n := Nat.le_mul_of_pos_right _ hm0
  have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
  -- the 2-adic part
  obtain ⟨u, v, huv⟩ : IsCoprime (5 : ℤ) (2 ^ (j + 2)) := IsCoprime.pow_right ⟨1, -2, by norm_num⟩
  have htodd : Odd (-u) := by
    obtain ⟨w, hw⟩ : (2 : ℤ) ∣ 2 ^ (j + 2) := dvd_pow_self 2 (by omega)
    rw [hw] at huv
    have h' : u * 5 + 2 * (v * w) = 1 := by linear_combination huv
    generalize v * w = z at h'
    exact Int.odd_iff.2 (by omega)
  obtain ⟨Y, hYlen, hYOT, hYdvd⟩ := two_adic j (-u) htodd
  -- the part modulo `m`
  obtain ⟨P, hPOT, hP, hPpos⟩ := mod_m m e hm he h10e (-((10 * Y + 2 : ℕ) : ZMod m))
  have h10s : (10 : ZMod m) ^ (j + 1) * 10 = 1 := by
    have : (10 : ZMod m) ^ (j + 2) = 1 := by rw [hj, hS_def, pow_mul, h10e, one_pow]
    rw [← pow_succ]
    exact this
  refine ⟨2 + 10 * (Y + 10 ^ (Nat.digits 10 Y).length * P), ?_, ?_, ?_⟩
  · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm))
    · have hdvd : (2 : ℤ) ^ (j + 2) ∣
          ((2 + 10 * (Y + 10 ^ (Nat.digits 10 Y).length * P) : ℕ) : ℤ) := by
        rw [hYlen]
        push_cast
        obtain ⟨q, hq⟩ := hYdvd
        refine ⟨2 * (5 * q + v) + 5 ^ (j + 2) * P, ?_⟩
        have h10 : (10 : ℤ) ^ (j + 1) * 10 = 2 ^ (j + 2) * 5 ^ (j + 2) := by
          rw [← mul_pow]; ring
        linear_combination 10 * hq - 2 * huv + (P : ℤ) * h10
      have ha : (2 : ℤ) ^ a ∣ 2 ^ (j + 2) := pow_dvd_pow 2 (by omega)
      exact_mod_cast ha.trans hdvd
    · apply (CharP.cast_eq_zero_iff (ZMod m) m _).1
      rw [hYlen]
      push_cast at hP ⊢
      linear_combination (P : ZMod m) * h10s + hP
  · rw [hYlen]
    have h1 : n < 10 ^ n := Nat.lt_pow_self (by norm_num)
    have h2 : 10 ^ n ≤ 10 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 10 ^ (j + 1) ≤ 10 ^ (j + 1) * P := Nat.le_mul_of_pos_right _ hPpos
    omega
  · unfold OnlyLastEven
    rw [Nat.digits_add 10 (by norm_num) 2 _ (by norm_num) (Or.inl (by norm_num)),
      ← Nat.digits_append_digits (by norm_num)]
    dsimp only
    refine ⟨even_two, ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · rcases hYOT x h with rfl | rfl <;> decide
    · rcases hPOT x h with rfl | rfl <;> decide

theorem proof : Claim := fun n hn h10n =>
  let ⟨N, hdvd, _, hN⟩ := strong n hn h10n
  ⟨N, hdvd, hN⟩

end MathsFactory.OeisA381699
