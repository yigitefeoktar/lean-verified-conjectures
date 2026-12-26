import MathsFactory.OeisA341691.Statement

/-!
Proof of Sigrist's formula for OEIS A341691: `a(n) = n - a(n - A006519(n))` for `n > 0`.

Write `x ⊆ n` for `n &&& x = x` (the binary 1's of `x` are among those of `n`).

1. `a n ⊆ n` (`land_a`): `a n = n - a k` with `a k ⊆ n`, and removing a submask keeps a submask.
2. For odd `n`, the chosen `k` is `n - 1`, so `a n = n - a (n - 1)`, and `a n` is odd (`a_odd`).
3. `a (2 n) = 2 a n` (`a_two_mul`): for odd `j`, `a j` is odd, so it is not a submask of `2 n`;
   for even `j = 2 j'`, `a j = 2 a j'` (induction) and `2 x ⊆ 2 n ↔ x ⊆ n`.
4. Write `n = 2 m` or `n` odd and induct.
-/

namespace MathsFactory.OeisA341691

/-! ### Bit facts -/

/-- Removing a submask: if `x ⊆ n` then `n ^^^ x + x = n`. -/
theorem xor_add_of_land (n : ℕ) : ∀ x : ℕ, n &&& x = x → (n ^^^ x) + x = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hx : x = 0 := by rw [← h, Nat.zero_and]
      subst hx
      rfl
    · have hdiv : n / 2 &&& x / 2 = x / 2 := by rw [← Nat.and_div_two, h]
      have ih' := ih (n / 2) (by omega) (x / 2) hdiv
      have hmod : x % 2 = 1 → n % 2 = 1 := by
        intro hx
        have : (n &&& x) % 2 = 1 := by rw [h]; exact hx
        exact (Nat.and_mod_two_eq_one.1 this).1
      have hxd : (n ^^^ x) / 2 = n / 2 ^^^ x / 2 := Nat.xor_div_two
      have hxm := @Nat.xor_mod_two_eq_one n x
      have e1 := Nat.mod_add_div (n ^^^ x) 2
      have e2 := Nat.mod_add_div n 2
      have e3 := Nat.mod_add_div x 2
      have h2n := Nat.mod_two_eq_zero_or_one n
      have h2x := Nat.mod_two_eq_zero_or_one x
      have h2y := Nat.mod_two_eq_zero_or_one (n ^^^ x)
      rcases h2n with h2n | h2n <;> rcases h2x with h2x | h2x <;>
        rcases h2y with h2y | h2y <;> simp_all <;> omega

/-- If `x ⊆ n` then `n - x ⊆ n`. -/
theorem land_sub_of_land {n x : ℕ} (h : n &&& x = x) : n &&& (n - x) = n - x := by
  have h1 := xor_add_of_land n x h
  have h2 : n - x = n ^^^ x := by omega
  rw [h2]
  apply Nat.eq_of_testBit_eq
  intro i
  have hb : x.testBit i = true → n.testBit i = true := by
    intro hx
    have : (n &&& x).testBit i = true := by rw [h]; exact hx
    rw [Nat.testBit_and] at this
    exact (Bool.and_eq_true _ _ ▸ this).1
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases hn : n.testBit i <;> cases hx : x.testBit i <;> simp_all

/-- Doubling both sides of an AND. -/
theorem two_mul_land_two_mul (n x : ℕ) : (2 * n) &&& (2 * x) = 2 * (n &&& x) := by
  have h1 : (2 * n &&& 2 * x) / 2 = n &&& x := by
    rw [Nat.and_div_two, Nat.mul_div_cancel_left n two_pos, Nat.mul_div_cancel_left x two_pos]
  have h2 : (2 * n &&& 2 * x) % 2 ≠ 1 := by
    rw [Ne, Nat.and_mod_two_eq_one]
    omega
  omega

theorem two_mul_sub_iff (n x : ℕ) : (2 * n) &&& (2 * x) = 2 * x ↔ n &&& x = x := by
  rw [two_mul_land_two_mul]
  omega

/-- An odd number is never a submask of an even one. -/
theorem not_land_of_odd {m x : ℕ} (hm : m % 2 = 0) (hx : x % 2 = 1) : m &&& x ≠ x := by
  intro h
  have : (m &&& x) % 2 = 1 := by rw [h]; exact hx
  have := (Nat.and_mod_two_eq_one.1 this).1
  omega

/-- A submask of an even number is even. -/
theorem even_of_land {m x : ℕ} (hm : m % 2 = 0) (h : m &&& x = x) : x % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact hx
  · exact absurd h (not_land_of_odd hm hx)

/-- For odd `n`, `n - 1 ⊆ n`. -/
theorem land_pred_of_odd {n : ℕ} (hn : n % 2 = 1) : n &&& (n - 1) = n - 1 := by
  have h1 : (n &&& (n - 1)) / 2 = (n - 1) / 2 := by
    have : (n - 1) / 2 = n / 2 := by omega
    rw [Nat.and_div_two, this, Nat.and_self]
  have h2 : (n &&& (n - 1)) % 2 ≠ 1 := by
    rw [Ne, Nat.and_mod_two_eq_one]
    omega
  omega

/-! ### The prefix list and the recursion -/

theorem findGreatest_congr' {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] :
    ∀ n : ℕ, (∀ k ≤ n, (P k ↔ Q k)) → Nat.findGreatest P n = Nat.findGreatest Q n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ,
      findGreatest_congr' n (fun k hk => h k (by omega))]
    by_cases hp : P (n + 1)
    · simp [hp, (h (n + 1) le_rfl).1 hp]
    · have hq : ¬Q (n + 1) := fun hq => hp ((h (n + 1) le_rfl).2 hq)
      simp [hp, hq]

theorem length_vals : ∀ n : ℕ, (vals n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [vals, length_vals n]

theorem getD_vals_succ (n k : ℕ) (hk : k ≤ n) :
    (vals (n + 1)).getD k 0 = (vals n).getD k 0 := by
  simp only [vals]
  rw [List.getD_append _ _ _ _ (by rw [length_vals]; omega)]

theorem getD_vals {k n : ℕ} (hk : k ≤ n) : (vals n).getD k 0 = a k := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hkn ih => rw [getD_vals_succ n k hkn, ih]

theorem a_zero : a 0 = 0 := rfl

theorem a_succ (n : ℕ) :
    a (n + 1) = (n + 1) - a (Nat.findGreatest (fun k => (n + 1) &&& a k = a k) n) := by
  have hcongr : Nat.findGreatest (fun k => (n + 1) &&& (vals n).getD k 0 = (vals n).getD k 0) n
      = Nat.findGreatest (fun k => (n + 1) &&& a k = a k) n :=
    findGreatest_congr' n (fun k hk => by rw [getD_vals hk])
  have hle := Nat.findGreatest_le (P := fun k => (n + 1) &&& a k = a k) n
  have hlast : a (n + 1) = (n + 1) - (vals n).getD
      (Nat.findGreatest (fun k => (n + 1) &&& (vals n).getD k 0 = (vals n).getD k 0) n) 0 := by
    unfold a
    simp only [vals]
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals])]
    simp [length_vals]
  rw [hlast, hcongr, getD_vals hle]

/-- The defining property of `a m` for `m > 0`, through the chosen index `k`. -/
theorem exists_k {m : ℕ} (hm : 0 < m) :
    ∃ k, k < m ∧ m &&& a k = a k ∧ (∀ j, k < j → j < m → m &&& a j ≠ a j) ∧
      a m = m - a k := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨Nat.findGreatest (fun k => (n + 1) &&& a k = a k) n, ?_, ?_, ?_, a_succ n⟩
  · have := Nat.findGreatest_le (P := fun k => (n + 1) &&& a k = a k) n
    omega
  · exact Nat.findGreatest_spec (P := fun k => (n + 1) &&& a k = a k) (Nat.zero_le n)
      (by rw [a_zero, Nat.and_zero])
  · intro j hj hjm
    exact Nat.findGreatest_is_greatest (P := fun k => (n + 1) &&& a k = a k) hj (by omega)

/-- Any index with the defining property is the chosen one. -/
theorem a_eq_of {m k : ℕ} (hkm : k < m) (hk : m &&& a k = a k)
    (hmax : ∀ j, k < j → j < m → m &&& a j ≠ a j) : a m = m - a k := by
  obtain ⟨k', hk'm, hk', hmax', ha⟩ := exists_k (m := m) (by omega)
  have : k' = k := by
    rcases lt_trichotomy k' k with h | h | h
    · exact absurd hk (hmax' k h hkm)
    · exact h
    · exact absurd hk' (hmax k' h hk'm)
  rw [ha, this]

/-! ### The three steps -/

theorem land_a (n : ℕ) : n &&& a n = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [a_zero, Nat.and_zero]
  · obtain ⟨k, -, hk, -, ha⟩ := exists_k hn
    rw [ha]
    exact land_sub_of_land hk

theorem a_le (n : ℕ) : a n ≤ n := by
  have := @Nat.and_le_left n (a n)
  rw [land_a] at this
  exact this

theorem a_odd {n : ℕ} (hn : n % 2 = 1) : a n = n - a (n - 1) ∧ a n % 2 = 1 := by
  have hsub : n &&& a (n - 1) = a (n - 1) := by
    rw [← land_a (n - 1), ← Nat.and_assoc, land_pred_of_odd hn]
  have ha : a n = n - a (n - 1) := a_eq_of (by omega) hsub (fun j hj hjn => by omega)
  refine ⟨ha, ?_⟩
  have heven : a (n - 1) % 2 = 0 := even_of_land (by omega) (land_a (n - 1))
  have hle := a_le (n - 1)
  omega

theorem a_two_mul (n : ℕ) : a (2 * n) = 2 * a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · obtain ⟨k, hkn, hk, hmax, ha⟩ := exists_k hn
      have hk2 : 2 * n &&& a (2 * k) = a (2 * k) := by
        rw [ih k hkn, two_mul_sub_iff]
        exact hk
      have hmax2 : ∀ j, 2 * k < j → j < 2 * n → 2 * n &&& a j ≠ a j := by
        intro j hj hjn
        rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
        · obtain ⟨j', rfl⟩ : ∃ j', j = 2 * j' := ⟨j / 2, by omega⟩
          rw [ih j' (by omega), Ne, two_mul_sub_iff]
          exact hmax j' (by omega) (by omega)
        · exact not_land_of_odd (by omega) (a_odd hj2).2
      rw [a_eq_of (by omega) hk2 hmax2, ih k hkn, ha]
      omega

/-! ### A006519 -/

theorem A006519_odd {n : ℕ} (hn : n % 2 = 1) : A006519 n = 1 := by
  unfold A006519
  have : Nat.findGreatest (fun e => 2 ^ e ∣ n) n = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro e he _ hdvd
    have h2 : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans hdvd
    omega
  rw [this, pow_zero]

theorem A006519_two_mul {n : ℕ} (hn : 0 < n) : A006519 (2 * n) = 2 * A006519 n := by
  unfold A006519
  have hspec : 2 ^ Nat.findGreatest (fun e => 2 ^ e ∣ n) n ∣ n :=
    Nat.findGreatest_spec (P := fun e => 2 ^ e ∣ n) (Nat.zero_le n) (by simp)
  have hle := Nat.findGreatest_le (P := fun e => 2 ^ e ∣ n) n
  have : Nat.findGreatest (fun e => 2 ^ e ∣ 2 * n) (2 * n)
      = Nat.findGreatest (fun e => 2 ^ e ∣ n) n + 1 := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => ?_, ?_⟩
    · rw [pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left 2 hspec
    · intro j hj hj2 hdvd
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, mul_comm] at hdvd
      have hd : 2 ^ j' ∣ n := Nat.dvd_of_mul_dvd_mul_left two_pos hdvd
      have hj'n : j' ≤ n := by
        have h1 := Nat.le_of_dvd hn hd
        have h2 := Nat.lt_two_pow_self (n := j')
        omega
      exact Nat.findGreatest_is_greatest (P := fun e => 2 ^ e ∣ n) (by omega) hj'n hd
  rw [this, pow_succ, mul_comm]

/-! ### The claim -/

theorem proof : Claim := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 0 < m := by omega
      have ihm := ih m (by omega) hm
      have hdvd : A006519 m ≤ m := by
        unfold A006519
        exact Nat.le_of_dvd hm
          (Nat.findGreatest_spec (P := fun e => 2 ^ e ∣ m) (Nat.zero_le m) (by simp))
      rw [A006519_two_mul hm, a_two_mul, ihm,
        show 2 * m - 2 * A006519 m = 2 * (m - A006519 m) by omega, a_two_mul]
      omega
    · rw [A006519_odd h2]
      exact (a_odd h2).1

end MathsFactory.OeisA341691
