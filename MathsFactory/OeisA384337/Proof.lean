import MathsFactory.OeisA384337.Statement

/-!
Proof that no term of OEIS A384337 is divisible by `4`: the answer to the entry's question
"Are there any terms divisible by 4?" is "no".

Let `J(a | n)` be the Jacobi symbol. Suppose `k ∣ m ^ 3 + 1`, `m ∣ k ^ 3 + 1` and `4 ∣ k`
(the condition `k < m` is not needed). Then `gcd(k, m) = 1`. Write `k = 2 ^ e * u` with `u` odd;
then `e ≥ 2`.
1. `4 ∣ k ∣ m ^ 3 + 1` forces `m ≡ 3 (mod 4)`; in particular `m` is odd.
2. `m ∣ k ^ 3 + 1` means `-k ^ 3 ≡ 1 (mod m)`, so `1 = J(-k ^ 3 | m) = J(-1 | m) * J(k | m)`
   (as `J(k | m) ^ 2 = 1`). Since `J(-1 | m) = -1`, `J(k | m) = -1`.
3. In the same way `u ∣ m ^ 3 + 1` gives `J(-1 | u) * J(m | u) = 1`, and quadratic
   reciprocity with `m ≡ 3 (mod 4)` turns this into `J(u | m) = 1` (both when `u ≡ 1` and when
   `u ≡ 3 (mod 4)`).
4. `J(2 ^ e | m) = J(2 | m) ^ e = 1`: if `m ≡ 7 (mod 8)` then `J(2 | m) = 1`; if `m ≡ 3 (mod 8)`
   then `8 ∤ m ^ 3 + 1`, so `e` (which is at least `2`) cannot be odd, and `(-1) ^ e = 1`.
5. Hence `J(k | m) = J(2 ^ e | m) * J(u | m) = 1`, contradicting step 2.
-/

namespace MathsFactory.OeisA384337

open scoped NumberTheorySymbols

/-- If `b ∣ a + 1`, then `-a ≡ 1 (mod b)`, so `J(-a | b) = 1`. -/
lemma jacobi_neg_of_dvd {a b : ℕ} (h : b ∣ a + 1) : J(-(a : ℤ) | b) = 1 := by
  have hmod : (-(a : ℤ)) % (b : ℤ) = 1 % (b : ℤ) := by
    have h' : (-(a : ℤ)) ≡ 1 [ZMOD (b : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have h'' : (b : ℤ) ∣ ((a + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h
      push_cast at h''
      simpa [sub_neg_eq_add, add_comm] using h''
    exact h'
  rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]

/-- If `b ∣ a ^ 3 + 1` and `gcd(a, b) = 1`, then `J(-1 | b) * J(a | b) = 1`. -/
lemma jacobi_cube {a b : ℕ} (h : b ∣ a ^ 3 + 1) (hab : Nat.Coprime a b) :
    J(-1 | b) * J(a | b) = 1 := by
  have h1 := jacobi_neg_of_dvd h
  have h2 : (-((a ^ 3 : ℕ) : ℤ)) = (-1) * (a : ℤ) ^ 3 := by push_cast; ring
  rw [h2, jacobiSym.mul_left, jacobiSym.pow_left] at h1
  have hsq : J(a | b) ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hab)
  linear_combination h1 - J(-1 | b) * J(a | b) * hsq

/-- `4 ∣ m ^ 3 + 1` forces `m ≡ 3 (mod 4)`. -/
lemma mod_four_of_dvd {m : ℕ} (h : 4 ∣ m ^ 3 + 1) : m % 4 = 3 := by
  have key : ∀ r < 4, (r ^ 3 + 1) % 4 = 0 → r = 3 := by decide
  have hmod : (m ^ 3 + 1) % 4 = ((m % 4) ^ 3 + 1) % 4 :=
    ((Nat.mod_modEq m 4).symm.pow 3).add_right 1
  exact key (m % 4) (Nat.mod_lt _ (by norm_num))
    (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h)

/-- `8 ∣ m ^ 3 + 1` forces `m ≡ 7 (mod 8)`. -/
lemma mod_eight_of_dvd {m : ℕ} (h : 8 ∣ m ^ 3 + 1) : m % 8 = 7 := by
  have key : ∀ r < 8, (r ^ 3 + 1) % 8 = 0 → r = 7 := by decide
  have hmod : (m ^ 3 + 1) % 8 = ((m % 8) ^ 3 + 1) % 8 :=
    ((Nat.mod_modEq m 8).symm.pow 3).add_right 1
  exact key (m % 8) (Nat.mod_lt _ (by norm_num))
    (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h)

/-- No term of A384337 is divisible by `4`. -/
theorem proof : Claim := by
  rintro k ⟨m, -, hk, hm⟩ h4
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hk
    exact Nat.succ_ne_zero _ hk
  -- `k` and `m` are coprime.
  have hcop : Nat.Coprime k m := by
    have h1 : Nat.gcd k m ∣ k ^ 3 + 1 := (Nat.gcd_dvd_right k m).trans hm
    have h2 : Nat.gcd k m ∣ k ^ 3 := (Nat.gcd_dvd_left k m).trans (dvd_pow_self k (by norm_num))
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 h1)
  -- `k = 2 ^ e * u` with `u` odd and `e ≥ 2`.
  obtain ⟨e, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have hu2 : u % 2 = 1 := Nat.odd_iff.1 hu
  have he : 2 ≤ e := by
    by_contra hlt
    rw [not_le] at hlt
    rw [hku] at h4
    interval_cases e <;> norm_num at h4 <;> omega
  -- Step 1: `m ≡ 3 (mod 4)`.
  have hm4 : m % 4 = 3 := mod_four_of_dvd (h4.trans hk)
  have hmodd : Odd m := Nat.odd_iff.2 (by omega)
  -- Step 2: `J(k | m) = -1`.
  have hJk : J(k | m) = -1 := by
    have h := jacobi_cube hm hcop
    rw [jacobiSym.at_neg_one hmodd, ZMod.χ₄_nat_three_mod_four hm4] at h
    linarith
  -- Step 3: `J(u | m) = 1`.
  have hum : Nat.Coprime u m := by
    rw [hku] at hcop
    exact Nat.Coprime.coprime_mul_left hcop
  have hu_dvd : u ∣ m ^ 3 + 1 := (Dvd.intro_left (2 ^ e) hku.symm).trans hk
  have hJmu := jacobi_cube hu_dvd hum.symm
  have hJum : J(u | m) = 1 := by
    rcases (show u % 4 = 1 ∨ u % 4 = 3 by omega) with h1 | h3
    · rw [jacobiSym.at_neg_one hu, ZMod.χ₄_nat_one_mod_four h1, one_mul] at hJmu
      rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hmodd, hJmu]
    · rw [jacobiSym.at_neg_one hu, ZMod.χ₄_nat_three_mod_four h3] at hJmu
      rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hm4]
      linarith
  -- Step 4: `J(2 ^ e | m) = 1`.
  have hJ2 : J((2 : ℤ) ^ e | m) = 1 := by
    rw [jacobiSym.pow_left, jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (show ¬ (m % 2 = 0) by omega)]
    rcases (show m % 8 = 3 ∨ m % 8 = 7 by omega) with h3 | h7
    · rw [ite_eq_right (show ¬ (m % 8 = 1 ∨ m % 8 = 7) by omega)]
      have hev : Even e := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        have he3 : 3 ≤ e := by
          obtain ⟨t, rfl⟩ := hodd
          omega
        have h8 : 2 ^ 3 ∣ m ^ 3 + 1 :=
          (pow_dvd_pow 2 he3).trans ((Dvd.intro u hku.symm).trans hk)
        have := mod_eight_of_dvd (by simpa using h8)
        omega
      exact hev.neg_one_pow
    · rw [ite_eq_left (Or.inr h7), one_pow]
  -- Step 5: `J(k | m) = J(2 ^ e | m) * J(u | m) = 1`, a contradiction.
  have hcast : (k : ℤ) = (2 : ℤ) ^ e * (u : ℤ) := by
    rw [hku]
    push_cast
    ring
  rw [hcast, jacobiSym.mul_left, hJ2, hJum] at hJk
  norm_num at hJk

end MathsFactory.OeisA384337
