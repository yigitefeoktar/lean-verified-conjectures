import MathsFactory.OeisA070797.Statement

/-!
Proof of Price's remark in A070797 (claude-opus-5-5).

1. A number is congruent mod 9 to the sum of its digits, and `rev x` has the same digits as
   `x` (in reverse order), so `rev x ≡ x` and `R x ≡ 2 * x (mod 9)`. By induction,
   `R^[i] x ≡ 2 ^ i * x (mod 9)`.
2. If `n` is a term, `R^[i] n = R^[j] 108`, so `2 ^ i * n ≡ 2 ^ j * 108 ≡ 0 (mod 9)`
   (`108 = 12 * 9`). As `2 ^ i` is coprime to 9, `9 ∣ n`.
3. `Nat.nth IsTerm m` is either a term or the junk value `0` (when the set is finite and has
   at most `m` elements), so it is `≡ 0 (mod 9)` in both cases, and any two values of
   `Nat.nth IsTerm` are congruent mod 9.
-/

namespace MathsFactory.OeisA070797

/-- Reversing the decimal digits does not change the residue mod 9. -/
theorem rev_modEq (x : ℕ) : rev x ≡ x [MOD 9] := by
  unfold rev
  have h1 : Nat.ofDigits 10 (Nat.digits 10 x).reverse ≡
      Nat.ofDigits (10 % 9) (Nat.digits 10 x).reverse [MOD 9] :=
    Nat.ofDigits_modEq 10 9 _
  rw [show 10 % 9 = 1 by norm_num, Nat.ofDigits_one, List.sum_reverse] at h1
  exact h1.trans (Nat.modEq_nine_digits_sum x).symm

/-- One "Reverse and Add!" step doubles the residue mod 9. -/
theorem R_modEq (x : ℕ) : R x ≡ 2 * x [MOD 9] := by
  unfold R
  rw [two_mul]
  exact Nat.ModEq.add_left x (rev_modEq x)

/-- `i` steps multiply the residue mod 9 by `2 ^ i`. -/
theorem iterate_R_modEq (x : ℕ) : ∀ i : ℕ, R^[i] x ≡ 2 ^ i * x [MOD 9]
  | 0 => by simp [Nat.ModEq.refl]
  | i + 1 => by
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ i) 2, mul_assoc]
    exact (R_modEq _).trans (Nat.ModEq.mul_left 2 (iterate_R_modEq x i))

/-- Every term of A070797 is a multiple of 9. -/
theorem nine_dvd_of_isTerm {n : ℕ} (hn : IsTerm n) : 9 ∣ n := by
  obtain ⟨i, j, h⟩ := hn
  have h1 : 2 ^ i * n ≡ 2 ^ j * 108 [MOD 9] :=
    (iterate_R_modEq n i).symm.trans (h ▸ iterate_R_modEq 108 j)
  have h2 : 9 ∣ 2 ^ i * n := by
    have h3 : 9 ∣ 2 ^ j * 108 := Dvd.dvd.mul_left (by norm_num) _
    exact (Nat.modEq_zero_iff_dvd.1 (h1.trans (Nat.modEq_zero_iff_dvd.2 h3)))
  have hcop : Nat.Coprime 9 (2 ^ i) :=
    Nat.Coprime.pow_right i (by norm_num)
  exact hcop.dvd_of_dvd_mul_left h2

/-- Every value of `Nat.nth IsTerm` (a term, or the junk value `0`) is a multiple of 9. -/
theorem nth_mod_nine (m : ℕ) : Nat.nth IsTerm m % 9 = 0 := by
  by_cases h : ∀ hf : (Set.ofPred IsTerm).Finite, m < hf.toFinset.card
  · exact Nat.mod_eq_zero_of_dvd (nine_dvd_of_isTerm (Nat.nth_mem m h))
  · push Not at h
    obtain ⟨hf, hle⟩ := h
    rw [Nat.nth_of_card_le hf hle]

theorem proof : Claim := fun m => by
  unfold Nat.ModEq
  rw [nth_mod_nine, nth_mod_nine]

end MathsFactory.OeisA070797
