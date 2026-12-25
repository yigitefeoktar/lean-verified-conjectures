import MathsFactory.OeisA241807.Statement

/-!
Proof of the A241807 period-16 formula.

Write `A = n^2+n+2` and `B = (n+1)(n+2)(n+3)`. The polynomial identity
`A * (n^2+7n+14) = (n+2) * B + 16` shows that `g = gcd(A, B)` divides `16`, so
`g = gcd(A mod 16, B mod 16, 16)` depends only on `n mod 16`; a 16-case check gives the
period block. Since `B > 0`, the numerator of `A/B` in lowest terms is `A / g`.
-/

namespace MathsFactory.OeisA241807

/-- The Bezout-type identity behind the period. -/
lemma key_identity (n : ℕ) :
    (n ^ 2 + n + 2) * (n ^ 2 + 7 * n + 14) = (n + 2) * ((n + 1) * (n + 2) * (n + 3)) + 16 := by
  ring

lemma gcd_dvd_sixteen (n : ℕ) :
    Nat.gcd (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)) ∣ 16 := by
  have h1 : Nat.gcd (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)) ∣
      (n ^ 2 + n + 2) * (n ^ 2 + 7 * n + 14) :=
    Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _
  have h2 : Nat.gcd (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)) ∣
      (n + 2) * ((n + 1) * (n + 2) * (n + 3)) :=
    Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) _
  rw [key_identity] at h1
  exact (Nat.dvd_add_right h2).mp h1

/-- Reducing both arguments modulo `m` does not change `gcd(A, B, m)`. -/
lemma gcd_gcd_mod (A B m : ℕ) :
    Nat.gcd (Nat.gcd A B) m = Nat.gcd (Nat.gcd (A % m) (B % m)) m := by
  apply Nat.dvd_antisymm
  · have hm : Nat.gcd (Nat.gcd A B) m ∣ m := Nat.gcd_dvd_right _ _
    have hA : Nat.gcd (Nat.gcd A B) m ∣ A := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hB : Nat.gcd (Nat.gcd A B) m ∣ B := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_mod_iff hm).2 hA) ((Nat.dvd_mod_iff hm).2 hB)) hm
  · have hm : Nat.gcd (Nat.gcd (A % m) (B % m)) m ∣ m := Nat.gcd_dvd_right _ _
    have hA : Nat.gcd (Nat.gcd (A % m) (B % m)) m ∣ A % m :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hB : Nat.gcd (Nat.gcd (A % m) (B % m)) m ∣ B % m :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_mod_iff hm).1 hA) ((Nat.dvd_mod_iff hm).1 hB)) hm

/-- The 16 residue classes. -/
lemma residues : ∀ r < 16, Nat.gcd (Nat.gcd ((r ^ 2 + r + 2) % 16)
    (((r + 1) * (r + 2) * (r + 3)) % 16)) 16 = period r := by
  decide

/-- `gcd(n^2+n+2, (n+1)(n+2)(n+3))` is the period entry of `n mod 16`. -/
lemma gcd_eq_period (n : ℕ) :
    Nat.gcd (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)) = period (n % 16) := by
  conv_lhs => rw [← Nat.gcd_eq_left (gcd_dvd_sixteen n), gcd_gcd_mod]
  have hn : n ≡ n % 16 [MOD 16] := (Nat.mod_modEq n 16).symm
  have hA : n ^ 2 + n + 2 ≡ (n % 16) ^ 2 + n % 16 + 2 [MOD 16] :=
    ((hn.pow 2).add hn).add_right 2
  have hB : (n + 1) * (n + 2) * (n + 3) ≡
      (n % 16 + 1) * (n % 16 + 2) * (n % 16 + 3) [MOD 16] :=
    ((hn.add_right 1).mul (hn.add_right 2)).mul (hn.add_right 3)
  unfold Nat.ModEq at hA hB
  rw [hA, hB]
  exact residues (n % 16) (Nat.mod_lt n (by norm_num))

/-- For `B > 0`, the numerator of `A/B` in lowest terms is `A / gcd(A, B)`. -/
lemma num_div_natCast (A B : ℕ) (hB : 0 < B) :
    ((A : ℚ) / B).num = ((A / Nat.gcd A B : ℕ) : ℤ) := by
  have hg : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_right _ hB
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hB' : 0 < B / Nat.gcd A B := Nat.div_pos (Nat.gcd_le_right _ hB) hg
  have e1 := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hgq : (Nat.gcd A B : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hq : (A : ℚ) / B =
      (((A / Nat.gcd A B : ℕ) : ℤ) : ℚ) / (((B / Nat.gcd A B : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
    conv_rhs => rw [← mul_div_mul_right _ _ hgq]
    rw [← Nat.cast_mul, ← Nat.cast_mul, e1, e2]
  rw [hq, Rat.num_div_eq_of_coprime]
  · exact_mod_cast hB'
  · exact hcop

/-- `a n` is `A / gcd(A, B)` with `A = n^2+n+2` and `B = (n+1)(n+2)(n+3)`. -/
lemma a_eq (n : ℕ) :
    a n = (((n ^ 2 + n + 2) / Nat.gcd (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)) : ℕ) : ℤ) := by
  have hcast : ((n : ℚ) ^ 2 + n + 2) / ((n + 1) * (n + 2) * (n + 3)) =
      ((n ^ 2 + n + 2 : ℕ) : ℚ) / (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℚ) := by
    push_cast
    ring
  unfold a
  rw [hcast, num_div_natCast _ _ (by positivity)]

theorem proof : Claim := by
  intro n
  rw [a_eq, ← gcd_eq_period n]
  unfold a014206
  have e := Nat.div_mul_cancel (Nat.gcd_dvd_left (n ^ 2 + n + 2) ((n + 1) * (n + 2) * (n + 3)))
  exact_mod_cast e

end MathsFactory.OeisA241807
