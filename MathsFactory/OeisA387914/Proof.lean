import Mathlib
import MathsFactory.OeisA387914.Statement

/-!
Proof that p divides a(p - 1) for every prime p ≥ 5 (OEIS A387914).

Write n = p - 1, C₁ = binomial(2n+4, n+3) and C₂ = binomial(2n+4, n+4).
* `choose_succ_right_eq` gives (n+4) C₂ = (n+1) C₁, so 3 C₁ = (n+4)(C₁ - C₂) and the first
  term of a(n) is exactly C₁ - C₂.
* Lucas's theorem with 2n+4 = 2p+2, n+3 = p+2, n+4 = p+3 gives C₁ ≡ 2 and C₂ ≡ 0 (mod p).
* So 2 a(n) = 2(C₁ - C₂) - (n+2)(n+3) - 2 ≡ 4 - 2 - 2 = 0 (mod p), and p is odd.
-/

namespace MathsFactory.OeisA387914

/-- The first term of a(n) is the difference of two binomial coefficients. -/
lemma first_term (n : ℕ) :
    3 * (Nat.choose (2 * n + 4) (n + 3) : ℤ) / ((n : ℤ) + 4) =
      (Nat.choose (2 * n + 4) (n + 3) : ℤ) - (Nat.choose (2 * n + 4) (n + 4) : ℤ) := by
  have key := Nat.choose_succ_right_eq (2 * n + 4) (n + 3)
  have hsub : 2 * n + 4 - (n + 3) = n + 1 := by omega
  rw [hsub] at key
  have key' : ((Nat.choose (2 * n + 4) (n + 4) : ℕ) : ℤ) * ((n : ℤ) + 4) =
      ((Nat.choose (2 * n + 4) (n + 3) : ℕ) : ℤ) * ((n : ℤ) + 1) := by
    exact_mod_cast key
  apply Int.ediv_eq_of_eq_mul_right (by positivity)
  linear_combination key'

/-- Twice the second term of a(n) is (n+2)(n+3). -/
lemma two_mul_second_term (n : ℕ) :
    2 * (((n : ℤ) + 2) * ((n : ℤ) + 3) / 2) = ((n : ℤ) + 2) * ((n : ℤ) + 3) := by
  apply Int.mul_ediv_cancel'
  have h := Int.even_mul_succ_self ((n : ℤ) + 2)
  rw [show (n : ℤ) + 2 + 1 = (n : ℤ) + 3 by ring] at h
  exact even_iff_two_dvd.mp h

/-- Lucas's theorem: binomial(2p+2, p+2) ≡ 2 (mod p). -/
lemma choose_one (n : ℕ) (hp : (n + 1).Prime) (h5 : 5 ≤ n + 1) :
    ((Nat.choose (2 * n + 4) (n + 3) : ℕ) : ZMod (n + 1)) = 2 := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * n + 4) (k := n + 3) (p := n + 1)
  have h1 : (2 * n + 4) / (n + 1) = 2 ∧ (2 * n + 4) % (n + 1) = 2 :=
    (Nat.div_mod_unique (by omega)).2 ⟨by ring, by omega⟩
  have h2 : (n + 3) / (n + 1) = 1 ∧ (n + 3) % (n + 1) = 2 :=
    (Nat.div_mod_unique (by omega)).2 ⟨by ring, by omega⟩
  rw [h1.1, h1.2, h2.1, h2.2] at h
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [h']
  norm_num [Nat.choose]

/-- Lucas's theorem: binomial(2p+2, p+3) ≡ 0 (mod p) for p ≥ 5. -/
lemma choose_two (n : ℕ) (hp : (n + 1).Prime) (h5 : 5 ≤ n + 1) :
    ((Nat.choose (2 * n + 4) (n + 4) : ℕ) : ZMod (n + 1)) = 0 := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * n + 4) (k := n + 4) (p := n + 1)
  have h1 : (2 * n + 4) / (n + 1) = 2 ∧ (2 * n + 4) % (n + 1) = 2 :=
    (Nat.div_mod_unique (by omega)).2 ⟨by ring, by omega⟩
  have h2 : (n + 4) / (n + 1) = 1 ∧ (n + 4) % (n + 1) = 3 :=
    (Nat.div_mod_unique (by omega)).2 ⟨by ring, by omega⟩
  rw [h1.1, h1.2, h2.1, h2.2] at h
  have h' := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [h']
  norm_num [Nat.choose]

theorem proof : Claim := by
  intro n _ hp h5
  -- 2 a(n), with both divisions removed
  have h2a : 2 * a n = 2 * ((Nat.choose (2 * n + 4) (n + 3) : ℤ) -
      (Nat.choose (2 * n + 4) (n + 4) : ℤ)) - ((n : ℤ) + 2) * ((n : ℤ) + 3) - 2 := by
    unfold a
    rw [first_term, mul_sub, mul_sub, two_mul_second_term]
    ring
  -- p divides 2 a(n)
  have hdvd : ((n + 1 : ℕ) : ℤ) ∣ 2 * a n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, h2a]
    have hn : ((n : ℕ) : ZMod (n + 1)) = -1 := by
      have := ZMod.natCast_self (n + 1)
      push_cast at this
      linear_combination this
    push_cast
    rw [choose_one n hp h5, choose_two n hp h5, hn]
    ring
  -- p is an odd prime
  have hpz : Prime ((n + 1 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hdvd with h | h
  · exfalso
    have := Int.le_of_dvd (by norm_num) h
    push_cast at this
    omega
  · push_cast at h
    exact h

end MathsFactory.OeisA387914
