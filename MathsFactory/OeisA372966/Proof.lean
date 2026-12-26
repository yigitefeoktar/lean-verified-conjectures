import MathsFactory.OeisA372966.Statement

/-!
Proof of the A372966 claim: `sigma_4(n^2)` divides `sigma_8(n^2)` and the quotient is
`1 (mod 240)`.

Idea. For a prime power `p ^ e`, put `x = p ^ 4`, `S_m(y) = 1 + y + ... + y ^ (m - 1)`. Then
`sigma_8(p^(2e)) = S_(2e+1)(x^2)`, `sigma_4(p^(2e)) = S_(2e+1)(x)`, and
`S_(2e+1)(x^2) = S_(2e+1)(x) * (1 + x (x - 1) S_e(x^2))`.
Every `x = p ^ 4` satisfies `x ^ 2 ≡ x (mod 240)`, so `240 ∣ x (x - 1)` and the quotient is
`1 (mod 240)`. Both sigmas are multiplicative, so the property passes to coprime products.
-/

namespace MathsFactory.OeisA372966

open Finset

/-- The key identity over `ℤ`: `S_(2e+1)(x^2) = S_(2e+1)(x) * (1 + x (x - 1) S_e(x^2))`. -/
lemma key_int (x : ℤ) (hx : x ^ 2 ≠ 1) (e : ℕ) :
    (∑ j ∈ range (2 * e + 1), (x ^ 2) ^ j) =
      (∑ j ∈ range (2 * e + 1), x ^ j) * (1 + x * (x - 1) * ∑ j ∈ range e, (x ^ 2) ^ j) := by
  have h1 := geom_sum_mul x (2 * e + 1)
  have h2 := geom_sum_mul (x ^ 2) (2 * e + 1)
  have h3 := geom_sum_mul (x ^ 2) e
  have hne : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx
  apply mul_right_cancel₀ hne
  linear_combination h2 - (x + 1) * (1 + x * (x - 1) * ∑ j ∈ range e, (x ^ 2) ^ j) * h1
    - (x ^ (2 * e + 1) - 1) * x * h3

/-- The key identity over `ℕ`, for `x ≥ 2`. -/
lemma key_nat (x : ℕ) (hx : 2 ≤ x) (e : ℕ) :
    (∑ j ∈ range (2 * e + 1), (x ^ 2) ^ j) =
      (∑ j ∈ range (2 * e + 1), x ^ j) * (1 + x * (x - 1) * ∑ j ∈ range e, (x ^ 2) ^ j) := by
  have hx' : (2 : ℤ) ≤ x := by exact_mod_cast hx
  have h := key_int (x : ℤ) (by intro h; nlinarith) e
  zify [(by omega : 1 ≤ x)]
  exact h

/-- `x ^ 2 ≡ x (mod 240)` for every fourth power `x = p ^ 4`. -/
lemma pow8_mod (p : ℕ) : p ^ 8 % 240 = p ^ 4 % 240 := by
  have key : ∀ r < 240, r ^ 8 % 240 = r ^ 4 % 240 := by decide +kernel
  rw [Nat.pow_mod, Nat.pow_mod p 4]
  exact key _ (Nat.mod_lt _ (by norm_num))

/-- `240 ∣ x (x - 1)` for `x = p ^ 4`. -/
lemma dvd240 (p : ℕ) : 240 ∣ p ^ 4 * (p ^ 4 - 1) := by
  rw [Nat.mul_sub_one, ← pow_add]
  exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (pow8_mod p))

/-- The property proved for every `n`, in a form that is closed under coprime products. -/
def P (n : ℕ) : Prop :=
  ∃ k, ArithmeticFunction.sigma 8 (n ^ 2) = ArithmeticFunction.sigma 4 (n ^ 2) * k ∧ k % 240 = 1

lemma P_prime_pow (p e : ℕ) (hp : p.Prime) : P (p ^ e) := by
  have hx : 2 ≤ p ^ 4 :=
    le_trans hp.two_le (Nat.le_self_pow (by norm_num) p)
  refine ⟨1 + p ^ 4 * (p ^ 4 - 1) * ∑ j ∈ range e, ((p ^ 4) ^ 2) ^ j, ?_, ?_⟩
  · rw [← pow_mul, ArithmeticFunction.sigma_apply_prime_pow hp,
      ArithmeticFunction.sigma_apply_prime_pow hp, mul_comm e 2]
    have h8 : ∀ j, p ^ (j * 8) = ((p ^ 4) ^ 2) ^ j := fun j => by ring
    have h4 : ∀ j, p ^ (j * 4) = (p ^ 4) ^ j := fun j => by ring
    simp only [h8, h4]
    exact key_nat (p ^ 4) hx e
  · obtain ⟨c, hc⟩ := dvd240 p
    rw [hc]
    generalize ∑ j ∈ range e, ((p ^ 4) ^ 2) ^ j = T
    rw [mul_assoc, Nat.add_mul_mod_self_left]

lemma P_mul (a b : ℕ) (hab : Nat.Coprime a b) (ha : P a) (hb : P b) : P (a * b) := by
  obtain ⟨k₁, h₁, hk₁⟩ := ha
  obtain ⟨k₂, h₂, hk₂⟩ := hb
  have hcop : Nat.Coprime (a ^ 2) (b ^ 2) := Nat.Coprime.pow 2 2 hab
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · rw [mul_pow, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, h₁, h₂]
    ring
  · rw [Nat.mul_mod, hk₁, hk₂]

lemma P_all (n : ℕ) : P n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp _ => exact P_prime_pow p e hp
  | zero => exact ⟨1, by simp, by norm_num⟩
  | one => exact ⟨1, by simp, by norm_num⟩
  | coprime a b _ _ hab ha hb => exact P_mul a b hab ha hb

theorem proof : Claim := by
  intro n hn
  obtain ⟨k, hk, hk240⟩ := P_all n
  have hpos : 0 < ArithmeticFunction.sigma 4 (n ^ 2) :=
    ArithmeticFunction.sigma_pos 4 (n ^ 2) (by positivity)
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [a, hk, Nat.mul_div_cancel_left k hpos]
  exact hk240

end MathsFactory.OeisA372966
