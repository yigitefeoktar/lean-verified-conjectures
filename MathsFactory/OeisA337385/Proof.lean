import MathsFactory.OeisA337385.Statement

/-!
Disproof of Pfoertner's remark on A337385: k = 8562829275 = 3^3*5^2*7*11*13*19*23*29 is odd,
its prime shift is S(k) = 5^3*7^2*11*13*17*23*29*31 = 307877945375, and
sigma(S(k)) = 156*57*12*14*18*24*30*32 = 619531960320 ≥ 2*S(k) = 615755890750,
so k is a term of A337385; but 17 does not divide k, so 255255 ∤ k.
-/

namespace MathsFactory.OeisA337385

/-- The prime shift of the witness, computed from its prime factorization. -/
theorem S_witness : S 8562829275 = 307877945375 := by
  have hf : Nat.primeFactorsList 8562829275 = [3, 3, 3, 5, 5, 7, 11, 13, 19, 23, 29] := by
    simp only [Nat.primeFactorsList_ofNat]
  unfold S
  rw [hf]
  have h3 : nextPrime 3 = 5 := by rw [nextPrime_eq_iff]; decide
  have h5 : nextPrime 5 = 7 := by rw [nextPrime_eq_iff]; decide
  have h7 : nextPrime 7 = 11 := by rw [nextPrime_eq_iff]; decide
  have h11 : nextPrime 11 = 13 := by rw [nextPrime_eq_iff]; decide
  have h13 : nextPrime 13 = 17 := by rw [nextPrime_eq_iff]; decide
  have h19 : nextPrime 19 = 23 := by rw [nextPrime_eq_iff]; decide
  have h23 : nextPrime 23 = 29 := by rw [nextPrime_eq_iff]; decide
  have h29 : nextPrime 29 = 31 := by rw [nextPrime_eq_iff]; decide
  simp only [List.map_cons, List.map_nil, h3, h5, h7, h11, h13, h19, h23, h29, List.prod_cons,
    List.prod_nil]
  norm_num

theorem sigma_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ArithmeticFunction.sigma 1 (a * b) =
      ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

/-- sigma of the shifted witness, by multiplicativity. -/
theorem sigma_witness : ArithmeticFunction.sigma 1 307877945375 = 619531960320 := by
  have e : (307877945375 : ℕ) = 125 * (49 * (11 * (13 * (17 * (23 * (29 * 31)))))) := by
    norm_num
  rw [e, sigma_mul (by norm_num), sigma_mul (by norm_num), sigma_mul (by norm_num),
    sigma_mul (by norm_num), sigma_mul (by norm_num), sigma_mul (by norm_num),
    sigma_mul (by norm_num)]
  have s125 : ArithmeticFunction.sigma 1 125 = 156 := by decide
  have s49 : ArithmeticFunction.sigma 1 49 = 57 := by decide
  have s11 : ArithmeticFunction.sigma 1 11 = 12 := by decide
  have s13 : ArithmeticFunction.sigma 1 13 = 14 := by decide
  have s17 : ArithmeticFunction.sigma 1 17 = 18 := by decide
  have s23 : ArithmeticFunction.sigma 1 23 = 24 := by decide
  have s29 : ArithmeticFunction.sigma 1 29 = 30 := by decide
  have s31 : ArithmeticFunction.sigma 1 31 = 32 := by decide
  rw [s125, s49, s11, s13, s17, s23, s29, s31]

theorem witness_mem : InA337385 8562829275 := by
  refine ⟨by decide, ?_⟩
  unfold A003973
  rw [S_witness, sigma_witness]
  norm_num

theorem proof : ¬ Claim := by
  intro h
  have := h _ witness_mem
  omega

end MathsFactory.OeisA337385
