import MathsFactory.OeisA392210.Statement

/-!
Proof of the A392210 conjecture.

For `n > 1`, the nested square is `x + F^2` with `F = nest (2*n-2) 1`, a power series with
integer coefficients, and `x` has no term of degree `2*n-1 >= 3`. In the square `F^2`, the
coefficient of an odd power `x^(2k+1)` is `Sum_{i+j=2k+1} f_i f_j`, and the terms pair up
`(i, j) <-> (j, i)` with `i ≠ j` (since `i + j` is odd). So it is `2 * Sum_{i<=k} f_i f_(2k+1-i)`,
which is even.
-/

namespace MathsFactory.OeisA392210

open PowerSeries

/-- The odd-degree coefficients of the square of an integer power series are even. -/
theorem even_coeff_sq_odd (f : PowerSeries ℤ) (k : ℕ) :
    Even (coeff (2 * k + 1) (f ^ 2)) := by
  rw [pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j f)]
  rw [show (2 * k + 1).succ = (k + 1) + (k + 1) by omega, Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range (k + 1), coeff (k + 1 + x) f * coeff (2 * k + 1 - (k + 1 + x)) f =
      ∑ x ∈ Finset.range (k + 1), coeff x f * coeff (2 * k + 1 - x) f := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x < k + 1 := Finset.mem_range.mp hx
    rw [show k + 1 + (k + 1 - 1 - x) = 2 * k + 1 - x by omega,
      show 2 * k + 1 - (2 * k + 1 - x) = x by omega, mul_comm]
  rw [h]
  exact ⟨_, rfl⟩

theorem proof : Claim := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a, show 2 * (k + 2) - 1 = 2 * (k + 1) + 1 by omega,
    show nest (2 * (k + 1) + 1) 0 = term 0 + nest (2 * (k + 1)) 1 ^ 2 from rfl,
    map_add, coeff_term]
  simpa using even_coeff_sq_odd (nest (2 * (k + 1)) 1) (k + 1)

end MathsFactory.OeisA392210
