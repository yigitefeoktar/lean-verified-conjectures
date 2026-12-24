import Mathlib

/-!
https://oeis.org/A383776 (offset 0, first terms 6, 16, 53, 186, 672)

Name: "a(n) = (11*n + 3 + 6/(n+2)) * Catalan(n)."

Comment (F. Chapoton): "It appears that for n >= 2 a(n-2) is the number of lattice points in
the n-dimensional lattice polytope defined, in the space with coordinates (x_1,x_2,...,x_n), by
the equations x_i >= 0 for every i, sum_i x_i <= n and x_1 + x_2 <= 2. For n=2, this is a
triangle with 6 lattice points."

Formalization choices:
* `a` is computed in `ℚ`, exactly as in the name, because `6/(n+2)` is not an integer.
* Lattice points are the points of `ℤ^n`, written `Fin n → ℤ`. Coordinate `x_1` is index `0`
  and `x_2` is index `1`; both exist because `2 ≤ n`.
* The count is `Set.ncard`. It is `0` for an infinite set, which would make the claim false
  (every `a m` is positive), so this choice cannot make the claim easier.
-/

namespace MathsFactory.OeisA383776

/-- a(n) = (11*n + 3 + 6/(n+2)) * Catalan(n), offset 0. -/
def a (n : ℕ) : ℚ := (11 * n + 3 + 6 / (n + 2)) * catalan n

/-- The lattice points of the polytope in dimension `n`: `x_i ≥ 0` for every `i`,
`∑ x_i ≤ n` and `x_1 + x_2 ≤ 2` (`x_1`, `x_2` are indices `0`, `1`). -/
def latticePoints (n : ℕ) (h : 2 ≤ n) : Set (Fin n → ℤ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ n ∧ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ≤ 2}

/-- For every `n ≥ 2`, the number of lattice points is `a(n-2)`. -/
def Claim : Prop :=
  ∀ n : ℕ, ∀ h : 2 ≤ n, ((latticePoints n h).ncard : ℚ) = a (n - 2)

example : a 0 = 6 := by norm_num [a]
example : a 1 = 16 := by norm_num [a]
example : a 2 = 53 := by
  norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
example : a 3 = 186 := by
  norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
example : a 4 = 672 := by
  norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
example : a 5 = 2472 := by
  norm_num [a, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

example : (![2, 0] : Fin 2 → ℤ) ∈ latticePoints 2 le_rfl := by
  simp [latticePoints, Fin.forall_fin_two]
example : (![1, 2] : Fin 2 → ℤ) ∉ latticePoints 2 le_rfl := by
  simp [latticePoints]
example : (![0, 0, 3] : Fin 3 → ℤ) ∈ latticePoints 3 (by norm_num) := by
  simp [latticePoints, Fin.forall_fin_succ, Fin.sum_univ_succ]
example : (![1, 1, 2] : Fin 3 → ℤ) ∉ latticePoints 3 (by norm_num) := by
  simp [latticePoints, Fin.sum_univ_succ]

end MathsFactory.OeisA383776
