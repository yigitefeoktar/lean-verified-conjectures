import Mathlib

/-!
OEIS A332011 (offset 0; Rémy Sigrist, Feb 2020): https://oeis.org/A332011

Name: "Let k be the least positive number such that n AND floor(n/k) = 0 (where AND denotes the
bitwise AND operator); a(n) = floor(n/k)."
Data: 0, 0, 1, 0, 2, 2, 1, 0, 4, 4, 5, 0, 3, 2, 1, 0, 8, 8, 9, 4, 10, 10, 1, 0, 6, 6, 5, 4, ...
Formulas: "a(n) = floor(n/A331985(n))." and
"Apparently, a(n) = 0 iff n = 0 or n belongs to A112714."

A112714 (offset 1): https://oeis.org/A112714
Name: "Numbers of the form k*2^m-1 with k<2^m and k odd."
Data: 1, 3, 7, 11, 15, 23, 31, 39, 47, 55, 63, 79, 95, 111, 127, 143, 159, 175, 191, ...

Formalization choices:
* `n &&& m` is Lean's bitwise AND on natural numbers, and `n / k` is floor division.
* `leastK n` is the least `k` with `0 < k` and `n &&& (n / k) = 0` (this is A331985). It exists
  because `k = n + 1` works: `n / (n + 1) = 0` and `n &&& 0 = 0` (`exists_k`).
* `a n = n / leastK n`, literally as in the name.
* `InA112714 n` says literally that `n = k * 2 ^ m - 1` for some odd `k` with `k < 2 ^ m`. The
  natural subtraction is harmless: `k` is odd, so `k * 2 ^ m ≥ 1`.
* `a_eq_search` and `inA112714_iff_bounded` rewrite `a` and `InA112714` as finite searches;
  they are used only to evaluate the data checks below.
* The claim is Sigrist's formula, for every index `n ≥ 0` of A332011.
-/

namespace MathsFactory.OeisA332011

/-- `k = n + 1` is positive and has `n AND floor(n/k) = 0`. -/
theorem succ_spec (n : ℕ) : 0 < n + 1 ∧ n &&& (n / (n + 1)) = 0 :=
  ⟨Nat.succ_pos n, by rw [Nat.div_eq_of_lt (Nat.lt_succ_self n), Nat.and_zero]⟩

/-- Some positive `k` has `n AND floor(n/k) = 0`: `k = n + 1`. -/
theorem exists_k (n : ℕ) : ∃ k, 0 < k ∧ n &&& (n / k) = 0 := ⟨n + 1, succ_spec n⟩

/-- The least positive `k` such that `n AND floor(n/k) = 0` (A331985). -/
def leastK (n : ℕ) : ℕ := Nat.find (exists_k n)

/-- A332011: `a(n) = floor(n/k)` for the least positive `k` with `n AND floor(n/k) = 0`. -/
def a (n : ℕ) : ℕ := n / leastK n

/-- A112714: numbers of the form `k * 2 ^ m - 1` with `k < 2 ^ m` and `k` odd. -/
def InA112714 (n : ℕ) : Prop := ∃ k m : ℕ, k < 2 ^ m ∧ Odd k ∧ n = k * 2 ^ m - 1

/-- `leastK` as a finite search over `k ≤ n + 1`, used only for the data checks. -/
theorem leastK_eq_search (n : ℕ) :
    leastK n = (List.range (n + 2)).findIdx (fun k => decide (0 < k ∧ n &&& (n / k) = 0)) := by
  have hle : leastK n ≤ n + 1 := Nat.find_min' (exists_k n) (succ_spec n)
  symm
  rw [List.findIdx_eq (by simp; omega)]
  simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨Nat.find_spec (exists_k n), fun j hj => Nat.find_min (exists_k n) hj⟩

/-- `a` with `leastK` replaced by the finite search, used only for the data checks. -/
theorem a_eq_search : a = fun n =>
    n / (List.range (n + 2)).findIdx (fun k => decide (0 < k ∧ n &&& (n / k) = 0)) := by
  funext n; simp only [a, leastK_eq_search]

/-- `InA112714` with bounded witnesses (`m ≤ n` and `k ≤ n + 1`), used only for the data checks. -/
theorem inA112714_iff_bounded (n : ℕ) :
    InA112714 n ↔ ∃ m < n + 1, ∃ k < n + 2, k < 2 ^ m ∧ k % 2 = 1 ∧ n = k * 2 ^ m - 1 := by
  constructor
  · rintro ⟨k, m, hk, hodd, rfl⟩
    have hk1 : 1 ≤ k := hodd.pos
    have hm : m < 2 ^ m := Nat.lt_two_pow_self
    have h1 : 2 ^ m ≤ k * 2 ^ m := Nat.le_mul_of_pos_left _ hk1
    have h2 : k ≤ k * 2 ^ m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
    exact ⟨m, by omega, k, by omega, hk, Nat.odd_iff.mp hodd, rfl⟩
  · rintro ⟨m, -, k, -, hk, hodd, rfl⟩
    exact ⟨k, m, hk, Nat.odd_iff.mpr hodd, rfl⟩

/- The 78 terms in the data section of A332011 (n = 0, ..., 77). -/
example : (List.range 78).map a =
    [0, 0, 1, 0, 2, 2, 1, 0, 4, 4, 5, 0, 3, 2, 1, 0, 8, 8, 9, 4, 10, 10, 1, 0, 6, 6, 5, 4, 3, 2,
     1, 0, 16, 16, 17, 8, 18, 18, 9, 0, 20, 20, 21, 4, 3, 2, 1, 0, 12, 12, 12, 12, 10, 10, 9, 0,
     7, 6, 5, 4, 3, 2, 1, 0, 32, 32, 33, 16, 34, 34, 17, 8, 36, 36, 37, 4, 19, 2] := by
  rw [a_eq_search]; decide +kernel

/- The terms of A112714 below 64 (the data starts 1, 3, 7, 11, 15, 23, 31, 39, 47, 55, 63). -/
example : ∀ n < 64, (InA112714 n ↔ n ∈ [1, 3, 7, 11, 15, 23, 31, 39, 47, 55, 63]) := by
  simp only [inA112714_iff_bounded]; decide +kernel

/-- Sigrist's formula in A332011: `a(n) = 0` if and only if `n = 0` or `n` is in A112714. -/
def Claim : Prop :=
  ∀ n : ℕ, a n = 0 ↔ n = 0 ∨ InA112714 n

end MathsFactory.OeisA332011
