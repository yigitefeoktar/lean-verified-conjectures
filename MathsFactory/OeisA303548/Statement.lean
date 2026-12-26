import Mathlib

/-!
OEIS A303548 (offset 1; Rémy Sigrist, Apr 26 2018): https://oeis.org/A303548

Name: "For any n > 0 and h > 0, let d_h(n) be the distance from n to the nearest number with
Hamming weight at most h; a(n) = Sum_{i > 0} d_i(n)."
Data: 0, 0, 1, 0, 1, 2, 2, 0, 1, 2, 4, 4, 4, 4, 3, 0, 1, 2, 4, 4, 6, 8, 9, 8, 8, 8, 9, 8, ...
Comment: "For any n > 0 and h >= A000120(n), d_h(n) = 0, hence the series in the name contains
only finitely many nonzero terms and is well defined."
Example: "For n = 42: - d_1(n) = |42 - 32| = 10, - d_2(n) = |42 - 40| = 2, - d_h(n) = 0 for
any h >= 3, - hence a(42) = 10 + 2 = 12."
Formula: "Apparently, a(2 * n) = 2 * a(n)."

A000120 (offset 0): https://oeis.org/A000120
Name: "1's-counting sequence: number of 1's in binary expansion of n (or the binary weight of n)."
Data: 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, ...

Formalization choices:
* `A000120 n` is the sum of the binary digits of `n` (`Nat.digits 2 n` lists them, least
  significant first), which is the number of 1's.
* `d h n` is the infimum of the distances `Nat.dist n m = |n - m|` over all `m` with
  `A000120 m ≤ h`: the distance to the nearest such number. The set is never empty (`m = 0` has
  weight 0), so the infimum is attained. The candidates `m` include `0`; for `h > 0` and
  `n > 0` this changes nothing, because the largest power of 2 that is `≤ n` has weight 1 and
  is strictly closer to `n` than `0` is. `d` is also defined for `h = 0`, but `a` never uses
  that value.
* `a n = ∑ i ∈ Finset.Icc 1 n, d i n`. The name's sum runs over all `i > 0`; the terms with
  `i > n` are zero because `A000120 n ≤ n` (`Nat.digit_sum_le`) and `d i n = 0` once
  `A000120 n ≤ i` (take `m = n`; proved below as `d_eq_zero_of_le`). So the finite sum is the
  name's sum.
* The claim is for every index `n ≥ 1` of A303548.
* `d_eq_search` rewrites `d` as a finite search (the least `k ≤ n` such that `n - k` or `n + k`
  has weight at most `h`); it is used only to evaluate the data checks below.
-/

namespace MathsFactory.OeisA303548

/-- A000120, the binary weight of `n`: the sum of its binary digits. -/
def A000120 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `d h n`: the distance from `n` to the nearest number with Hamming weight at most `h`,
i.e. the infimum of `|n - m|` over all `m` with `A000120 m ≤ h`. -/
noncomputable def d (h n : ℕ) : ℕ := sInf (Nat.dist n '' {m | A000120 m ≤ h})

/-- A303548: `a n = ∑_{i > 0} d i n`, written as a sum over `1 ≤ i ≤ n` (the terms with
`i > n` are zero, see the module docstring and `d_eq_zero_of_le`). -/
noncomputable def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 n, d i n

/-- The terms of the name's sum vanish once `h ≥ A000120 n` (the comment on the OEIS page). -/
theorem d_eq_zero_of_le {h n : ℕ} (hw : A000120 n ≤ h) : d h n = 0 := by
  have : d h n ≤ Nat.dist n n := Nat.sInf_le ⟨n, hw, rfl⟩
  rw [Nat.dist_self] at this
  omega

/-- `d h n` as a finite search, used only to evaluate the data checks. -/
theorem d_eq_search (h n : ℕ) :
    d h n = (List.range (n + 1)).findIdx
      (fun k => decide ((k ≤ n ∧ A000120 (n - k) ≤ h) ∨ A000120 (n + k) ≤ h)) := by
  have hne : (Nat.dist n '' {m | A000120 m ≤ h}).Nonempty :=
    ⟨Nat.dist n 0, 0, by simp [A000120], rfl⟩
  obtain ⟨m, hm, he⟩ := Nat.sInf_mem hne
  have hle : ∀ m', A000120 m' ≤ h → d h n ≤ Nat.dist n m' := fun m' hm' =>
    Nat.sInf_le ⟨m', hm', rfl⟩
  change Nat.dist n m = d h n at he
  have hdn : d h n ≤ n := by
    have := hle 0 (by simp [A000120]); simpa [Nat.dist] using this
  symm
  rw [List.findIdx_eq (by simpa using Nat.lt_succ_of_le hdn)]
  simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and,
    not_le]
  refine ⟨?_, fun j hj => ⟨fun hjn => ?_, ?_⟩⟩
  · replace hm : A000120 m ≤ h := hm
    unfold Nat.dist at he
    rcases le_or_gt m n with hmn | hmn
    · left; refine ⟨hdn, ?_⟩
      have : n - d h n = m := by omega
      rw [this]; exact hm
    · right
      have : n + d h n = m := by omega
      rw [this]; exact hm
  · by_contra hc; push Not at hc
    have := hle (n - j) hc; unfold Nat.dist at this; omega
  · by_contra hc; push Not at hc
    have := hle (n + j) hc; unfold Nat.dist at this; omega

/-- `a` with `d` replaced by the finite search of `d_eq_search`, used only for the data checks. -/
theorem a_eq_search : a = fun n => ∑ i ∈ Finset.Icc 1 n, (List.range (n + 1)).findIdx
      (fun k => decide ((k ≤ n ∧ A000120 (n - k) ≤ i) ∨ A000120 (n + k) ≤ i)) := by
  funext n; simp only [a, d_eq_search]

/- The first 16 terms of A000120 (n = 0, ..., 15). -/
example : (List.range 16).map A000120 = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4] := by
  decide +kernel

/- The 78 terms in the data section of A303548 (n = 1, ..., 78). -/
example : (List.range' 1 78).map a =
    [0, 0, 1, 0, 1, 2, 2, 0, 1, 2, 4, 4, 4, 4, 3, 0, 1, 2, 4, 4, 6, 8, 9, 8, 8, 8, 9, 8, 7, 6,
     4, 0, 1, 2, 4, 4, 6, 8, 9, 8, 10, 12, 15, 16, 17, 18, 18, 16, 16, 16, 17, 16, 17, 18, 18,
     16, 15, 14, 14, 12, 10, 8, 5, 0, 1, 2, 4, 4, 6, 8, 9, 8, 10, 12, 15, 16, 17, 18] := by
  rw [a_eq_search]; decide +kernel

/- The worked example on the OEIS page: d_1(42) = 10, d_2(42) = 2, d_3(42) = 0, a(42) = 12. -/
example : d 1 42 = 10 ∧ d 2 42 = 2 ∧ d 3 42 = 0 ∧ a 42 = 12 := by
  simp only [d_eq_search, a_eq_search]; decide +kernel

/-- Sigrist's formula in A303548: `a(2n) = 2 a(n)` for every `n ≥ 1`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → a (2 * n) = 2 * a n

end MathsFactory.OeisA303548
