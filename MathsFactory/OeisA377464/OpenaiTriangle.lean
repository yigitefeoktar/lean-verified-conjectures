import MathsFactory.OeisA377464.Statement

/-! Binary recurrences for the two sums in the OEIS formula. -/

namespace MathsFactory.OeisA377464

open Finset

private theorem cancelPair (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem squareBit (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

def C (n k : ℕ) : ZMod 2 := n.choose k

private theorem lucas (n k : ℕ) : C n k = C (n % 2) (k % 2) * C (n / 2) (k / 2) := by
  unfold C
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

private theorem c00 (n k : ℕ) : C (2*n) (2*k) = C n k := by
  rw [lucas, show 2*n % 2 = 0 by omega, show 2*k % 2 = 0 by omega,
      show 2*n / 2 = n by omega, show 2*k / 2 = k by omega,
      show C 0 0 = 1 by decide, one_mul]

private theorem c01 (n k : ℕ) : C (2*n) (2*k+1) = 0 := by
  rw [lucas, show 2*n % 2 = 0 by omega, show (2*k+1) % 2 = 1 by omega,
      show C 0 1 = 0 by decide, zero_mul]

private theorem c10 (n k : ℕ) : C (2*n+1) (2*k) = C n k := by
  rw [lucas, show (2*n+1) % 2 = 1 by omega, show 2*k % 2 = 0 by omega,
      show (2*n+1) / 2 = n by omega, show 2*k / 2 = k by omega,
      show C 1 0 = 1 by decide, one_mul]

private theorem c11 (n k : ℕ) : C (2*n+1) (2*k+1) = C n k := by
  rw [lucas, show (2*n+1) % 2 = 1 by omega, show (2*k+1) % 2 = 1 by omega,
      show (2*n+1) / 2 = n by omega, show (2*k+1) / 2 = k by omega,
      show C 1 1 = 1 by decide, one_mul]

/-- Equal positive sizes of two disjoint sets have an even number of orderings. -/
private theorem diagonal {n j : ℕ} (hj : j < n) : C n j * C j (n-j) = 0 := by
  unfold C
  by_cases h : n-j ≤ j
  · rw [← Nat.cast_mul, ← Nat.choose_symm h,
        Nat.choose_mul (show j-(n-j) ≤ j by omega),
        show n-(j-(n-j)) = 2*(n-j) by omega, show j-(j-(n-j)) = n-j by omega,
        Nat.cast_mul, ← Nat.centralBinom_eq_two_mul_choose]
    have hz : (↑(n-j).centralBinom : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.two_dvd_centralBinom_of_one_le (by omega))
    rw [hz, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega : j < n-j), Nat.cast_zero, mul_zero]

private theorem shortRow {n : ℕ} (hn : 0 < n) : ∑ i ∈ range n, C n i = 1 := by
  have h := congrArg (fun x : ℕ => (x : ZMod 2)) (Nat.sum_range_choose n)
  rw [sum_range_succ, Nat.choose_self] at h
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_pow hn.ne'] at h
  exact add_right_cancel (h.trans (cancelPair 1).symm)

private theorem pairs (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ k ∈ range (2*n), f k = ∑ k ∈ range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- Each pair of columns has full two-by-two blocks and a single diagonal entry. -/
private theorem blocks (f : ℕ → ℕ → ZMod 2) (n : ℕ) :
    (∑ j ∈ range (2*n), ∑ i ∈ range j, f i j) =
    ∑ j ∈ range n, ((∑ i ∈ range j,
      ((f (2*i) (2*j) + f (2*i+1) (2*j)) +
       (f (2*i) (2*j+1) + f (2*i+1) (2*j+1)))) + f (2*j) (2*j+1)) := by
  rw [pairs]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_succ, pairs, pairs, ← add_assoc, ← sum_add_distrib]

/-- Pairs with distinct positive sizes, before excluding disjoint pairs. -/
def total (n : ℕ) : ZMod 2 :=
  ∑ j ∈ range n, ∑ i ∈ range j, C n i * C n j

/-- The disjoint pairs among those counted by total. -/
def apart (n : ℕ) : ZMod 2 :=
  ∑ j ∈ range n, ∑ i ∈ range j, C n i * C i (n-j)

theorem splitCount (n : ℕ) : (a n : ZMod 2) = total n - apart n := by
  unfold a total apart C
  rw [Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hj' := mem_range.mp hj
  have hi' := mem_range.mp hi
  have h : i.choose (n-j) ≤ n.choose j := by
    calc
      _ ≤ n.choose (n-j) := Nat.choose_le_choose _ (by omega)
      _ = _ := Nat.choose_symm hj'.le
  rw [Nat.cast_mul, Nat.cast_sub h, mul_sub]

theorem total_even (n : ℕ) : total (2*n) = total n := by
  unfold total
  rw [blocks]
  simp only [c00, c01, zero_mul, mul_zero, add_zero]

theorem apart_even (n : ℕ) : apart (2*n) = apart n := by
  unfold apart
  rw [blocks]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [show 2*n - 2*j = 2*(n-j) by omega, show 2*n - (2*j+1) = 2*(n-j-1)+1 by omega]
  simp only [c00, c01, zero_mul, mul_zero, add_zero]

theorem total_odd {n : ℕ} (hn : 0 < n) : total (2*n+1) = 1 := by
  unfold total
  rw [sum_range_succ, blocks, pairs (fun i => C (2*n+1) i * C (2*n+1) (2*n))]
  simp only [c10, c11, cancelPair, sum_const_zero, zero_add, add_zero, squareBit]
  exact shortRow hn

theorem apart_odd {n : ℕ} (hn : 0 < n) : apart (2*n+1) = apart n + 1 := by
  unfold apart
  rw [sum_range_succ, blocks]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show 2*n+1 - 2*j = 2*(n-j)+1 by omega, show 2*n+1 - (2*j+1) = 2*(n-j) by omega]
    simp only [c01, c10, c11, c00, mul_zero, zero_add, cancelPair, diagonal hj', add_zero]
  · rw [pairs, show 2*n+1 - 2*n = 1 by omega, ← shortRow hn]
    refine sum_congr rfl fun i _ => ?_
    rw [c10, c11, show (1 : ℕ) = 2*0+1 by rfl, c01, c11]
    simp [C]

end MathsFactory.OeisA377464
