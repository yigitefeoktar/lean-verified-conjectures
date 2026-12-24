import MathsFactory.OeisA375485.Statement

/-!
# Proof of the OEIS A375485 reflection identity

Let `B = 2^k` and `B ≤ n < 2B`, so `n = B + m` with `m < B` and `A054429 n = B + (B - 1 - m)`.

* `a_two_pow_add`: `a (B + m) = P + a m`, where `P` counts primes in `[B, 2B)`. The `j < B` part of
  the count is a bijection onto `[B, 2B)`, and for `j = B + j'` we have `(B + m) XOR (B + j') = m XOR j'`.
* `a_add_a_compl`: `a m + a (B - 1 - m) = Q`, where `Q` counts primes in `[0, B)`. Writing
  `B - 1 - x = x XOR (B - 1)` turns the second count into the count over `i ∈ [m, B)` of
  `[m XOR i prime]`, and together with the first count this covers all of `[0, B)`
  (with `i = m` counted twice, but `m XOR m = 0` is not prime).

So `a n + a (A054429 n) = 2 P + Q`, which only depends on `k`.
-/

namespace MathsFactory.OeisA375485

open Finset

/-- Indicator of "`m XOR i` is prime". -/
def ind (m i : ℕ) : ℕ := if (m ^^^ i).Prime then 1 else 0

lemma a_eq_sum (n : ℕ) : a n = ∑ j ∈ range (n + 1), ind n j := by
  unfold a ind
  rw [card_filter]

/-- Adding the top bit is an XOR: for `x < 2^k`, `2^k + x = 2^k XOR x`. -/
lemma two_pow_add_eq_xor {k x : ℕ} (hx : x < 2 ^ k) : 2 ^ k + x = 2 ^ k ^^^ x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]
    simp [h.ne']
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    simp
  · have h1 : 2 ^ k + x < 2 ^ i := by
      have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this
      omega
    have h2 : x < 2 ^ i := lt_of_le_of_lt (Nat.le_add_left _ _) h1
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    simp [h.ne]

/-- Complementing the low `k` bits: for `x < 2^k`, `x XOR (2^k - 1) = 2^k - 1 - x`. -/
lemma xor_two_pow_sub_one {k x : ℕ} (hx : x < 2 ^ k) : x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x := by
  have h := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNatLT x hx))
  rw [BitVec.toNat_xor, BitVec.toNat_allOnes, BitVec.toNat_not, BitVec.toNat_ofNatLT] at h
  exact h

lemma xor_cancel_left (b x y : ℕ) : (b ^^^ x) ^^^ (b ^^^ y) = x ^^^ y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases b.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl

lemma xor_rotate (x y z : ℕ) : (x ^^^ z) ^^^ y = x ^^^ (y ^^^ z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> rfl

/-- XOR with a fixed `x < 2^k` permutes `[0, 2^k)`. -/
lemma sum_xor_range {k x : ℕ} (hx : x < 2 ^ k) (g : ℕ → ℕ) :
    ∑ i ∈ range (2 ^ k), g (x ^^^ i) = ∑ i ∈ range (2 ^ k), g i := by
  apply Finset.sum_nbij' (fun i => x ^^^ i) (fun i => x ^^^ i)
  · intro i hi
    simp only [mem_range] at hi ⊢
    exact Nat.xor_lt_two_pow hx hi
  · intro i hi
    simp only [mem_range] at hi ⊢
    exact Nat.xor_lt_two_pow hx hi
  · intro i _
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro i _
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro i _
    rfl

/-- Lemma L1: `a (2^k + m) = P + a m` for `m < 2^k`. -/
lemma a_two_pow_add {k m : ℕ} (hm : m < 2 ^ k) :
    a (2 ^ k + m) = (∑ i ∈ range (2 ^ k), if (2 ^ k + i).Prime then 1 else 0) + a m := by
  rw [a_eq_sum (2 ^ k + m), a_eq_sum m, Nat.add_assoc, Finset.sum_range_add]
  congr 1
  · calc ∑ j ∈ range (2 ^ k), ind (2 ^ k + m) j
          = ∑ j ∈ range (2 ^ k), (fun i => if (2 ^ k + i).Prime then 1 else 0) (m ^^^ j) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj' : j < 2 ^ k := mem_range.mp hj
            show (if ((2 ^ k + m) ^^^ j).Prime then 1 else 0)
                = if (2 ^ k + (m ^^^ j)).Prime then 1 else 0
            rw [two_pow_add_eq_xor hm, two_pow_add_eq_xor (Nat.xor_lt_two_pow hm hj'),
              Nat.xor_assoc]
      _ = ∑ i ∈ range (2 ^ k), if (2 ^ k + i).Prime then 1 else 0 :=
            sum_xor_range hm (fun i => if (2 ^ k + i).Prime then 1 else 0)
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < 2 ^ k := by
      have := mem_range.mp hj
      omega
    unfold ind
    rw [two_pow_add_eq_xor hm, two_pow_add_eq_xor hj', xor_cancel_left]

/-- Lemma L2: `a m + a (2^k - 1 - m) = Q` for `m < 2^k`. -/
lemma a_add_a_compl {k m : ℕ} (hm : m < 2 ^ k) :
    a m + a (2 ^ k - 1 - m) = ∑ i ∈ range (2 ^ k), if i.Prime then 1 else 0 := by
  have hQ : ∑ i ∈ range (2 ^ k), ind m i = ∑ i ∈ range (2 ^ k), if i.Prime then 1 else 0 :=
    sum_xor_range hm (fun i => if i.Prime then 1 else 0)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ k = m + N := ⟨2 ^ k - m, by omega⟩
  have hsplit : ∑ i ∈ range (2 ^ k), ind m i
      = ∑ i ∈ range m, ind m i + ∑ t ∈ range N, ind m (m + t) := by
    rw [hN, Finset.sum_range_add]
  have ha : a m = ∑ i ∈ range m, ind m i := by
    rw [a_eq_sum, Finset.sum_range_succ]
    have h0 : ind m m = 0 := by simp [ind, Nat.not_prime_zero]
    rw [h0, add_zero]
  have hb : a (2 ^ k - 1 - m) = ∑ t ∈ range N, ind m (m + t) := by
    rw [← Finset.sum_range_reflect (fun t => ind m (m + t)) N, a_eq_sum,
      show 2 ^ k - 1 - m + 1 = N by omega]
    apply Finset.sum_congr rfl
    intro j hj
    have hjN : j < N := mem_range.mp hj
    have hj' : j < 2 ^ k := by omega
    have e1 : m + (N - 1 - j) = 2 ^ k - 1 - j := by omega
    show ind (2 ^ k - 1 - m) j = ind m (m + (N - 1 - j))
    rw [e1]
    unfold ind
    rw [← xor_two_pow_sub_one hj', ← xor_two_pow_sub_one hm, xor_rotate]
  rw [ha, hb, ← hsplit, hQ]

theorem proof : Claim := by
  intro k
  refine ⟨2 * (∑ i ∈ range (2 ^ k), if (2 ^ k + i).Prime then 1 else 0)
    + ∑ i ∈ range (2 ^ k), if i.Prime then 1 else 0, ?_⟩
  intro n h1 h2
  have hlog : Nat.log 2 n = k := Nat.log_eq_of_pow_le_of_lt_pow h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 ^ k + m := ⟨n - 2 ^ k, by omega⟩
  have hm : m < 2 ^ k := by
    rw [pow_succ] at h2
    omega
  have hA : A054429 (2 ^ k + m) = 2 ^ k + (2 ^ k - 1 - m) := by
    unfold A054429
    rw [hlog]
    omega
  have hc : 2 ^ k - 1 - m < 2 ^ k := by omega
  rw [hA, a_two_pow_add hm, a_two_pow_add hc]
  have := a_add_a_compl hm
  omega

end MathsFactory.OeisA375485
