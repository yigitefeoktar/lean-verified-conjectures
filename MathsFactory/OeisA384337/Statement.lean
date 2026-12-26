import Mathlib

/-!
OEIS A384337, https://oeis.org/A384337 (entry by Robert Israel, May 2025):
"Numbers k such that there exists m > k with k | m^3 + 1 and m | k^3 + 1."
Offset 1. Data: 1, 2, 3, 5, 9, 14, 35, 45, 49, 54, 61, 65, 93, 99, 114, 117, 146, 147, ...
Comments (Robert Israel): "If k is a term with m > k, k | m^3 + 1 and m | k^3 + 1, then m is
also a term, as with s = (m^3 + 1)/k we have s > m (in fact s > m^2), s | m^3 + 1 and
m | s^3 + 1.  In particular, the sequence is infinite."
"Are there any terms divisible by 4?"

This file formalizes that question with the answer "no".

Formalization choices:
* `InSeq k` is the defining property of the entry, read literally over the natural numbers:
  some natural number `m` with `k < m`, `k ∣ m ^ 3 + 1` and `m ∣ k ^ 3 + 1`. (`k = 0` never
  qualifies, since `0 ∣ m ^ 3 + 1` would force `m ^ 3 + 1 = 0`; the entry's terms are positive.)
* `Claim`: no `k` with `InSeq k` is divisible by `4`. A proof of `Claim` answers the entry's
  question "Are there any terms divisible by 4?" with "no"; a proof of `¬ Claim` would answer
  it with "yes".
-/

namespace MathsFactory.OeisA384337

/-- `k` is a term of A384337: there exists `m > k` with `k ∣ m ^ 3 + 1` and `m ∣ k ^ 3 + 1`. -/
def InSeq (k : ℕ) : Prop :=
  ∃ m : ℕ, k < m ∧ k ∣ m ^ 3 + 1 ∧ m ∣ k ^ 3 + 1

/-- The question in A384337, answered "no": no term of the sequence is divisible by `4`. -/
def Claim : Prop :=
  ∀ k : ℕ, InSeq k → ¬ 4 ∣ k

/-! ### Sanity checks against the entry -/

/-- Since `m ∣ k ^ 3 + 1` forces `m ≤ k ^ 3 + 1`, membership is a finite search. -/
lemma inSeq_iff_bounded (k : ℕ) :
    InSeq k ↔ ∃ m ∈ Finset.Ioc k (k ^ 3 + 1), k ∣ m ^ 3 + 1 ∧ m ∣ k ^ 3 + 1 := by
  constructor
  · rintro ⟨m, hkm, h1, h2⟩
    exact ⟨m, Finset.mem_Ioc.2 ⟨hkm, Nat.le_of_dvd (Nat.succ_pos _) h2⟩, h1, h2⟩
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨m, (Finset.mem_Ioc.1 hm).1, h1, h2⟩

/- The data terms up to 61 are in the sequence, with partners
1 → 2, 2 → 3, 3 → 14, 5 → 9, 9 → 146, 14 → 45, 35 → 54, 45 → 6509, 49 → 325, 54 → 4499,
61 → 16213. -/
example : InSeq 1 ∧ InSeq 2 ∧ InSeq 3 ∧ InSeq 5 ∧ InSeq 9 ∧ InSeq 14 ∧ InSeq 35 ∧ InSeq 45 ∧
    InSeq 49 ∧ InSeq 54 ∧ InSeq 61 :=
  ⟨⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨14, by norm_num⟩, ⟨9, by norm_num⟩,
    ⟨146, by norm_num⟩, ⟨45, by norm_num⟩, ⟨54, by norm_num⟩, ⟨6509, by norm_num⟩,
    ⟨325, by norm_num⟩, ⟨4499, by norm_num⟩, ⟨16213, by norm_num⟩⟩

/- The numbers between the first six terms are not in the sequence (and neither is 0), so the
terms up to 14 are exactly 1, 2, 3, 5, 9, 14, as in the entry's data. -/
example : ∀ k ∈ [0, 4, 6, 7, 8, 10, 11, 12, 13], ¬ InSeq k := by
  simp only [inSeq_iff_bounded]
  decide +kernel

end MathsFactory.OeisA384337
