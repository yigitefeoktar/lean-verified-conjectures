import Mathlib

/-!
OEIS A062400 (offset 1; Amarnath Murthy, Jun 28 2001): https://oeis.org/A062400

Name: "Smallest multiple of n with property that digits are even and each digit is two more
(mod 10) than the previous digit; or 0 if no such multiple exists."
Data: 2, 2, 6, 4, 80, 6, 46802, 8, 468, 80, 68024, 24, 468, 46802, 4680, 80, 68, 468, 6802,
80, 80246802468, 68024, 46, 24, 0, 468, 680246802, 80246802468, 680246802468, 4680,
24680246802468, 0, 680246802468024, 68, 802468024680, 468, 24680246802468, 6802
Example: "a(7) = 7*6686 = 46802 and this number has increasing larger even digits (mod 10).
a(12) = 24 = 12*2 has increasing even digits."
Comments: "25 is impossible; its multiples end either with the digits 00 or 50."
"Multiples of 16 except 16 and 80 are impossible. Of the 625 multiples of 16 mod 10000, none
are 246, 2468, 4680, 6802, or 8024. That leaves only 80 as a possible value for multiples of
16. It appears that the multiples of 16 and 25 are the only numbers for which a(n) = 0.
- Franklin T. Adams-Watters, Nov 03 2009"
PARI (Charles R Greathouse IV):
`a(n)=if(n%25==0 || (n%16==0&80%n!=0), 0, k=0; while(evenincr(k)%n!=0, k++); evenincr(k))`
"/* This program will loop if the conjecture above is incorrect. */"

Formalization choices:
* "Multiple of n" means a positive multiple (the Mathematica program of the entry tries
  `k = n, 2n, 3n, ...`); `0` is excluded, otherwise every term would be `0`.
* `IsRun x`: `x > 0`, every decimal digit of `x` is even, and, reading the digits from the most
  significant one (`(Nat.digits 10 x).reverse`, as `IntegerDigits` in the entry's Mathematica
  program), each digit is the previous one plus 2, mod 10. `List.IsChain R [d₁, d₂, ..., dₖ]`
  says `R d₁ d₂`, `R d₂ d₃`, ..., `R dₖ₋₁ dₖ`; one-digit numbers satisfy it trivially.
* `a n` is the least `x` with `IsRun x` and `n ∣ x` (`Nat.find`), or `0` if no such `x` exists,
  for every `n ≥ 1` (offset 1).
* The conjecture: `a(n) = 0` exactly for the multiples of 25 and the multiples of 16 other than
  16 and 80. The PARI program writes this as `n%25==0 || (n%16==0 && 80%n!=0)`; for `n ≥ 1`,
  `80 % n ≠ 0` means `¬ n ∣ 80`. The claim is that equivalence for all `n ≥ 1`.
* Checks below: some runs and non-runs; every nonzero data term `v = a(n)` is a run divisible
  by `n` (so `a(n) ≠ 0` and `a(n) ≤ v`); and `a(n) = v` exactly for the data terms up to 468.
-/

namespace MathsFactory.OeisA062400

/-- `x` is positive, its decimal digits are all even, and each digit is two more (mod 10) than
the previous digit (digits read from the most significant one). -/
def IsRun (x : ℕ) : Prop :=
  0 < x ∧ (∀ d ∈ Nat.digits 10 x, Even d) ∧
    (Nat.digits 10 x).reverse.IsChain (fun p q => q = (p + 2) % 10)

instance : DecidablePred IsRun := fun x => by unfold IsRun; infer_instance

open Classical in
/-- A062400: the smallest positive multiple of `n` that is a run, or `0` if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ x, IsRun x ∧ n ∣ x then Nat.find h else 0

/-- The conjecture of the entry: `a(n) = 0` iff `25 ∣ n`, or `16 ∣ n` and `n ∤ 80`. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ 25 ∣ n ∨ (16 ∣ n ∧ ¬ n ∣ 80))

/- Runs and non-runs: the rule goes from the most significant digit (`24` is a run, `42` is
not), wraps around mod 10 (`80`, `6802`), needs even digits (`13579` rises by 2 but is not a
run), and `0` is not a run. -/
example : IsRun 2 ∧ IsRun 24 ∧ IsRun 80 ∧ IsRun 6802 ∧ IsRun 46802 ∧ IsRun 80246802468 := by
  decide +kernel
example : ¬ IsRun 0 ∧ ¬ IsRun 42 ∧ ¬ IsRun 13579 ∧ ¬ IsRun 2460 ∧ ¬ IsRun 28 ∧ ¬ IsRun 20 := by
  decide +kernel

/-- The data: `(n, a(n))` for `n = 1, ..., 38`. -/
def data : List (ℕ × ℕ) :=
  [(1, 2), (2, 2), (3, 6), (4, 4), (5, 80), (6, 6), (7, 46802), (8, 8), (9, 468), (10, 80),
    (11, 68024), (12, 24), (13, 468), (14, 46802), (15, 4680), (16, 80), (17, 68), (18, 468),
    (19, 6802), (20, 80), (21, 80246802468), (22, 68024), (23, 46), (24, 24), (25, 0),
    (26, 468), (27, 680246802), (28, 80246802468), (29, 680246802468), (30, 4680),
    (31, 24680246802468), (32, 0), (33, 680246802468024), (34, 68), (35, 802468024680),
    (36, 468), (37, 24680246802468), (38, 6802)]

/- Every nonzero data term `v` at `n` is a run divisible by `n`, so `a n ≠ 0` and `a n ≤ v`. -/
example : ∀ t ∈ data, t.2 ≠ 0 → IsRun t.2 ∧ t.1 ∣ t.2 := by decide +kernel

/-- `a n = v` follows from: `v` is a run divisible by `n`, and no smaller run is. -/
theorem a_eq_of_check (n v : ℕ) (hv : IsRun v ∧ n ∣ v) (hlt : ∀ x < v, ¬ (IsRun x ∧ n ∣ x)) :
    a n = v := by
  unfold a
  split_ifs with h
  · rw [Nat.find_eq_iff]
    exact ⟨hv, hlt⟩
  · exact absurd ⟨v, hv⟩ h

/- The data terms up to 468 are exact. -/
example : a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 6 ∧ a 4 = 4 ∧ a 6 = 6 ∧ a 8 = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact a_eq_of_check _ _ (by decide +kernel) (by decide +kernel)
example : a 5 = 80 ∧ a 10 = 80 ∧ a 12 = 24 ∧ a 16 = 80 ∧ a 17 = 68 ∧ a 20 = 80 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact a_eq_of_check _ _ (by decide +kernel) (by decide +kernel)
example : a 23 = 46 ∧ a 24 = 24 ∧ a 34 = 68 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact a_eq_of_check _ _ (by decide +kernel) (by decide +kernel)
example : a 9 = 468 ∧ a 13 = 468 ∧ a 18 = 468 ∧ a 26 = 468 ∧ a 36 = 468 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact a_eq_of_check _ _ (by decide +kernel) (by decide +kernel)

end MathsFactory.OeisA062400
