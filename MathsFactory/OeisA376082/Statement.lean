import Mathlib

/-!
OEIS A376082, https://oeis.org/A376082 (offset 1; entry by Paolo Xausa, Sep 10 2024):
"a(n) is the period of the Leonardo numbers (A001595) modulo n."
Data: 1, 1, 8, 3, 20, 8, 16, 6, 24, 20, 10, 24, 28, 16, 40, 12, 36, 24, 18, 60, ...
Formula section: "Apparently, a(2*k) = A001175(k), for k >= 1."

OEIS A001595, https://oeis.org/A001595 (offset 0):
"a(n) = a(n-1) + a(n-2) + 1, with a(0) = a(1) = 1." ("Sometimes called Leonardo numbers.")
Data: 1, 1, 3, 5, 9, 15, 25, 41, 67, 109, 177, 287, 465, 753, 1219, 1973, 3193, 5167, ...

OEIS A001175, https://oeis.org/A001175 (offset 1):
"Pisano periods (or Pisano numbers): period of Fibonacci numbers mod n."
Data: 1, 3, 8, 6, 20, 24, 16, 12, 24, 60, 10, 24, 28, 48, 40, 24, 36, 24, 18, 60, ...
(Comment there: "a(n) = least positive integer k such that F(k) == 0 (mod n) and
F(k+1) == 1 (mod n)".)

This file formalizes the "Apparently" claim: for every `k ≥ 1`, the period of the Leonardo
numbers modulo `2k` equals the period of the Fibonacci numbers modulo `k`.

Formalization choices:
* `leonardo` is A001595 with its offset 0: `leonardo 0 = leonardo 1 = 1`.
* The Fibonacci numbers are Mathlib's `Nat.fib` (`fib 0 = 0`, `fib 1 = 1`), i.e. A000045.
* "The period of `x` modulo `m`" is `periodMod x m`: the least `p > 0` with
  `x (i + p) % m = x i % m` for every `i ≥ 0` (`sInf` of the set of such `p`, which is `0`
  if the set were empty; for `m ≥ 1` it is not empty for either sequence). Both sequences are
  purely periodic modulo every `m ≥ 1` (their recurrences can be run backwards modulo `m`), so
  this is the same as the length of the periodic part. A001175's comment above (least `k` with
  `F(k) ≡ 0`, `F(k+1) ≡ 1`) is exactly this definition for the Fibonacci numbers; see
  `isPeriodMod_fib_iff` below.
* `a n = periodMod leonardo n` is A376082 and `pisano n = periodMod Nat.fib n` is A001175.
* `Claim` says: for every `k ≥ 1`, `a (2 * k) = pisano k`. A proof of `¬ Claim` shows the
  "Apparently" claim is false.

The lemmas `periodMod_eq`, `isPeriodMod_leonardo_iff` and `isPeriodMod_fib_iff` only serve the
data checks at the end: a sequence given by a two-term recurrence has period `p` modulo `m`
exactly when its first two terms come back at positions `p` and `p + 1`.
-/

namespace MathsFactory.OeisA376082

/-- The Leonardo numbers, A001595: `a(0) = a(1) = 1`, `a(n) = a(n-1) + a(n-2) + 1`. -/
def leonardo : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => leonardo (n + 1) + leonardo n + 1

/-- `p` is a period of the sequence `x` modulo `m`: `p > 0` and `x (i + p) ≡ x i (mod m)` for
every `i`. -/
def IsPeriodMod (x : ℕ → ℕ) (m p : ℕ) : Prop :=
  0 < p ∧ ∀ i, x (i + p) % m = x i % m

/-- The period of the sequence `x` modulo `m`: the least `p` with `IsPeriodMod x m p`. -/
noncomputable def periodMod (x : ℕ → ℕ) (m : ℕ) : ℕ :=
  sInf {p | IsPeriodMod x m p}

/-- A376082: the period of the Leonardo numbers modulo `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  periodMod leonardo n

/-- A001175: the Pisano period, the period of the Fibonacci numbers modulo `n`. -/
noncomputable def pisano (n : ℕ) : ℕ :=
  periodMod Nat.fib n

/-- The claim from the Formula section of A376082: `a(2*k) = A001175(k)` for `k ≥ 1`. -/
def Claim : Prop :=
  ∀ k : ℕ, 1 ≤ k → a (2 * k) = pisano k

/-! ### Data checks -/

/- The first terms of A001595 match its data section. -/
example : (List.range 18).map leonardo =
    [1, 1, 3, 5, 9, 15, 25, 41, 67, 109, 177, 287, 465, 753, 1219, 1973, 3193, 5167] := by
  decide

theorem periodMod_eq {x : ℕ → ℕ} {m p : ℕ} (hp : IsPeriodMod x m p)
    (hmin : ∀ q < p, ¬ IsPeriodMod x m q) : periodMod x m = p := by
  apply le_antisymm (Nat.sInf_le hp)
  by_contra h
  exact hmin _ (not_le.mp h) (Nat.sInf_mem (s := {p | IsPeriodMod x m p}) ⟨p, hp⟩)

theorem isPeriodMod_leonardo_iff (m p : ℕ) : IsPeriodMod leonardo m p ↔
    0 < p ∧ leonardo p % m = leonardo 0 % m ∧ leonardo (p + 1) % m = leonardo 1 % m := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, by simpa using h 0, by simpa [Nat.add_comm] using h 1⟩
  · rintro ⟨hp, h0, h1⟩
    refine ⟨hp, fun i => ?_⟩
    have key : ∀ i, leonardo (i + p) % m = leonardo i % m ∧
        leonardo (i + 1 + p) % m = leonardo (i + 1) % m := by
      intro i
      induction i with
      | zero => exact ⟨by simpa using h0, by simpa [Nat.add_comm] using h1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have e : n + 1 + 1 + p = (n + p) + 2 := by omega
        rw [e, leonardo, show n + p + 1 = n + 1 + p by omega, leonardo]
        exact Nat.ModEq.add_right 1 (Nat.ModEq.add ih.2 ih.1)
    exact (key i).1

theorem isPeriodMod_fib_iff (m p : ℕ) : IsPeriodMod Nat.fib m p ↔
    0 < p ∧ Nat.fib p % m = 0 ∧ Nat.fib (p + 1) % m = 1 % m := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, by simpa using h 0, by simpa [Nat.add_comm] using h 1⟩
  · rintro ⟨hp, h0, h1⟩
    refine ⟨hp, fun i => ?_⟩
    have key : ∀ i, Nat.fib (i + p) % m = Nat.fib i % m ∧
        Nat.fib (i + 1 + p) % m = Nat.fib (i + 1) % m := by
      intro i
      induction i with
      | zero => exact ⟨by simpa using h0, by simpa [Nat.add_comm] using h1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have e : n + 1 + 1 + p = (n + p) + 2 := by omega
        rw [e, Nat.fib_add_two, show n + p + 1 = n + 1 + p by omega, Nat.fib_add_two]
        exact Nat.ModEq.add ih.1 ih.2
    exact (key i).1

instance (m p : ℕ) : Decidable (IsPeriodMod leonardo m p) :=
  decidable_of_iff _ (isPeriodMod_leonardo_iff m p).symm

instance (m p : ℕ) : Decidable (IsPeriodMod Nat.fib m p) :=
  decidable_of_iff _ (isPeriodMod_fib_iff m p).symm

/- The first ten terms of A376082 match its data section. -/
example : a 1 = 1 := periodMod_eq (by decide) (by decide)
example : a 2 = 1 := periodMod_eq (by decide) (by decide)
example : a 3 = 8 := periodMod_eq (by decide) (by decide)
example : a 4 = 3 := periodMod_eq (by decide) (by decide)
example : a 5 = 20 := periodMod_eq (by decide) (by decide)
example : a 6 = 8 := periodMod_eq (by decide) (by decide)
example : a 7 = 16 := periodMod_eq (by decide) (by decide)
example : a 8 = 6 := periodMod_eq (by decide) (by decide)
example : a 9 = 24 := periodMod_eq (by decide) (by decide)
example : a 10 = 20 := periodMod_eq (by decide) (by decide)

/- The first ten terms of A001175 match its data section. -/
example : pisano 1 = 1 := periodMod_eq (by decide) (by decide)
example : pisano 2 = 3 := periodMod_eq (by decide) (by decide)
example : pisano 3 = 8 := periodMod_eq (by decide) (by decide)
example : pisano 4 = 6 := periodMod_eq (by decide) (by decide)
example : pisano 5 = 20 := periodMod_eq (by decide) (by decide)
example : pisano 6 = 24 := periodMod_eq (by decide) (by decide)
example : pisano 7 = 16 := periodMod_eq (by decide) (by decide)
example : pisano 8 = 12 := periodMod_eq (by decide) (by decide)
example : pisano 9 = 24 := periodMod_eq (by decide) (by decide)
example : pisano 10 = 60 := periodMod_eq (by decide) (by decide)

end MathsFactory.OeisA376082
