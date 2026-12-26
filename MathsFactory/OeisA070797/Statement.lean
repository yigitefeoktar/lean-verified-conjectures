import Mathlib

/-!
OEIS A070797 (offset 1; Klaus Brockhaus, May 2002): https://oeis.org/A070797

Name: "Integers n such that the 'Reverse and Add!' trajectory of n joins the trajectory of
108."
Data: 108, 126, 144, 153, 162, 171, 180, 189, 207, 225, 243, 252, 261, 270, 279, 288, 306,
324, 342, 351, 360, 378, 387, 405, 423, 441, 450, 477, 486, 504, 522, 540, 549, 576, 585, 603,
621, 648, 675, 684, 702, 720, 747, 774, 783, 801, 846, 873, 882, 900, 909
Example: "The trajectory of 909 is part of the trajectory of 108; the trajectory of 126 joins
the trajectory of 108 at 4069593 after 12 steps."
Comment: "It appears that the first differences of this sequence are always a multiple of 9.
- _Robert Price_, Oct 20 2019"

Formalization choices:
* `rev x` is `x` with its decimal digits reversed: `Nat.digits 10 x` lists the digits of `x`
  from the least significant one, and `Nat.ofDigits 10` reads the reversed list back. Leading
  zeros of the reversal vanish (`rev 120 = 21`), and `rev 0 = 0`.
* One "Reverse and Add!" step is `R x = x + rev x`. The trajectory of `x` is
  `x, R x, R (R x), ...`; it does not stop at palindromes (the entry's example: the trajectory
  of 909 = R 108 is part of the trajectory of 108).
* `n` is a term iff the two trajectories meet: `R^[i] n = R^[j] 108` for some `i, j ≥ 0`
  (`IsTerm`). The terms are natural numbers (keyword `nonn`); `0` is not a term (its
  trajectory is constantly `0`, while that of `108` increases), so nothing changes by starting
  from `ℕ`.
* The sequence lists the terms in increasing order with offset 1, so `a(m + 1) = Nat.nth
  IsTerm m`, and the first differences are `a(m + 2) - a(m + 1) = Nat.nth IsTerm (m + 1) -
  Nat.nth IsTerm m` for `m ≥ 0`. Since the sequence increases, "this difference is a multiple
  of 9" says exactly `Nat.nth IsTerm (m + 1) ≡ Nat.nth IsTerm m [MOD 9]`, which is the claim
  (stated with `Nat.ModEq`, so no truncated subtraction is involved).
* Below, every one of the 51 data terms is checked to be a term, with explicit meeting indices
  (`126` meets at `R^[12] 126 = 4069593 = R^[8] 108`, as in the example). That no other number
  below 909 is a term cannot be checked by a finite computation (a non-meeting trajectory is
  infinite), so it is not checked here.
-/

namespace MathsFactory.OeisA070797

/-- `x` with its decimal digits reversed (leading zeros of the result dropped). -/
def rev (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- One "Reverse and Add!" step. -/
def R (x : ℕ) : ℕ := x + rev x

/-- `n` is a term of A070797: the "Reverse and Add!" trajectory of `n` joins that of `108`. -/
def IsTerm (n : ℕ) : Prop := ∃ i j : ℕ, R^[i] n = R^[j] 108

/- Reversal drops leading zeros; the trajectory of 108 begins 108, 909, 1818, 9999, 19998. -/
example : rev 120 = 21 ∧ rev 0 = 0 ∧ rev 4069593 = 3959604 := by decide +kernel
example : R 108 = 909 ∧ R 909 = 1818 ∧ R 1818 = 9999 ∧ R 9999 = 19998 := by decide +kernel

/- The entry's example: the trajectory of 126 joins that of 108 at 4069593 after 12 steps
(the 8th step of the trajectory of 108), and not earlier: none of the first 12 points of 126's
trajectory is among the first 20 points of 108's (and `R^[19] 108` already exceeds
4069593, while both trajectories increase). -/
example : R^[12] 126 = 4069593 ∧ R^[8] 108 = 4069593 := by decide +kernel
example : ∀ i < 12, ∀ j < 20, R^[i] 126 ≠ R^[j] 108 := by decide +kernel

/-- The 51 data terms `n`, each with meeting indices `(i, j)`: `R^[i] n = R^[j] 108`. -/
def dataWitnesses : List (ℕ × ℕ × ℕ) :=
  [(108, 0, 0), (126, 12, 8), (144, 14, 8), (153, 2, 1), (162, 13, 8), (171, 15, 8),
    (180, 14, 8), (189, 13, 8), (207, 1, 1), (225, 12, 8), (243, 14, 8), (252, 2, 1),
    (261, 13, 8), (270, 15, 8), (279, 4, 3), (288, 13, 8), (306, 1, 1), (324, 12, 8),
    (342, 14, 8), (351, 2, 1), (360, 13, 8), (378, 4, 3), (387, 13, 8), (405, 1, 1),
    (423, 12, 8), (441, 14, 8), (450, 2, 1), (477, 4, 3), (486, 13, 8), (504, 1, 1),
    (522, 12, 8), (540, 14, 8), (549, 11, 8), (576, 4, 3), (585, 13, 8), (603, 1, 1),
    (621, 12, 8), (648, 11, 8), (675, 4, 3), (684, 13, 8), (702, 1, 1), (720, 12, 8),
    (747, 11, 8), (774, 4, 3), (783, 13, 8), (801, 1, 1), (846, 11, 8), (873, 4, 3),
    (882, 13, 8), (900, 1, 1), (909, 0, 1)]

/- The first components are exactly the entry's data. -/
example : dataWitnesses.map Prod.fst =
    [108, 126, 144, 153, 162, 171, 180, 189, 207, 225, 243, 252, 261, 270, 279, 288, 306, 324,
      342, 351, 360, 378, 387, 405, 423, 441, 450, 477, 486, 504, 522, 540, 549, 576, 585, 603,
      621, 648, 675, 684, 702, 720, 747, 774, 783, 801, 846, 873, 882, 900, 909] := by
  decide

/- The indices are correct, so every data term is a term. -/
theorem dataWitnesses_meet : ∀ t ∈ dataWitnesses, R^[t.2.1] t.1 = R^[t.2.2] 108 := by
  decide +kernel

example : ∀ t ∈ dataWitnesses, IsTerm t.1 := fun t ht => ⟨t.2.1, t.2.2, dataWitnesses_meet t ht⟩

/-- Price's remark in A070797: every first difference of the sequence is a multiple of 9,
i.e. consecutive terms `a(m + 1) = Nat.nth IsTerm m` and `a(m + 2)` are congruent mod 9. -/
def Claim : Prop := ∀ m : ℕ, Nat.nth IsTerm (m + 1) ≡ Nat.nth IsTerm m [MOD 9]

end MathsFactory.OeisA070797
