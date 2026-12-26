import Mathlib

/-!
OEIS A381079, https://oeis.org/A381079 (entry by Gus Wiseman, Mar 03 2025):
"Number of integer partitions of n whose greatest multiplicity is equal to their sum of distinct
parts."
Offset 0. Data: 0, 1, 0, 0, 1, 1, 0, 3, 1, 3, 1, 2, 0, 7, 2, 6, 7, 11, 3, 19, 8, 22, 16, ...
Comment: "Are there only 4 zeros?"
Example: "The partition (3,2,2,1,1,1,1,1,1) has greatest multiplicity 6 and distinct parts
(3,2,1) with sum 6, so is counted under a(13)."
Mathematica:
`Table[Length[Select[IntegerPartitions[n],Max@@Length/@Split[#]==Total[Union[#]]&]],{n,0,30}]`.

This file formalizes the question with the answer "yes".

Formalization choices:
* A partition of `n` is Mathlib's `Nat.Partition n`: a multiset of positive integers (the parts)
  with sum `n`. The multiplicity of a part `i` is `p.parts.count i`.
* `IsCounted p`: the greatest multiplicity of `p` equals the sum of its distinct parts. The
  greatest multiplicity is the multiplicity of a most frequent part, so this says: some part `i`
  occurs at least as often as every part (`Max@@Length/@Split[#]` is its multiplicity), and that
  multiplicity equals the sum of the distinct parts, `p.parts.dedup.sum` (`Total[Union[#]]`).
  The empty partition has no parts, so it is not counted. This matches the entry: Mathematica's
  `Max@@{}` is `-Infinity`, which is not `Total[{}] = 0`, and the data has `a(0) = 0`.
* `a n` counts the partitions of `n` satisfying `IsCounted`.
* The data has five zeros, at `n = 0, 2, 3, 6, 12`. The value `a(0) = 0` comes from the
  convention for the empty partition above, so the "4 zeros" of the comment are the zeros at
  positive `n`: 2, 3, 6 and 12. `Claim` says these are the only ones: for every `n ≥ 1`,
  `a n = 0` exactly when `n` is 2, 3, 6 or 12.
-/

namespace MathsFactory.OeisA381079

/-- The greatest multiplicity of the partition `p` equals the sum of its distinct parts: some part
`i` occurs at least as often as every other part, and its multiplicity equals the sum of the
distinct parts of `p`. -/
def IsCounted {n : ℕ} (p : n.Partition) : Prop :=
  ∃ i ∈ p.parts, (∀ j ∈ p.parts, p.parts.count j ≤ p.parts.count i) ∧
    p.parts.count i = p.parts.dedup.sum

instance {n : ℕ} : DecidablePred (IsCounted (n := n)) := fun _ =>
  Multiset.decidableExistsMultiset

/-- A381079: the number of integer partitions of `n` whose greatest multiplicity is equal to
their sum of distinct parts. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter IsCounted).card

/-- Wiseman's question "Are there only 4 zeros?", answered "yes": for `n ≥ 1`, `a n = 0` exactly
when `n` is 2, 3, 6 or 12. -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 12)

/-! ### Sanity checks against the entry

`decide` cannot evaluate `a n` for `n ≥ 1` (Mathlib's `Fintype (Nat.Partition n)` instance goes
through compositions and does not reduce in the kernel), so the checks below test `IsCounted` on
the partitions the entry lists, plus `a 0 = 0`. -/

/- The entry's example: (3,2,2,1,1,1,1,1,1) is counted under a(13). -/
example : IsCounted (Nat.Partition.ofMultiset {3, 2, 2, 1, 1, 1, 1, 1, 1}) := by
  decide +kernel

/- Every partition in the entry's table "The a(1) = 1 through a(13) = 7 partitions" is counted:
a(1): 1; a(4): 22; a(5): 2111; a(7): 2221, 22111, 31111; a(8): 22211;
a(9): 333, 222111, 411111; a(10): 331111; a(11): 5111111, 32111111;
a(13): 33331, 322222, 3331111, 4411111, 61111111, 322111111, 421111111. -/
example : ∀ s ∈ ([{1}, {2, 2}, {2, 1, 1, 1}, {2, 2, 2, 1}, {2, 2, 1, 1, 1}, {3, 1, 1, 1, 1},
    {2, 2, 2, 1, 1}, {3, 3, 3}, {2, 2, 2, 1, 1, 1}, {4, 1, 1, 1, 1, 1}, {3, 3, 1, 1, 1, 1},
    {5, 1, 1, 1, 1, 1, 1}, {3, 2, 1, 1, 1, 1, 1, 1}, {3, 3, 3, 3, 1}, {3, 2, 2, 2, 2, 2},
    {3, 3, 3, 1, 1, 1, 1}, {4, 4, 1, 1, 1, 1, 1}, {6, 1, 1, 1, 1, 1, 1, 1},
    {3, 2, 2, 1, 1, 1, 1, 1, 1}, {4, 2, 1, 1, 1, 1, 1, 1, 1}] : List (Multiset ℕ)),
    IsCounted (Nat.Partition.ofMultiset s) := by
  decide +kernel

/- Some partitions that are not counted: (1,1) has greatest multiplicity 2 but distinct parts
summing to 1; (2,2,2) has 3 and 2; (3,2,1) has 1 and 6; (2,1,1,1,1) has 4 and 3. -/
example : ∀ s ∈ ([{1, 1}, {2, 2, 2}, {3, 2, 1}, {2, 1, 1, 1, 1}] : List (Multiset ℕ)),
    ¬ IsCounted (Nat.Partition.ofMultiset s) := by
  decide +kernel

/- The empty partition (the only partition of 0) is not counted, so `a 0 = 0`, as in the data. -/
example : a 0 = 0 := by
  decide +kernel

end MathsFactory.OeisA381079
