import Mathlib

/-!
OEIS A365661, https://oeis.org/A365661 (Gus Wiseman, Sep 2023):
"Triangle read by rows where T(n,k) is the number of strict integer partitions of n with a
submultiset summing to k."
Offset 0, keyword `tabl`: rows `n ≥ 0`, entries `0 ≤ k ≤ n`. Data: 1, 1, 1, 1, 0, 1, 2, 1, 1,
2, 2, 1, 0, 1, 2, 3, 1, 1, 1, 1, 3, 4, 2, 2, 1, 2, 2, 4, 5, 2, 2, 2, 2, 2, 2, 5, ...

Comment in A365661 (Gus Wiseman), the question formalized here:
"Are there only two zeros in the whole triangle?"
The two zeros in the data are T(2,1) and T(4,2).

Formalization choices:
* A strict integer partition of `n` (a partition of `n` into distinct parts) is determined by
  its set of parts, so it is represented as a `Finset ℕ` of positive integers whose sum is `n`.
  Every part is at most the sum `n`, so these sets are exactly the subsets of
  `{0, 1, ..., n}` (`Finset.range (n + 1)`) that avoid `0` and sum to `n`: `strictPartitions n`.
  (Mathlib's `Nat.Partition` with `Nodup` parts would be equivalent, but its `Fintype` instance
  does not reduce in the kernel, so the data checks below could not be run with it.)
* Because the parts are distinct, a submultiset of the parts is the same thing as a subset of
  the set of parts. "Has a submultiset summing to k" is: some `t ⊆ s` (`t ∈ s.powerset`) has
  `∑ i ∈ t, i = k`. The empty submultiset is allowed, so column `k = 0` counts all strict
  partitions of `n` (A000009, as the cross-references of A365661 say); row 0 is the empty
  partition.
* `T n k` is defined for all `n k`; the triangle is its part with `k ≤ n`, so `Claim`
  quantifies over `k ≤ n`.
* "Only two zeros in the whole triangle" is stated as: for `k ≤ n`, `T n k = 0` exactly when
  `(n, k) = (2, 1)` or `(4, 2)`, the two zeros visible in the data (checked below). This says
  the set of zeros of the triangle is exactly these two entries.
-/

namespace MathsFactory.OeisA365661

/-- The strict integer partitions of `n`, each given by its set of (distinct, positive) parts. -/
def strictPartitions (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (n + 1)).powerset.filter fun s => 0 ∉ s ∧ ∑ i ∈ s, i = n

/-- A365661: the number of strict integer partitions of `n` with a submultiset summing
to `k`. -/
def T (n k : ℕ) : ℕ :=
  ((strictPartitions n).filter fun s => ∃ t ∈ s.powerset, ∑ i ∈ t, i = k).card

/- The strict partitions of 0, ..., 7 are counted by A000009: 1, 1, 1, 2, 2, 3, 4, 5. -/
example : (List.range 8).map (fun n => (strictPartitions n).card) = [1, 1, 1, 2, 2, 3, 4, 5] := by
  decide +kernel

/- The strict partitions of 6 are (6), (5,1), (4,2) and (3,2,1). -/
example : strictPartitions 6 = {{6}, {1, 5}, {2, 4}, {1, 2, 3}} := by
  decide +kernel

/- Rows 0 to 7 of A365661 (the first 36 terms) match the OEIS data. -/
example : (List.range 8).map (fun n => (List.range (n + 1)).map (T n)) =
    [[1], [1, 1], [1, 0, 1], [2, 1, 1, 2], [2, 1, 0, 1, 2], [3, 1, 1, 1, 1, 3],
     [4, 2, 2, 1, 2, 2, 4], [5, 2, 2, 2, 2, 2, 2, 5]] := by
  decide +kernel

/-- Wiseman's question in A365661: the only zeros of the triangle are `T(2,1)` and
`T(4,2)`. -/
def Claim : Prop :=
  ∀ n k : ℕ, k ≤ n → (T n k = 0 ↔ (n = 2 ∧ k = 1) ∨ (n = 4 ∧ k = 2))

end MathsFactory.OeisA365661
