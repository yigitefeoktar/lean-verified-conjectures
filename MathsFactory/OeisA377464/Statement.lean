import Mathlib

/-!
https://oeis.org/A377464 (offset 0)

"Number of connected pairs of subsets of [n] with each being a different size."

"Empirically, a(A075930(n)) == 1 (mod 2)."

Use the entry's binomial formula with the same domain 0 ≤ i < j < m,
summing over j first. The two subset sizes are m - i and m - j.

https://oeis.org/A075930 (offset 0, first terms 7, 11, 13, 14, 19)
adjoins the inverted parity bit to each positive nonpower of two
(https://oeis.org/A057716, omitting its initial zero). Equivalently, the
range consists of numbers with an odd number of binary ones, at least three.
Indeed the input has at least two ones, and deleting the low bit of any
such output recovers a valid input. Only the range matters for a universal claim.
-/

namespace MathsFactory.OeisA377464

def a (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
    m.choose i * (m.choose j - i.choose (m - j))

def weight (m : ℕ) : ℕ := (Nat.digits 2 m).sum

def Claim : Prop := ∀ m : ℕ, 3 ≤ weight m → weight m % 2 = 1 → a m % 2 = 1

example : a 0 = 0 := by decide
example : a 1 = 0 := by decide
example : a 2 = 2 := by decide
example : a 3 = 12 := by decide
example : a 4 = 62 := by decide
example : a 7 = 5579 := by decide
example : weight 7 = 3 ∧ weight 11 = 3 ∧ weight 13 = 3 ∧ weight 14 = 3 := by decide

end MathsFactory.OeisA377464
