import Mathlib

/-!
OEIS A387911, https://oeis.org/A387911 (offset 1, Stefano Spezia)

"It appears that for n > 1 the number of n-digit terms is A229127(n)."

The terms are decimal integers admitting a cut into two blocks with equal digital
roots. Only the second block may begin with zeros. For n > 1 the formula at
https://oeis.org/A229127 (offset 1) is 9 * 10^(n-1) - 9^n.
-/

namespace MathsFactory.OeisA387911

def digitalRoot (x : ℕ) : ℕ :=
  if x = 0 then 0 else 1 + (x - 1) % 9

/-- For an n-digit number x, let j be the number of places in the right block.
Taking the remainder preserves the value of that block even if it starts with zeros. -/
def hasSplit (n x : ℕ) : Prop :=
  ∃ j ∈ Finset.Ico 1 n, digitalRoot (x / 10 ^ j) = digitalRoot (x % 10 ^ j)

instance (n x : ℕ) : Decidable (hasSplit n x) := by
  unfold hasSplit
  infer_instance

/-- Count each number once, regardless of how many cuts work. -/
def count (n : ℕ) : ℕ :=
  ((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (hasSplit n)).card

def Claim : Prop := ∀ n : ℕ, 1 < n → count n = 9 * 10 ^ (n - 1) - 9 ^ n

example : hasSplit 2 11 := by decide
example : hasSplit 2 99 := by decide
example : ¬ hasSplit 2 90 := by decide
example : hasSplit 3 101 := by decide
example : hasSplit 3 292 := by decide
example : hasSplit 4 1001 := by decide
example : hasSplit 4 3984 := by decide
example : hasSplit 5 56727 := by decide
example : count 2 = 9 := by decide

end MathsFactory.OeisA387911
