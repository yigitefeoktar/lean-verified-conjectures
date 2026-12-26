import Mathlib

/-!
OEIS A387914, https://oeis.org/A387914 (offset 1, F. Chapoton, Sep 12 2025)

Name: "a(n) = 3*binomial(2*n+4,n+3)/(n+4) - (n+2)*(n+3)/2 - 1."

Comment: "When n+1 >= 5 is prime, a(n) seems to be divisible by n+1."

The sequence is defined in `ℤ`, so the subtractions are genuine. Both divisions are exact
(the entry's formula section gives a(n) = A000245(n+2) - A000124(n+2), and (n+2)*(n+3) is
even), so `ℤ` division here is ordinary exact division, as in the entry's SageMath program.
The data section starts 2, 17, 74, 275, 972, 3395, 11888, ...
-/

namespace MathsFactory.OeisA387914

/-- a(n) = 3*binomial(2*n+4,n+3)/(n+4) - (n+2)*(n+3)/2 - 1, for n ≥ 1. -/
def a (n : ℕ) : ℤ :=
  3 * (Nat.choose (2 * n + 4) (n + 3) : ℤ) / ((n : ℤ) + 4) - ((n : ℤ) + 2) * ((n : ℤ) + 3) / 2 - 1

/-- "When n+1 >= 5 is prime, a(n) is divisible by n+1." -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 1).Prime → 5 ≤ n + 1 → ((n : ℤ) + 1) ∣ a n

example : a 1 = 2 := by decide
example : a 2 = 17 := by decide
example : a 3 = 74 := by decide
example : a 4 = 275 := by decide
example : a 5 = 972 := by decide
example : a 6 = 3395 := by decide
example : a 7 = 11888 := by decide

end MathsFactory.OeisA387914
