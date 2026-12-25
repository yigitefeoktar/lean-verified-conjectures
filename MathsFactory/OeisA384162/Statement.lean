import Mathlib

/-!
OEIS A384162, https://oeis.org/A384162 (offset 1, John Tyler Rascoe, May 2025)

Name: "Number of length n words over an n-ary alphabet such that a single letter in every
run of letters is marked."

Formula section: "Conjecture: a(n) = n * A342168(n-1)."

A342168, https://oeis.org/A342168 (offset 0, Seiichi Manyama): "a(n) = U(n, (n+3)/2) where
U(n, x) is a Chebyshev polynomial of the 2nd kind." Its data begins 1, 4, 24, 204, 2255.

Formalization choices:
* A word of length `n` over an `n`-letter alphabet is a function `Fin n → Fin n`; the marks
  are a set of positions.
* Positions `i` and `j` lie in the same run when every letter from position `min i j` to
  position `max i j` equals the letter at `i`. These classes are exactly the maximal runs.
* "A single letter in every run is marked": for each position `i`, exactly one marked position
  lies in the run of `i` (the set of such positions has cardinality 1).
* A342168 is defined from Mathlib's Chebyshev polynomial `U` evaluated in `ℚ`, and the claim
  is compared in `ℚ`, which avoids any division in `ℕ`.
-/

namespace MathsFactory.OeisA384162

/-- Positions `i` and `j` of the word `w` lie in the same (maximal) run of letters. -/
def SameRun {n : ℕ} (w : Fin n → Fin n) (i j : Fin n) : Prop :=
  ∀ k : Fin n, min i j ≤ k → k ≤ max i j → w k = w i

instance {n : ℕ} (w : Fin n → Fin n) (i j : Fin n) : Decidable (SameRun w i j) := by
  unfold SameRun
  infer_instance

/-- Every run of `w` contains exactly one position of `m`. -/
def Valid {n : ℕ} (w : Fin n → Fin n) (m : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter (fun j => SameRun w i j ∧ j ∈ m)).card = 1

instance {n : ℕ} (w : Fin n → Fin n) (m : Finset (Fin n)) : Decidable (Valid w m) := by
  unfold Valid
  infer_instance

/-- A384162(n): the number of length-`n` words over an `n`-letter alphabet with exactly one
marked letter in every run. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin n → Fin n) × Finset (Fin n))).filter
    (fun p => Valid p.1 p.2)).card

/-- A342168(n) = U(n, (n+3)/2), with `U` the Chebyshev polynomial of the second kind. -/
noncomputable def A342168 (n : ℕ) : ℚ :=
  (Polynomial.Chebyshev.U ℚ (n : ℤ)).eval (((n : ℚ) + 3) / 2)

/-- The conjecture as printed in A384162. -/
def Claim : Prop := ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = n * A342168 (n - 1)

-- The definitions reproduce the OEIS data.
example : a 1 = 1 := by decide
example : a 2 = 6 := by decide
example : A342168 0 = 1 := by simp [A342168]
example : A342168 1 = 4 := by
  simp [A342168, Polynomial.Chebyshev.U_one]; norm_num
example : A342168 2 = 24 := by
  simp [A342168, Polynomial.Chebyshev.U_two]; norm_num

end MathsFactory.OeisA384162
