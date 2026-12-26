import Mathlib

/-!
OEIS A401850, https://oeis.org/A401850 (offset 1; entry by Mahmoud Elgamal, Nov 07 2026,
revision 16 of Dec 25 2026):
"Number of sets {u, v, w} of vectors in Z^3 with u + v + w = 0 and
|u|^2 = |v|^2 = |w|^2 = 2*n."
Data: 8, 0, 8, 8, 0, 0, 16, 0, 32, 0, 0, 8, 16, 0, 0, 8, 0, 0, 16, 0, 16, 0, 0, 0, 56, ...
Comment: "Empirically, all terms are divisible by 8 (verified for n <= 250)."

This file formalizes that comment: for every `n ≥ 1`, `8` divides `a(n)`.

Formalization choices:
* A vector in Z^3 is a function `Fin 3 → ℤ`, and `normSq u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2`
  is `|u|^2`. Addition and `0` are the pointwise ones.
* `triangleSets n` is, literally, the set of all finite sets `S` of vectors for which there
  are vectors `u, v, w` with `S = {u, v, w}`, `u + v + w = 0` and
  `|u|^2 = |v|^2 = |w|^2 = 2n`. (For `n ≥ 1` such `u, v, w` are automatically distinct, so
  every such `S` has exactly 3 elements; the entry's Python program counts the ordered
  pairs `(u, v)` with `u.v = -n` and divides by 6, which is the same count.)
* `a n = (triangleSets n).ncard`. Since `Set.ncard` is `0` for an infinite set, `Claim`
  also asserts that `triangleSets n` is finite, so that `8 ∣ a n` cannot hold vacuously.
  (It is finite: all vectors involved have coordinates in `[-n, n]`.)
* `Claim`: for every `n ≥ 1`, `triangleSets n` is finite and `8 ∣ a n`.
  A proof of `¬ Claim` would show the comment false.

The data checks at the end compute `a n` through an explicit finite enumeration
(`triangleFinset`, vectors with coordinates in `[-n, n]`), which `triangleSets_eq` proves equal
to `triangleSets n`.
-/

namespace MathsFactory.OeisA401850

/-- The squared Euclidean length `|u|^2` of a vector `u` in Z^3. -/
def normSq (u : Fin 3 → ℤ) : ℤ :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

/-- The sets `{u, v, w}` of vectors in Z^3 with `u + v + w = 0` and
`|u|^2 = |v|^2 = |w|^2 = 2n`. -/
def triangleSets (n : ℕ) : Set (Finset (Fin 3 → ℤ)) :=
  {S | ∃ u v w : Fin 3 → ℤ, S = {u, v, w} ∧ u + v + w = 0 ∧
    normSq u = 2 * n ∧ normSq v = 2 * n ∧ normSq w = 2 * n}

/-- A401850: the number of such sets. -/
noncomputable def a (n : ℕ) : ℕ :=
  (triangleSets n).ncard

/-- The comment of A401850: all terms are divisible by 8 (with the finiteness that makes the
count meaningful). -/
def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → (triangleSets n).Finite ∧ 8 ∣ a n

/-! ### Data checks -/

/-- The vectors with `|u|^2 = 2n`, found among those with all coordinates in `[-n, n]`. -/
def sphere (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun u => normSq u = 2 * n

/-- An explicit enumeration of `triangleSets n`: `u, v` range over `sphere n` and
`w = -u - v`. -/
def triangleFinset (n : ℕ) : Finset (Finset (Fin 3 → ℤ)) :=
  ((sphere n ×ˢ sphere n).filter fun p => normSq (-p.1 - p.2) = 2 * n).image
    fun p => {p.1, p.2, -p.1 - p.2}

/-- A coordinate `x` with `x ^ 2 ≤ 2n` lies in `[-n, n]`. -/
theorem abs_le_of_sq_le {x : ℤ} {n : ℕ} (h : x ^ 2 ≤ 2 * n) : -(n : ℤ) ≤ x ∧ x ≤ n := by
  constructor <;> nlinarith [sq_nonneg (x + n), sq_nonneg (x - n), sq_nonneg (x + 1),
    sq_nonneg (x - 1)]

theorem mem_sphere {n : ℕ} {u : Fin 3 → ℤ} : u ∈ sphere n ↔ normSq u = 2 * n := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  apply abs_le_of_sq_le
  unfold normSq at h
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem triangleSets_eq (n : ℕ) : triangleSets n = ↑(triangleFinset n) := by
  ext S
  simp only [triangleSets, triangleFinset, Set.mem_ofPred_eq, Finset.coe_image,
    Finset.coe_filter, Set.mem_image, Finset.mem_product, mem_sphere, Prod.exists]
  constructor
  · rintro ⟨u, v, w, rfl, hs, hu, hv, hw⟩
    have hw' : w = -u - v := by
      funext i
      have := congrFun hs i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.sub_apply, Pi.neg_apply]
      linarith
    subst hw'
    exact ⟨u, v, ⟨⟨hu, hv⟩, hw⟩, rfl⟩
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, hw⟩, rfl⟩
    exact ⟨u, v, -u - v, rfl, by abel, hu, hv, hw⟩

theorem a_eq_card (n : ℕ) : a n = (triangleFinset n).card := by
  rw [a, triangleSets_eq, Set.ncard_coe_finset]

/- The first 12 terms match the data section: 8, 0, 8, 8, 0, 0, 16, 0, 32, 0, 0, 8. -/
example : (List.range' 1 12).map (fun n => (triangleFinset n).card) =
    [8, 0, 8, 8, 0, 0, 16, 0, 32, 0, 0, 8] := by
  decide +kernel

/- So, for example, a(1) = 8 (the 8 sets in the entry's example). -/
example : a 1 = 8 := by
  rw [a_eq_card]
  decide +kernel

end MathsFactory.OeisA401850
