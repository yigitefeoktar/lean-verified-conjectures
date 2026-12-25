import Mathlib

/-!
Hirotaka Sato, OEIS A395426, https://oeis.org/A395426 (offset 1).

"It appears that T(n,k) = 2^(n*k) - 2^(n*(k-1)) - 2^((n-1)*k) + 2^((n-1)*(k-1)) + 1."

The triangle counts subsets of an n by k Braille grid up to translation, including
the empty subset. We move both negative terms to the left to work in ℕ.
-/

namespace MathsFactory.OeisA395426

abbrev Dot := ℤ × ℤ
abbrev Pattern := Finset Dot

def grid (n k : ℕ) : Pattern :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) k

/-- Translate every dot by the same vector in the integer plane. -/
def shift (s : Pattern) (v : Dot) : Pattern := s.image (· + v)

/-- A finite code for a translation class: all its translates with a dot at the
origin. Only the empty pattern has the empty code. -/
def rooted (s : Pattern) : Finset Pattern := s.image fun p => shift s (-p)

theorem shift_shift (s : Pattern) (u v : Dot) :
    shift (shift s u) v = shift s (u + v) := by
  simp only [shift, Finset.image_image, Function.comp_def, add_assoc]

@[simp] theorem shift_zero (s : Pattern) : shift s 0 = s := by
  simp [shift]

theorem rooted_shift (s : Pattern) (v : Dot) : rooted (shift s v) = rooted s := by
  simp only [rooted, shift, Finset.image_image, Function.comp_def,
    neg_add_rev, ← add_assoc, add_neg_cancel_right]

/-- Equality of codes means exactly translation, with no clipping or wraparound. -/
theorem rooted_eq_iff (s t : Pattern) :
    rooted s = rooted t ↔ ∃ v : Dot, shift s v = t := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with hs | ⟨p, hp⟩
    · subst s
      have ht : t = ∅ := by simpa [rooted] using h.symm
      exact ⟨0, by simp [ht]⟩
    have hm : shift s (-p) ∈ rooted t := h ▸ Finset.mem_image_of_mem _ hp
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hm
    refine ⟨-p + q, ?_⟩
    rw [← shift_shift, ← hq, shift_shift, neg_add_cancel, shift_zero]
  · rintro ⟨v, rfl⟩
    exact (rooted_shift s v).symm

/-- Count distinct translation classes among all subsets of the rectangle. -/
def T (n k : ℕ) : ℕ := ((grid n k).powerset.image rooted).card

def Claim : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    T n k + 2 ^ (n * (k - 1)) + 2 ^ ((n - 1) * k) =
      2 ^ (n * k) + 2 ^ ((n - 1) * (k - 1)) + 1

example : T 1 1 = 2 := by decide
example : T 2 1 = 3 := by decide
example : T 2 2 = 11 := by decide

end MathsFactory.OeisA395426
