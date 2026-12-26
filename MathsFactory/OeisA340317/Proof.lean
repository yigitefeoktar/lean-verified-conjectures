import MathsFactory.OeisA340317.Statement

namespace MathsFactory.OeisA340317

/-- The primorial is squarefree: it is the product of its own prime factors. -/
theorem squarefree_primorial (n : ℕ) : Squarefree (primorial n) := by
  have h := Nat.squarefree_prod_primeFactors (primorial n)
  rwa [primeFactors_primorial, ← primorial_eq_prod_primesLE] at h

/-- `a n = 0` exactly when `n` is squarefree. -/
theorem a_eq_zero_iff (n : ℕ) : a n = 0 ↔ Squarefree n := by
  unfold a
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => (squarefree_primorial n).squarefree_of_dvd h, fun h => h.dvd_primorial⟩

theorem proof : Claim := by
  intro n _
  exact ⟨fun h hsq => h ((a_eq_zero_iff n).mpr hsq), (a_eq_zero_iff n).mp⟩

end MathsFactory.OeisA340317
