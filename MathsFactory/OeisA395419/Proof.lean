import MathsFactory.OeisA395419.Statement

namespace MathsFactory.OeisA395419

/-- Splitting an even number `2m = x + y` with `x ≤ y` as `x = m - t`, `y = m + t`. -/
theorem inA383268_of_split {m x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hsum : x + y = 2 * m)
    (h : ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y = 2 * (x + y)) :
    InA383268 m := by
  refine ⟨by omega, m - x, by omega, ?_⟩
  have h1 : m - (m - x) = x := by omega
  have h2 : m + (m - x) = y := by omega
  rw [h1, h2, h, hsum]
  ring

theorem proof : Claim := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨x, y, hx, hy, hxy, h⟩, ⟨m, hm⟩⟩
    refine ⟨m, ?_, by omega⟩
    rcases le_total x y with hle | hle
    · exact inA383268_of_split hx hle (by omega) h
    · exact inA383268_of_split hy hle (by omega) (by rw [add_comm, h, add_comm x y])
  · rintro ⟨m, ⟨hm, t, ht, h⟩, rfl⟩
    refine ⟨⟨m - t, m + t, by omega, by omega, by omega, ?_⟩, ⟨m, by omega⟩⟩
    rw [h]
    omega

end MathsFactory.OeisA395419
