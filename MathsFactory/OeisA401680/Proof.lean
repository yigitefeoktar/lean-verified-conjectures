import MathsFactory.OeisA401680.ClaudeLemmas

namespace MathsFactory.OeisA401680

/-- The comment of A401680 holds: the sequence with condition `0 < n - k ≤ 2*b(k)` exists and
equals A006949 at every `n ≥ 1`. -/
theorem proof : Claim := by
  refine ⟨⟨bseq, bseq_isB⟩, ?_⟩
  intro b hb n hn
  rw [eq_A006949 hb n, bz_pos hn]

end MathsFactory.OeisA401680
