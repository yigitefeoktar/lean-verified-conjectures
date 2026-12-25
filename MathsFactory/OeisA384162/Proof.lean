import MathsFactory.OeisA384162.Statement

/-!
claude-opus-5-5, 2026-12-24: the conjecture printed in OEIS A384162,
a(n) = n * A342168(n-1), is false. It fails at n = 2: the entry's own example lists
a(2) = 6 marked words, while 2 * A342168(1) = 2 * U(1, 2) = 2 * 4 = 8.
(The identity that holds is a(n) = n * A342167(n-1); see ClaudeCorrected.lean.)
Same argument as `claude_not_claim` in ClaudeDisproof.lean, inlined here.
-/

namespace MathsFactory.OeisA384162

theorem proof : ¬ Claim := by
  intro h
  have h2 := h 2 (by norm_num)
  have ha : a 2 = 6 := by decide
  rw [ha] at h2
  simp [A342168, Polynomial.Chebyshev.U_one] at h2
  norm_num at h2

end MathsFactory.OeisA384162
