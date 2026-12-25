import MathsFactory.OeisA398180.Statement

/-!
Disproof of the literal conjectures of OEIS A398180 (claude-opus-5-5).

The comment's row-sum clause "A193657(n) = row sums of row n", with the entry's rows numbered
from 1, already fails at `n = 1`: row 1 is `[1]`, so its sum is 1, while A193657(1) = 2.
So the conjunction `Claim` is false.

The other four identities, and the row-sum identity shifted by one row (row `n + 1` sums to
A193657(n)), are all true: see `ClaudeCorrected.corrected`, which also shows
(`ClaudeCorrected.literal_rowsum_ne`) that the literal row-sum identity fails for every row.
-/

namespace MathsFactory.OeisA398180

open Finset

theorem proof : ¬ Claim := by
  intro h
  have h1 := h.2.2.2.1 1 le_rfl
  revert h1
  decide

end MathsFactory.OeisA398180
