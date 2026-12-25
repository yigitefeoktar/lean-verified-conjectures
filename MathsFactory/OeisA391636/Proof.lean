import MathsFactory.OeisA391636.ClaudeSearch

/-!
# A391636: the positive fixed points of A088116 are exactly 36 * 10^j and 1314 * 10^j

The proof is in `ClaudeSearch.lean`: the fixed-point equation becomes a carry automaton read
from the lowest digit, the top digit bounds the digit sum by 19, and a kernel computation
enumerates the accepted digit strings for every digit sum up to 19.
-/

namespace MathsFactory.OeisA391636

theorem proof : Claim := claim_proof

end MathsFactory.OeisA391636
