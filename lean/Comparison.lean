/-
SPDX-License-Identifier: Apache-2.0
Only two rational tests of the same numerical expression are proved here.
The first three inputs and the terminal factor come from
https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/higher-k-lifts/main.tex#L290
The fourth input is the k=32 octic entry of witness_wave4_spectral.json.
This file supplies no real logarithm theorem or admissibility result.
-/
module

public import Wave4Spectral.MainBounds

@[expose] public section

namespace Wave4Spectral.Comparison

open Wave4Spectral.Q
open Wave4Spectral.MainBounds

/-- Lower and upper rational surrogate comparisons for the mixed input at k=32. -/
theorem mixed_k32_rational_tests :
    checkTier5LowerRefute (mkQ 8 9) (mkQ 1 2) (mkQ 1 5) (mkQ 247313 18900000)
      (mkQ 1 2) (mkQ 9079610 1000000) = true ∧
    checkTier5 (mkQ 8 9) (mkQ 1 2) (mkQ 1 5) (mkQ 247313 18900000)
      (mkQ 1 2) (mkQ 9079611 1000000) = true := by
  decide

#print axioms mixed_k32_rational_tests

end Wave4Spectral.Comparison

end
