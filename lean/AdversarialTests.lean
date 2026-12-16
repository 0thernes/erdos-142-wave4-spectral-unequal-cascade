module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Wave4Spectral

@[expose] public section

namespace Wave4Spectral.AdversarialTests

open Wave4Spectral.Q

/-- Refutes an over-tight false C_32 target (9.595000 < true C_32) using exact lower log_2 bounds. -/
theorem refutes_over_tight_c32_target :
    Wave4Spectral.MainBounds.checkTier5LowerRefute (Wave4Spectral.Q.mkQ 129141 148960) (Wave4Spectral.Q.mkQ 8 17) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 247313 18900000) (Wave4Spectral.Q.mkQ 1 2) (mkQ 9595000 1000000) = true := by decide

/-- Refutes an over-tight false C_9 target (8.376000 < true C_9) using exact lower log_2 bounds. -/
theorem refutes_over_tight_c9_target :
    Wave4Spectral.MainBounds.checkTier4LowerRefute (Wave4Spectral.Q.mkQ 23 30) (Wave4Spectral.Q.mkQ 583 1728) (Wave4Spectral.Q.mkQ 1 16) (Wave4Spectral.Q.mkQ 1 1) (mkQ 8376000 1000000) = true := by decide

/-- Refutes inflated Stage-1 k=9 caps U = (4/5, 23/30) -> must return false (period 4 survives). -/
theorem refutes_inflated_stage1_k9 :
    Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 4 2 9 [48, 46] 45 60 47 60 = false := by decide

/-- Refutes q = 6 surviving 1/2-span dichotomy (2*1 + 2 <= 6, 2-step displacement >= 1/2). -/
theorem refutes_period6_halfspan :
    let vmax : Int := 6 - 1
    let vprev : Int := vmax - 2 * 1
    vprev + vmax ≥ 6 := by decide

end Wave4Spectral.AdversarialTests

end
