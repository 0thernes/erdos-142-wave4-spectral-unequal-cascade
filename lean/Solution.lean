module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

@[expose] public section

namespace Solution

theorem t1_quadratic_halfspan_dichotomy : Wave4Spectral.Challenge.P1_QuadraticHalfSpanDichotomy :=
  ⟨Wave4Spectral.QuadraticHalfSpan.universal_quadratic_halfspan_dichotomy,
   Wave4Spectral.QuadraticHalfSpan.linear_threshold_collapse_all_k_ge_26⟩

theorem t2_stage1_period4_and_period7 : Wave4Spectral.Challenge.P2_Stage1Period4And7 :=
  ⟨Wave4Spectral.Stage1Period4And7.stage1_k9_p4_all_kill_certified,
   Wave4Spectral.Stage1Period4And7.stage1_k25_p7_all_kill_certified,
   Wave4Spectral.Stage1Period4And7.stage1_k32_p7_all_kill_certified⟩

theorem t3_octic_mod16_snf_and_k22_25 : Wave4Spectral.Challenge.P3_OcticMod16SNF :=
  ⟨Wave4Spectral.OcticMod16SNF.snfBinom_mod16_all_s,
   Wave4Spectral.OcticMod16SNF.snfInhom_mod16_eq_8_all_s⟩

theorem t4_octic_shifted_period3_and_duals : Wave4Spectral.Challenge.P4_OcticShiftedPeriod3 :=
  ⟨Wave4Spectral.OcticShiftedPeriod3.octic_peel_p5_k26_certified,
   Wave4Spectral.OcticShiftedPeriod3.octic_mixed_p6_k26_certified⟩

theorem t5_headline_twelve_records : Wave4Spectral.Challenge.P5_HeadlineTwelveRecords :=
  ⟨Wave4Spectral.MainBounds.wave4_tier4_k9_certified,
   Wave4Spectral.MainBounds.wave4_tier5_k22_32_certified.2.2.2.2.2.2.2.2.2.2⟩

theorem t6_strict_dominance_all_12 :
    (Wave4Spectral.Q.mkQ 4188077 500000 <q Wave4Spectral.Q.mkQ 2136061 250000) ∧
    (Wave4Spectral.Q.mkQ 4797697 500000 <q Wave4Spectral.Q.mkQ 960 100) := by
  exact ⟨Wave4Spectral.MainBounds.wave4_strict_dominance_all_12_records.1,
         Wave4Spectral.MainBounds.wave4_strict_dominance_all_12_records.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Solution

end
