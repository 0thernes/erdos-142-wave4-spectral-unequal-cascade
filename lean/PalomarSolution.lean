module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Palomar v0.4 verified solution module (ZERO sorry, ZERO admit, ZERO native_decide, ZERO custom axioms).

public import Wave4Spectral

@[expose] public section

namespace Wave4Spectral.Palomar

theorem target_quadratic_halfspan_and_linear_collapse :
    (∀ q a : Nat, 1 ≤ q → 1 ≤ a → 2 * a ≤ q → Nat.gcd a q = 1 →
      (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 5) ∨ (2 * a + 2 ≤ q) ∨
      (∃ r : Nat, 3 ≤ r ∧ q = 2 * r + 1 ∧ a = r)) ∧
    (∀ k : Nat, 26 ≤ k →
      let r := k / 2
      (5 + 3 * (1 + 2 + 4) = 26) ∧ (30 * 30 = 900) ∧ (13 ≤ r) ∧ (2 * r ≤ k) ∧
      (r + 3 ≤ k) ∧ (11 * (2 * (r + 1)) < 24 * r) ∧ (2 * r < 2 * (r + 1))) :=
  ⟨Wave4Spectral.QuadraticHalfSpan.universal_quadratic_halfspan_dichotomy,
   Wave4Spectral.QuadraticHalfSpan.linear_threshold_collapse_all_k_ge_26⟩

theorem target_stage1_period4_and_period7_all_kill :
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 4 2 9 [48, 44] 45 60 23 30 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 25 [294, 288, 294, 288, 288, 287, 294] 288 336 2033 2352 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 26 [637, 624, 637, 624, 624, 623, 637] 624 728 2203 2548 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 27 [49, 48, 49, 48, 48, 48, 49] 48 56 339 392 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 28 [11760, 11760, 11760, 11424, 11480, 11760, 11445] 11520 13440 1661 1920 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 29 [43491, 43624, 44688, 44688, 44688, 43680, 44688] 43776 51072 44221 51072 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 30 [92820, 94962, 92568, 92701, 94962, 94962, 94962] 93024 108528 93991 108528 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 31 [2870, 2940, 2877, 2940, 2940, 2940, 2880] 2880 3360 20387 23520 = true) ∧
    (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 32 [18620, 18200, 18620, 18240, 18221, 18620, 18620] 18240 21280 129141 148960 = true) ∧
    (23 * 4 > 3 * 30) ∧ (2033 * 7 > 6 * 2352) ∧ (129141 * 7 > 6 * 148960) :=
  Wave4Spectral.Stage1Period4And7.all_stage1_period4_and_period7_certified

theorem target_octic_mod16_snf_and_k22_25 :
    (∀ s : Nat, Wave4Spectral.OcticMod16SNF.snfBinom 0 s % 16 = 0 ∧
      Wave4Spectral.OcticMod16SNF.snfBinom 1 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 2 s % 16 = 0 ∧
      Wave4Spectral.OcticMod16SNF.snfBinom 3 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 4 s % 16 = 0 ∧
      Wave4Spectral.OcticMod16SNF.snfBinom 5 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 6 s % 16 = 0 ∧
      Wave4Spectral.OcticMod16SNF.snfBinom 7 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 8 s % 16 = 0) ∧
    (∀ s : Nat, Wave4Spectral.OcticMod16SNF.snfInhom s % 16 = 8) ∧
    (Wave4Spectral.OcticMod16SNF.verifyOcticMod16Cert 22 11 [0, 1, 2, 3] [3, 4, 5, 6, 7] [20000, 20000, 13030, 20000, -6244, -4346, -8069, -5972, -6194, -4346, -4346, -4924, -6194, -5878, -4346, -8086] 20000 (-4346) 64817 16384000 Wave4Spectral.OcticMod16SNF.midWits_k22 Wave4Spectral.OcticMod16SNF.survWits_k22 = true) ∧
    (Wave4Spectral.OcticMod16SNF.verifyOcticMod16Cert 23 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -8069, -3292, -8069, -8069, -3292, -3292, -3292, -3292, -8069, -8069, -3292, -8069] 20000 (-3292) 165917 40960000 Wave4Spectral.OcticMod16SNF.midWits_k23 Wave4Spectral.OcticMod16SNF.survWits_k23 = true) ∧
    (Wave4Spectral.OcticMod16SNF.verifyOcticMod16Cert 24 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -3292, -3292, -3292, -3292, -3292, -3292, -3292, -6367, -6367, -3292, -3292, -3292] 20000 (-3292) 177173 40960000 Wave4Spectral.OcticMod16SNF.midWits_k24 Wave4Spectral.OcticMod16SNF.survWits_k24 = true) ∧
    (Wave4Spectral.OcticMod16SNF.verifyOcticMod16Cert 25 13 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8, 9] [82620000, 82620000, 82620000, 82620000, -12100000, -12100000, -12100000, -26302077, -26302077, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000] 82620000 (-12100000) 739397923 169205760000 Wave4Spectral.OcticMod16SNF.midWits_k25 Wave4Spectral.OcticMod16SNF.survWits_k25 = true) :=
  Wave4Spectral.OcticMod16SNF.all_octic_mod16_k22_25_certified

theorem target_octic_shifted_period3_and_duals :
    Wave4Spectral.OcticShiftedPeriod3.checkAllPeel5 26 Wave4Spectral.OcticShiftedPeriod3.peel5Duals_k26 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.checkAllMixedP6 26 Wave4Spectral.OcticShiftedPeriod3.mixedP6Duals_k26 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.verifyShiftedP3One 28 [900000, 591381, 900000] [0, 0, 287469] 56700000 700000 29221 2362500 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k28_m0 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k28_m1 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k28_m2 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.verifyShiftedP3One 29 [900000, 612360, 900000] [0, 0, 287469] 56700000 700000 236099 18900000 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k29_m0 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k29_m1 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k29_m2 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.verifyShiftedP3One 30 [900000, 612360, 900000] [0, 0, 287469] 56700000 700000 236099 18900000 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k30_m0 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k30_m1 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k30_m2 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.verifyShiftedP3One 31 [450000, 306180, 450000] [0, 0, 123039] 28350000 350000 120349 9450000 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k31_m0 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k31_m1 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k31_m2 = true ∧
    Wave4Spectral.OcticShiftedPeriod3.verifyShiftedP3One 32 [900000, 652050, 900000] [0, 0, 226233] 56700000 700000 247313 18900000 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k32_m0 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k32_m1 Wave4Spectral.OcticShiftedPeriod3.p3Wits_k32_m2 = true :=
  Wave4Spectral.OcticShiftedPeriod3.all_octic_shifted_p3_k28_32_certified

theorem target_headline_twelve_world_records :
    Wave4Spectral.MainBounds.checkTier4 (Wave4Spectral.Q.mkQ 23 30) (Wave4Spectral.Q.mkQ 583 1728) (Wave4Spectral.Q.mkQ 1 16) (Wave4Spectral.Q.mkQ 1 1) (Wave4Spectral.Q.mkQ 4188077 500000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 17 20) (Wave4Spectral.Q.mkQ 14087 32400) (Wave4Spectral.Q.mkQ 63059 479808) (Wave4Spectral.Q.mkQ 64817 16384000) (Wave4Spectral.Q.mkQ 4 5) (Wave4Spectral.Q.mkQ 6068421 500000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 17 20) (Wave4Spectral.Q.mkQ 157 360) (Wave4Spectral.Q.mkQ 63059 479808) (Wave4Spectral.Q.mkQ 165917 40960000) (Wave4Spectral.Q.mkQ 8 11) (Wave4Spectral.Q.mkQ 2972193 250000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 17 20) (Wave4Spectral.Q.mkQ 1759 3960) (Wave4Spectral.Q.mkQ 25 144) (Wave4Spectral.Q.mkQ 177173 40960000) (Wave4Spectral.Q.mkQ 8 11) (Wave4Spectral.Q.mkQ 11464017 1000000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 2033 2352) (Wave4Spectral.Q.mkQ 2879 6480) (Wave4Spectral.Q.mkQ 25 144) (Wave4Spectral.Q.mkQ 739397923 169205760000) (Wave4Spectral.Q.mkQ 5 7) (Wave4Spectral.Q.mkQ 5585967 500000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 2203 2548) (Wave4Spectral.Q.mkQ 13 28) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 1 81) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 5132807 500000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 339 392) (Wave4Spectral.Q.mkQ 13 28) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 1 81) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 1026241 100000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 1661 1920) (Wave4Spectral.Q.mkQ 7 15) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 29221 2362500) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 2560697 250000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 44221 51072) (Wave4Spectral.Q.mkQ 7 15) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 236099 18900000) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 10225851 1000000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 93991 108528) (Wave4Spectral.Q.mkQ 15 32) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 236099 18900000) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 5105321 500000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 20387 23520) (Wave4Spectral.Q.mkQ 15 32) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 120349 9450000) (Wave4Spectral.Q.mkQ 2 3) (Wave4Spectral.Q.mkQ 10189471 1000000) = true ∧
    Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 129141 148960) (Wave4Spectral.Q.mkQ 8 17) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 247313 18900000) (Wave4Spectral.Q.mkQ 1 2) (Wave4Spectral.Q.mkQ 4797697 500000) = true :=
  ⟨Wave4Spectral.MainBounds.wave4_tier4_k9_certified, Wave4Spectral.MainBounds.wave4_tier5_k22_32_certified⟩

theorem target_strict_dominance_all_12 :
    ((Wave4Spectral.Q.mkQ 4188077 500000) <q (Wave4Spectral.Q.mkQ 2136061 250000)) ∧
    ((Wave4Spectral.Q.mkQ 6068421 500000) <q (Wave4Spectral.Q.mkQ 12142403 1000000)) ∧
    ((Wave4Spectral.Q.mkQ 2972193 250000) <q (Wave4Spectral.Q.mkQ 2380881 200000)) ∧
    ((Wave4Spectral.Q.mkQ 11464017 1000000) <q (Wave4Spectral.Q.mkQ 2876661 250000)) ∧
    ((Wave4Spectral.Q.mkQ 5585967 500000) <q (Wave4Spectral.Q.mkQ 11344053 1000000)) ∧
    ((Wave4Spectral.Q.mkQ 5132807 500000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 1026241 100000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 2560697 250000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 10225851 1000000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 5105321 500000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 10189471 1000000) <q (Wave4Spectral.Q.mkQ 5209869 500000)) ∧
    ((Wave4Spectral.Q.mkQ 4797697 500000) <q (Wave4Spectral.Q.mkQ 1967429 200000)) ∧
    ((Wave4Spectral.Q.mkQ 4188077 500000) <q Wave4Spectral.Q.mkQ 838 100) ∧
    ((Wave4Spectral.Q.mkQ 4797697 500000) <q Wave4Spectral.Q.mkQ 960 100) :=
  Wave4Spectral.MainBounds.wave4_strict_dominance_all_12_records

end Wave4Spectral.Palomar

end
