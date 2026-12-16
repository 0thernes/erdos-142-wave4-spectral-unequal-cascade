module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Wave4Spectral

@[expose] public section

namespace Wave4Spectral.Challenge

abbrev P1_QuadraticHalfSpanDichotomy : Prop :=
  (∀ q a : Nat, 1 ≤ q → 1 ≤ a → 2 * a ≤ q → Nat.gcd a q = 1 →
    (q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 5) ∨ (2 * a + 2 ≤ q) ∨
    (∃ r : Nat, 3 ≤ r ∧ q = 2 * r + 1 ∧ a = r)) ∧
  (∀ k : Nat, 26 ≤ k →
    let r := k / 2
    (5 + 3 * (1 + 2 + 4) = 26) ∧ (30 * 30 = 900) ∧ (13 ≤ r) ∧ (2 * r ≤ k) ∧
    (r + 3 ≤ k) ∧ (11 * (2 * (r + 1)) < 24 * r) ∧ (2 * r < 2 * (r + 1)))

abbrev P2_Stage1Period4And7 : Prop :=
  (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 4 2 9 [48, 44] 45 60 23 30 = true) ∧
  (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 25 [294, 288, 294, 288, 288, 287, 294] 288 336 2033 2352 = true) ∧
  (Wave4Spectral.Stage1Period4And7.verifyAllKillStage1 7 7 32 [18620, 18200, 18620, 18240, 18221, 18620, 18620] 18240 21280 129141 148960 = true)

abbrev P3_OcticMod16SNF : Prop :=
  (∀ s : Nat, Wave4Spectral.OcticMod16SNF.snfBinom 0 s % 16 = 0 ∧
    Wave4Spectral.OcticMod16SNF.snfBinom 1 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 2 s % 16 = 0 ∧
    Wave4Spectral.OcticMod16SNF.snfBinom 3 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 4 s % 16 = 0 ∧
    Wave4Spectral.OcticMod16SNF.snfBinom 5 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 6 s % 16 = 0 ∧
    Wave4Spectral.OcticMod16SNF.snfBinom 7 s % 16 = 0 ∧ Wave4Spectral.OcticMod16SNF.snfBinom 8 s % 16 = 0) ∧
  (∀ s : Nat, Wave4Spectral.OcticMod16SNF.snfInhom s % 16 = 8)

abbrev P4_OcticShiftedPeriod3 : Prop :=
  (Wave4Spectral.OcticShiftedPeriod3.checkAllPeel5 26 Wave4Spectral.OcticShiftedPeriod3.peel5Duals_k26 = true) ∧
  (Wave4Spectral.OcticShiftedPeriod3.checkAllMixedP6 26 Wave4Spectral.OcticShiftedPeriod3.mixedP6Duals_k26 = true)

abbrev P5_HeadlineTwelveRecords : Prop :=
  (Wave4Spectral.MainBounds.checkTier4 (Wave4Spectral.Q.mkQ 23 30) (Wave4Spectral.Q.mkQ 583 1728) (Wave4Spectral.Q.mkQ 1 16) (Wave4Spectral.Q.mkQ 1 1) (Wave4Spectral.Q.mkQ 4188077 500000) = true) ∧
  (Wave4Spectral.MainBounds.checkTier5 (Wave4Spectral.Q.mkQ 129141 148960) (Wave4Spectral.Q.mkQ 8 17) (Wave4Spectral.Q.mkQ 1 5) (Wave4Spectral.Q.mkQ 247313 18900000) (Wave4Spectral.Q.mkQ 1 2) (Wave4Spectral.Q.mkQ 4797697 500000) = true)

end Wave4Spectral.Challenge

end
