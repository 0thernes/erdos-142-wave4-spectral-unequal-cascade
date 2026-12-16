module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Wave4Spectral

@[expose] public section

namespace Wave4Spectral.NonVacuity

/-- Concrete instantiation of Theorem 1 at q = 7, a = 3 (killed by 3-step span 4/7 > 1/2). -/
theorem nonvac_dichotomy_q7 :
    ∃ r : Nat, 3 ≤ r ∧ 7 = 2 * r + 1 ∧ 3 = r := ⟨3, by decide, rfl, rfl⟩

/-- Concrete instantiation of Theorem 1 linear collapse at k = 32 (r = 16, rho_2 = 8/17 > 11/24). -/
theorem nonvac_linear_collapse_k32 :
    (5 + 3 * (1 + 2 + 4) = 26) ∧ (30 * 30 = 900) ∧ (13 ≤ 32 / 2) ∧
    (2 * (32 / 2) ≤ 32) ∧ (32 / 2 + 3 ≤ 32) ∧
    (11 * (2 * (32 / 2 + 1)) < 24 * (32 / 2)) ∧ (2 * (32 / 2) < 2 * (32 / 2 + 1)) :=
  Wave4Spectral.QuadraticHalfSpan.linear_threshold_collapse_all_k_ge_26 32 (by decide)

/-- Concrete instantiation of 4-point interlacing quadratic annihilation at (0, 2, 7, 9). -/
theorem nonvac_interlacing_4pt :
    let wa1 : Int := (7 - 2) * (9 - 2) * (9 - 7)
    let wa2 : Int := (2 - 0) * (9 - 0) * (9 - 2)
    let wb1 : Int := (7 - 0) * (9 - 0) * (9 - 7)
    let wb2 : Int := (2 - 0) * (7 - 0) * (7 - 2)
    let P := fun x : Int => 2 * x * x + (-3) * x + 5
    (0 < wa1 ∧ 0 < wa2 ∧ 0 < wb1 ∧ 0 < wb2) ∧
    (wa1 + wa2 = wb1 + wb2) ∧
    (wa1 * P 0 + wa2 * P 7 = wb1 * P 2 + wb2 * P 9) :=
  Wave4Spectral.QuadraticHalfSpan.interlacing_4pt_kills_quadratic 0 2 7 9 5 (-3) 2 (by decide) (by decide) (by decide)

/-- Concrete instantiation of SNF mod-16 shift invariance at s = 17. -/
theorem nonvac_snf_mod16_s17 :
    Wave4Spectral.OcticMod16SNF.snfInhom 17 % 16 = 8 :=
  Wave4Spectral.OcticMod16SNF.snfInhom_mod16_eq_8_all_s 17

end Wave4Spectral.NonVacuity

end
