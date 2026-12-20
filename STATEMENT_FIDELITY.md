# Reading the Lean declarations

The names below refer to the arithmetic portions of the paper. In particular, the conclusion of the dichotomy includes two alternatives giving obstruction cases. Deducing a period restriction for real-valued functions requires the paper to exclude them. The interpolation lemma quantifies over integer coefficients. The constant comparisons evaluate rational surrogates and require separate analytic justification.

The Palomar challenge is an input template. The solution and the printed dependency list are separate. Check [the full file](lean/Wave4Spectral/MainBounds.lean) for all twelve coefficient evaluations. A bundled target can select fewer components.

1. **Theorem 1.1 (Universal $D=2$ $1/2$-Span Dichotomy & Linear-Threshold Collapse):**
   - `Wave4Spectral.QuadraticHalfSpan.open_half_interval_unique`: exact integer-scaled uniqueness on $(-q, q)$ (`0 < q` explicit).
   - `Wave4Spectral.QuadraticHalfSpan.mean_zero_equally_spaced_start`: exact zero-mean forced endpoints `s0 = -(q - 1)` and `s_{q-1} = q - 1`.
   - `Wave4Spectral.QuadraticHalfSpan.case_small_numerator_two_step_ge_half` & `case_odd_ge7_three_step_gt_half`: exact 2-step ($\ge 1/2$) and 3-step ($1 - 3/q \ge 4/7 > 1/2$) contradictions.
   - `Wave4Spectral.QuadraticHalfSpan.universal_quadratic_halfspan_dichotomy`: universally quantified over ALL `q a : Nat` with `1 ≤ q`, `1 ≤ a`, `2 * a ≤ q`, `Nat.gcd a q = 1`.
   - `Wave4Spectral.QuadraticHalfSpan.interlacing_4pt_kills_quadratic`: universally quantified over ALL `a1 < b1 < a2 < b2` and ALL quadratic coefficients `c0 c1 c2 : Int`.
   - `Wave4Spectral.QuadraticHalfSpan.linear_threshold_collapse_all_k_ge_26`: universally quantified over ALL `k : Nat` with `26 ≤ k`.
2. **Theorem 1.2 (Stage-1 All-Kill Period-4 & Period-7):**
   - `Wave4Spectral.Stage1Period4And7.stage1_pair_interpolation_sound` & `stage1_single_interpolation_sound`: formal soundness of the integer interpolation witnesses.
   - `Wave4Spectral.Stage1Period4And7.all_stage1_period4_and_period7_certified`: checks `0 < U_p <= r/(r+1)`, exact rational mean, and exhaustive kill of all $32$ ($k=9$) and $8 \times 2{,}058 = 16{,}464$ ($k=25..32$) primitive cases.
3. **Theorem 1.3 (Octic SNF Mod-16 Congruence & $k=22..25$):**
   - `Wave4Spectral.OcticMod16SNF.vMinus1_even_step`, `vMinus1_even_div256`, `snfBinom_mod16_all_s`, `snfInhom_mod16_eq_8_all_s`: universally quantified over ALL `s : Nat`.
   - `Wave4Spectral.OcticMod16SNF.backward_mod16_unique`: exact uniqueness of backward reconstruction mod 16 (`7 * 7 ≡ 1`).
   - `Wave4Spectral.OcticMod16SNF.all_octic_mod16_k22_25_certified`: checks exact degree-$\le 8$ orthogonality, parity signs, uniform non-$G$ single-position kill, and exhaustive survivor kill over all $G^5$ seeds for $k = 22..25$.
4. **Theorem 1.4 (Octic Peel-$p=5$, Mixed-$p_6$ & Shifted-Endpoint Period-3):**
   - `Wave4Spectral.OcticShiftedPeriod3.octic_cyclotomic_norms_and_lucas_mod3`: exact $L^1$ norms (`126, 84, 57`) and Lucas mod-3 vanishing of $\binom{9}{1..8}$.
   - `Wave4Spectral.OcticShiftedPeriod3.all_octic_shifted_p3_k28_32_certified`: verifies all 5 peel-$p=5$ duals ($> 1/63$), all 48 mixed-$p_6$ duals ($> 1/63$), Lagrange moment orthogonality of every shifted-endpoint witness, $0 \le L_p \le U_p \le 1/63$, and exhaustive kill of all $5 \times 3 \times 729 = 10{,}935$ decoupled cases across $k = 28..32$.
5. **Corollary 1.5 (Twelve Fixed Coefficient Comparisons):**
   - `Wave4Spectral.MainBounds.wave4_tier4_k9_certified`, `wave4_tier5_k22_32_certified`, `wave4_strict_dominance_all_12_records`: strict rational upper-bound inequalities using conservative `log2UB` (`lnxUB / ln2LB`), paired with formal lower-bound refutations in `AdversarialTests.lean`.
6. **Non-Vacuity & Adversarial Controls:**
   - `NonVacuity.lean` instantiates selected theorems on concrete inputs; `AdversarialTests.lean` checks that tighter targets on these fixed inputs (`C_32 < 9.595`, `C_9 < 8.376`) and inflated Stage-1 caps are rejected. Both Python verifiers reject `6/6` adversarial negative controls (`12/12` total).
