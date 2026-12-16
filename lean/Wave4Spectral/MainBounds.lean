module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Theorem 5: Exact zero-float 10-term range-reduced atanh certification of ALL 12 Wave-4
-- world-record upper bounds (k = 9 and k = 22..32) + strict dominance over ZachL111 and Wave 3.

public import Wave4Spectral.RatMath

@[expose] public section

namespace Wave4Spectral.MainBounds

open Wave4Spectral
open Wave4Spectral.Q

def invQ (r : Q) : Q := if h : 0 < r.num then divPos (ofNat 1) r h else ofNat 1

def checkTier4 (r1 r2 r4 gam cCert : Q) : Bool :=
  let l1 := log2UB (invQ r1) 10
  let l2 := log2UB (invQ r2) 10
  let l4 := log2UB (invQ r4) 10
  let lhs := reduce (mul (ofNat 2048) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 l4)))))))
  let rhs := powQ cCert 4
  decide (lhs <q rhs)

def checkTier5 (r1 r2 r4 r8 gam cCert : Q) : Bool :=
  let l1 := log2UB (invQ r1) 10
  let l2 := log2UB (invQ r2) 10
  let l4 := log2UB (invQ r4) 10
  let l8 := log2UB (invQ r8) 10
  let lhs := reduce (mul (ofNat 50000) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 (reduce (mul l4 l8)))))))))
  let rhs := powQ cCert 5
  decide (lhs <q rhs)

def checkTier5LowerRefute (r1 r2 r4 r8 gam cFalse : Q) : Bool :=
  let l1 := log2LB (invQ r1) 10
  let l2 := log2LB (invQ r2) 10
  let l4 := log2LB (invQ r4) 10
  let l8 := log2LB (invQ r8) 10
  let lhs := reduce (mul (ofNat 50000) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 (reduce (mul l4 l8)))))))))
  let rhs := powQ cFalse 5
  decide (rhs <q lhs)

def checkTier4LowerRefute (r1 r2 r4 gam cFalse : Q) : Bool :=
  let l1 := log2LB (invQ r1) 10
  let l2 := log2LB (invQ r2) 10
  let l4 := log2LB (invQ r4) 10
  let lhs := reduce (mul (ofNat 2048) (reduce (mul gam (reduce (mul l1 (reduce (mul l2 l4)))))))
  let rhs := powQ cFalse 4
  decide (rhs <q lhs)

theorem wave4_tier4_k9_certified :
    checkTier4 (mkQ 23 30) (mkQ 583 1728) (mkQ 1 16) (mkQ 1 1) (mkQ 4188077 500000) = true := by decide

theorem wave4_tier5_k22_32_certified :
    checkTier5 (mkQ 17 20) (mkQ 14087 32400) (mkQ 63059 479808) (mkQ 64817 16384000) (mkQ 4 5) (mkQ 6068421 500000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 157 360) (mkQ 63059 479808) (mkQ 165917 40960000) (mkQ 8 11) (mkQ 2972193 250000) = true ∧
    checkTier5 (mkQ 17 20) (mkQ 1759 3960) (mkQ 25 144) (mkQ 177173 40960000) (mkQ 8 11) (mkQ 11464017 1000000) = true ∧
    checkTier5 (mkQ 2033 2352) (mkQ 2879 6480) (mkQ 25 144) (mkQ 739397923 169205760000) (mkQ 5 7) (mkQ 5585967 500000) = true ∧
    checkTier5 (mkQ 2203 2548) (mkQ 13 28) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 5132807 500000) = true ∧
    checkTier5 (mkQ 339 392) (mkQ 13 28) (mkQ 1 5) (mkQ 1 81) (mkQ 2 3) (mkQ 1026241 100000) = true ∧
    checkTier5 (mkQ 1661 1920) (mkQ 7 15) (mkQ 1 5) (mkQ 29221 2362500) (mkQ 2 3) (mkQ 2560697 250000) = true ∧
    checkTier5 (mkQ 44221 51072) (mkQ 7 15) (mkQ 1 5) (mkQ 236099 18900000) (mkQ 2 3) (mkQ 10225851 1000000) = true ∧
    checkTier5 (mkQ 93991 108528) (mkQ 15 32) (mkQ 1 5) (mkQ 236099 18900000) (mkQ 2 3) (mkQ 5105321 500000) = true ∧
    checkTier5 (mkQ 20387 23520) (mkQ 15 32) (mkQ 1 5) (mkQ 120349 9450000) (mkQ 2 3) (mkQ 10189471 1000000) = true ∧
    checkTier5 (mkQ 129141 148960) (mkQ 8 17) (mkQ 1 5) (mkQ 247313 18900000) (mkQ 1 2) (mkQ 4797697 500000) = true := by decide

theorem wave4_strict_dominance_all_12_records :
    ((mkQ 4188077 500000) <q (mkQ 2136061 250000))  ∧
    ((mkQ 6068421 500000) <q (mkQ 12142403 1000000))  ∧
    ((mkQ 2972193 250000) <q (mkQ 2380881 200000))  ∧
    ((mkQ 11464017 1000000) <q (mkQ 2876661 250000))  ∧
    ((mkQ 5585967 500000) <q (mkQ 11344053 1000000))  ∧
    ((mkQ 5132807 500000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 1026241 100000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 2560697 250000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 10225851 1000000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 5105321 500000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 10189471 1000000) <q (mkQ 5209869 500000))  ∧
    ((mkQ 4797697 500000) <q (mkQ 1967429 200000))  ∧
    ((mkQ 4188077 500000) <q mkQ 838 100) ∧
    ((mkQ 4797697 500000) <q mkQ 960 100) := by decide

end Wave4Spectral.MainBounds

end
