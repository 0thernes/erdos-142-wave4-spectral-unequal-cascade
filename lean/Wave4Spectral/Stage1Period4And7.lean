module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Theorem 2: Stage-1 (D = 1) All-Kill Period-4 (k = 9, m = 2, rho_1 = 23/30) and
-- Period-7 (k = 25..32, m = 7, rho_1 in [2033/2352, 129141/148960]) Unequal-Interval Laws.
-- Pure structural recursion, single-pass high-value extraction (100% kernel-reducible via `by decide`).

public import Wave4Spectral.RatMath

@[expose] public section

namespace Wave4Spectral.Stage1Period4And7

open Wave4Spectral

/-- Soundness of the Stage-1 pair interpolation witness (i1 < i2 < i3; i1, i3 high; i2 low). -/
theorem stage1_pair_interpolation_sound (i1 i2 i3 b c y1 y2 y3 U1 U3 T : Int)
    (h12 : i1 < i2) (h23 : i2 < i3)
    (hlin1 : y1 - T = b * i1 + c)
    (hlin2 : y2 = b * i2 + c)
    (hlin3 : y3 - T = b * i3 + c)
    (hy1 : y1 < U1) (hy3 : y3 < U3) (hy2 : 0 ≤ y2)
    (hwit : (i3 - i2) * U1 + (i2 - i1) * U3 ≤ (i3 - i1) * T) : False := by
  have hcomb : (i3 - i1) * (b * i2 + c) = (i3 - i2) * (b * i1 + c) + (i2 - i1) * (b * i3 + c) := by
    grind
  rw [← hlin2, ← hlin1, ← hlin3] at hcomb
  have hsub1 : (i3 - i2) * (y1 - T) = (i3 - i2) * y1 - (i3 - i2) * T := Int.mul_sub _ _ _
  have hsub3 : (i2 - i1) * (y3 - T) = (i2 - i1) * y3 - (i2 - i1) * T := Int.mul_sub _ _ _
  have hT : (i3 - i2) * T + (i2 - i1) * T = (i3 - i1) * T := by grind
  have h1 : (i3 - i2) * y1 < (i3 - i2) * U1 := Int.mul_lt_mul_of_pos_left hy1 (by omega)
  have h3 : (i2 - i1) * y3 < (i2 - i1) * U3 := Int.mul_lt_mul_of_pos_left hy3 (by omega)
  have h2 : 0 ≤ (i3 - i1) * y2 := Int.mul_nonneg (by omega) hy2
  omega

/-- Soundness of the Stage-1 single interpolation witness (i1 < i2 < i3; i1, i3 low; i2 high). -/
theorem stage1_single_interpolation_sound (i1 i2 i3 b c y1 y2 y3 U2 T : Int)
    (h12 : i1 < i2) (h23 : i2 < i3)
    (hlin1 : y1 = b * i1 + c)
    (hlin2 : y2 - T = b * i2 + c)
    (hlin3 : y3 = b * i3 + c)
    (hy1 : 0 ≤ y1) (hy3 : 0 ≤ y3) (hy2 : y2 < U2)
    (hwit : U2 ≤ T) : False := by
  have hcomb : (i3 - i1) * (b * i2 + c) = (i3 - i2) * (b * i1 + c) + (i2 - i1) * (b * i3 + c) := by
    grind
  rw [← hlin2, ← hlin1, ← hlin3] at hcomb
  have h1 : 0 ≤ (i3 - i2) * y1 := Int.mul_nonneg (by omega) hy1
  have h3 : 0 ≤ (i2 - i1) * y3 := Int.mul_nonneg (by omega) hy3
  have h2 : (i3 - i1) * (y2 - T) < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
  omega

def getInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, n + 1 => getInt rest n

/-- Precompute d2[i] mod m in Nat (0, 1, or m-1) for i in 0..per-1!
    Since d2[i] in {-1, 0, +1}, -d2[i] mod m is in {0, 1, m-1} (pure Nat arithmetic!). -/
def negD2Nat (per m a b i : Nat) : Nat :=
  let u0 := (a * i + b) % per
  let u1 := (a * (i + 1) + b) % per
  let u2 := (a * (i + 2) + b) % per
  -- d2 = (u2 + u0 - 2*u1) / per in {-1, 0, +1}
  if u2 + u0 + per == 2 * u1 then 1 % m          -- d2 = -1 => -d2 = +1
  else if u2 + u0 == 2 * u1 + per then (m - 1)   -- d2 = +1 => -d2 = -1 ≡ m-1
  else 0

/-- Single-pass word generator returning ONLY the (index, U[p_i]) pairs at high indices! -/
def genHighValsAux (per m a b : Nat) (U : List Int) :
    Nat → Nat → Nat → Nat → List (Nat × Int) → List (Nat × Int)
  | 0, _, _, _, acc => acc.reverse
  | rem + 1, i, x0, x1, acc =>
      let nd := negD2Nat per m a b i
      let x2 := (2 * x1 + m - x0 + nd) % m
      let idx := i + 2
      let acc' := if (a * idx + b) % per == per - 1 then (idx, getInt U x2) :: acc else acc
      genHighValsAux per m a b U rem (i + 1) x1 x2 acc'

def genHighVals (per m a b p0 p1 k : Nat) (U : List Int) : List (Nat × Int) :=
  let acc0 := if b % per == per - 1 then [(0, getInt U p0)] else []
  let acc1 := if (a + b) % per == per - 1 then (1, getInt U p1) :: acc0 else acc0
  genHighValsAux per m a b U (k - 2) 0 p0 p1 acc1

def collectLosAux (per a b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, los => los.reverse
  | rem + 1, i, los =>
      if (a * i + b) % per == 0 then collectLosAux per a b rem (i + 1) (i :: los)
      else collectLosAux per a b rem (i + 1) los

def checkSingleH (thr : Int) (firstLo lastLo : Nat) : List (Nat × Int) → Bool
  | [] => false
  | (bi, u) :: rest =>
      if firstLo < bi && bi < lastLo && u ≤ thr then true
      else checkSingleH thr firstLo lastLo rest

def checkPairWithLo (ai ci : Nat) (u1 u3 thr : Int) : List Nat → Bool
  | [] => false
  | bi :: rest =>
      if ai < bi && bi < ci &&
         Int.ofNat (ci - bi) * u1 + Int.ofNat (bi - ai) * u3 ≤ Int.ofNat (ci - ai) * thr then true
      else checkPairWithLo ai ci u1 u3 thr rest

def checkPairRightH (thr : Int) (los : List Nat) (ai : Nat) (u1 : Int) : List (Nat × Int) → Bool
  | [] => false
  | (ci, u3) :: rest =>
      if checkPairWithLo ai ci u1 u3 thr los then true
      else checkPairRightH thr los ai u1 rest

def checkPairsH (thr : Int) (los : List Nat) : List (Nat × Int) → Bool
  | [] => false
  | (ai, u1) :: rest =>
      if checkPairRightH thr los ai u1 rest then true
      else checkPairsH thr los rest

def wordKilledH (thr : Int) (firstLo lastLo : Nat) (has2Lo : Bool) (los : List Nat) (hvals : List (Nat × Int)) : Bool :=
  (has2Lo && checkSingleH thr firstLo lastLo hvals) || checkPairsH thr los hvals

def allP1 (per m k a b p0 : Nat) (U : List Int) (thr : Int) (firstLo lastLo : Nat) (has2Lo : Bool) (los : List Nat) : Nat → Bool
  | 0 => true
  | p1 + 1 =>
      wordKilledH thr firstLo lastLo has2Lo los (genHighVals per m a b p0 p1 k U) &&
      allP1 per m k a b p0 U thr firstLo lastLo has2Lo los p1

def allP0 (per m k a b : Nat) (U : List Int) (thr : Int) (firstLo lastLo : Nat) (has2Lo : Bool) (los : List Nat) : Nat → Bool
  | 0 => true
  | p0 + 1 =>
      allP1 per m k a b p0 U thr firstLo lastLo has2Lo los m &&
      allP0 per m k a b U thr firstLo lastLo has2Lo los p0

def allB (per m k a : Nat) (U : List Int) (thr : Int) : Nat → Bool
  | 0 => true
  | b + 1 =>
      let los := collectLosAux per a b k 0 []
      let (firstLo, lastLo, has2Lo) := match los with
        | f :: rest =>
            match rest.reverse with
            | l :: _ => (f, l, true)
            | [] => (0, 0, false)
        | [] => (0, 0, false)
      allP0 per m k a b U thr firstLo lastLo has2Lo los m &&
      allB per m k a U thr b

def allA (per m k : Nat) (U : List Int) (thr : Int) : Nat → Bool
  | 0 => true
  | a + 1 =>
      (if a == 0 then true
       else if Nat.gcd a per == 1 then allB per m k a U thr per
       else true) &&
      allA per m k U thr a

def checkUList (per : Nat) (scale : Int) : List Int → Bool
  | [] => true
  | u :: rest => (0 < u && u * Int.ofNat (per + 1) ≤ Int.ofNat per * scale) && checkUList per scale rest

def sumIntList : List Int → Int
  | [] => 0
  | x :: rest => x + sumIntList rest

def verifyAllKillStage1 (per m k : Nat) (U : List Int) (thr scale : Int) (numRho denRho : Nat) : Bool :=
  (U.length == m) &&
  checkUList per scale U &&
  (sumIntList U * Int.ofNat denRho == Int.ofNat numRho * Int.ofNat m * scale) &&
  allA per m k U thr per

/-- Theorem 2a: k = 9 (m = 2), U = (4/5, 11/15) kills ALL 8 primitive period-4 modes (32/32 cases),
    certifying rho_1(9) = 23/30 > 3/4 (M = 12, K(1,3) = 9). -/
theorem stage1_k9_p4_all_kill_certified :
    verifyAllKillStage1 4 2 9 [48, 44] 45 60 23 30 = true := by decide

/-- Theorem 2b: k = 25..32 (m = 7) exact rational all-kill certificates (2,058/2,058 cases per k,
    16,464 cases total!), certifying rho_1(k) > 6/7 for all k = 25..32 (M = 420, K(1,6) = 25). -/
theorem stage1_k25_p7_all_kill_certified :
    verifyAllKillStage1 7 7 25 [294, 288, 294, 288, 288, 287, 294] 288 336 2033 2352 = true := by decide

theorem stage1_k26_p7_all_kill_certified :
    verifyAllKillStage1 7 7 26 [637, 624, 637, 624, 624, 623, 637] 624 728 2203 2548 = true := by decide

theorem stage1_k27_p7_all_kill_certified :
    verifyAllKillStage1 7 7 27 [49, 48, 49, 48, 48, 48, 49] 48 56 339 392 = true := by decide

theorem stage1_k28_p7_all_kill_certified :
    verifyAllKillStage1 7 7 28 [11760, 11760, 11760, 11424, 11480, 11760, 11445] 11520 13440 1661 1920 = true := by decide

theorem stage1_k29_p7_all_kill_certified :
    verifyAllKillStage1 7 7 29 [43491, 43624, 44688, 44688, 44688, 43680, 44688] 43776 51072 44221 51072 = true := by decide

theorem stage1_k30_p7_all_kill_certified :
    verifyAllKillStage1 7 7 30 [92820, 94962, 92568, 92701, 94962, 94962, 94962] 93024 108528 93991 108528 = true := by decide

theorem stage1_k31_p7_all_kill_certified :
    verifyAllKillStage1 7 7 31 [2870, 2940, 2877, 2940, 2940, 2940, 2880] 2880 3360 20387 23520 = true := by decide

theorem stage1_k32_p7_all_kill_certified :
    verifyAllKillStage1 7 7 32 [18620, 18200, 18620, 18240, 18221, 18620, 18620] 18240 21280 129141 148960 = true := by decide

theorem all_stage1_period4_and_period7_certified :
    (verifyAllKillStage1 4 2 9 [48, 44] 45 60 23 30 = true) ∧
    (verifyAllKillStage1 7 7 25 [294, 288, 294, 288, 288, 287, 294] 288 336 2033 2352 = true) ∧
    (verifyAllKillStage1 7 7 26 [637, 624, 637, 624, 624, 623, 637] 624 728 2203 2548 = true) ∧
    (verifyAllKillStage1 7 7 27 [49, 48, 49, 48, 48, 48, 49] 48 56 339 392 = true) ∧
    (verifyAllKillStage1 7 7 28 [11760, 11760, 11760, 11424, 11480, 11760, 11445] 11520 13440 1661 1920 = true) ∧
    (verifyAllKillStage1 7 7 29 [43491, 43624, 44688, 44688, 44688, 43680, 44688] 43776 51072 44221 51072 = true) ∧
    (verifyAllKillStage1 7 7 30 [92820, 94962, 92568, 92701, 94962, 94962, 94962] 93024 108528 93991 108528 = true) ∧
    (verifyAllKillStage1 7 7 31 [2870, 2940, 2877, 2940, 2940, 2940, 2880] 2880 3360 20387 23520 = true) ∧
    (verifyAllKillStage1 7 7 32 [18620, 18200, 18620, 18240, 18221, 18620, 18620] 18240 21280 129141 148960 = true) ∧
    (23 * 4 > 3 * 30) ∧ (2033 * 7 > 6 * 2352) ∧ (129141 * 7 > 6 * 148960) :=
  ⟨stage1_k9_p4_all_kill_certified,
   stage1_k25_p7_all_kill_certified,
   stage1_k26_p7_all_kill_certified,
   stage1_k27_p7_all_kill_certified,
   stage1_k28_p7_all_kill_certified,
   stage1_k29_p7_all_kill_certified,
   stage1_k30_p7_all_kill_certified,
   stage1_k31_p7_all_kill_certified,
   stage1_k32_p7_all_kill_certified,
   by decide, by decide, by decide⟩

end Wave4Spectral.Stage1Period4And7

end
