module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Theorem 3: Octic (D = 8) SNF 6-Term Mod-16 Congruence (ALL s : Nat) &
-- First Break of O'Bryant's 1/256 Barrier Below K(8,{2}) = 26 (k = 22, 23, 24, 25).
-- Zero Mathlib, zero floats, pure structural recursion (`by decide` + induction).

public import Wave4Spectral.RatMath

@[expose] public section

namespace Wave4Spectral.OcticMod16SNF

open Wave4Spectral

/-- Exact Pascal binomial coefficient. -/
def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_step2 (n k : Nat) :
    binom (n + 2) (k + 2) = binom n (k + 2) + 2 * binom n (k + 1) + binom n k := by
  change binom (n + 1 + 1) (k + 1 + 1) = binom n (k + 1 + 1) + 2 * binom n (k + 1) + binom n k
  simp only [binom]
  omega

theorem binom_step2_one (n : Nat) :
    binom (n + 2) 1 = binom n 1 + 2 := by
  change binom (n + 1 + 1) (0 + 1) = binom n (0 + 1) + 2
  simp only [binom]
  omega

theorem binom_step2_zero (n : Nat) : binom (n + 2) 0 = 1 := rfl

/-- Shift-invariant 6-term SNF combination f(j, s) = sum_{r=0}^5 a_r * C(2(s+r), j) with a = (7,5,6,-6,3,1). -/
def snfBinom (j s : Nat) : Int :=
  7 * binom (2 * s) j + 5 * binom (2 * s + 2) j + 6 * binom (2 * s + 4) j
  - 6 * binom (2 * s + 6) j + 3 * binom (2 * s + 8) j + binom (2 * s + 10) j

theorem snfBinom_step (j s : Nat) :
    snfBinom (j + 2) (s + 1) = snfBinom (j + 2) s + 2 * snfBinom (j + 1) s + snfBinom j s := by
  unfold snfBinom
  have h0 : binom (2 * (s + 1)) (j + 2) = binom (2 * s) (j + 2) + 2 * binom (2 * s) (j + 1) + binom (2 * s) j := by
    rw [show 2 * (s + 1) = 2 * s + 2 by omega]; exact binom_step2 (2 * s) j
  have h1 : binom (2 * (s + 1) + 2) (j + 2) = binom (2 * s + 2) (j + 2) + 2 * binom (2 * s + 2) (j + 1) + binom (2 * s + 2) j := by
    rw [show 2 * (s + 1) + 2 = (2 * s + 2) + 2 by omega]; exact binom_step2 (2 * s + 2) j
  have h2 : binom (2 * (s + 1) + 4) (j + 2) = binom (2 * s + 4) (j + 2) + 2 * binom (2 * s + 4) (j + 1) + binom (2 * s + 4) j := by
    rw [show 2 * (s + 1) + 4 = (2 * s + 4) + 2 by omega]; exact binom_step2 (2 * s + 4) j
  have h3 : binom (2 * (s + 1) + 6) (j + 2) = binom (2 * s + 6) (j + 2) + 2 * binom (2 * s + 6) (j + 1) + binom (2 * s + 6) j := by
    rw [show 2 * (s + 1) + 6 = (2 * s + 6) + 2 by omega]; exact binom_step2 (2 * s + 6) j
  have h4 : binom (2 * (s + 1) + 8) (j + 2) = binom (2 * s + 8) (j + 2) + 2 * binom (2 * s + 8) (j + 1) + binom (2 * s + 8) j := by
    rw [show 2 * (s + 1) + 8 = (2 * s + 8) + 2 by omega]; exact binom_step2 (2 * s + 8) j
  have h5 : binom (2 * (s + 1) + 10) (j + 2) = binom (2 * s + 10) (j + 2) + 2 * binom (2 * s + 10) (j + 1) + binom (2 * s + 10) j := by
    rw [show 2 * (s + 1) + 10 = (2 * s + 10) + 2 by omega]; exact binom_step2 (2 * s + 10) j
  rw [h0, h1, h2, h3, h4, h5]
  omega

theorem snfBinom_zero_all (s : Nat) : snfBinom 0 s = 16 := by
  unfold snfBinom binom; omega

theorem snfBinom_one_step (s : Nat) : snfBinom 1 (s + 1) = snfBinom 1 s + 32 := by
  unfold snfBinom
  have h0 : binom (2 * (s + 1)) 1 = binom (2 * s) 1 + 2 := by
    rw [show 2 * (s + 1) = 2 * s + 2 by omega]; exact binom_step2_one (2 * s)
  have h1 : binom (2 * (s + 1) + 2) 1 = binom (2 * s + 2) 1 + 2 := by
    rw [show 2 * (s + 1) + 2 = (2 * s + 2) + 2 by omega]; exact binom_step2_one (2 * s + 2)
  have h2 : binom (2 * (s + 1) + 4) 1 = binom (2 * s + 4) 1 + 2 := by
    rw [show 2 * (s + 1) + 4 = (2 * s + 4) + 2 by omega]; exact binom_step2_one (2 * s + 4)
  have h3 : binom (2 * (s + 1) + 6) 1 = binom (2 * s + 6) 1 + 2 := by
    rw [show 2 * (s + 1) + 6 = (2 * s + 6) + 2 by omega]; exact binom_step2_one (2 * s + 6)
  have h4 : binom (2 * (s + 1) + 8) 1 = binom (2 * s + 8) 1 + 2 := by
    rw [show 2 * (s + 1) + 8 = (2 * s + 8) + 2 by omega]; exact binom_step2_one (2 * s + 8)
  have h5 : binom (2 * (s + 1) + 10) 1 = binom (2 * s + 10) 1 + 2 := by
    rw [show 2 * (s + 1) + 10 = (2 * s + 10) + 2 by omega]; exact binom_step2_one (2 * s + 10)
  rw [h0, h1, h2, h3, h4, h5]
  omega

/-- Universal SNF basis vanishing: for ALL s : Nat and ALL 0 <= j <= 8, snfBinom j s % 16 = 0! -/
theorem snfBinom_mod16_all_s (s : Nat) :
    snfBinom 0 s % 16 = 0 ∧ snfBinom 1 s % 16 = 0 ∧ snfBinom 2 s % 16 = 0 ∧
    snfBinom 3 s % 16 = 0 ∧ snfBinom 4 s % 16 = 0 ∧ snfBinom 5 s % 16 = 0 ∧
    snfBinom 6 s % 16 = 0 ∧ snfBinom 7 s % 16 = 0 ∧ snfBinom 8 s % 16 = 0 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [snfBinom_zero_all]; decide
    · rw [snfBinom_one_step]; omega
    · have h := snfBinom_step 0 s; change snfBinom 2 (s + 1) = snfBinom 2 s + 2 * snfBinom 1 s + snfBinom 0 s at h; omega
    · have h := snfBinom_step 1 s; change snfBinom 3 (s + 1) = snfBinom 3 s + 2 * snfBinom 2 s + snfBinom 1 s at h; omega
    · have h := snfBinom_step 2 s; change snfBinom 4 (s + 1) = snfBinom 4 s + 2 * snfBinom 3 s + snfBinom 2 s at h; omega
    · have h := snfBinom_step 3 s; change snfBinom 5 (s + 1) = snfBinom 5 s + 2 * snfBinom 4 s + snfBinom 3 s at h; omega
    · have h := snfBinom_step 4 s; change snfBinom 6 (s + 1) = snfBinom 6 s + 2 * snfBinom 5 s + snfBinom 4 s at h; omega
    · have h := snfBinom_step 5 s; change snfBinom 7 (s + 1) = snfBinom 7 s + 2 * snfBinom 6 s + snfBinom 5 s at h; omega
    · have h := snfBinom_step 6 s; change snfBinom 8 (s + 1) = snfBinom 8 s + 2 * snfBinom 7 s + snfBinom 6 s at h; omega

/-- Degree-8 Newton polynomial v(i) agreeing with e_i = 1_{i even} on 0..8, shifted by -1. -/
def vMinus1 (i : Nat) : Int :=
  -binom i 1 + 2 * binom i 2 - 4 * binom i 3 + 8 * binom i 4
  - 16 * binom i 5 + 32 * binom i 6 - 64 * binom i 7 + 128 * binom i 8

/-- Exact telescoping identity: vMinus1(2(s+1)) - vMinus1(2s) = 256 * C(2s, 7) for ALL s : Nat! -/
theorem vMinus1_even_step (s : Nat) :
    vMinus1 (2 * (s + 1)) = vMinus1 (2 * s) + 256 * binom (2 * s) 7 := by
  unfold vMinus1
  have e : 2 * (s + 1) = 2 * s + 2 := by omega
  have b1 := binom_step2_one (2 * s)
  have b2 : binom (2 * s + 2) 2 = binom (2 * s) 2 + 2 * binom (2 * s) 1 + 1 := by
    have h := binom_step2 (2 * s) 0
    change binom (2 * s + 2) 2 = binom (2 * s) 2 + 2 * binom (2 * s) 1 + binom (2 * s) 0 at h
    rw [show binom (2 * s) 0 = 1 by simp only [binom]] at h
    exact h
  have b3 : binom (2 * s + 2) 3 = binom (2 * s) 3 + 2 * binom (2 * s) 2 + binom (2 * s) 1 := binom_step2 (2 * s) 1
  have b4 : binom (2 * s + 2) 4 = binom (2 * s) 4 + 2 * binom (2 * s) 3 + binom (2 * s) 2 := binom_step2 (2 * s) 2
  have b5 : binom (2 * s + 2) 5 = binom (2 * s) 5 + 2 * binom (2 * s) 4 + binom (2 * s) 3 := binom_step2 (2 * s) 3
  have b6 : binom (2 * s + 2) 6 = binom (2 * s) 6 + 2 * binom (2 * s) 5 + binom (2 * s) 4 := binom_step2 (2 * s) 4
  have b7 : binom (2 * s + 2) 7 = binom (2 * s) 7 + 2 * binom (2 * s) 6 + binom (2 * s) 5 := binom_step2 (2 * s) 5
  have b8 : binom (2 * s + 2) 8 = binom (2 * s) 8 + 2 * binom (2 * s) 7 + binom (2 * s) 6 := binom_step2 (2 * s) 6
  rw [e, b1, b2, b3, b4, b5, b6, b7, b8]
  omega

/-- Exact divisibility: 256 | vMinus1(2s) for ALL s : Nat! -/
theorem vMinus1_even_div256 (s : Nat) : vMinus1 (2 * s) % 256 = 0 := by
  induction s with
  | zero => decide
  | succ s ih => rw [vMinus1_even_step]; omega

/-- Universal inhomogeneous 6-term mod-16 shift-invariant constant = 8 (mod 16) for ALL s : Nat! -/
def snfInhom (s : Nat) : Int :=
  7 * (vMinus1 (2 * s) / 256) + 5 * (vMinus1 (2 * s + 2) / 256)
  + 6 * (vMinus1 (2 * s + 4) / 256) - 6 * (vMinus1 (2 * s + 6) / 256)
  + 3 * (vMinus1 (2 * s + 8) / 256) + (vMinus1 (2 * s + 10) / 256)

theorem div256_add_mul (a b : Int) (ha : a % 256 = 0) : (a + 256 * b) / 256 = a / 256 + b := by
  omega

theorem snfInhom_step (s : Nat) : snfInhom (s + 1) = snfInhom s + snfBinom 7 s := by
  unfold snfInhom snfBinom
  have h0 := vMinus1_even_step s
  have h1 := vMinus1_even_step (s + 1)
  have h2 := vMinus1_even_step (s + 2)
  have h3 := vMinus1_even_step (s + 3)
  have h4 := vMinus1_even_step (s + 4)
  have h5 := vMinus1_even_step (s + 5)
  have d0 := vMinus1_even_div256 s
  have d1 := vMinus1_even_div256 (s + 1)
  have d2 := vMinus1_even_div256 (s + 2)
  have d3 := vMinus1_even_div256 (s + 3)
  have d4 := vMinus1_even_div256 (s + 4)
  have d5 := vMinus1_even_div256 (s + 5)
  have q0 : vMinus1 (2 * (s + 1)) / 256 = vMinus1 (2 * s) / 256 + binom (2 * s) 7 := by
    rw [h0]; exact div256_add_mul _ _ d0
  have q1 : vMinus1 (2 * (s + 1) + 2) / 256 = vMinus1 (2 * s + 2) / 256 + binom (2 * s + 2) 7 := by
    have e1 : 2 * (s + 1) + 2 = 2 * (s + 1 + 1) := by omega
    have e2 : 2 * s + 2 = 2 * (s + 1) := by omega
    rw [e1, h1, ← e2]; exact div256_add_mul _ _ (by rw [e2]; exact d1)
  have q2 : vMinus1 (2 * (s + 1) + 4) / 256 = vMinus1 (2 * s + 4) / 256 + binom (2 * s + 4) 7 := by
    have e1 : 2 * (s + 1) + 4 = 2 * (s + 2 + 1) := by omega
    have e2 : 2 * s + 4 = 2 * (s + 2) := by omega
    rw [e1, h2, ← e2]; exact div256_add_mul _ _ (by rw [e2]; exact d2)
  have q3 : vMinus1 (2 * (s + 1) + 6) / 256 = vMinus1 (2 * s + 6) / 256 + binom (2 * s + 6) 7 := by
    have e1 : 2 * (s + 1) + 6 = 2 * (s + 3 + 1) := by omega
    have e2 : 2 * s + 6 = 2 * (s + 3) := by omega
    rw [e1, h3, ← e2]; exact div256_add_mul _ _ (by rw [e2]; exact d3)
  have q4 : vMinus1 (2 * (s + 1) + 8) / 256 = vMinus1 (2 * s + 8) / 256 + binom (2 * s + 8) 7 := by
    have e1 : 2 * (s + 1) + 8 = 2 * (s + 4 + 1) := by omega
    have e2 : 2 * s + 8 = 2 * (s + 4) := by omega
    rw [e1, h4, ← e2]; exact div256_add_mul _ _ (by rw [e2]; exact d4)
  have q5 : vMinus1 (2 * (s + 1) + 10) / 256 = vMinus1 (2 * s + 10) / 256 + binom (2 * s + 10) 7 := by
    have e1 : 2 * (s + 1) + 10 = 2 * (s + 5 + 1) := by omega
    have e2 : 2 * s + 10 = 2 * (s + 5) := by omega
    rw [e1, h5, ← e2]; exact div256_add_mul _ _ (by rw [e2]; exact d5)
  rw [q0, q1, q2, q3, q4, q5]
  omega

/-- Universal 6-term mod-16 shift-invariant constant theorem: snfInhom s % 16 = 8 for ALL s : Nat! -/
theorem snfInhom_mod16_eq_8_all_s (s : Nat) : snfInhom s % 16 = 8 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h7 := (snfBinom_mod16_all_s s).2.2.2.2.2.2.2.1
    rw [snfInhom_step]; omega

/-- Exact backward mod-16 invertibility: 7 * 7 ≡ 1 (mod 16), so ANY 5 consecutive even labels
    uniquely determine the entire word forward and backward! -/
theorem backward_mod16_unique (p0 p1 p2 p3 p4 p5 : Nat)
    (h0 : p0 < 16) (hcongr : (7 * p0 + 5 * p1 + 6 * p2 + 10 * p3 + 3 * p4 + p5) % 16 = 8) :
    p0 = (7 * (8 + 11 * p1 + 10 * p2 + 6 * p3 + 13 * p4 + 15 * p5)) % 16 := by
  omega

-- ==============================================================================
-- EXACT INTEGER FARKAS & COMPRESSED CASE-SPLIT VERIFIER (k = 22, 23, 24, 25)
-- ==============================================================================

def getInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, n + 1 => getInt r n

def getNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: r, n + 1 => getNat r n

def powInt (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * powInt base n

def momentSum (w : List Int) (j : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => momentSum w j n + getInt w n * powInt (Int.ofNat n) j

def checkOrthoDeg8 (w : List Int) (k : Nat) : Bool :=
  (w.length == k) &&
  (momentSum w 0 k == 0) && (momentSum w 1 k == 0) && (momentSum w 2 k == 0) &&
  (momentSum w 3 k == 0) && (momentSum w 4 k == 0) && (momentSum w 5 k == 0) &&
  (momentSum w 6 k == 0) && (momentSum w 7 k == 0) && (momentSum w 8 k == 0)

def checkParitySignsAux : List Int → Nat → Bool
  | [], _ => true
  | x :: r, i => (if i % 2 == 0 then 0 ≤ x else x ≤ 0) && checkParitySignsAux r (i + 1)

def evenSumAux : List Int → Nat → Int
  | [], _ => 0
  | x :: r, i => (if i % 2 == 0 then x else 0) + evenSumAux r (i + 1)

def checkFarkasVec (k : Nat) (w : List Int) : Bool :=
  checkOrthoDeg8 w k && checkParitySignsAux w 0 && (0 < evenSumAux w 0)

def checkAllFarkas (k : Nat) : List (List Int) → Bool
  | [] => true
  | w :: rest => checkFarkasVec k w && checkAllFarkas k rest

def dotEvenAux (w : List Int) (S : List Int) : List Nat → Nat → Int
  | [], _ => 0
  | p :: rest, t => getInt w (2 * t) * getInt S p + dotEvenAux w S rest (t + 1)

def anyWitKills (S : List Int) (word : List Nat) : List (List Int) → Bool
  | [] => false
  | w :: rest => (dotEvenAux w S word 0 ≤ 0) || anyWitKills S word rest

def stepFwd (a b c d e : Nat) : Nat :=
  (8 + 9 * a + 11 * b + 10 * c + 6 * d + 13 * e) % 16

def stepBwd (b c d e f : Nat) : Nat :=
  (7 * (8 + 11 * b + 10 * c + 6 * d + 13 * e + 15 * f)) % 16

def inG (G : List Nat) (x : Nat) : Bool := G.contains x

/-- Expand (p3, p4, p5, p6, p7) uniquely to length n_ev via exact forward & backward mod-16 recurrence. -/
def expandWord (n_ev p3 p4 p5 p6 p7 : Nat) : List Nat :=
  let p2 := stepBwd p3 p4 p5 p6 p7
  let p1 := stepBwd p2 p3 p4 p5 p6
  let p0 := stepBwd p1 p2 p3 p4 p5
  let p8 := stepFwd p3 p4 p5 p6 p7
  let p9 := stepFwd p4 p5 p6 p7 p8
  let p10 := stepFwd p5 p6 p7 p8 p9
  let p11 := stepFwd p6 p7 p8 p9 p10
  let p12 := stepFwd p7 p8 p9 p10 p11
  ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]).take n_ev

def checkMidInG (G : List Nat) (word : List Nat) : List Nat → Bool
  | [] => true
  | t :: rest => inG G (getNat word t) && checkMidInG G word rest

def checkMidSingleKill (k : Nat) (maxS maxNonG : Int) : List (Nat × List Int) → Bool
  | [] => true
  | (t, w) :: rest =>
      let tot := evenSumAux w 0
      let wt := getInt w (2 * t)
      checkFarkasVec k w && (wt * maxNonG + (tot - wt) * maxS ≤ 0) &&
      checkMidSingleKill k maxS maxNonG rest

def checkG5Loop5 (n_ev : Nat) (G midIdx : List Nat) (S : List Int) (wits : List (List Int))
    (p3 p4 p5 p6 : Nat) : List Nat → Bool
  | [] => true
  | p7 :: rest =>
      let word := expandWord n_ev p3 p4 p5 p6 p7
      let ok := if checkMidInG G word midIdx then anyWitKills S word wits else true
      ok && checkG5Loop5 n_ev G midIdx S wits p3 p4 p5 p6 rest

def checkG5Loop4 (n_ev : Nat) (G midIdx : List Nat) (S : List Int) (wits : List (List Int))
    (p3 p4 p5 : Nat) : List Nat → Bool
  | [] => true
  | p6 :: rest =>
      checkG5Loop5 n_ev G midIdx S wits p3 p4 p5 p6 G &&
      checkG5Loop4 n_ev G midIdx S wits p3 p4 p5 rest

def checkG5Loop3 (n_ev : Nat) (G midIdx : List Nat) (S : List Int) (wits : List (List Int))
    (p3 p4 : Nat) : List Nat → Bool
  | [] => true
  | p5 :: rest =>
      checkG5Loop4 n_ev G midIdx S wits p3 p4 p5 G &&
      checkG5Loop3 n_ev G midIdx S wits p3 p4 rest

def checkG5Loop2 (n_ev : Nat) (G midIdx : List Nat) (S : List Int) (wits : List (List Int))
    (p3 : Nat) : List Nat → Bool
  | [] => true
  | p4 :: rest =>
      checkG5Loop3 n_ev G midIdx S wits p3 p4 G &&
      checkG5Loop2 n_ev G midIdx S wits p3 rest

def checkG5Loop1 (n_ev : Nat) (G midIdx : List Nat) (S : List Int) (wits : List (List Int)) : List Nat → Bool
  | [] => true
  | p3 :: rest =>
      checkG5Loop2 n_ev G midIdx S wits p3 G &&
      checkG5Loop1 n_ev G midIdx S wits rest

def sumIntList : List Int → Int
  | [] => 0
  | x :: r => x + sumIntList r

def checkSBounds (G : List Nat) (scale maxNonG : Int) : List Int → Nat → Bool
  | [], _ => true
  | x :: r, idx =>
      (-scale < x && x ≤ scale) && (if inG G idx then true else x ≤ maxNonG) &&
      checkSBounds G scale maxNonG r (idx + 1)

def verifyOcticMod16Cert (k n_ev : Nat) (G midIdx : List Nat) (S : List Int) (scale maxNonG : Int)
    (numRho denRho : Nat) (midWits : List (Nat × List Int)) (survWits : List (List Int)) : Bool :=
  (S.length == 16) &&
  checkSBounds G scale maxNonG S 0 &&
  ((16 * scale + sumIntList S) * Int.ofNat denRho == Int.ofNat numRho * 256 * 16 * scale) &&
  (Int.ofNat numRho * 256 > Int.ofNat denRho) &&
  checkMidSingleKill k scale maxNonG midWits &&
  checkAllFarkas k survWits &&
  checkG5Loop1 n_ev G midIdx S survWits G

def midWits_k22 : List (Nat × List Int) := [
  (3, [0, -238238, 700245, 0, 0, -7142499, 15540822, -10445820, 0, 0, 2263261, 0, 0, -944775, 0, 0, 352716, 0, 0, -146300, 60588, 0]),
  (4, [54340, -139230, 0, 0, 460845, 0, 0, -4093056, 7461300, -4115020, 0, 0, 411502, 0, 0, 0, 0, -61446, 0, 0, 37485, -16720]),
  (5, [4, 0, 0, -50, 0, 0, 357, 0, 0, -4165, 8262, -4998, 0, 0, 765, 0, 0, -225, 0, 0, 84, -34]),
  (6, [0, -4284, 10640, 0, 0, -29070, 0, 0, 101745, 0, 0, -696388, 1177335, -610470, 0, 0, 61047, 0, 0, -17100, 6545, 0]),
  (7, [60588, -146300, 0, 0, 352716, 0, 0, -944775, 0, 0, 2263261, 0, 0, -10445820, 15540822, -7142499, 0, 0, 700245, -238238, 0, 0])
]
def survWits_k22 : List (List Int) := [
  [0, 0, 136136, -720252, 1371249, -969969, 0, 0, 298452, 0, 0, -184756, 0, 0, 100776, 0, 0, -42636, 0, 0, 19019, -8019],
  [16302, -37128, 0, 0, 69825, 0, 0, -113696, 0, 0, 0, 0, 411502, 0, 0, -2821728, 4526522, -2212056, 0, 0, 247401, -86944],
  [0, -8019, 19019, 0, 0, -42636, 0, 0, 100776, 0, 0, -184756, 0, 0, 298452, 0, 0, -969969, 1371249, -720252, 136136, 0],
  [1333800, -6679827, 11911900, -7780500, 0, 0, 1587222, 0, 0, 0, 0, -823004, 0, 0, 726750, 0, 0, -389025, 0, 0, 200200, -87516],
  [113696, -760760, 2088450, -2956096, 2173600, -671517, 0, 0, 0, 0, 16796, 0, 0, -4522, 0, 0, 0, 0, 418, 0, 0, -65],
  [57057, -255255, 392700, -209000, 0, 0, 0, 0, 0, 0, 50388, 0, 0, 0, 0, -596904, 1119195, -611325, 0, 0, 84084, -30940],
  [114400, -592515, 1100385, -755820, 0, 0, 203490, 0, 0, -92378, 0, 0, 0, 0, 52326, 0, 0, -100035, 95095, -24948, 0, 0],
  [165750, -816816, 1430000, -914375, 0, 0, 170544, 0, 0, 0, 0, -58786, 0, 0, 0, 0, 63954, 0, 0, -144375, 143000, -38896],
  [3003, 0, 0, -110000, 275625, -194922, 0, 0, 0, 0, 63648, 0, 0, 0, 0, -519792, 937125, -495000, 0, 0, 63063, -22750],
  [0, 0, 70070, -375921, 727056, -523600, 0, 0, 173264, 0, 0, -121550, 0, 0, 86632, 0, 0, -104720, 90882, -22113, 0, 0],
  [0, 0, 114400, -592515, 1100385, -755820, 0, 0, 203490, 0, 0, -92378, 0, 0, 0, 0, 52326, 0, 0, -100035, 95095, -24948],
  [0, -2860, 5643, 0, 0, 0, 0, -27132, 0, 0, 92378, 0, 0, 0, 0, -3453516, 11085360, -14965236, 10503675, -3803800, 565488, 0],
  [5720, -12740, 0, 0, 21945, 0, 0, -31008, 0, 0, 0, 0, 58786, 0, 0, 0, 0, -1106028, 2766400, -2722720, 1237005, -217360]
]
theorem octic_mod16_k22_certified :
    verifyOcticMod16Cert 22 11 [0, 1, 2, 3] [3, 4, 5, 6, 7] [20000, 20000, 13030, 20000, -6244, -4346, -8069, -5972, -6194, -4346, -4346, -4924, -6194, -5878, -4346, -8086] 20000 (-4346) 64817 16384000 midWits_k22 survWits_k22 = true := by decide

def midWits_k23 : List (Nat × List Int) := [
  (3, [0, -86944, 247401, 0, 0, -2212056, 4526522, -2821728, 0, 0, 411502, 0, 0, 0, 0, -113696, 0, 0, 69825, 0, 0, -37128, 16302]),
  (4, [54340, -139230, 0, 0, 460845, 0, 0, -4093056, 7461300, -4115020, 0, 0, 411502, 0, 0, 0, 0, -61446, 0, 0, 37485, -16720, 0]),
  (5, [4, 0, 0, -50, 0, 0, 357, 0, 0, -4165, 8262, -4998, 0, 0, 765, 0, 0, -225, 0, 0, 84, -34, 0]),
  (6, [0, -34, 84, 0, 0, -225, 0, 0, 765, 0, 0, -4998, 8262, -4165, 0, 0, 357, 0, 0, -50, 0, 0, 4]),
  (7, [0, -16720, 37485, 0, 0, -61446, 0, 0, 0, 0, 411502, 0, 0, -4115020, 7461300, -4093056, 0, 0, 460845, 0, 0, -139230, 54340]),
  (8, [16302, -37128, 0, 0, 69825, 0, 0, -113696, 0, 0, 0, 0, 411502, 0, 0, -2821728, 4526522, -2212056, 0, 0, 247401, -86944, 0])
]
def survWits_k23 : List (List Int) := [
  [0, -8019, 19019, 0, 0, -42636, 0, 0, 100776, 0, 0, -184756, 0, 0, 298452, 0, 0, -969969, 1371249, -720252, 136136, 0, 0],
  [0, -19448, 43680, 0, 0, -77805, 0, 0, 116280, 0, 0, 0, 0, -293930, 0, 0, 705432, 0, 0, -2766400, 4084080, -2226609, 434720],
  [0, -217360, 1237005, -2722720, 2766400, -1106028, 0, 0, 0, 0, 58786, 0, 0, 0, 0, -31008, 0, 0, 21945, 0, 0, -12740, 5720],
  [114400, -592515, 1100385, -755820, 0, 0, 203490, 0, 0, -92378, 0, 0, 0, 0, 52326, 0, 0, -100035, 95095, -24948, 0, 0, 0],
  [165750, -816816, 1430000, -914375, 0, 0, 170544, 0, 0, 0, 0, -58786, 0, 0, 0, 0, 63954, 0, 0, -144375, 143000, -38896, 0],
  [0, 0, 70070, -375921, 727056, -523600, 0, 0, 173264, 0, 0, -121550, 0, 0, 86632, 0, 0, -104720, 90882, -22113, 0, 0, 0],
  [0, 0, 114400, -592515, 1100385, -755820, 0, 0, 203490, 0, 0, -92378, 0, 0, 0, 0, 52326, 0, 0, -100035, 95095, -24948, 0],
  [5720, -12740, 0, 0, 21945, 0, 0, -31008, 0, 0, 0, 0, 58786, 0, 0, 0, 0, -1106028, 2766400, -2722720, 1237005, -217360, 0],
  [0, -8019, 19019, 0, 0, -42636, 0, 0, 100776, 0, 0, -184756, 0, 0, 298452, 0, 0, -969969, 1371249, -720252, 136136, 0, 0],
  [0, -87516, 200200, 0, 0, -389025, 0, 0, 726750, 0, 0, -823004, 0, 0, 0, 0, 1587222, 0, 0, -7780500, 11911900, -6679827, 1333800]
]
theorem octic_mod16_k23_certified :
    verifyOcticMod16Cert 23 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -8069, -3292, -8069, -8069, -3292, -3292, -3292, -3292, -8069, -8069, -3292, -8069] 20000 (-3292) 165917 40960000 midWits_k23 survWits_k23 = true := by decide

def midWits_k24 : List (Nat × List Int) := [
  (3, [0, -86944, 247401, 0, 0, -2212056, 4526522, -2821728, 0, 0, 411502, 0, 0, 0, 0, -113696, 0, 0, 69825, 0, 0, -37128, 16302, 0]),
  (4, [222300, -557175, 0, 0, 1685992, 0, 0, -12748164, 21246940, -10296594, 0, 0, 0, 0, 653752, 0, 0, -235543, 0, 0, 0, 0, 59432, -30940]),
  (5, [14619150, -29745716, 0, 0, 0, 0, 209868813, 0, 0, -2427054300, 4404654100, -2299884678, 0, 0, 0, 0, 210344706, 0, 0, -115911950, 0, 0, 58503375, -25393500]),
  (6, [0, -34, 84, 0, 0, -225, 0, 0, 765, 0, 0, -4998, 8262, -4165, 0, 0, 357, 0, 0, -50, 0, 0, 4, 0]),
  (7, [0, -16720, 37485, 0, 0, -61446, 0, 0, 0, 0, 411502, 0, 0, -4115020, 7461300, -4093056, 0, 0, 460845, 0, 0, -139230, 54340, 0]),
  (8, [537966, -1219920, 0, 0, 2258025, 0, 0, -3595636, 0, 0, 0, 0, 12168702, 0, 0, -76488984, 116858170, -53300016, 0, 0, 2980593, 0, 0, -198900])
]
def survWits_k24 : List (List Int) := [
  [0, 0, 434720, -2226609, 4084080, -2766400, 0, 0, 705432, 0, 0, -293930, 0, 0, 0, 0, 116280, 0, 0, -77805, 0, 0, 43680, -19448],
  [0, -19448, 43680, 0, 0, -77805, 0, 0, 116280, 0, 0, 0, 0, -293930, 0, 0, 705432, 0, 0, -2766400, 4084080, -2226609, 434720, 0],
  [643500, -1420250, 0, 0, 2365550, 0, 0, -3187041, 0, 0, 0, 0, 5215158, 0, 0, 0, 0, -59962518, 112483800, -61504300, 0, 0, 8498776, -3132675],
  [0, -217360, 1237005, -2722720, 2766400, -1106028, 0, 0, 0, 0, 58786, 0, 0, 0, 0, -31008, 0, 0, 21945, 0, 0, -12740, 5720, 0],
  [77000, -327750, 475893, -236555, 0, 0, 0, 0, 0, 0, 0, 0, 59432, 0, 0, 0, 0, -951786, 1850695, -1043625, 0, 0, 154836, -58140],
  [15288, 0, 0, -503217, 1204280, -807576, 0, 0, 0, 0, 163438, 0, 0, 0, 0, 0, 0, -1730520, 3432198, -1956955, 0, 0, 293020, -109956],
  [5720, -12740, 0, 0, 21945, 0, 0, -31008, 0, 0, 0, 0, 58786, 0, 0, 0, 0, -1106028, 2766400, -2722720, 1237005, -217360, 0, 0],
  [66300, -136850, 0, 0, 161161, 0, 0, 0, 0, -312018, 0, 0, 0, 0, 980628, 0, 0, 0, 0, -21917896, 56040075, -56241900, 26001500, -4641000]
]
theorem octic_mod16_k24_certified :
    verifyOcticMod16Cert 24 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -3292, -3292, -3292, -3292, -3292, -3292, -3292, -6367, -6367, -3292, -3292, -3292] 20000 (-3292) 177173 40960000 midWits_k24 survWits_k24 = true := by decide

def midWits_k25 : List (Nat × List Int) := [
  (3, [0, -265200, 742900, 0, 0, -6262256, 12498200, -7571025, 0, 0, 980628, 0, 0, 0, 0, -163438, 0, 0, 0, 0, 68816, 0, 0, -54625, 26000]),
  (4, [222300, -557175, 0, 0, 1685992, 0, 0, -12748164, 21246940, -10296594, 0, 0, 0, 0, 653752, 0, 0, -235543, 0, 0, 0, 0, 59432, -30940, 0]),
  (5, [14619150, -29745716, 0, 0, 0, 0, 209868813, 0, 0, -2427054300, 4404654100, -2299884678, 0, 0, 0, 0, 210344706, 0, 0, -115911950, 0, 0, 58503375, -25393500, 0]),
  (6, [0, -34, 84, 0, 0, -225, 0, 0, 765, 0, 0, -4998, 8262, -4165, 0, 0, 357, 0, 0, -50, 0, 0, 4, 0, 0]),
  (7, [0, -25393500, 58503375, 0, 0, -115911950, 0, 0, 210344706, 0, 0, 0, 0, -2299884678, 4404654100, -2427054300, 0, 0, 209868813, 0, 0, 0, 0, -29745716, 14619150]),
  (8, [0, -30940, 59432, 0, 0, 0, 0, -235543, 0, 0, 653752, 0, 0, 0, 0, -10296594, 21246940, -12748164, 0, 0, 1685992, 0, 0, -557175, 222300]),
  (9, [26000, -54625, 0, 0, 68816, 0, 0, 0, 0, -163438, 0, 0, 0, 0, 980628, 0, 0, -7571025, 12498200, -6262256, 0, 0, 742900, -265200, 0])
]
def survWits_k25 : List (List Int) := [
  [0, 0, 434720, -2226609, 4084080, -2766400, 0, 0, 705432, 0, 0, -293930, 0, 0, 0, 0, 116280, 0, 0, -77805, 0, 0, 43680, -19448, 0],
  [0, -19448, 43680, 0, 0, -77805, 0, 0, 116280, 0, 0, 0, 0, -293930, 0, 0, 705432, 0, 0, -2766400, 4084080, -2226609, 434720, 0, 0],
  [0, -4641000, 26001500, -56241900, 56040075, -21917896, 0, 0, 0, 0, 980628, 0, 0, 0, 0, -312018, 0, 0, 0, 0, 161161, 0, 0, -136850, 66300],
  [1292000, -6229872, 10644975, -6623540, 0, 0, 1110417, 0, 0, 0, 0, -267444, 0, 0, 0, 0, 0, 0, 264385, 0, 0, -756976, 791775, -225720, 0],
  [66300, -136850, 0, 0, 161161, 0, 0, 0, 0, -312018, 0, 0, 0, 0, 980628, 0, 0, 0, 0, -21917896, 56040075, -56241900, 26001500, -4641000, 0]
]
theorem octic_mod16_k25_certified :
    verifyOcticMod16Cert 25 13 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8, 9] [82620000, 82620000, 82620000, 82620000, -12100000, -12100000, -12100000, -26302077, -26302077, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000] 82620000 (-12100000) 739397923 169205760000 midWits_k25 survWits_k25 = true := by decide

theorem all_octic_mod16_k22_25_certified :
    (∀ s : Nat, snfBinom 0 s % 16 = 0 ∧ snfBinom 1 s % 16 = 0 ∧ snfBinom 2 s % 16 = 0 ∧
      snfBinom 3 s % 16 = 0 ∧ snfBinom 4 s % 16 = 0 ∧ snfBinom 5 s % 16 = 0 ∧
      snfBinom 6 s % 16 = 0 ∧ snfBinom 7 s % 16 = 0 ∧ snfBinom 8 s % 16 = 0) ∧
    (∀ s : Nat, snfInhom s % 16 = 8) ∧
    (verifyOcticMod16Cert 22 11 [0, 1, 2, 3] [3, 4, 5, 6, 7] [20000, 20000, 13030, 20000, -6244, -4346, -8069, -5972, -6194, -4346, -4346, -4924, -6194, -5878, -4346, -8086] 20000 (-4346) 64817 16384000 midWits_k22 survWits_k22 = true) ∧
    (verifyOcticMod16Cert 23 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -8069, -3292, -8069, -8069, -3292, -3292, -3292, -3292, -8069, -8069, -3292, -8069] 20000 (-3292) 165917 40960000 midWits_k23 survWits_k23 = true) ∧
    (verifyOcticMod16Cert 24 12 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8] [20000, 20000, 20000, 20000, -3292, -3292, -3292, -3292, -3292, -3292, -3292, -6367, -6367, -3292, -3292, -3292] 20000 (-3292) 177173 40960000 midWits_k24 survWits_k24 = true) ∧
    (verifyOcticMod16Cert 25 13 [0, 1, 2, 3] [3, 4, 5, 6, 7, 8, 9] [82620000, 82620000, 82620000, 82620000, -12100000, -12100000, -12100000, -26302077, -26302077, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000, -12100000] 82620000 (-12100000) 739397923 169205760000 midWits_k25 survWits_k25 = true) :=
  ⟨snfBinom_mod16_all_s, snfInhom_mod16_eq_8_all_s, octic_mod16_k22_certified, octic_mod16_k23_certified, octic_mod16_k24_certified, octic_mod16_k25_certified⟩

end Wave4Spectral.OcticMod16SNF

end
