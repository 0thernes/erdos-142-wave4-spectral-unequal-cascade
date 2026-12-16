module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
-- Exact constructive rational arithmetic, polynomial algebra over Z[z],
-- and range-reduced atanh rational log_2 upper/lower bounds (zero Mathlib, zero floats).

@[expose] public section

namespace Wave4Spectral

/-- Constructive exact rational number with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving DecidableEq, Repr

namespace Q

def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩
def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨Int.ofNat n, 1, by decide⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def reduce (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : 0 < g then
    ⟨a.num / Int.ofNat g, a.den / g,
      Nat.div_pos (Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else a

def invPos (a : Q) (h : 0 < a.num) : Q :=
  ⟨Int.ofNat a.den, a.num.toNat, by omega⟩

def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  reduce (mul a (invPos b hb))

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩

infix:50 " ≈q " => eqv
infix:50 " <q " => lt
infix:50 " ≤q " => le

instance (a b : Q) : Decidable (a ≈q b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (a <q b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))
instance (a b : Q) : Decidable (a ≤q b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

def powQ (a : Q) : Nat → Q
  | 0 => ofNat 1
  | n + 1 => reduce (mul a (powQ a n))

def atanhSumLoop (t2 : Q) (N : Nat) : Nat → Q → Q → Q
  | 0, _, acc => acc
  | rem + 1, p, acc =>
      let j := N - 1 - rem
      let denom := 2 * j + 1
      let term : Q := reduce ⟨p.num, p.den * denom, Nat.mul_pos p.den_pos (by omega)⟩
      atanhSumLoop t2 N rem (reduce (mul p t2)) (reduce (add acc term))

def lnUnitLB (m : Q) (N : Nat) : Q :=
  let numT := m.num - Int.ofNat m.den
  let denT := (m.num + Int.ofNat m.den).toNat
  if hd : 0 < denT then
    let t : Q := reduce ⟨numT, denT, hd⟩
    let t2 : Q := reduce (mul t t)
    reduce (mul (ofNat 2) (atanhSumLoop t2 N N t (ofNat 0)))
  else ofNat 0

def lnUnitUB (m : Q) (N : Nat) : Q :=
  let numT := m.num - Int.ofNat m.den
  let denT := (m.num + Int.ofNat m.den).toNat
  if hd : 0 < denT then
    let t : Q := reduce ⟨numT, denT, hd⟩
    let t2 : Q := reduce (mul t t)
    let base := reduce (mul (ofNat 2) (atanhSumLoop t2 N N t (ofNat 0)))
    let pN := reduce (mul t (powQ t2 N))
    let oneMinusT2 := reduce (sub (ofNat 1) t2)
    let denomQ := reduce (mul (ofNat (2 * N + 1)) oneMinusT2)
    if hpos : 0 < denomQ.num then
      let rem := divPos (reduce (mul (ofNat 2) pN)) denomQ hpos
      reduce (add base rem)
    else base
  else ofNat 0

def rangeReduce (fuel : Nat) (x : Q) (e : Nat) : Nat × Q :=
  match fuel with
  | 0 => (e, x)
  | f + 1 =>
      if x.num < 2 * Int.ofNat x.den then (e, x)
      else rangeReduce f (reduce ⟨x.num, 2 * x.den, Nat.mul_pos (by decide) x.den_pos⟩) (e + 1)

def log2UB (x : Q) (N : Nat := 10) : Q :=
  let (e, m) := rangeReduce 64 x 0
  let ln2LB := lnUnitLB (ofNat 2) N
  let ln2UB := lnUnitUB (ofNat 2) N
  let lnmUB := lnUnitUB m N
  let lnxUB := reduce (add (mul (ofNat e) ln2UB) lnmUB)
  if hpos : 0 < ln2LB.num then divPos lnxUB ln2LB hpos else ofNat 1000

def log2LB (x : Q) (N : Nat := 10) : Q :=
  let (e, m) := rangeReduce 64 x 0
  let ln2LB := lnUnitLB (ofNat 2) N
  let ln2UB := lnUnitUB (ofNat 2) N
  let lnmLB := lnUnitLB m N
  let lnxLB := reduce (add (mul (ofNat e) ln2LB) lnmLB)
  if hpos : 0 < ln2UB.num then divPos lnxLB ln2UB hpos else ofNat 0

end Q

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (fun x => c * x)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyDeltaPow : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul [-1, 1] (polyDeltaPow n)

def polyPhi (p : Nat) : List Int :=
  List.replicate p 1

def polyCyclotomicOp (D : Nat) (primes : List Nat) : List Int :=
  primes.foldl (fun acc p => polyMul acc (polyPhi p)) (polyDeltaPow (D + 1))

def posSum (p : List Int) : Int :=
  p.foldl (fun acc c => if 0 < c then acc + c else acc) 0

def negSum (p : List Int) : Int :=
  p.foldl (fun acc c => if c < 0 then acc - c else acc) 0

end Wave4Spectral

end
