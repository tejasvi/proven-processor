/-
Chip.FloatChk: the finite check of the stored rows of the attention parts.  With the ranges of the columns it says that every row is exact in 32 bits and short, and which columns the output rows write;
the kernel runs it in the modules `Check.A1` to `Check.A21`.
-/
import Chip.Ranges
import Chip.Net

namespace Chip

/-! ### one row -/

/-- All products are multiples of `2 ^ (j - 186)` and add up to less than 2^24 of it, whatever their signs. -/
def rowE (rg : ℕ → Rng) (j : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  let b := rowB rg (2 ^ j) es
  b.1 && decide (b.2.2.2 ≤ 2 ^ (j + 24)) && es.all readsE

/-- … and the value has at most 8 significant bits -/
def rowK (rg : ℕ → Rng) (j : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  rowE rg j es && decide (max |(rowB rg (2 ^ j) es).2.1| |(rowB rg (2 ^ j) es).2.2.1| ≤ 2 ^ (j + 8)) && Nat.ble 66 j && Nat.ble j 286

/-! ### all rows of a part -/

/-- the steps that occur: 128, 2^24, 1, 2, … -/
def stepsA : List ℕ := [193, 210, 186, 187]

/-- The check of a stored row of a head.  Rows of query, key, value, output gate and write gate are exact and short; a decay row may be exact only (its value is 0, 110 or 238).  An output row has one
number, 128, in a column whose number stays between 0 and 1. -/
def rowA (l : ℕ) (r : RRow) : Bool :=
  bif Nat.blt r.tag 10 then stepsA.any (fun j => rowK (rgC l) j r.es) || (Nat.blt 5 r.tag && Nat.blt r.tag 8 && rowE (rgC l) 187 r.es)
  else match r.es with
    | [(s, b)] => (ival b == 2 ^ 140) && Nat.ble 62 s && Nat.blt s 1408 && Nat.ble 2 r.i && Nat.blt r.i 128
    | _ => false

/-- the places of the rows of query and key are different ones, all below 128 -/
def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !(l.any fun b => Nat.beq a b) && nodupB l
def placesB (h : List RRow) : Bool := [0, 1].all fun t => nodupB ((kind t h).map (·.i)) && ((kind t h).map (·.i)).all fun i => Nat.blt i 128

def partA (l : ℕ) : Bool := (hd l).all fun h => h.all (rowA l) && placesB h

/-! ### the output rows -/

/-- the four halving counters: key heads 1, 2, 3 of the first part, and the one head of the third -/
def cntHead (l j : ℕ) : Bool := (Nat.beq l 1 && Nat.ble 1 j && Nat.ble j 3) || Nat.beq l 3
/-- the column that a counter writes -/
def cntSlot (l j : ℕ) : ℕ := T0.slot (bif Nat.beq l 3 then 440 else 301 + j)

/-- An output row holds the one number 128.  It writes a column whose number stays between 0 and 1 and was not negative before; or it is the row of a counter, whose column was empty. -/
def outB (l j w : ℕ) (r : RRow) : Bool :=
  match r.es with
  | [(s, b)] => (ival b == 2 ^ 140) && Nat.ble 62 s && Nat.blt s 1408 && Nat.ble 2 r.i && Nat.blt r.i 128 &&
      (bif cntHead l j then Nat.beq w 0 && Nat.beq r.i 2 && Nat.beq s (cntSlot l j) && Nat.blt KM (rgC (l + 1) s).k && decide ((rgC l s).lo = 0) && decide ((rgC l s).hi = 0) && Nat.beq (rgC l s).k 0
       else Nat.ble (rgC (l + 1) s).k KM && decide ((rgC (l + 1) s).hi ≤ 2 ^ (rgC (l + 1) s).k) && Nat.ble (rgC l s).k KM && decide (0 ≤ (rgC l s).lo))
  | _ => false
def headsB (l : ℕ) : ℕ → List (List RRow) → Bool
  | _, [] => true
  | j, h :: hs => ([0, 1].all fun w => (kind (10 + w) h).all (outB l j w)) && headsB l (j + 1) hs
/-- the number of products of a column -/
def outLen (hs : List (List RRow)) : ℕ := (hs.map fun h => ([0, 1].map fun w => ((kind (10 + w) h).map fun r => r.es.length).sum).sum).sum
def outsB (l : ℕ) : Bool := headsB l 0 (hd l) && Nat.ble (outLen (hd l)) 65536 && decide (cntSlot 1 1 ≠ cntSlot 1 2) && decide (cntSlot 1 1 ≠ cntSlot 1 3) && decide (cntSlot 1 2 ≠ cntSlot 1 3)

end Chip
