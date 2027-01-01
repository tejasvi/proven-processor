/-
Chip.ChatSame: two positions whose tables hold the same have the same values, whatever their tokens are, except for the marks of the tokens themselves and a few values that only the first layers use.  So what is known at a start
token holds at a token of the text, at a printed character and at the end mark of a run.
-/
import Chip.Site
import Chip.NetTrace

open scoped BigOperators

namespace Chip

/-- The values in which two such positions may differ: marks and payloads of the tokens (a value piece, a printed byte, the end mark, the start token; the token's own code, the marks of a text token and its bytes), the raw numbers of
two counters, the run flag, the flag of an open tool call, the mark, the count and the thermometer of caught text, the word that a store would write, and the mark "the machine writes the next token". -/
def apart (v : ℕ) : Bool :=
  Nat.beq v 1 || (Nat.ble 1743 v && Nat.blt v 1775) || Nat.beq v 7 || Nat.beq v 18 || Nat.beq v 19 || (Nat.ble 100 v && Nat.blt v 109) || (Nat.ble 132 v && Nat.blt v 286) || Nat.beq v 303 || Nat.beq v 304 || (Nat.ble 437 v && Nat.blt v 521) || Nat.beq v 2917

/-- the marks "more than `m` tokens" of the two counters of a record -/
def placeMark (v : ℕ) : Bool := Nat.ble 368 v && Nat.blt v 437

/-- a form that part `l` may read: its values are made before, and both positions share them -/
def knownF (l : ℕ) (f : Form) : Bool := f.all fun p => !apart p.1 && Nat.blt p.1 2954 && Nat.ble (T0.level p.1) l
def knownN (l : ℕ) (n : Node) : Bool := apart n.d || placeMark n.d || n.us.all fun u => knownF l u.a && knownF l u.b
/-- a channel of a query looks at the present token only -/
def nowC (c : Ch) : Bool := (c.t.getD 0 0 == 1) && (c.t.getD 1 0 == 0) && (c.t.getD 2 0 == 0) && (c.t.getD 3 0 == 0)
def knownH (l : ℕ) (h : HD) : Bool := (h.q.all fun c => nowC c && knownF l c.f) && h.vh.all fun v => v.z.all fun p => knownF l p.2

/-- the values that part `l` makes, as the bits of one number -/
def madeMask (ds : List Node) : ℕ := ds.foldl (fun a n => a ||| 1 <<< n.d) 0

/-- where a value comes from: a token, an attention part, or a feed-forward part -/
def sourceOk (v : ℕ) : Bool :=
  let L := T0.level v
  apart v || placeMark v || (Nat.ble L 1 && Nat.blt v 286) || (Nat.beq L 2 && Nat.ble 286 v && Nat.blt v 303) || (Nat.beq L 6 && Nat.ble 2918 v && Nat.blt v 2922) || (Nat.beq L 8 && Nat.ble 562 v && Nat.blt v 566) ||
    (Nat.beq L 10 && Nat.ble 761 v && Nat.blt v 889) || (Nat.beq L 12 && Nat.ble 1087 v && Nat.blt v 1151) || (Nat.beq L 14 && Nat.ble 2922 v && Nat.blt v 2954) || (Nat.beq L 16 && Nat.ble 2689 v && Nat.blt v 2721) ||
    (Nat.beq L 18 && Nat.ble 2721 v && Nat.blt v 2725) || (Nat.beq L 20 && Nat.ble 2757 v && Nat.blt v 2789)

end Chip
