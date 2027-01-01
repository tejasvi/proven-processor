/-
Chip.Net: the eleven layers of the machine in exact arithmetic, on the stored numbers alone.

A layer has two parts: an attention part (odd number) and a feed-forward part (even number).  Exact arithmetic means: the norm in front of a part divides
by 2^37, SiLU is `max y 0`, a chosen key row is overwritten when the write gate is positive, the state keeps its value, half of it or nothing, and the read of
a state is divided by an eighth of the constant that stands in its first column.  Every sum and product is exact.  Nothing here speaks of named values.
-/
import Chip.Table
import Chip.HeadData
import Chip.Data.HAll
import Chip.Circuit

open scoped BigOperators

namespace Chip

/-- the stored rows of the key heads of attention part `l`: part 1 is the one of the first layer, part 21 the one of the eleventh -/
def hd : ℕ → List (List RRow)
  | 1 => Data.hlits1.map unpackRows
  | 3 => Data.hlits3.map unpackRows
  | 5 => Data.hlits5.map unpackRows
  | 7 => Data.hlits7.map unpackRows
  | 9 => Data.hlits9.map unpackRows
  | 11 => Data.hlits11.map unpackRows
  | 13 => Data.hlits13.map unpackRows
  | 15 => Data.hlits15.map unpackRows
  | 17 => Data.hlits17.map unpackRows
  | 19 => Data.hlits19.map unpackRows
  | _ => []

/-- the rows of one matrix of a key head: 0 query, 1 key, `2 + w` value, `4 + w` output gate, `6 + w` decay, `8 + w` write gate, `10 + w` output, for its two
value heads `w = 0, 1` -/
def kind (t : ℕ) (h : List RRow) : List RRow := h.filter fun r => Nat.beq r.tag t

/-- a row times the normalised stream, then the convolution over the last four positions; `x m` is the stream at position `m` before the part -/
def chan (x : ℕ → Col) (n : ℕ) (r : RRow) : ℚ :=
  val16 (r.taps.getD 0 0) * rdot (x n) r.es + val16 (r.taps.getD 1 0) * rdot (x (n - 1)) r.es + val16 (r.taps.getD 2 0) * rdot (x (n - 2)) r.es +
    val16 (r.taps.getD 3 0) * rdot (x (n - 3)) r.es

/-- the places whose channel is positive -/
def onR (x : ℕ → Col) (n : ℕ) (rs : List RRow) : List ℕ := (rs.filter fun r => decide (0 < chan x n r)).map (·.i)

/-- the written row of the state -/
def newR (x : ℕ → Col) (n : ℕ) (rs : List RRow) (c : ℕ) : ℚ :=
  match rs.find? fun r => Nat.beq r.i c with
  | none => 0
  | some r => max (chan x n r) 0

/-- the row at place `c` times the normalised stream; 0 if nothing is stored there -/
def formR (x : Col) (rs : List RRow) (c : ℕ) : ℚ :=
  match rs.find? fun r => Nat.beq r.i c with
  | none => 0
  | some r => rdot x r.es

/-- the state of value head `w` after position `n` -/
def stepR (x : ℕ → Col) (n : ℕ) (h : List RRow) (w : ℕ) (S : St) : St := fun r c =>
  if r ∈ onR x n (kind 1 h) ∧ 0 < formR (x n) (kind (8 + w) h) 0 then newR x n (kind (2 + w) h) c else fade (formR (x n) (kind (6 + w) h) 0) * S r c

/-- what value head `w` adds to column `s` -/
def addR (x : ℕ → Col) (n : ℕ) (h : List RRow) (w : ℕ) (S : St) (s : ℕ) : ℚ :=
  ((kind (10 + w) h).map fun r => (r.es.map fun e => if e.1 = s then
    val16 e.2 * (max (formR (x n) (kind (4 + w) h) r.i) 0 * readCol S (onR x n (kind 0 h)) r.i) else 0).sum).sum

/-- what the key heads `hs` add to column `s`; `S j w` is the state of value head `w` of key head `j` -/
def attR (x : ℕ → Col) (n : ℕ) (hs : List (List RRow)) (S : ℕ → ℕ → St) (s : ℕ) : ℚ :=
  (numbered (fun j h => addR x n h 0 (S j 0) s + addR x n h 1 (S j 1) s) 0 hs).sum

/-- the columns that the output rows of the key heads `hs` write -/
def writes (hs : List (List RRow)) (s : ℕ) : Prop := ∃ h ∈ hs, ∃ w, w < 2 ∧ ∃ r ∈ kind (10 + w) h, ∃ e ∈ r.es, e.1 = s

/-- no token at this position: the convolutions see zeros -/
def Silent (x : ℕ → ℕ → Col) (n : ℕ) : Prop := ∀ l s, x n l s = 0

/-- A token at a position whose attention states are not followed: only this is used of the attention parts, that they change no column that none of their
output rows writes. -/
structure Early (row : Col) (x : ℕ → Col) : Prop where
  emb : ∀ s, x 1 s = row s
  ff : ∀ l, 1 ≤ l → l < 23 → l % 2 = 0 → ∀ s, x (l + 1) s = x l s + rawMlp (ff l) (x l) s
  att : ∀ l, l < 23 → l % 2 = 1 → ∀ s, ¬writes (hd l) s → x (l + 1) s = x l s

/-- One position of a run of the eleven layers in exact arithmetic.  `row`: the machine columns of the vocabulary row of the token at position `n`; `x n l`: the
stream at position `n` before part `l`; `S l j w n`: the state of value head `w` of key head `j` of attention part `l` after position `n`. -/
structure At (row : Col) (x : ℕ → ℕ → Col) (S : States) (n : ℕ) : Prop where
  emb : ∀ s, x n 1 s = row s
  ff : ∀ l, 1 ≤ l → l < 23 → l % 2 = 0 → ∀ s, x n (l + 1) s = x n l s + rawMlp (ff l) (x n l) s
  att : ∀ l, l < 23 → l % 2 = 1 → ∀ s, x n (l + 1) s = x n l s + attR (fun m => x m l) n (hd l) (fun j w => S l j w n) s
  state : ∀ l j h, (hd l)[j]? = some h → ∀ w, w < 2 → kind (10 + w) h ≠ [] → S l j w n = stepR (fun m => x m l) n h w (S l j w (n - 1))

/-- A run of the eleven layers in exact arithmetic up to position `N`, followed from position 3 on, with any states after position 2.  The three positions before,
which the convolutions still see, hold any tokens or none. -/
structure NetTo (N : ℕ) (row : ℕ → Col) (x : ℕ → ℕ → Col) (S : States) : Prop where
  before : ∀ n, n < 3 → Silent x n ∨ Early (row n) (x n)
  at' : ∀ n, 3 ≤ n → n ≤ N → At (row n) x S n

/-- a run without a last position -/
structure Net (row : ℕ → Col) (x : ℕ → ℕ → Col) (S : States) : Prop where
  before : ∀ n, n < 3 → Silent x n ∨ Early (row n) (x n)
  at' : ∀ n, 3 ≤ n → At (row n) x S n

end Chip
