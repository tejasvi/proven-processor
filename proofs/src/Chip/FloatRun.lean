/-
Chip.FloatRun: the eleven layers of the machine as they run.  Every number is a 16-bit or a 32-bit number, and every operation follows the rules of the machine's arithmetic (`Arith`,
`RowRule`, `NormRule`, `StateRule`, `ReadRule`).  The steps are those of the published code of the layers, one token at a time, with the states kept between the tokens.
-/
import Chip.FloatHead
import Chip.FloatFF
import Chip.Net

open scoped BigOperators

namespace Chip

/-! ### an attention part -/

/-- the number that a matrix gives at place `i`; where no number of its row is stored, all weights are 0, and so is the result -/
def AtRow (rs : List RRow) (i : ℕ) (P : RRow → ℚ → Prop) (v : ℚ) : Prop :=
  match rs.find? fun r => Nat.beq r.i i with
  | none => v = 0
  | some r => P r v

/-- a stored row times the normed stream: the rounded sum of the products -/
def Lin (A : Arith) (nx : Col) (r : RRow) (v : ℚ) : Prop := RowRule A (termsOf nx r.es) v

/-- one channel of query, key or value: the numbers of its row at this position and at the three before it (`c k r`: `k` positions back), with the four weights of the convolution;
then the activation -/
def Chan (A : Arith) (c : ℕ → RRow → ℚ) (r : RRow) (v : ℚ) : Prop :=
  ∃ w, RowRule A [val16 (r.taps.getD 0 0) * c 0 r, val16 (r.taps.getD 1 0) * c 1 r, val16 (r.taps.getD 2 0) * c 2 r, val16 (r.taps.getD 3 0) * c 3 r] w ∧ v = A.silu16 w

/-- One key head with its value heads at one position.  `T w`, `T' w`: the state of value head `w` before and behind; `f w i`: what the head hands to the output rows, that is what was read
from the state, normed, times the activation of the output gate. -/
structure HeadRun (A : Arith) (nx : Col) (c : ℕ → RRow → ℚ) (h : List RRow) (T T' : ℕ → St) (f : ℕ → ℕ → ℚ) : Prop where
  now : ∀ t, t < 4 → ∀ r ∈ kind t h, Lin A nx r (c 0 r)
  run : ∃ Q K : ℕ → ℚ, (∀ i, i < 128 → AtRow (kind 0 h) i (Chan A c) (Q i)) ∧ (∀ i, i < 128 → AtRow (kind 1 h) i (Chan A c) (K i)) ∧
    ∀ w, w < 2 → kind (10 + w) h ≠ [] → ∃ (V z o y : ℕ → ℚ) (a b : ℚ),
      (∀ i, i < 128 → AtRow (kind (2 + w) h) i (Chan A c) (V i)) ∧ (∀ i, i < 128 → AtRow (kind (4 + w) h) i (Lin A nx) (z i)) ∧
      AtRow (kind (6 + w) h) 0 (Lin A nx) a ∧ AtRow (kind (8 + w) h) 0 (Lin A nx) b ∧
      StateRule K V a b (T w) (T' w) ∧ ReadRule A Q (T' w) o ∧ NormRule A 128 o y ∧ ∀ i, i < 128 → RowRule A [y i * A.silu (z i)] (f w i)

/-- the products of the output row of column `s` with what the key heads `hs` hand over -/
def outTerms (f : ℕ → ℕ → ℕ → ℚ) (s : ℕ) (hs : List (List RRow)) : List ℚ :=
  (numbered (fun j h => [0, 1].flatMap fun w => (kind (10 + w) h).flatMap fun r => r.es.map fun e => if e.1 = s then val16 e.2 * f j w r.i else 0) 0 hs).flatten

/-- An attention part in the machine's arithmetic: norm, key heads, output rows, and the rounded sum with the stream.  `c k j r`: the number that row `r` of key head `j` gave `k` positions
back; `T j w`, `T' j w`: the states before and behind. -/
def AttRun (A : Arith) (hs : List (List RRow)) (x y : Col) (c : ℕ → ℕ → RRow → ℚ) (T T' : ℕ → ℕ → St) : Prop :=
  ∃ (nx : Col) (f : ℕ → ℕ → ℕ → ℚ) (d : Col), StreamNorm A x nx ∧ (∀ j h, hs[j]? = some h → HeadRun A nx (fun k => c k j) h (T j) (T' j) (f j)) ∧
    (∀ s, s < 1408 → RowRule A (outTerms f s hs) (d s)) ∧ ∀ s, s < 1408 → RowRule A [x s, d s] (y s)

/-! ### one position -/

/-- what the convolutions keep: the number of each row of query, key and value by position, part, key head and row -/
abbrev Cache := ℕ → ℕ → ℕ → RRow → ℚ

/-- One position of a run of the eleven layers in the machine's arithmetic.  `row`: the machine columns of the vocabulary row of the token at position `n`; `x n l`: the stream before
part `l`; `T l j w n`: the state of value head `w` of key head `j` of attention part `l` after position `n`. -/
structure FAt (A : Arith) (row : Col) (x : ℕ → ℕ → Col) (c : Cache) (T : States) (n : ℕ) : Prop where
  emb : ∀ s, s < 1408 → x n 1 s = row s
  ff : ∀ l, 1 ≤ l → l < 23 → l % 2 = 0 → FFRun A (ff l) (x n l) (x n (l + 1))
  att : ∀ l, l < 23 → l % 2 = 1 → AttRun A (hd l) (x n l) (x n (l + 1)) (fun k => c (n - k) l) (fun j w => T l j w (n - 1)) (fun j w => T l j w n)

end Chip
