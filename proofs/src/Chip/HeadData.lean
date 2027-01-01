/-
Chip.HeadData: how the stored rows of the attention heads are packed, and the check that they are the rows of named heads.  A row is a run of
16-bit words, lowest first: matrix, place, four weights of the convolution (0 where there is none), number of entries, then (column, pattern).
-/
import Chip.Heads
import Chip.Decode

namespace Chip

/-- `n` stored rows -/
def rowsOf : ℕ → ℕ → List RRow
  | 0, _ => []
  | n + 1, x =>
    let k := x / 2 ^ 96 % 65536
    ⟨x % 65536, x / 65536 % 65536, [x / 2 ^ 32 % 65536, x / 2 ^ 48 % 65536, x / 2 ^ 64 % 65536, x / 2 ^ 80 % 65536], pairs k (x / 2 ^ 112)⟩ ::
      rowsOf n (x / 2 ^ (112 + 32 * k))

/-- the stored rows of a list of literals -/
def unpackRows : List (ℕ × ℕ) → List RRow
  | [] => []
  | (n, x) :: l => rowsOf n x ++ unpackRows l

/-- the stored weights of the convolution are the integers `t`; without a convolution they are 0 -/
def chkTaps : List ℤ → List ℕ → Bool
  | [], bs => bs.all fun b => Nat.beq b 0
  | t :: ts, b :: bs => ival b == t * 2 ^ 133 && match ts with
    | [] => bs.isEmpty
    | _ => chkTaps ts bs
  | _ :: _, [] => false

/-- the entries of an output row: one number, in the column of the value -/
def chkOut (slot : ℕ → ℕ) : Form → List (ℕ × ℕ) → Bool
  | [(v, w)], [(s, b)] => Nat.beq (slot v) s && Nat.ble 62 s && ival b == w * 2 ^ 133
  | _, _ => false

/-- the stored row `r` is the named row `n` -/
def chkRow (own slot : ℕ → ℕ) (n : NRow) (r : RRow) : Bool :=
  Nat.beq n.tag r.tag && Nat.beq n.i r.i && chkTaps n.taps r.taps &&
    bif Nat.blt n.tag 10 then same (conv own r.es) (smul (2 ^ 170) n.f) else chkOut slot n.f r.es

/-- the stored rows are the named rows, in the same order -/
def chkRows (own slot : ℕ → ℕ) : List NRow → List RRow → Bool
  | [], [] => true
  | n :: ns, r :: rs => chkRow own slot n r && chkRows own slot ns rs
  | _, _ => false

/-- the stored key heads of a part are the named ones, in the same order -/
def chkHeads (own slot : ℕ → ℕ) : List HD → List (List (ℕ × ℕ)) → Bool
  | [], [] => true
  | h :: hs, l :: ls => chkRows own slot (hdRows h) (unpackRows l) && chkHeads own slot hs ls
  | _, _ => false

end Chip
