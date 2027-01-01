/-
Sha.ProgramTest: the program runs on the plain machine of `Step32`, by evaluation.
-/
import Sha.Program
open Sha Step32
/-- four bytes of a word, the lowest first -/
def byteOf (w : Sha.Word) (k : Nat) : Sha.Byte := w.extractLsb' (8 * k) 8
def loaded (m : List Sha.Byte) : State where
  reg _ := 0
  pc := 0x40000
  mem a := let n := a.toNat
    if n < 64 then (pad m).getD n 0
    else if 0x20000 ≤ n ∧ n < 0x20000 + 288 then byteOf (constants.getD ((n - 0x20000) / 4) 0) (n % 4)
    else if 0x40000 ≤ n ∧ n < 0x40000 + 4 * program.length then byteOf (program.getD ((n - 0x40000) / 4) 0) (n % 4)
    else 0
def messageOf (s : String) : List Sha.Byte := s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat
/-- the number of steps until the program stops, and the registers a0 to a7 there -/
partial def go (n : Nat) (s : State) : Nat × List Sha.Word × Bool :=
  match step s with
  | .next s' => go (n + 1) s'
  | .fault .breakpoint => (n, [s.x 10, s.x 11, s.x 12, s.x 13, s.x 14, s.x 15, s.x 16, s.x 17], true)
  | _ => (n, [], false)
def msgs : List (List Sha.Byte) := [messageOf "", messageOf "abc", messageOf "The quick brown fox jumps over the lazy dog.", (List.range 55).map fun i => BitVec.ofNat 8 (7 * i + 200)]
#eval msgs.map fun m => go 0 (loaded m)
#guard msgs.all fun m => go 0 (loaded m) == (4733, sha256 m, true)
