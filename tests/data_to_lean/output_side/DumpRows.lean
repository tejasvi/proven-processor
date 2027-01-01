/-
DumpRows FILE LO HI OUT: writes rows LO to HI - 1 of `Chip.vrow` in the byte order of the model file, 1,408 numbers of 16 bits a row, low byte first.
FILE holds the first 16 bytes of each text token.  Every number is computed by the definition itself.
-/
import Chip.Rows
open Chip

def txtOf (b : ByteArray) (q : ℕ) : ℕ := (List.range 16).foldr (fun k acc => (b.get! (16 * q + k)).toNat + 256 * acc) 0

def main (args : List String) : IO Unit := do
  match args with
  | [f, lo, hi, out] =>
    let b ← IO.FS.readBinFile f
    unless b.size == 248320 * 16 do throw (IO.userError "wrong size of the text table")
    let txt := txtOf b
    let h ← IO.FS.Handle.mk out .write
    for r in [lo.toNat!:hi.toNat!] do
      let mut a := ByteArray.emptyWithCapacity 2816
      for c in [0:1408] do
        let p := vrow txt r c
        a := (a.push (UInt8.ofNat (p % 256))).push (UInt8.ofNat (p / 256))
      h.write a
    h.flush
  | _ => throw (IO.userError "usage: DumpRows FILE LO HI OUT")
