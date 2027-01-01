import Sha.Spec
/-! `Sha.sha256` of Spec.lean, evaluated on messages from a file, against the digests of another implementation. -/
open Sha
def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def parseHex (s : String) : List Byte := if s == "-" then [] else Id.run do
  let cs := s.toList.toArray
  let mut r : Array Byte := #[]
  for i in List.range (cs.size / 2) do r := r.push (BitVec.ofNat 8 (16 * hexVal cs[2 * i]! + hexVal cs[2 * i + 1]!))
  return r.toList
def hex8 (w : Word) : String := String.join ((List.range 8).map fun i => String.singleton (Nat.digitChar (w.toNat / 16 ^ (7 - i) % 16)))
partial def go (h : IO.FS.Stream) (n bad longest : Nat) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then IO.println s!"messages {n}, digests different from the other implementation {bad}, longest {longest} bytes"; return
  let f := l.trimAscii.toString.splitOn " "
  let m := parseHex f[0]!
  let d := String.join ((sha256 m).map hex8)
  go h (n + 1) (if d == f[1]! then bad else bad + 1) (max longest m.length)
def main : IO Unit := do go (← IO.getStdin) 0 0 0
