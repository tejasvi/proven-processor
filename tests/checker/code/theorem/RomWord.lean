import Chip.Same
/-! `Chip.romWord` and the plain decoder, evaluated, against the words that the author's own host code stores. -/
open Chip
partial def go (h : IO.FS.Stream) (n own bad ownbad : ℕ) (kinds : Std.HashMap ℕ ℕ) (first : List String) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then
    IO.println s!"words {n}; left out by `Own`: {own}, of them stored differently by the host {ownbad}; all others: {n - own}, different {bad} {first}"
    IO.println s!"operation numbers that occurred outside `Own`: {(kinds.toList.map (·.1)).mergeSort} ({kinds.size})"
    return
  let f := l.trimAscii.toString.splitOn " "
  let w := BitVec.ofNat 32 f[0]!.toNat!
  let i := f[1]!.toNat!
  let e := f[2]!.toNat!
  let r := (romWord (codeAddr i) (Step32.decode w)).toNat
  if Own w then go h (n + 1) (own + 1) bad (if r = e then ownbad else ownbad + 1) kinds first
  else go h (n + 1) own (if r = e then bad else bad + 1) ownbad (kinds.insert (e % 128) 1) (if r = e || first.length > 5 then first else first ++ [s!"{f} -> {r}"])
def main : IO Unit := do go (← IO.getStdin) 0 0 0 0 {} []
