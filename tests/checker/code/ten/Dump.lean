import Chip.TenAll
open Chip

/-- one stored unit as text: down TAB up TAB gate, the columns moved by `off` -/
def showRow (off : Nat) (es : List (Nat × Nat)) : String := " ".intercalate (es.map fun e => s!"{e.1 + off}:{e.2}")

def dumpPart (l : Nat) (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  let mut i := 0
  for r in ff l do
    h.putStrLn s!"{i}\t{r.out + 2560}:{r.c}\t{showRow 2560 r.up}\t{showRow 2560 r.gate}"
    i := i + 1
  IO.println s!"part {l}: {i} units"

def dumpTables (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for v in List.range 4096 do
    h.putStrLn s!"v\t{v}\t{T0.slot v}\t{T0.old v}\t{T0.level v}"
  for l in List.range 24 do
    for s in List.range 1500 do
      h.putStrLn s!"own\t{l}\t{s}\t{T0.own l s}"

def dumpIval (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  for b in List.range 65536 do
    h.putStrLn s!"{b}\t{ival b}"

#eval show IO Unit from do
  for l in List.range 24 do dumpPart l s!"lean/lean_{l}.txt"
#eval dumpTables "lean/tables.txt"
#eval dumpIval "lean/ival.txt"
#eval show IO Unit from do
  IO.println s!"uopId 0 = {uopId 0}, valId 0 = {valId 0}, uADD {uADD} uSUB {uSUB} uSLL {uSLL} uSLT {uSLT} uSLTU {uSLTU} uXOR {uXOR} uSRL {uSRL} uSRA {uSRA} uOR {uOR} uAND {uAND}"
  IO.println s!"early: {(List.range 5000).filter early}"
