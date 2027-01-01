import Chip.Net
open Chip
#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "heads_lean.txt" .write
  for l in List.range 24 do
    let mut j := 0
    for rows in hd l do
      for r in rows do
        h.putStrLn s!"{l} {j} {r.tag} {r.i} {",".intercalate (r.taps.map toString)} {" ".intercalate (r.es.map fun e => s!"{e.1}:{e.2}")}"
      j := j + 1
    IO.println s!"part {l}: {j} key heads"
