/-
Prints the stored numbers that the theorems are about, as Lean holds them (`ff l` and `hd l`), into log/data_units.txt and log/data_heads.txt, for tools/compare_data.py.
In the built tree: lake env lean tools/PrintData.lean
-/
import Chip.Net
open Chip

/-- entries of a row as `column:pattern`; the column counts the 1,408 columns of the processor, the pattern is the 16-bit number of the file -/
def entries (es : List (ℕ × ℕ)) : String := " ".intercalate (es.map fun e => s!"{e.1}:{e.2}")

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "log/data_units.txt" .write
  for l in List.range 24 do
    let mut i := 0
    for r in ff l do
      h.putStrLn s!"{l}\t{i}\t{r.out}:{r.c}\t{entries r.up}\t{entries r.gate}"
      i := i + 1
    if i > 0 then IO.println s!"part {l}: {i} units"

#eval show IO Unit from do
  let h ← IO.FS.Handle.mk "log/data_heads.txt" .write
  for l in List.range 24 do
    let mut j := 0
    for rows in hd l do
      for r in rows do
        h.putStrLn s!"{l}\t{j}\t{r.tag}\t{r.i}\t{",".intercalate (r.taps.map toString)}\t{entries r.es}"
      j := j + 1
    if j > 0 then IO.println s!"part {l}: {j} key heads"
