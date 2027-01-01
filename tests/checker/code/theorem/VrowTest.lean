import Chip.Next
/-! `Chip.vrow` and `Chip.rowCol`, evaluated, against the raw patterns of the vocabulary rows in the weight file (all 1,408 machine columns). -/
open Chip
partial def go (h : IO.FS.Stream) (n bad : ℕ) (first : List String) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then IO.println s!"rows {n}, patterns {n * 1408}, different {bad} {first}"; return
  let f := l.trimAscii.toString.splitOn " "
  let r := f[0]!.toNat!
  let t := f[1]!.toNat!
  let m : Std.HashMap ℕ ℕ := (f.drop 2).foldl (fun m e => match e.splitOn ":" with | [a, b] => m.insert a.toNat! b.toNat! | _ => m) {}
  let txt : ℕ → ℕ := fun q => if q = r then t else 0
  let b := (List.range 1408).filter fun s => m.getD s 0 != vrow txt r s || (s % 97 = 0 && rowCol txt r s != val16 (m.getD s 0))
  go h (n + 1) (bad + b.length) (if b.isEmpty || first.length > 3 then first else first ++ [s!"row {r} columns {b.take 5}"])
def main : IO Unit := do go (← IO.getStdin) 0 0 []
