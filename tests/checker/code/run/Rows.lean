import Chip.Trace
import Chip.Circuit
/-! `Chip.feat` as Lean evaluates it against the embedding rows of the weight file, all 1,408 machine columns. -/
open Chip
partial def go (h : IO.FS.Stream) (n bad : ℕ) (first : List String) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then IO.println s!"tokens {n}, numbers {n * 1408}, different {bad} {first}"; return
  let f := l.trimAscii.toString.splitOn " "
  let t : M.Tok := ⟨f[0]!.toNat!, f[1]!.toNat!⟩
  let m : Std.HashMap ℕ ℤ := (f.drop 2).foldl (fun m e => match e.splitOn ":" with | [a, b] => m.insert a.toNat! b.toInt! | _ => m) {}
  let b := (List.range 1408).filter fun s =>
    let want : ℚ := if s < 62 then 2 ^ 40 else let v := T0.own 1 s; if v = 4095 then 0 else feat t v
    ((m.getD s 0 : ℤ) : ℚ) != want
  go h (n + 1) (bad + b.length) (if b.isEmpty || first.length > 3 then first else first ++ [s!"token {t.fam} {t.pay} columns {b.take 5}"])
def main : IO Unit := do go (← IO.getStdin) 0 0 []
