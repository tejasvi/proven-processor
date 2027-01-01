import Chip.ChatBegin
/-! The states that `ChatStarts` allows at the beginning of a chat, as numbers: `loadS (Caught.nothing.env E) s0`, where `E` is the program with each word as the host stores it (`romWord`) and `s0` the parked machine.
input: `A anchor n` and the lines P G I M D of RunChat.  output: for every head of the eleven layers and every row that is not empty the entries that are not 0. -/
open Chip
structure P where
  anchor : ℕ := 0
  n : ℕ := 0
  pc : ℕ := 0
  regs : Array ℕ := #[]
  prog : Std.HashMap ℕ ℕ := {}
  ram : Std.HashMap ℕ ℕ := {}
  drom : Std.HashMap ℕ ℕ := {}
def plain (p : P) : Step32.State where
  reg r := BitVec.ofNat 32 (p.regs.getD r.toNat 0)
  pc := BitVec.ofNat 32 p.pc
  mem a := let i := a.toNat
    let w := if i < 0x8000 then p.ram.getD (i / 4) 0 else if 0x20000 ≤ i ∧ i < 0x40000 then p.drom.getD ((i - 0x20000) / 4) 0 else if 0x40000 ≤ i ∧ i < 0x80000 then p.prog.getD ((i - 0x40000) / 4) 0 else 0
    BitVec.ofNat 8 (w / 256 ^ (i % 4))
def heads : List (ℕ × ℕ × ℕ) :=
  let two : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun l n => (List.range n).flatMap fun j => [(l, j, 0), (l, j, 1)]
  (List.range 6).map (fun j => (1, j, 0)) ++ [(3, 0, 0)] ++ two 5 16 ++ two 7 16 ++ (List.range 3).map (fun j => (9, j, 0)) ++ ((List.range 4).flatMap fun j => [(9, 3 + j, 0), (9, 3 + j, 1)]) ++ two 11 8 ++ two 13 16 ++ two 15 16 ++ two 17 16 ++ two 19 1
partial def read (h : IO.FS.Stream) (p : P) : IO P := do
  let l ← h.getLine
  if l.isEmpty then return p
  let f := l.trimAscii.toString.splitOn " "
  let g := fun i => (f[i]!).toNat!
  match f.head! with
  | "A" => read h { p with anchor := g 1, n := g 2 }
  | "P" => read h { p with pc := g 1 }
  | "G" => read h { p with regs := (f.tail.map String.toNat!).toArray }
  | "I" => read h { p with prog := p.prog.insert (g 1) (g 2) }
  | "M" => read h { p with ram := p.ram.insert (g 1) (g 2) }
  | "D" => read h { p with drom := p.drom.insert (g 1) (g 2) }
  | _ => read h p
def main : IO Unit := do
  let p ← read (← IO.getStdin) {}
  let σ := plain p
  let rom := (Array.range 65536).map fun i => (hostEnv σ).rom i
  let drom := (Array.range 32768).map fun i => (hostEnv σ).drom i
  let ram := (Array.range 8192).map fun i => (hostState σ).ram i
  let E : M.Env := { hostEnv σ with rom := fun i => rom.getD i 0, drom := fun i => drom.getD i 0 }
  let s0 : M.State := { hostState σ with anchor := p.anchor, n := p.n, ram := fun i => ram.getD i 0 }
  let S := loadS (Caught.nothing.env E) s0
  IO.println s!"pc {p.pc} = 0x40000 + 4 (anchor + n): {262144 + 4 * (p.anchor + p.n) == p.pc}"
  for (l, j, x) in heads do
    for r in List.range 128 do
      let e := ((List.range 128).map fun c => (c, S l j x 2 r c)).filter fun (_, v) => v ≠ 0
      if !e.isEmpty then IO.println (s!"S {l} {j} {x} {r} " ++ String.intercalate " " (e.map fun (c, v) => s!"{c}:{v}"))
  IO.println "end"
