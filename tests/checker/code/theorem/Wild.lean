import Chip.MachineM
/-! `Chip.M.stepM` on machines whose memories are repeated tables; prints the tokens, and at the end registers, counter and the whole data memory. -/
open Chip.M
def sizes : List ℕ := [32768, 32768, 32768, 4, 65536, 65536, 512, 8, 16, 16, 128, 256, 1, 1, 1, 1, 1, 1, 1, 1]
def firsts : Array ℕ := (sizes.foldl (fun (a, n) s => (a.push n, n + s)) ((#[] : Array ℕ), 0)).1
def num (t : Tok) : ℕ := firsts[t.fam]! + t.pay
structure P where
  name : String := ""
  anchor : ℕ := 0
  n : ℕ := 0
  limit : ℕ := 0
  regs : Array ℕ := #[]
  rom : Array ℕ := #[]
  ram : Array ℕ := #[]
  drom : Array ℕ := #[]
def tab (a : Array ℕ) : ℕ → Word := fun i => BitVec.ofNat 32 (a.getD (i % a.size) 0)
partial def go (E : Env) (s : State) (limit count : ℕ) (out : Array String) : Array String × State × String :=
  if count ≥ limit then (out, s, "limit") else
  match stepM E s with
  | none => (out, s, "none")
  | some r =>
    let out := r.toks.foldl (fun o t => o.push (toString (num t))) out
    match r.next with
    | none => (out, s, "stopped")
    | some t => go E t limit (count + r.toks.length) out
partial def loop (inp out : IO.FS.Stream) (p : P) : IO Unit := do
  let l ← inp.getLine
  if l.isEmpty then return
  let f := l.trimAscii.toString.splitOn " "
  match f.head! with
  | "P" => loop inp out { name := f[1]!, anchor := f[2]!.toNat!, n := f[3]!.toNat!, limit := f[4]!.toNat! }
  | "G" => loop inp out { p with regs := (f.tail.map String.toNat!).toArray }
  | "T" =>
    let v := ((f.drop 2).map String.toNat!).toArray
    loop inp out (match f[1]! with | "rom" => { p with rom := v } | "ram" => { p with ram := v } | _ => { p with drom := v })
  | "E" =>
    let (o, s, why) := go ⟨tab p.rom, tab p.drom, fun _ => 0#32⟩ ⟨fun i => BitVec.ofNat 32 (p.regs.getD i 0), tab p.ram, p.anchor, p.n⟩ p.limit 0 #[]
    out.putStrLn s!"T {p.name} {why} {" ".intercalate o.toList}"
    out.putStrLn s!"S {p.name} {s.anchor} {s.n} {" ".intercalate ((List.range 32).map fun r => toString (s.get r).toNat)} {" ".intercalate ((List.range 8192).map fun i => toString (s.ram i).toNat)}"
    loop inp out {}
  | _ => loop inp out p
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout) {}
