import Chip.HeadsReg
import Chip.HeadsRam
import Chip.Trace
/-! Evaluates every field of `Chip.Holding` (what the main theorem says about the states) on the states of the published model after a position, with the machine state that
an independent emulator has there. -/
open Chip Chip.M
structure P where
  name : String := ""
  anchor : ℕ := 0
  n : ℕ := 0
  regs : Array ℕ := #[]
  ram : Std.HashMap ℕ ℕ := {}
  st : Std.HashMap ℕ ℚ := {}
def key (l j x r c : ℕ) : ℕ := (((l * 32 + j) * 2 + x) * 128 + r) * 128 + c
def colSumQ (S : St) (r i : ℕ) : ℚ := ((List.range rcN).map fun j => if (rc j).1 = i then S r (2 + j) else 0).sum
def check (h : IO.FS.Stream) (p : P) : IO Unit := do
  let S : ℕ → ℕ → ℕ → St := fun l j x r c => if c < 128 then p.st.getD (key l j x r c) 0 else 0
  let s : State := ⟨fun i => BitVec.ofNat 32 (p.regs.getD i 0), fun i => BitVec.ofNat 32 (p.ram.getD i 0), p.anchor, p.n⟩
  let mut rows := 0
  let mut bad := 0
  for pt in List.range 3 do for r in List.range 32 do
    if 1 ≤ r then
      rows := rows + 1
      let S' := S 9 pt 0
      if !(S' r 0 == 16777216 && (List.range 32).all fun i => colSumQ S' r i == 128 * B ((s.reg r).toNat.testBit i = true)) then bad := bad + 1
  let mut mrows := 0
  let mut mbad := 0
  let mut second := 0
  for hd in List.range 32 do for x in List.range 2 do for r in List.range 128 do
    let S' := if hd < 16 then S 13 hd x else S 15 (hd - 16) x
    let w := s.ram (ramIdx hd x r)
    mrows := mrows + 1
    if (List.range 32).any fun i => S' r (34 + i) != 0 then second := second + 1
    if !((S' r 0 == 0 && w == 0) || (S' r 0 == 16777216 && (List.range 32).all fun i => S' r (2 + i) + S' r (34 + i) == 128 * B (w.toNat.testBit i = true))) then mbad := mbad + 1
  let a := s.anchor < 65536 && (List.range 140).all fun c => S 1 0 0 0 c == bitRow 16 s.anchor c
  let c := s.n ≤ 63 && (List.range 140).all fun c => S 1 1 0 0 c == if c = 2 then 128 * (1 / 2) ^ s.n else 0
  h.putStrLn s!"{p.name}: anchor {p.anchor} n {p.n}; register rows {rows}, wrong {bad}; memory words {mrows} ({second} in the second block), wrong {mbad}; program counter row right: {a}; counter row right: {c}"
partial def loop (inp out : IO.FS.Stream) (p : P) : IO Unit := do
  let l ← inp.getLine
  if l.isEmpty then return
  let f := l.trimAscii.toString.splitOn " "
  match f.head! with
  | "P" => loop inp out { name := f[1]!, anchor := f[2]!.toNat!, n := f[3]!.toNat! }
  | "G" => loop inp out { p with regs := (f.tail.map String.toNat!).toArray }
  | "M" => loop inp out { p with ram := p.ram.insert f[1]!.toNat! f[2]!.toNat! }
  | "Z" =>
    let v := (f.tail.take 6).map String.toNat!
    let e := f[7]!.toInt!
    let q : ℚ := if e ≥ 0 then (v[5]! : ℚ) * 2 ^ e.toNat else (v[5]! : ℚ) / 2 ^ (-e).toNat
    loop inp out { p with st := p.st.insert (key v[0]! v[1]! v[2]! v[3]! v[4]!) q }
  | "E" => check out p; loop inp out {}
  | _ => loop inp out p
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout) {}
