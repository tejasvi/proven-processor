import Chip.Trace
/-! Evaluates every field of `Chip.Loaded` on states from a text file, number by number, with the definitions of Chip.Trace themselves. -/
open Chip Chip.M

structure P where
  name : String := ""
  anchor : ℕ := 0
  n : ℕ := 0
  regs : Array ℕ := #[]
  rom : Std.HashMap ℕ ℕ := {}
  ram : Std.HashMap ℕ ℕ := {}
  drom : Std.HashMap ℕ ℕ := {}
  text : Std.HashMap ℕ ℕ := {}
  st : Std.HashMap ℕ ℚ := {}

def key (l j x r c : ℕ) : ℕ := (((l * 32 + j) * 2 + x) * 128 + r) * 128 + c
def look (m : Std.HashMap ℕ ℕ) : ℕ → Word := fun i => BitVec.ofNat 32 (m.getD i 0)

/-- the row holds the numbers `f`; all 128 columns, and the formula gives 0 behind them -/
def rowIs (p : P) (l j x r : ℕ) (f : ℕ → ℚ) : Bool :=
  (List.range 128).all fun c => p.st.getD (key l j x r c) 0 == f c
def tailZero (f : ℕ → ℚ) : Bool := (List.range 40).all fun c => f (128 + c) == 0

structure R where
  rows : ℕ := 0
  bad : ℕ := 0
  first : List String := []

def R.add (r : R) (ok : Bool) (s : Unit → String) : R :=
  if ok then { r with rows := r.rows + 1 } else ⟨r.rows + 1, r.bad + 1, if r.bad < 4 then r.first ++ [s ()] else r.first⟩

def pr (h : IO.FS.Stream) (n : String) (r : R) : IO Unit :=
  h.putStrLn s!"   {n}: rows {r.rows}, not as Loaded says {r.bad} {r.first}"

def check (h : IO.FS.Stream) (p : P) : IO Unit := do
  let E : Env := ⟨look p.rom, look p.drom, look p.text⟩
  let s : State := ⟨fun i => BitVec.ofNat 32 (p.regs.getD i 0), look p.ram, p.anchor, p.n⟩
  h.putStrLn s!"{p.name}: anchor {s.anchor}, n {s.n}, non-zero state numbers {p.st.size}"
  let row := fun l j x r => (List.range 128).filterMap fun c => let v := p.st.getD (key l j x r c) 0; if v == 0 then none else some (c, v)
  let e : R := {}
  pr h "arm (part 1, head 5, row 0; first version: a written row)" (e.add ((List.range 2).any fun a => rowIs p 1 5 0 0 (bitRow 1 a)) fun _ => s!"row holds {row 1 5 0 0}")
  pr h "arm (second version: a written row or a row of zeros)" (e.add ((rowIs p 1 5 0 0 fun _ => 0) || (List.range 2).any fun a => rowIs p 1 5 0 0 (bitRow 1 a)) fun _ => s!"row holds {row 1 5 0 0}")
  pr h "cap (part 3, head 0, row 0; first version only)" (e.add ((List.range 200).any fun k => rowIs p 3 0 0 0 fun c => if c = 2 then 128 * (1 / 2) ^ k else 0) fun _ => s!"row holds {row 3 0 0 0}")
  let mut r := e
  for j in List.range 8 do for x in List.range 2 do for q in List.range 128 do
    r := r.add ((List.range 16).any fun a => rowIs p 11 j x q (bitRow 4 a)) fun _ => s!"head {j} {x} row {q}: {row 11 j x q}"
  pr h "dig (part 11)" r
  r := e
  for x in List.range 2 do for q in List.range 128 do
    if 1 ≤ q ∧ q ≤ 80 then
      let w := twoWords E.text (2 * q + x)
      r := r.add ((rowIs p 19 0 x q fun _ => 0) && w == 0 || rowIs p 19 0 x q (bitRow 64 w)) fun _ => s!"{x} row {q}: {row 19 0 x q}"
  pr h "text (part 19)" r
  pr h "text0" (e.add ((List.range 512).all fun i => !(i < 4 || 324 ≤ i) || E.text i == 0) fun _ => "")
  pr h "pc (part 1, head 0, row 0)" (e.add (rowIs p 1 0 0 0 (bitRow 16 s.anchor)) fun _ => s!"{row 1 0 0 0}")
  pr h "cnt0 (part 1, head 1, row 0)" (e.add (rowIs p 1 1 0 0 fun c => if c = 2 then 128 * (1 / 2) ^ s.n else 0) fun _ => s!"{row 1 1 0 0}")
  pr h "cnt1 (part 1, head 1, row 1)" (e.add (rowIs p 1 1 0 1 fun c => if c < 2 then 16777216 else 0) fun _ => s!"{row 1 1 0 1}")
  r := e
  for hd in List.range 32 do for x in List.range 2 do for q in List.range 128 do
    let (l, j) := if hd < 16 then (5, hd) else (7, hd - 16)
    r := r.add (rowIs p l j x q (tableRow E.rom (2048 * hd + 1024 * x) q)) fun _ => s!"{l} {j} {x} row {q}: {row l j x q}"
  pr h "rom (parts 5 and 7)" r
  r := e
  for pt in List.range 3 do for q in List.range 32 do
    if 1 ≤ q then
      let v := (regCols.map fun a => a.1).toArray
      r := r.add (rowIs p 9 pt 0 q (regRow (s.reg q)) && v.size == 86 || rowIs p 9 pt 0 q (regRow (s.reg q))) fun _ => s!"port {pt} row {q}: {row 9 pt 0 q}"
  pr h "reg (part 9, heads 0 to 2)" r
  r := e
  for hd in List.range 4 do for x in List.range 2 do
    r := r.add (rowIs p 9 (3 + hd) x 0 (bitRow 0 0)) fun _ => s!"{hd} {x}: {row 9 (3 + hd) x 0}"
  pr h "quo (part 9, heads 3 to 6, row 0)" r
  r := e
  for hd in List.range 16 do for x in List.range 2 do for q in List.range 128 do
    r := r.add (rowIs p 17 hd x q (tableRow E.drom (2048 * hd + 1024 * x) q)) fun _ => s!"{hd} {x} row {q}: {row 17 hd x q}"
  pr h "drom (part 17)" r
  r := e
  let mut never := 0
  for hd in List.range 32 do for x in List.range 2 do for q in List.range 128 do
    let (l, j) := if hd < 16 then (13, hd) else (15, hd - 16)
    let w := s.ram (4096 * (hd / 16) + 32 * q + 16 * x + hd % 16)
    let z := rowIs p l j x q fun _ => 0
    if z then never := never + 1
    r := r.add (z && w == 0 || rowIs p l j x q (bitRow 32 w.toNat)) fun _ => s!"{l} {j} {x} row {q}: {row l j x q}"
  pr h s!"ram (parts 13 and 15; {never} rows never written)" r
  -- what the state holds outside the rows that Loaded speaks of
  let named := fun (k : ℕ) =>
    let q := k / 128 % 128; let x := k / 16384 % 2; let j := k / 32768 % 32; let l := k / 1048576
    (l == 1 && (j == 5 || j == 0) && x == 0 && q == 0) || (l == 1 && j == 1 && x == 0 && q ≤ 1) || (l == 3 && j == 0 && x == 0 && q == 0) || (l == 11 && j < 8) ||
      (l == 19 && j == 0 && 1 ≤ q && q ≤ 80) || l == 5 || l == 7 || (l == 9 && j < 3 && x == 0 && 1 ≤ q && q < 32) || (l == 9 && 3 ≤ j && j < 7 && q == 0) || l == 17 || l == 13 || l == 15
  let other := (p.st.toList.filter fun (k, _) => !named k).map fun (k, v) => (k / 1048576, k / 32768 % 32, k / 16384 % 2, k / 128 % 128, k % 128, v)
  h.putStrLn s!"   non-zero numbers in rows that Loaded does not name (part, head, value head, row, column, number): {other.length} {other.take 12}"

partial def loop (inp out : IO.FS.Stream) (p : P) : IO Unit := do
  let l ← inp.getLine
  if l.isEmpty then return
  let f := l.trimAscii.toString.splitOn " "
  match f.head! with
  | "P" => loop inp out { name := f[1]!, anchor := f[2]!.toNat!, n := f[3]!.toNat! }
  | "G" => loop inp out { p with regs := (f.tail.map String.toNat!).toArray }
  | "C" => loop inp out { p with rom := p.rom.insert f[1]!.toNat! f[2]!.toNat! }
  | "M" => loop inp out { p with ram := p.ram.insert f[1]!.toNat! f[2]!.toNat! }
  | "D" => loop inp out { p with drom := p.drom.insert f[1]!.toNat! f[2]!.toNat! }
  | "Q" => loop inp out { p with text := p.text.insert f[1]!.toNat! f[2]!.toNat! }
  | "Z" =>
    let v := (f.tail.take 6).map String.toNat!
    let e := f[7]!.toInt!
    let q : ℚ := if e ≥ 0 then (v[5]! : ℚ) * 2 ^ e.toNat else (v[5]! : ℚ) / 2 ^ (-e).toNat
    loop inp out { p with st := p.st.insert (key v[0]! v[1]! v[2]! v[3]! v[4]!) q }
  | "E" => check out p; loop inp out {}
  | _ => loop inp out p

def main : IO Unit := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  loop i o {}
