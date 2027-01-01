import Chip.Trace
/-! Evaluates every field of the weaker `Chip.Loaded` (rows as they are read) on states from a text file, number by number, with the definitions of Chip.Trace themselves. -/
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

structure R where
  rows : ℕ := 0
  bad : ℕ := 0
  first : List String := []
def R.add (r : R) (ok : Bool) (s : Unit → String) : R :=
  if ok then { r with rows := r.rows + 1 } else ⟨r.rows + 1, r.bad + 1, if r.bad < 4 then r.first ++ [s ()] else r.first⟩
def pr (h : IO.FS.Stream) (n : String) (r : R) : IO Unit := h.putStrLn s!"   {n}: rows {r.rows}, not as Loaded says {r.bad} {r.first}"

/-- `colSum` as a list sum, to be computed -/
def colSumQ (S : St) (r i : ℕ) : ℚ := ((List.range rcN).map fun j => if (rc j).1 = i then S r (2 + j) else 0).sum
example (S : St) (r i : ℕ) : colSumQ S r i = colSum S r i := by
  unfold colSumQ colSum; first | rfl | simp [Finset.sum, Multiset.range]

def check (h : IO.FS.Stream) (p : P) : IO Unit := do
  let E : Env := ⟨look p.rom, look p.drom, look p.text⟩
  let s : State := ⟨fun i => BitVec.ofNat 32 (p.regs.getD i 0), look p.ram, p.anchor, p.n⟩
  -- the states after position 2; behind column 127 there is nothing
  let S : ℕ → ℕ → ℕ → St := fun l j x r c => if c < 128 then p.st.getD (key l j x r c) 0 else 0
  let C := List.range 136
  let is := fun (l j x r : ℕ) (f : ℕ → ℚ) => C.all fun c => S l j x r c == f c
  let row := fun l j x r => (List.range 128).filterMap fun c => let v := S l j x r c; if v == 0 then none else some (c, v)
  h.putStrLn s!"{p.name}: anchor {s.anchor}, n {s.n}, non-zero state numbers {p.st.size}"
  let e : R := {}
  pr h "arm" (e.add (is 1 5 0 0 (fun _ => 0) || (List.range 2).any fun a => is 1 5 0 0 (bitRow 1 a)) fun _ => s!"{row 1 5 0 0}")
  pr h "closed (no tool call is open: `Closed`)" (e.add (is 1 5 0 0 (fun _ => 0) || is 1 5 0 0 (bitRow 1 0)) fun _ => s!"{row 1 5 0 0}")
  pr h "cap" (e.add (is 3 0 0 0 (fun _ => 0) || (List.range 81).any fun k => is 3 0 0 0 fun c => if c = 2 then 128 * (1 / 2) ^ k else 0) fun _ => s!"{row 3 0 0 0}")
  let mut r := e
  for j in List.range 8 do for x in List.range 2 do for q in List.range 128 do
    r := r.add ((List.range 16).any fun a => is 11 j x q (bitRow 4 a)) fun _ => s!"head {j} {x} row {q}: {row 11 j x q}"
  pr h "dig" r
  r := e
  for x in List.range 2 do for q in List.range 128 do
    if 1 ≤ q ∧ q ≤ 80 then
      let w := twoWords E.text (2 * q + x)
      r := r.add (is 19 0 x q (fun _ => 0) && w == 0 || is 19 0 x q (bitRow 64 w)) fun _ => s!"{x} row {q}: {row 19 0 x q}"
  pr h "text" r
  pr h "text0" (e.add ((List.range 512).all fun i => !(i < 4 || 324 ≤ i) || E.text i == 0) fun _ => "")
  pr h "pc" (e.add (is 1 0 0 0 (bitRow 16 s.anchor)) fun _ => s!"{row 1 0 0 0}")
  pr h "cnt0" (e.add (is 1 1 0 0 fun c => if c = 2 then 128 * (1 / 2) ^ s.n else 0) fun _ => s!"{row 1 1 0 0}")
  pr h "cnt1" (e.add (is 1 1 0 1 (fun c => if c < 2 then 16777216 else 0) || is 1 1 0 1 fun _ => 0) fun _ => s!"{row 1 1 0 1}")
  r := e
  for hd in List.range 32 do for x in List.range 2 do for q in List.range 128 do
    let (l, j) := if hd < 16 then (5, hd) else (7, hd - 16)
    r := r.add (is l j x q (tableRow E.rom (2048 * hd + 1024 * x) q)) fun _ => s!"{l} {j} {x} row {q}: {row l j x q}"
  pr h "rom" r
  r := e
  for pt in List.range 3 do for q in List.range 32 do
    if 1 ≤ q then
      let S' := S 9 pt 0
      r := r.add (S' q 0 == 16777216 && (List.range 32).all fun i => colSumQ S' q i == 128 * B ((s.reg q).toNat.testBit i = true)) fun _ => s!"port {pt} row {q}: {row 9 pt 0 q}"
  pr h "reg (RegRows)" r
  r := e
  let mut digs : List ℕ := []
  for d in List.range 8 do
    let f := (List.range 16).find? fun g => is 9 (3 + d / 2) (d % 2) 0 (quoRow (4 * (8 - d)) g)
    digs := digs ++ [f.getD 99]
    r := r.add f.isSome fun _ => s!"digit {d}: {row 9 (3 + d / 2) (d % 2) 0}"
  pr h s!"quo (digits {digs})" r
  r := e
  for hd in List.range 16 do for x in List.range 2 do for q in List.range 128 do
    r := r.add (is 17 hd x q (tableRow E.drom (2048 * hd + 1024 * x) q)) fun _ => s!"{hd} {x} row {q}: {row 17 hd x q}"
  pr h "drom" r
  r := e
  let mut second := 0
  for hd in List.range 32 do for x in List.range 2 do for q in List.range 128 do
    let S' := if hd < 16 then S 13 hd x else S 15 (hd - 16) x
    let w := s.ram (ramIdx hd x q)
    if (List.range 32).any fun i => S' q (34 + i) != 0 then second := second + 1
    r := r.add ((S' q 0 == 0 && w == 0) || (S' q 0 == 16777216 && (List.range 32).all fun i => S' q (2 + i) + S' q (34 + i) == 128 * B (w.toNat.testBit i = true))) fun _ => s!"{hd} {x} row {q}"
  pr h s!"ram (RamRow; {second} words in the second block)" r
  r := e
  let tables := [(1, 0, 0), (1, 4, 0), (1, 5, 0)] ++ (List.range 3).map (fun j => (9, j, 0)) ++ ((List.range 7).filter (3 ≤ ·)).flatMap (fun j => [(9, j, 0), (9, j, 1)]) ++
    (List.range 8).flatMap (fun j => [(11, j, 0), (11, j, 1)]) ++ (List.range 16).flatMap (fun j => [(13, j, 0), (13, j, 1), (15, j, 0), (15, j, 1)]) ++ [(19, 0, 0), (19, 0, 1)]
  for (l, j, x) in tables do for q in List.range 128 do
    r := r.add (is l j x q (fun _ => 0) || (S l j x q 0 == 16777216 && S l j x q 1 == 16777216 && C.all fun c => c < 2 || S l j x q c == 0 || S l j x q c == 128)) fun _ => s!"{l} {j} {x} row {q}: {row l j x q}"
  pr h s!"clean ({tables.length} tables of bits, 128 rows each)" r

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
  loop (← IO.getStdin) (← IO.getStdout) {}
