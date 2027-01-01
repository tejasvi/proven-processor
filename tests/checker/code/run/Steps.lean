import Chip.MachineM
/-! Runs `Chip.M.stepM` (it contains `Chip.M.step`) on programs from a text file and prints the numbers of the tokens.  A word that the file does not name is 0xDEADBEEF: a step that reads
something that it should not read shows itself. -/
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
  rom : Std.HashMap ℕ ℕ := {}
  ram : Std.HashMap ℕ ℕ := {}
  drom : Std.HashMap ℕ ℕ := {}
  text : Std.HashMap ℕ ℕ := {}
  patch : Std.HashMap ℕ (List ℕ) := {}

def look (m : Std.HashMap ℕ ℕ) : ℕ → Word := fun i => BitVec.ofNat 32 (m.getD i 0xDEADBEEF)

def takePairs : ℕ → List ℕ → List (ℕ × ℕ) × List ℕ
  | n + 1, a :: b :: l => let (p, q) := takePairs n l; ((a, b) :: p, q)
  | _, l => ([], l)

/-- a record of an instruction outside the base set has been left out: its effect on the state -/
def patched (s : State) (l : List ℕ) : State :=
  match l with
  | nr :: l =>
    let (rs, l) := takePairs nr l
    match l with
    | nm :: l =>
      let (ms, l) := takePairs nm l
      let s := rs.foldl (fun s (r, v) => { s with reg := fun i => if i = r then BitVec.ofNat 32 v else s.reg i }) s
      let s := ms.foldl (fun s (a, v) => { s with ram := fun i => if i = a then BitVec.ofNat 32 v else s.ram i }) s
      { s with anchor := l.getD 0 0, n := l.getD 1 0 }
    | [] => s
  | [] => s

partial def go (p : P) (E : Env) (s : State) (k count : ℕ) (out : Array String) : Array String × State × String :=
  match p.patch[k]? with
  | some l => go p E (patched s l) (k + 1) count (out.push "|")
  | none =>
    if count ≥ p.limit then (out, s, "limit") else
    match stepM E s with
    | none => (out, s, "none")
    | some r =>
      let out := r.toks.foldl (fun o t => o.push (toString (num t))) (out.push "/")
      match r.next with
      | none => (out, s, "stopped")
      | some t => go p E t (k + 1) (count + r.toks.length) out

def finishP (h : IO.FS.Stream) (p : P) : IO Unit := do
  let E : Env := ⟨look p.rom, look p.drom, look p.text⟩
  let s0 : State := ⟨fun i => BitVec.ofNat 32 (p.regs.getD i 0), look p.ram, p.anchor, p.n⟩
  let (out, s, why) := go p E s0 0 0 #[]
  h.putStrLn s!"T {p.name} {why} {" ".intercalate out.toList}"
  let rs := (List.range 32).map fun r => toString (s.get r).toNat
  let ms := (p.ram.toList.map fun (i, _) => (i, (s.ram i).toNat)).mergeSort (fun a b => a.1 ≤ b.1)
  h.putStrLn s!"S {p.name} {s.anchor} {s.n} {" ".intercalate rs} {" ".intercalate (ms.map fun (i, v) => s!"{i}:{v}")}"

partial def loop (inp out : IO.FS.Stream) (p : P) : IO Unit := do
  let l ← inp.getLine
  if l.isEmpty then return
  let f := (l.trimAscii.toString.splitOn " ")
  let nums := fun (_ : Unit) => f.tail.map String.toNat!
  match f.head! with
  | "P" => loop inp out { name := f[1]!, anchor := f[2]!.toNat!, n := f[3]!.toNat!, limit := f[4]!.toNat! }
  | "G" => loop inp out { p with regs := (nums ()).toArray }
  | "C" => let v := nums (); loop inp out { p with rom := p.rom.insert v[0]! v[1]! }
  | "M" => let v := nums (); loop inp out { p with ram := p.ram.insert v[0]! v[1]! }
  | "D" => let v := nums (); loop inp out { p with drom := p.drom.insert v[0]! v[1]! }
  | "Q" => let v := nums (); loop inp out { p with text := p.text.insert v[0]! v[1]! }
  | "X" => let v := nums (); loop inp out { p with patch := p.patch.insert v[0]! v.tail }
  | "E" => finishP out p; loop inp out {}
  | _ => loop inp out p

def main : IO Unit := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  loop i o {}
