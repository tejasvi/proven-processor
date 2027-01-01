import Riscv
/-! The official model itself, run (compiled) on many programs: start-up, `Link.load`, then its step function; its registers, program counter and data memory after every instruction against the
machine state of an independent emulator (whose tokens the published model has printed for the same programs).  With the fourth memory region, the text buffer at 0x8000.  Before every third step the clock ticks, as `OfficialStep` allows. -/
open Chip Link
open LeanRV32DExecutable.Functions (try_step tick_clock)
structure P where
  name : String := ""
  pc : ℕ := 0
  regs : Array ℕ := #[]
  prog : Std.HashMap ℕ ℕ := {}
  ram : Std.HashMap ℕ ℕ := {}
  drom : Std.HashMap ℕ ℕ := {}
  txt : Std.HashMap ℕ ℕ := {}
  st : Option OState := none
  now : ℕ := 0
structure T where
  progs : ℕ := 0
  steps : ℕ := 0
  ticks : ℕ := 0
  bad : ℕ := 0
  ends : Std.HashMap String ℕ := {}
  first : List String := []
def plain (p : P) : Step32.State where
  reg r := BitVec.ofNat 32 (p.regs.getD r.toNat 0)
  pc := BitVec.ofNat 32 p.pc
  mem a := let i := a.toNat
    let w := if i < 0x8000 then p.ram.getD (i / 4) 0 else if i < 0x8800 then p.txt.getD ((i - 0x8000) / 4) 0 else if 0x20000 ≤ i ∧ i < 0x40000 then p.drom.getD ((i - 0x20000) / 4) 0
      else if 0x40000 ≤ i ∧ i < 0x80000 then p.prog.getD ((i - 0x40000) / 4) 0 else 0
    BitVec.ofNat 8 (w / 256 ^ (i % 4))
def boot (p : P) : Option OState :=
  match Link.run Link.officialBoot Link.blank with
  | .ok _ o => some (Link.load (plain p) o)
  | .error _ _ => none
def tick (o : OState) : Option OState := match Link.run (tick_clock ()) o with | .ok _ o' => some o' | .error _ _ => none
def step1 (o : OState) (n : ℕ) : Option OState := match Link.run (try_step n false) o with | .ok _ o' => some o' | .error _ _ => none
def step (o : OState) (n : ℕ) : Option OState := if n % 3 = 0 then (tick o).bind fun o1 => step1 o1 n else step1 o n
def word (o : OState) (a : ℕ) : ℕ := (List.range 4).foldl (fun s j => s + ((o.mem.get? (a + j)).getD 0).toNat * 256 ^ j) 0
partial def loop (h : IO.FS.Stream) (p : P) (t : T) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then
    IO.println s!"programs {t.progs} official steps compared {t.steps} (clock ticks {t.ticks}) different {t.bad} {t.first}"
    for (k, v) in t.ends.toList do IO.println s!"end {v} x {k}"
    return
  let f := l.trimAscii.toString.splitOn " "
  let v := fun (_ : Unit) => (f.tail.map String.toNat!).toArray
  match f.head! with
  | "P" => loop h { name := f[2]!, pc := f[1]!.toNat! } { t with progs := t.progs + 1 }
  | "G" => loop h { p with regs := v () } t
  | "I" => loop h { p with prog := p.prog.insert f[1]!.toNat! f[2]!.toNat! } t
  | "M" => loop h { p with ram := p.ram.insert f[1]!.toNat! f[2]!.toNat! } t
  | "D" => loop h { p with drom := p.drom.insert f[1]!.toNat! f[2]!.toNat! } t
  | "Q" => loop h { p with txt := p.txt.insert f[1]!.toNat! f[2]!.toNat! } t
  | "S" =>
    let o0 := match p.st with | some o => some o | none => boot p
    match o0.bind fun o => step o p.now with
    | none => IO.println s!"{p.name}: the official model stopped with an error of its own at step {p.now}"; loop h p { t with bad := t.bad + 1 }
    | some o =>
      let regs := (List.range 32).all fun r => (Link.xval o (BitVec.ofNat 5 r)).toNat == f[3 + r]!.toNat!
      let pc := (pcOf o).toNat == f[2]!.toNat!
      let mem := (f.drop 35).all fun e => match e.splitOn ":" with | [a, b] => word o (4 * a.toNat!) == b.toNat! | _ => e.isEmpty
      let ok := regs && pc && mem
      let first := if ok || t.first.length ≥ 3 then t.first else t.first ++ [s!"{p.name} after instruction {f[1]!}: registers {regs} pc {pc} memory {mem}"]
      let ticks := t.ticks + (if p.now % 3 = 0 then 1 else 0)
      let bad := if ok then t.bad else t.bad + 1
      loop h { p with st := some o, now := p.now + 1 } { t with steps := t.steps + 1, ticks := ticks, bad := bad, first := first }
  | "F" =>
    let o0 := match p.st with | some o => some o | none => boot p
    match o0.bind fun o => (step o p.now).map fun o' => (o, o') with
    | none => IO.println s!"{p.name}: no last step"; loop h p { t with bad := t.bad + 1 }
    | some (o, o') =>
      let inC := Step32.isCode (pcOf o')
      let here := (pcOf o).toNat == f[3]!.toNat!
      let exc := (Link.val o' .mepc : BitVec 32).toNat == f[3]!.toNat! && (pcOf o').toNat == (Link.val o' .mtvec : BitVec 32).toNat
      let k := s!"machine cause {f[2]!}: official program counter afterwards in the code memory {inC}; " ++ (if exc then s!"exception, mcause {(Link.val o' .mcause : BitVec 32).toNat}, mepc = address of the instruction" else "no exception, the jump was made") ++ (if here then "" else " WRONG PLACE")
      loop h p { t with ends := t.ends.insert k (t.ends.getD k 0 + 1) }
  | _ => loop h p t
def main : IO Unit := do loop (← IO.getStdin) {} {}
