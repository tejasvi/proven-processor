import ChatServes
/-! Is a recorded conversation a chat with the official model?  The official model is executed along the recorded tokens, with the definitions of the statement (`Caught.add`, `Caught.text`, `putText`, `resume`, `charTok`, `isWord`, `qClose`):
for every position `N` of the record it is decided whether there is a `side` with `OfficialChat txt o0 c0 (visible ids N) side` and `side.KeepsPace ids N`.  The run of the official model has no choice (but for the clock, which
ticks before every third step here), so there is one way through each record.  The conditions of the theorem are evaluated too: every word of the code memory (`PlainCode`), every instruction reached (`Keeps`).
input lines:  P pc   G 32 registers   I index word   M index word   D index word   W token bytes-as-number   T name tokens ... -/
open Chip Link
open LeanRV32DExecutable.Functions (try_step tick_clock)
structure P where
  pc : ℕ := 0
  regs : Array ℕ := #[]
  prog : Std.HashMap ℕ ℕ := {}
  ram : Std.HashMap ℕ ℕ := {}
  drom : Std.HashMap ℕ ℕ := {}
  rows : Std.HashMap ℕ ℕ := {}
  st : Option OState := none
def plain (p : P) : Step32.State where
  reg r := BitVec.ofNat 32 (p.regs.getD r.toNat 0)
  pc := BitVec.ofNat 32 p.pc
  mem a := let i := a.toNat
    let w := if i < 0x8000 then p.ram.getD (i / 4) 0 else if 0x20000 ≤ i ∧ i < 0x40000 then p.drom.getD ((i - 0x20000) / 4) 0 else if 0x40000 ≤ i ∧ i < 0x80000 then p.prog.getD ((i - 0x40000) / 4) 0 else 0
    BitVec.ofNat 8 (w / 256 ^ (i % 4))
def boot (p : P) : Option OState := match Link.run Link.officialBoot Link.blank with | .ok _ o => some (Link.load (plain p) o) | .error _ _ => none
def tick (o : OState) : Option OState := match Link.run (tick_clock ()) o with | .ok _ o' => some o' | .error _ _ => none
def step1 (o : OState) (n : ℕ) : Option OState := match Link.run (try_step n false) o with | .ok _ o' => some o' | .error _ _ => none
def step (o : OState) (n : ℕ) : Option OState := if n % 3 = 0 then (tick o).bind fun o1 => step1 o1 n else step1 o n
def word (o : OState) (a : ℕ) : ℕ := (List.range 4).foldl (fun s j => s + ((o.mem.get? (a + j)).getD 0).toNat * 256 ^ j) 0
def regs (o : OState) : List ℕ := (List.range 32).map fun r => (Link.xval o (BitVec.ofNat 5 r)).toNat
/-- `PlainCode`, word by word; the first address where it fails -/
def notPlain (o : OState) : Option ℕ := (List.range 65536).find? fun i => let w := BitVec.ofNat 32 (word o (262144 + 4 * i)); decide (Own w ∨ w = 0x30200073#32 ∨ w = 0x10500073#32)
/-- `Keeps` at one instruction -/
def keeps (o : OState) : Bool :=
  let σ := plainOf o
  let gap := match Step32.decode (σ.load32 σ.pc) with | .inst (.load _ _ _ a imm) => Step32.isGap (σ.x a + imm.signExtend 32) | _ => false
  !gap && pcOf o != 0x7FFFC#32
inductive Ev
  | goes (o : OState)
  | prints (ch : ℕ) (o : OState)
  | ends (cause : ℕ) (o : OState)
  | wrong (s : String)
/-- what the official model does next at `o`: constructors `step`, `print` and `stop` of `OfficialChat` -/
def event (o : OState) (now : ℕ) : Ev :=
  if !keeps o then .wrong s!"the condition Keeps fails at pc {(pcOf o).toNat}" else
  match step o now with
  | none => .wrong s!"the official model stops with an error of its own at pc {(pcOf o).toNat}"
  | some t =>
    let inside := Step32.isCode (pcOf t)
    if word o (pcOf o).toNat = 0x73 ∧ Link.xval o 17 = 1 then
      let o' := resume o
      let raised := !inside && (Link.val t .mepc : BitVec 32) == pcOf o && pcOf o' == (Link.val t .mepc : BitVec 32) + 4 && regs o' == regs t && (List.range 8192).all fun i => word o' (4 * i) == word t (4 * i)
      if raised then .prints ((Link.xval o 10).toNat % 512) o' else .wrong "the state behind the call that prints is not `Returned`"
    else if inside then .goes t else .ends (if (Link.val t .mepc : BitVec 32) == pcOf o then (Link.val t .mcause : BitVec 32).toNat else 999) (resume o)
structure R where
  name : String
  run : Bool := false
  o : OState
  c : Caught := Caught.nothing
  k : ℕ := 0
  n : ℕ := 0
  most : ℕ := 0
  now : ℕ := 0
  vis : List ℕ := []
  calls : ℕ := 0
  prints : ℕ := 0
  lines : ℕ := 0
  log : List String := []
def R.steps (r : R) := r.now
/-- a token of the text while a run is going -/
partial def text (r : R) (q : ℕ) : Except String R :=
  match event r.o r.now with
  | .wrong s => .error s
  | .goes o => text { r with o := o, k := r.k + 1, now := r.now + 1 } q
  | .prints ch o =>
    if ch < 260 ∧ charTok ch = q then .ok { r with o := o, k := 0, n := 0, most := max r.most (r.n - 13 * r.k), now := r.now + 1, prints := r.prints + 1, log := s!"p{ch}:{r.n}/{r.k + 1}" :: r.log }
    else .error s!"the official model prints {ch} (token {charTok ch}), the record has token {q}; {r.n} tokens, {r.k} instructions"
  | .ends cause o =>
    if charTok 10 = q then .ok { r with run := false, n := 0, o := o, now := r.now + 1, lines := r.lines + 1, log := s!"end{cause}:{r.n}/{r.k}" :: r.log }
    else .error s!"the run of the official model ends here (cause {cause}), a new line is due, the record has token {q}; {r.n} tokens, {r.k} instructions"
/-- a token of the machine: the official model goes on until the pace is kept -/
partial def pace (r : R) : Except String R :=
  if r.n ≤ 13 * (r.k + 1) + 1 then .ok r else
  match event r.o r.now with
  | .wrong s => .error s
  | .goes o => pace { r with o := o, k := r.k + 1, now := r.now + 1 }
  | .prints ch _ => .error s!"no side keeps pace: {r.n} tokens of the machine since the last token of the text, and the official model waits after {r.k} instructions to print {ch}"
  | .ends c _ => .error s!"no side keeps pace: {r.n} tokens of the machine since the last token of the text, and the run of the official model ended after {r.k} instructions (cause {c})"
def one (txt : ℕ → ℕ) (r : R) (q : ℕ) : Except String R :=
  if isWord q then
    let r := { r with vis := q :: r.vis }
    if r.run then text r q
    else if q = qClose then let c := r.c.add txt qClose; .ok { r with run := true, o := putText c.text r.o, c := c, k := 0, n := 0, calls := r.calls + 1 }
    else .ok { r with c := r.c.add txt q }
  else
    let r := { r with n := r.n + 1 }
    if r.run then pace r else .error "the language model is next, and a token of the machine stands here (`KeepsPace` of `.model`: `ids N < 248320`)"
partial def go (txt : ℕ → ℕ) (ids : ℕ → ℕ) (r : R) (i : ℕ) : List ℕ → String × R
  | [] => (s!"a chat with the official model at every position", r)
  | q :: l => match one txt r q with
    | .error s => (s!"REFUSED at position {i + 3}: {s}", r)
    | .ok r' => go txt ids r' (i + 1) l
partial def loop (h : IO.FS.Stream) (p : P) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let f := l.trimAscii.toString.splitOn " "
  let v := fun (_ : Unit) => (f.tail.map String.toNat!).toArray
  match f.head! with
  | "P" => loop h { p with pc := f[1]!.toNat! }
  | "G" => loop h { p with regs := v () }
  | "I" => loop h { p with prog := p.prog.insert f[1]!.toNat! f[2]!.toNat! }
  | "M" => loop h { p with ram := p.ram.insert f[1]!.toNat! f[2]!.toNat! }
  | "D" => loop h { p with drom := p.drom.insert f[1]!.toNat! f[2]!.toNat! }
  | "W" => loop h { p with rows := p.rows.insert f[1]!.toNat! f[2]!.toNat! }
  | "T" =>
    let o0 := match p.st with | some o => some o | none => boot p
    match o0 with
    | none => IO.println "no start"
    | some o0 =>
      if p.st.isNone then
        IO.println s!"the code: {match notPlain o0 with | none => "every one of the 65,536 words is allowed (PlainCode)" | some i => s!"word {i} is not allowed by PlainCode"}; last word {word o0 0x7FFFC}; pc in the code memory {Step32.isCode (pcOf o0)}"
      let toks := (f.drop 2).map String.toNat!
      let arr := toks.toArray
      let ids := fun n => arr.getD (n - 3) 0
      let (s, r) := go (fun q => p.rows.getD q 0) ids { name := f[1]!, o := o0 } 0 toks
      let N := toks.length + 2
      let whole := (s.startsWith "a chat")
      let own := if whole then s!"; visible and trailing of the statement give the same: {visible ids N == r.vis.reverse && trailing ((List.range (N - 2)).map fun i => ids (i + 3)) == r.n}" else ""
      IO.println s!"{f[1]!}: {s}; tokens {toks.length}, text {r.vis.length}, calls closed {r.calls}, instructions {r.now}, printed {r.prints}, lines {r.lines}{own}"
      IO.println s!"  {String.intercalate " " r.log.reverse}"
      (← IO.getStdout).flush
      loop h { p with st := some o0 }
  | _ => loop h p
def main : IO Unit := do loop (← IO.getStdin) {}
