/-
Chip.Machine: the processor as a machine on tokens.  One step reads a predecoded instruction word, and gives the tokens that the step writes and
the state after it.  The circuit is proven to follow this machine; this machine is proven to follow the RISC-V specification.
-/
import Mathlib

namespace Chip.M

/-- a token: its family and its payload -/
structure Tok where
  fam : ℕ
  pay : ℕ
deriving DecidableEq, Repr

/-- the families, numbered as in the output code -/
def fV := 0
def fF0 := 1
def fF1 := 2
def fF2 := 3
def fJ := 4
def fR := 5
def fBYTE := 6
def fFLT := 7
def fHEX := 8
def fQS := 9
def fQD := 10
def fBD := 11
def fNT := 12
def fST0 := 13
def fST1 := 14
def fSS0 := 15
def fSS1 := 16
def fHALT := 17
def fGO := 18
def fSC := 19

/-- the tokens that end a record; only they change the state -/
def Tok.final (t : Tok) : Bool :=
  t.fam = fF0 || t.fam = fF1 || t.fam = fF2 || t.fam = fJ || t.fam = fR || t.fam = fBYTE || t.fam = fNT || t.fam = fST0 || t.fam = fST1 ||
    t.fam = fSS0 || t.fam = fSS1 || t.fam = fHALT

abbrev Word := BitVec 32

/-- the memories that do not change during a run: the predecoded code (65,536 words), the read-only data (32,768 words), the text buffer
(512 words) -/
structure Env where
  rom : ℕ → Word
  drom : ℕ → Word
  text : ℕ → Word

/-- the state between two records: registers (number 0 is never read), data memory (8,192 words), and the program counter as an anchor plus the
number of instructions since the last jump -/
structure State where
  reg : ℕ → Word
  ram : ℕ → Word
  anchor : ℕ
  n : ℕ

/-- the content of register `r`; register 0 reads 0 -/
def State.get (s : State) (r : ℕ) : Word := if r = 0 then 0 else s.reg r
/-- write register `r`; a write to register 0 is lost -/
def State.set (s : State) (r : ℕ) (v : Word) : State := { s with reg := fun i => if i = r then v else s.reg i }
/-- the word index of the current instruction: it has 16 bits -/
def State.pc (s : State) : ℕ := (s.anchor + s.n) % 65536
/-- go to word `w` -/
def State.jump (s : State) (w : ℕ) : State := { s with anchor := w, n := 0 }
/-- go to the next word -/
def State.next (s : State) : State := { s with n := s.n + 1 }

/-! ### the fields of a predecoded word -/

/-- byte `k` -/
def byte (w : Word) (k : ℕ) : ℕ := w.toNat / 256 ^ k % 256
def opOf (w : Word) : ℕ := byte w 0 % 128
def rdOf (w : Word) : ℕ := byte w 1 / 8
def rs1Of (w : Word) : ℕ := byte w 2 / 8
def rs2Of (w : Word) : ℕ := byte w 3 / 8
/-- the ten spare bits as a number -/
def spareOf (w : Word) : ℕ := byte w 0 / 128 + 2 * (byte w 1 % 8) + 16 * (byte w 2 % 8) + 128 * (byte w 3 % 8)
/-- the 12-bit immediate, sign-extended -/
def immOf (w : Word) : Word := (BitVec.ofNat 12 (rs2Of w + 32 * (spareOf w % 128))).signExtend 32
/-- the word offset of a branch, sign-extended to 16 bits -/
def boffOf (w : Word) : ℕ := ((BitVec.ofNat 11 (rdOf w + 32 * (spareOf w % 64))).signExtend 16).toNat
/-- the target word of a jump -/
def jtgtOf (w : Word) : ℕ := rs1Of w + 32 * rs2Of w + 1024 * (spareOf w % 64)
/-- the upper 20 bits of a constant -/
def upperOf (w : Word) : ℕ := rs1Of w + 32 * rs2Of w + 1024 * spareOf w
/-- the mark of a static target outside the code memory -/
def badOf (w : Word) : Bool := (spareOf w).testBit 6

/-! ### records -/

/-- the record of a value: as few 15-bit pieces as its sign-extended size needs -/
def valRec (v : Word) : List Tok :=
  if ((v.setWidth 15).signExtend 32) = v then [⟨fF0, v.toNat % 32768⟩]
  else if ((v.setWidth 30).signExtend 32) = v then [⟨fV, v.toNat % 32768⟩, ⟨fF1, v.toNat / 32768 % 32768⟩]
  else [⟨fV, v.toNat % 32768⟩, ⟨fV, v.toNat / 32768 % 32768⟩, ⟨fF2, v.toNat / 1073741824⟩]

/-- the record of a fault: its cause, the eight hexadecimal digits of the program counter, the end of the run -/
def faultRec (cause pc : ℕ) : List Tok :=
  ⟨fFLT, cause⟩ :: ((List.range 8).map fun i => (⟨fHEX, (262144 + 4 * pc) / 16 ^ (7 - i) % 16⟩ : Tok)) ++ [⟨fHALT, 0⟩]

/-- what one step does: the tokens it writes and the state after it, if the run goes on -/
structure Step where
  toks : List Tok
  next : Option State

/-! ### one step -/

/-- the operation codes of the predecoded words -/
def oLUI := 1
def oAUIPC := 2
def oADDI := 4
def oSLTI := 5
def oSLTIU := 6
def oXORI := 7
def oORI := 8
def oANDI := 9
def oSLLI := 10
def oSRLI := 11
def oSRAI := 12
def oADD := 13
def oSUB := 14
def oSLL := 15
def oSLT := 16
def oSLTU := 17
def oXOR := 18
def oSRL := 19
def oSRA := 20
def oOR := 21
def oAND := 22
def oLB := 23
def oLH := 24
def oLW := 25
def oLBU := 26
def oLHU := 27
def oSB := 28
def oSH := 29
def oSW := 30
def oBEQ := 31
def oBNE := 32
def oBLT := 33
def oBGE := 34
def oBLTU := 35
def oBGEU := 36
def oJAL := 37
def oJALR := 38
def oFENCE := 41
def oECALL := 39

/-- the results of the register and constant operations -/
def alu (op : ℕ) (a b c : Word) : Option Word :=
  if op = oADD then some (a + b) else if op = oADDI then some (a + c)
  else if op = oSUB then some (a - b)
  else if op = oAND then some (a &&& b) else if op = oANDI then some (a &&& c)
  else if op = oOR then some (a ||| b) else if op = oORI then some (a ||| c)
  else if op = oXOR then some (a ^^^ b) else if op = oXORI then some (a ^^^ c)
  else if op = oSLL then some (a <<< (b.toNat % 32)) else if op = oSLLI then some (a <<< (c.toNat % 32))
  else if op = oSRL then some (a >>> (b.toNat % 32)) else if op = oSRLI then some (a >>> (c.toNat % 32))
  else if op = oSRA then some (a.sshiftRight (b.toNat % 32)) else if op = oSRAI then some (a.sshiftRight (c.toNat % 32))
  else if op = oSLT then some (if a.slt b then 1 else 0) else if op = oSLTI then some (if a.slt c then 1 else 0)
  else if op = oSLTU then some (if a.ult b then 1 else 0) else if op = oSLTIU then some (if a.ult c then 1 else 0)
  else none

/-- the condition of a branch -/
def cond (op : ℕ) (a b : Word) : Option Bool :=
  if op = oBEQ then some (a == b) else if op = oBNE then some (a != b)
  else if op = oBLT then some (a.slt b) else if op = oBGE then some (!a.slt b)
  else if op = oBLTU then some (a.ult b) else if op = oBGEU then some (!a.ult b)
  else none

/-- the size of a load or store in bytes, and whether a load extends the sign -/
def loadSize (op : ℕ) : Option (ℕ × Bool) :=
  if op = oLB then some (1, true) else if op = oLH then some (2, true) else if op = oLW then some (4, false)
  else if op = oLBU then some (1, false) else if op = oLHU then some (2, false) else none
def storeSize (op : ℕ) : Option ℕ := if op = oSB then some 1 else if op = oSH then some 2 else if op = oSW then some 4 else none

/-- the word at address `e`, if a load may read there -/
def readWord (E : Env) (s : State) (e : ℕ) : Option Word :=
  if e < 32768 then some (s.ram (e / 4)) else if 131072 ≤ e ∧ e < 262144 then some (E.drom ((e - 131072) / 4))
  else if 32768 ≤ e ∧ e < 34816 then some (E.text ((e - 32768) / 4)) else none

/-- `k` bytes of the word `w` from byte `l`, extended to 32 bits -/
def lane (w : Word) (l k : ℕ) (signed : Bool) : Word :=
  let x : BitVec (8 * k) := BitVec.ofNat (8 * k) (w.toNat / 256 ^ l)
  if signed then x.signExtend 32 else x.setWidth 32

/-- the word `w` with its `k` bytes from byte `l` replaced by the lowest bytes of `d` -/
def putLane (w : Word) (l k : ℕ) (d : Word) : Word :=
  BitVec.ofNat 32 (w.toNat % 256 ^ l + 256 ^ l * (d.toNat % 256 ^ k) + 256 ^ (l + k) * (w.toNat / 256 ^ (l + k)))

/-- stop with a fault -/
def stop (s : State) (cause : ℕ) : Step := ⟨faultRec cause s.pc, none⟩
/-- An environment call, which the processor serves itself.  The number in register a7 says which call it is; the code stores a7 as the first source of this instruction and a0 as the second.  The number 93
ends the run: the processor writes its end mark, and the exit code stays in a0.  The number 1 prints a character; this definition leaves it out.  At any other number the run stops with the fault number 7. -/
def call (s : State) (a7 : Word) : Option Step := if a7 = 93 then some ⟨[⟨fHALT, 0⟩], none⟩ else if a7 = 1 then none else some (stop s 7)
/-- finish an instruction with a value for register `rd` -/
def finish (s : State) (rd : ℕ) (v : Word) : Step :=
  if rd = 0 then ⟨[⟨fNT, 0⟩], some s.next⟩ else ⟨valRec v, some (s.set rd v).next⟩

/-- One step for the base instructions: the refresh of the counter, or the instruction at the program counter.  `none` for the operations that this
definition leaves out (the call that prints a character, the constant of the identification register, multiplication, division, address shifts, digit
operations). -/
def step (E : Env) (s : State) : Option Step :=
  if s.n = 63 then some ⟨[⟨fR, s.pc⟩], some (s.jump s.pc)⟩ else
  let w := E.rom s.pc
  let op := opOf w
  let a := s.get (rs1Of w)
  let b := s.get (rs2Of w)
  let c := immOf w
  let rd := rdOf w
  let link := BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1))
  match alu op a b c with
  | some v => some (finish s rd v)
  | none =>
  match cond op a b with
  | some t => some (if t then (if badOf w then stop s 6 else ⟨[⟨fJ, (s.pc + boffOf w) % 65536⟩], some (s.jump ((s.pc + boffOf w) % 65536))⟩)
      else ⟨[⟨fNT, 0⟩], some s.next⟩)
  | none =>
  match loadSize op with
  | some (k, signed) =>
    let e := (a + c).toNat
    some (if e % k ≠ 0 then stop s 2 else match readWord E s e with
      | none => stop s 4
      | some m => finish s rd (lane m (e % 4) k signed))
  | none =>
  match storeSize op with
  | some k =>
    let e := (a + c).toNat
    let d := s.get rd
    some (if e % k ≠ 0 then stop s 3 else if 32768 ≤ e then stop s 5 else
      let m := putLane (s.ram (e / 4)) (e % 4) k d
      let s' : State := { s with ram := fun i => if i = e / 4 then m else s.ram i }
      if k = 4 then ⟨[⟨if e / 64 % 2 = 0 then fST0 else fST1, 0⟩], some s'.next⟩
      else ⟨[⟨fV, m.toNat % 32768⟩, ⟨fV, m.toNat / 32768 % 32768⟩, ⟨fV, m.toNat / 1073741824⟩, ⟨if e / 64 % 2 = 0 then fSS0 else fSS1, 0⟩],
        some s'.next⟩)
  | none =>
  if op = oLUI then some (finish s rd (BitVec.ofNat 32 (4096 * upperOf w)))
  else if op = oAUIPC then some (finish s rd (BitVec.ofNat 32 (4096 * upperOf w + 4 * (s.pc % 1024))))
  else if op = oJAL then some (if badOf w then stop s 6 else ⟨[⟨fJ, jtgtOf w⟩], some ((s.set rd link).jump (jtgtOf w))⟩)
  else if op = oJALR then
    let e := (a + c).toNat
    some (if 262144 ≤ e ∧ e < 524288 ∧ e % 4 < 2 then ⟨[⟨fJ, (e - 262144) / 4⟩], some ((s.set rd link).jump ((e - 262144) / 4))⟩ else stop s 6)
  else if op = oFENCE then some ⟨[⟨fNT, 0⟩], some s.next⟩
  else if op = 0 then some (stop s 0)
  else if op = 40 then some (stop s 1)
  else if op = oECALL then call s a
  else none

/-- the state after `k` records, if the run goes on that long inside the operations that `step` covers -/
def after (E : Env) (s : State) : ℕ → Option State
  | 0 => some s
  | k + 1 => match after E s k with
    | none => none
    | some t => match step E t with
      | none => none
      | some r => r.next

end Chip.M
