/-!
# RV32IM with Zba, one instruction at a time

A plain functional semantics of the 32-bit RISC-V base instruction set with multiplication and division (M) and address
generation (Zba): a state, a decoder, an executor and one `step`.  It is written to be read against the RISC-V manual.
Nothing in the claim rests on it being right: the files `Link/*.lean` prove that it agrees with the official RISC-V model.

What a program can see is the state below: 31 registers, the program counter and the bytes of the memory.  A step either gives the
next state or ends with a fault.  The memory map (which addresses hold code, which can be read, which can be written) is the one of
the machine that this file is about.
-/

namespace Step32

abbrev Word := BitVec 32
abbrev Byte := BitVec 8
abbrev Reg := BitVec 5

/-! ## State -/

/-- `reg r` is register `x r` for `r ≠ 0`; the entry for `0` is never read, because `x0` is always 0. -/
structure State where
  reg : Reg → Word
  pc : Word
  mem : Word → Byte

/-- The value of register `r`. -/
def State.x (s : State) (r : Reg) : Word := if r = 0 then 0 else s.reg r

/-- Writing register `r`; a write to `x0` has no effect. -/
def State.setX (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else { s with reg := fun q => if q = r then v else s.reg q }

/-! ## Memory map and memory access (little endian) -/

/-- 32 KB of RAM at address 0: read and write. -/
def isRam (a : Word) : Bool := a.toNat < 0x8000

/-- 2 KB of text at 0x8000: read.  The program cannot write here; between two runs the host puts the text there that the model has written. -/
def isText (a : Word) : Bool := 0x8000 ≤ a.toNat && a.toNat < 0x8800

/-- The 2 KB behind the text.  The machine has nothing here; the official model knows only whole pages of 4 KB and counts them to the text.  A load from here is left out. -/
def isGap (a : Word) : Bool := 0x8800 ≤ a.toNat && a.toNat < 0x9000

/-- 128 KB of read-only data at 0x20000: read. -/
def isRodata (a : Word) : Bool := 0x20000 ≤ a.toNat && a.toNat < 0x40000

/-- 256 KB of code at 0x40000: instruction fetch. -/
def isCode (a : Word) : Bool := 0x40000 ≤ a.toNat && a.toNat < 0x80000

inductive Width
  | byte | half | word
  deriving DecidableEq, Repr

/-- Number of bytes. -/
def Width.bytes : Width → Nat
  | .byte => 1
  | .half => 2
  | .word => 4

def State.load8 (s : State) (a : Word) : BitVec 8 := s.mem a
def State.load16 (s : State) (a : Word) : BitVec 16 := s.mem (a + 1) ++ s.mem a
def State.load32 (s : State) (a : Word) : BitVec 32 := s.mem (a + 3) ++ s.mem (a + 2) ++ s.mem (a + 1) ++ s.mem a

/-- The value that a load brings into a register: zero-extended or sign-extended. -/
def State.load (s : State) (w : Width) (unsigned : Bool) (a : Word) : Word :=
  match w, unsigned with
  | .byte, true => (s.load8 a).setWidth 32
  | .byte, false => (s.load8 a).signExtend 32
  | .half, true => (s.load16 a).setWidth 32
  | .half, false => (s.load16 a).signExtend 32
  | .word, _ => s.load32 a

/-- Storing the low bytes of `v` at `a`, `a + 1`, ... -/
def State.store (s : State) (w : Width) (a : Word) (v : Word) : State :=
  { s with mem := fun b =>
      if b = a then v.extractLsb' 0 8
      else if b = a + 1 ∧ w ≠ .byte then v.extractLsb' 8 8
      else if b = a + 2 ∧ w = .word then v.extractLsb' 16 8
      else if b = a + 3 ∧ w = .word then v.extractLsb' 24 8
      else s.mem b }

/-- The address is a multiple of the width. -/
def aligned (w : Width) (a : Word) : Bool := a.toNat % w.bytes = 0

/-! ## Instructions -/

/-- Register-register operations (the first ten also take an immediate as their second operand). -/
inductive Alu
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  | sh1add | sh2add | sh3add
  deriving DecidableEq, Repr

inductive Cond
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr

inductive Inst
  | lui (rd : Reg) (imm : BitVec 20)
  | auipc (rd : Reg) (imm : BitVec 20)
  | jal (rd : Reg) (offset : BitVec 21)
  | jalr (rd rs1 : Reg) (imm : BitVec 12)
  | branch (c : Cond) (rs1 rs2 : Reg) (offset : BitVec 13)
  | load (w : Width) (unsigned : Bool) (rd rs1 : Reg) (imm : BitVec 12)
  | store (w : Width) (rs1 rs2 : Reg) (imm : BitVec 12)
  /-- `addi`, `slti`, `sltiu`, `xori`, `ori`, `andi`: the immediate is sign-extended -/
  | opImm (op : Alu) (rd rs1 : Reg) (imm : BitVec 12)
  /-- `slli`, `srli`, `srai` -/
  | shiftImm (op : Alu) (rd rs1 : Reg) (shamt : BitVec 5)
  | op (op : Alu) (rd rs1 rs2 : Reg)
  /-- `fence` and `fence.i`: nothing to do for one processor whose code cannot be written -/
  | fence
  | ecall
  | ebreak
  deriving DecidableEq, Repr

/-! ## Decoder -/

section fields
variable (w : Word)
def opcode : BitVec 7 := w.extractLsb' 0 7
def rd : Reg := w.extractLsb' 7 5
def funct3 : BitVec 3 := w.extractLsb' 12 3
def rs1 : Reg := w.extractLsb' 15 5
def rs2 : Reg := w.extractLsb' 20 5
def funct7 : BitVec 7 := w.extractLsb' 25 7
def immI : BitVec 12 := w.extractLsb' 20 12
def immS : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
def immB : BitVec 13 := w.extractLsb' 31 1 ++ w.extractLsb' 7 1 ++ w.extractLsb' 25 6 ++ w.extractLsb' 8 4 ++ 0#1
def immU : BitVec 20 := w.extractLsb' 12 20
def immJ : BitVec 21 := w.extractLsb' 31 1 ++ w.extractLsb' 12 8 ++ w.extractLsb' 20 1 ++ w.extractLsb' 21 10 ++ 0#1
end fields

/-- What an instruction word means.  `outside` marks the two privileged instructions (`mret`, `wfi`) that are legal in the official
model in machine mode and that this file leaves out. -/
inductive Decoded
  | inst (i : Inst)
  | illegal
  | outside
  deriving DecidableEq, Repr

def decodeOp (f7 : BitVec 7) (f3 : BitVec 3) : Option Alu :=
  if f7 = 0b0000000 then
    match f3 with
    | 0b000 => some .add | 0b001 => some .sll | 0b010 => some .slt | 0b011 => some .sltu
    | 0b100 => some .xor | 0b101 => some .srl | 0b110 => some .or | 0b111 => some .and
  else if f7 = 0b0100000 then
    match f3 with
    | 0b000 => some .sub | 0b101 => some .sra | _ => none
  else if f7 = 0b0000001 then
    match f3 with
    | 0b000 => some .mul | 0b001 => some .mulh | 0b010 => some .mulhsu | 0b011 => some .mulhu
    | 0b100 => some .div | 0b101 => some .divu | 0b110 => some .rem | 0b111 => some .remu
  else if f7 = 0b0010000 then
    match f3 with
    | 0b010 => some .sh1add | 0b100 => some .sh2add | 0b110 => some .sh3add | _ => none
  else none

def decode (w : Word) : Decoded :=
  if opcode w = 0b0110111 then .inst (.lui (rd w) (immU w))
  else if opcode w = 0b0010111 then .inst (.auipc (rd w) (immU w))
  else if opcode w = 0b1101111 then .inst (.jal (rd w) (immJ w))
  else if opcode w = 0b1100111 then
    if funct3 w = 0b000 then .inst (.jalr (rd w) (rs1 w) (immI w)) else .illegal
  else if opcode w = 0b1100011 then
    match funct3 w with
    | 0b000 => .inst (.branch .eq (rs1 w) (rs2 w) (immB w))
    | 0b001 => .inst (.branch .ne (rs1 w) (rs2 w) (immB w))
    | 0b100 => .inst (.branch .lt (rs1 w) (rs2 w) (immB w))
    | 0b101 => .inst (.branch .ge (rs1 w) (rs2 w) (immB w))
    | 0b110 => .inst (.branch .ltu (rs1 w) (rs2 w) (immB w))
    | 0b111 => .inst (.branch .geu (rs1 w) (rs2 w) (immB w))
    | _ => .illegal
  else if opcode w = 0b0000011 then
    match funct3 w with
    | 0b000 => .inst (.load .byte false (rd w) (rs1 w) (immI w))
    | 0b001 => .inst (.load .half false (rd w) (rs1 w) (immI w))
    | 0b010 => .inst (.load .word false (rd w) (rs1 w) (immI w))
    | 0b100 => .inst (.load .byte true (rd w) (rs1 w) (immI w))
    | 0b101 => .inst (.load .half true (rd w) (rs1 w) (immI w))
    | _ => .illegal
  else if opcode w = 0b0100011 then
    match funct3 w with
    | 0b000 => .inst (.store .byte (rs1 w) (rs2 w) (immS w))
    | 0b001 => .inst (.store .half (rs1 w) (rs2 w) (immS w))
    | 0b010 => .inst (.store .word (rs1 w) (rs2 w) (immS w))
    | _ => .illegal
  else if opcode w = 0b0010011 then
    match funct3 w with
    | 0b000 => .inst (.opImm .add (rd w) (rs1 w) (immI w))
    | 0b010 => .inst (.opImm .slt (rd w) (rs1 w) (immI w))
    | 0b011 => .inst (.opImm .sltu (rd w) (rs1 w) (immI w))
    | 0b100 => .inst (.opImm .xor (rd w) (rs1 w) (immI w))
    | 0b110 => .inst (.opImm .or (rd w) (rs1 w) (immI w))
    | 0b111 => .inst (.opImm .and (rd w) (rs1 w) (immI w))
    | 0b001 => if funct7 w = 0b0000000 then .inst (.shiftImm .sll (rd w) (rs1 w) (rs2 w)) else .illegal
    | 0b101 =>
      if funct7 w = 0b0000000 then .inst (.shiftImm .srl (rd w) (rs1 w) (rs2 w))
      else if funct7 w = 0b0100000 then .inst (.shiftImm .sra (rd w) (rs1 w) (rs2 w))
      else .illegal
  else if opcode w = 0b0110011 then
    match decodeOp (funct7 w) (funct3 w) with
    | some op => .inst (.op op (rd w) (rs1 w) (rs2 w))
    | none => .illegal
  else if opcode w = 0b0001111 then
    if funct3 w = 0b000 ∨ funct3 w = 0b001 then .inst .fence else .illegal          -- fence, fence.i
  else if w = 0x00000073 then .inst .ecall
  else if w = 0x00100073 then .inst .ebreak
  else if w = 0x30200073 then .outside          -- mret
  else if w = 0x10500073 then .outside          -- wfi
  else .illegal

/-! ## Execution -/

/-- The integer with the low 32 bits kept. -/
def ofInt (i : Int) : Word := BitVec.ofInt 32 i

def alu : Alu → Word → Word → Word
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .sll, a, b => a <<< (b.toNat % 32)
  | .slt, a, b => if a.toInt < b.toInt then 1 else 0
  | .sltu, a, b => if a.toNat < b.toNat then 1 else 0
  | .xor, a, b => a ^^^ b
  | .srl, a, b => a >>> (b.toNat % 32)
  | .sra, a, b => a.sshiftRight (b.toNat % 32)
  | .or, a, b => a ||| b
  | .and, a, b => a &&& b
  | .mul, a, b => a * b
  | .mulh, a, b => ofInt (a.toInt * b.toInt / 2 ^ 32)
  | .mulhsu, a, b => ofInt (a.toInt * b.toNat / 2 ^ 32)
  | .mulhu, a, b => ofInt (a.toNat * b.toNat / 2 ^ 32)
  | .div, a, b => if b = 0 then ofInt (-1) else ofInt (a.toInt.tdiv b.toInt)
  | .divu, a, b => if b = 0 then ofInt (-1) else ofInt (a.toNat / b.toNat)
  | .rem, a, b => if b = 0 then a else ofInt (a.toInt.tmod b.toInt)
  | .remu, a, b => if b = 0 then a else ofInt (a.toNat % b.toNat)
  | .sh1add, a, b => (a <<< 1) + b
  | .sh2add, a, b => (a <<< 2) + b
  | .sh3add, a, b => (a <<< 3) + b

def cond : Cond → Word → Word → Bool
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a.toInt < b.toInt
  | .ge, a, b => b.toInt ≤ a.toInt
  | .ltu, a, b => a.toNat < b.toNat
  | .geu, a, b => b.toNat ≤ a.toNat

/-- The ways in which a step can end without a next state, with the exception codes of the RISC-V manual. -/
inductive Fault
  | fetchMisaligned | fetchAccess | illegal | breakpoint | loadMisaligned | loadAccess | storeMisaligned | storeAccess | ecall
  deriving DecidableEq, Repr

def Fault.code : Fault → Nat
  | .fetchMisaligned => 0
  | .fetchAccess => 1
  | .illegal => 2
  | .breakpoint => 3
  | .loadMisaligned => 4
  | .loadAccess => 5
  | .storeMisaligned => 6
  | .storeAccess => 7
  | .ecall => 11

inductive Outcome
  /-- the instruction is done -/
  | next (s : State)
  /-- the instruction (or its fetch) raises an exception; registers and memory are as before -/
  | fault (f : Fault)
  /-- left out: the word is one of the two privileged instructions, or it loads from the 2 KB behind the text -/
  | outside

/-- Going on with the next instruction. -/
def State.advance (s : State) : State := { s with pc := s.pc + 4 }

/-- A jump: the target must be a multiple of 4; `s` is the state apart from the program counter. -/
def jump (s : State) (target : Word) : Outcome :=
  if target.toNat % 4 = 0 then .next { s with pc := target } else .fault .fetchMisaligned

def exec (i : Inst) (s : State) : Outcome :=
  match i with
  | .lui rd imm => .next (s.setX rd (imm ++ 0#12)).advance
  | .auipc rd imm => .next (s.setX rd (s.pc + (imm ++ 0#12))).advance
  | .jal rd offset => jump (s.setX rd (s.pc + 4)) (s.pc + offset.signExtend 32)
  | .jalr rd rs1 imm => jump (s.setX rd (s.pc + 4)) ((s.x rs1 + imm.signExtend 32) &&& ~~~1#32)
  | .branch c rs1 rs2 offset =>
    if cond c (s.x rs1) (s.x rs2) then jump s (s.pc + offset.signExtend 32) else .next s.advance
  | .load w unsigned rd rs1 imm =>
    let a := s.x rs1 + imm.signExtend 32
    if !aligned w a then .fault .loadMisaligned
    else if isRam a || isRodata a || isText a then .next (s.setX rd (s.load w unsigned a)).advance
    else if isGap a then .outside
    else .fault .loadAccess
  | .store w rs1 rs2 imm =>
    let a := s.x rs1 + imm.signExtend 32
    if !aligned w a then .fault .storeMisaligned
    else if isRam a then .next (s.store w a (s.x rs2)).advance
    else .fault .storeAccess
  | .opImm op rd rs1 imm => .next (s.setX rd (alu op (s.x rs1) (imm.signExtend 32))).advance
  | .shiftImm op rd rs1 shamt => .next (s.setX rd (alu op (s.x rs1) (shamt.setWidth 32))).advance
  | .op op rd rs1 rs2 => .next (s.setX rd (alu op (s.x rs1) (s.x rs2))).advance
  | .fence => .next s.advance
  | .ecall => .fault .ecall
  | .ebreak => .fault .breakpoint

/-- One step with the instruction word `w`. -/
def stepWord (w : Word) (s : State) : Outcome :=
  match decode w with
  | .inst i => exec i s
  | .illegal => .fault .illegal
  | .outside => .outside

/-- One step: fetch the word at the program counter and execute it. -/
def step (s : State) : Outcome :=
  if s.pc.toNat % 4 ≠ 0 then .fault .fetchMisaligned
  else if !isCode s.pc then .fault .fetchAccess
  else stepWord (s.load32 s.pc) s

/-- `n` steps, if none of them faults. -/
def run : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match step s with
    | .next s' => run n s'
    | _ => none

end Step32
