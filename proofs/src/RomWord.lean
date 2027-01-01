import Step32

/-!
# The word that the host stores for an instruction

The machine does not read RISC-V instruction words.  A host program decodes every word once and stores a packed word of four bytes in its place: the number of the operation
(7 bits), three register slots (5 bits each) and ten spare bits, one in byte 0 and three in each other byte.  The upper 20 bits of a constant, the target of a jump and the
offset of a branch are computed by the host, because it knows the address; spare bit 6 marks a jump target that is not a multiple of 4 inside the code memory.

`romWord` is the plain definition of this word from what `Step32.decode` says.
-/

namespace RomWord
open Step32 (Inst Decoded Alu Cond Width)

/-- A stored word from its parts. -/
def pack (op rd a b spare : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (op + 128 * (spare % 2) + 256 * (spare / 2 % 8 + 8 * rd) + 65536 * (spare / 16 % 8 + 8 * a) + 16777216 * (spare / 128 % 8 + 8 * b))

/-- The numbers of the operations with two registers. -/
def opNum : Alu → Nat
  | .add => 13 | .sub => 14 | .sll => 15 | .slt => 16 | .sltu => 17 | .xor => 18 | .srl => 19 | .sra => 20 | .or => 21 | .and => 22
  | .mul => 42 | .mulh => 43 | .mulhsu => 44 | .mulhu => 45 | .div => 46 | .divu => 47 | .rem => 48 | .remu => 49
  | .sh1add => 50 | .sh2add => 51 | .sh3add => 52

/-- The numbers of the operations with a constant. -/
def immNum : Alu → Nat
  | .add => 4 | .slt => 5 | .sltu => 6 | .xor => 7 | .or => 8 | .and => 9 | .sll => 10 | .srl => 11 | .sra => 12 | _ => 0

def condNum : Cond → Nat
  | .eq => 31 | .ne => 32 | .lt => 33 | .ge => 34 | .ltu => 35 | .geu => 36

def loadNum : Width → Bool → Nat
  | .byte, false => 23 | .half, false => 24 | .word, _ => 25 | .byte, true => 26 | .half, true => 27

def storeNum : Width → Nat
  | .byte => 28 | .half => 29 | .word => 30

/-- A jump target is good: a multiple of 4 inside the code memory. -/
def goodTarget (t : BitVec 32) : Bool := t.toNat % 4 = 0 && Step32.isCode t

/-- The word that the host stores for a decoded instruction at address `pc`; 0 for illegal words. -/
def romWord (pc : BitVec 32) : Decoded → BitVec 32
  | .inst (.lui rd imm) => pack 1 rd.toNat (imm.toNat % 32) (imm.toNat / 32 % 32) (imm.toNat / 1024)
  | .inst (.auipc rd imm) =>
    let up := (pc + (imm ++ 0#12)).toNat / 4096
    pack 2 rd.toNat (up % 32) (up / 32 % 32) (up / 1024)
  | .inst (.jal rd offset) =>
    let t := pc + offset.signExtend 32
    let i := (t - 0x40000#32).toNat / 4 % 65536
    pack 37 rd.toNat (i % 32) (i / 32 % 32) (i / 1024 + if goodTarget t then 0 else 64)
  | .inst (.jalr rd rs1 imm) => pack 38 rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.branch c rs1 rs2 offset) =>
    let o := offset.toNat / 4
    pack (condNum c) (o % 32) rs1.toNat rs2.toNat (o / 32 + if goodTarget (pc + offset.signExtend 32) then 0 else 64)
  | .inst (.load w unsigned rd rs1 imm) => pack (loadNum w unsigned) rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.store w rs1 rs2 imm) => pack (storeNum w) rs2.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.opImm op rd rs1 imm) => pack (immNum op) rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.shiftImm op rd rs1 shamt) => pack (immNum op) rd.toNat rs1.toNat shamt.toNat 0
  | .inst (.op op rd rs1 rs2) => pack (opNum op) rd.toNat rs1.toNat rs2.toNat 0
  | .inst .fence => pack 41 0 0 0 0
  | .inst .ecall => pack 39 0 17 10 0
  | .inst .ebreak => pack 40 0 0 0 0
  | .illegal => 0
  | .outside => 0

end RomWord
