/-
Chip.Host: the words of the code memory.  The host that loads a program decodes every instruction word once and stores, in its place, a word with the
fields that the circuit reads.  `romWord` says which word this is, for every instruction at every address.
-/
import Step32
import Chip.MachineM

namespace Chip

open M (Word)
open Step32 (Inst Decoded Alu Cond Width)

/-! ### the parts of a stored word -/

/-- a stored word from its parts: the number of the operation (7 bits), three register slots of 5 bits, and ten spare bits, one in byte 0 and three in each
other byte -/
def pack (op rd a b spare : ℕ) : Word :=
  BitVec.ofNat 32 (op + 128 * (spare % 2) + 256 * (spare / 2 % 8 + 8 * rd) + 65536 * (spare / 16 % 8 + 8 * a) + 16777216 * (spare / 128 % 8 + 8 * b))

/-- the fields that the machine reads from a stored word -/
structure Fields (w : Word) (op rd a b spare : ℕ) : Prop where
  op : M.opOf w = op
  rd : M.rdOf w = rd
  rs1 : M.rs1Of w = a
  rs2 : M.rs2Of w = b
  spare : M.spareOf w = spare

/-- the four bytes of a word that is given by its bytes -/
theorem bytes_of {w : Word} {b0 b1 b2 b3 : ℕ} (h : w.toNat = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) : M.byte w 0 = b0 ∧ M.byte w 1 = b1 ∧ M.byte w 2 = b2 ∧ M.byte w 3 = b3 := by
  simp only [M.byte, h, Nat.reducePow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem pack_fields {op rd a b spare : ℕ} (h : op < 128) (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) (h4 : spare < 1024) :
    Fields (pack op rd a b spare) op rd a b spare := by
  obtain ⟨k0, k1, k2, k3⟩ := bytes_of (w := pack op rd a b spare) (b0 := op + 128 * (spare % 2)) (b1 := spare / 2 % 8 + 8 * rd) (b2 := spare / 16 % 8 + 8 * a)
    (b3 := spare / 128 % 8 + 8 * b) (by unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega) (by omega) (by omega) (by omega) (by omega)
  constructor <;> simp only [M.opOf, M.rdOf, M.rs1Of, M.rs2Of, M.spareOf, k0, k1, k2, k3] <;> omega

/-! ### the word for each instruction -/

/-- the numbers of the operations with two registers -/
def opNum : Alu → ℕ
  | .add => M.oADD | .sub => M.oSUB | .sll => M.oSLL | .slt => M.oSLT | .sltu => M.oSLTU | .xor => M.oXOR | .srl => M.oSRL | .sra => M.oSRA | .or => M.oOR
  | .and => M.oAND | .mul => M.oMUL | .mulh => M.oMULH | .mulhsu => M.oMULHSU | .mulhu => M.oMULHU | .div => M.oDIV | .divu => M.oDIVU | .rem => M.oREM
  | .remu => M.oREMU | .sh1add => M.oSH1ADD | .sh2add => M.oSH2ADD | .sh3add => M.oSH3ADD

/-- the numbers of the operations with a constant -/
def immNum : Alu → ℕ
  | .add => M.oADDI | .slt => M.oSLTI | .sltu => M.oSLTIU | .xor => M.oXORI | .or => M.oORI | .and => M.oANDI | .sll => M.oSLLI | .srl => M.oSRLI
  | .sra => M.oSRAI | _ => 0

def condNum : Cond → ℕ
  | .eq => M.oBEQ | .ne => M.oBNE | .lt => M.oBLT | .ge => M.oBGE | .ltu => M.oBLTU | .geu => M.oBGEU

def loadNum : Width → Bool → ℕ
  | .byte, false => M.oLB | .half, false => M.oLH | .word, _ => M.oLW | .byte, true => M.oLBU | .half, true => M.oLHU

def storeNum : Width → ℕ
  | .byte => M.oSB | .half => M.oSH | .word => M.oSW

/-- the target of a jump is good: a multiple of 4 inside the code memory -/
def goodTarget (t : Word) : Bool := t.toNat % 4 = 0 && Step32.isCode t

/-- The word that the host stores for a decoded instruction at address `pc`.  The upper 20 bits of a constant, the target of a jump and the offset of a branch are
computed here, because the address is known; spare bit 6 marks a target that is not good.  Illegal words are stored as 0. -/
def romWord (pc : Word) : Decoded → Word
  | .inst (.lui rd imm) => pack M.oLUI rd.toNat (imm.toNat % 32) (imm.toNat / 32 % 32) (imm.toNat / 1024)
  | .inst (.auipc rd imm) =>
    let up := (pc + (imm ++ 0#12)).toNat / 4096
    pack M.oAUIPC rd.toNat (up % 32) (up / 32 % 32) (up / 1024)
  | .inst (.jal rd offset) =>
    let t := pc + offset.signExtend 32
    let i := (t - 0x40000#32).toNat / 4 % 65536
    pack M.oJAL rd.toNat (i % 32) (i / 32 % 32) (i / 1024 + if goodTarget t then 0 else 64)
  | .inst (.jalr rd rs1 imm) => pack M.oJALR rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.branch c rs1 rs2 offset) =>
    let o := offset.toNat / 4
    pack (condNum c) (o % 32) rs1.toNat rs2.toNat (o / 32 + if goodTarget (pc + offset.signExtend 32) then 0 else 64)
  | .inst (.load w unsigned rd rs1 imm) => pack (loadNum w unsigned) rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.store w rs1 rs2 imm) => pack (storeNum w) rs2.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.opImm op rd rs1 imm) => pack (immNum op) rd.toNat rs1.toNat (imm.toNat % 32) (imm.toNat / 32)
  | .inst (.shiftImm op rd rs1 shamt) => pack (immNum op) rd.toNat rs1.toNat shamt.toNat 0
  | .inst (.op op rd rs1 rs2) => pack (opNum op) rd.toNat rs1.toNat rs2.toNat 0
  | .inst .fence => pack M.oFENCE 0 0 0 0
  | .inst .ecall => pack 39 0 17 10 0
  | .inst .ebreak => pack 40 0 0 0 0
  | .illegal => 0
  | .outside => 0

/-- The instruction words that mean something to the machine or to its host but are illegal in the official model with this configuration: the machine's own
operations on long numbers (opcodes 0x0B and 0x2B), the words of opcode 0x0F other than `fence` and `fence.i` (cache instructions and reserved words), and the instructions on control
registers (opcode 0x73). -/
def Own (w : Word) : Prop :=
  Step32.opcode w = 0x0B ∨ Step32.opcode w = 0x2B ∨ (Step32.opcode w = 0x0F ∧ Step32.funct3 w ≠ 0 ∧ Step32.funct3 w ≠ 1) ∨ (Step32.opcode w = 0x73 ∧ Step32.funct3 w ≠ 0)
instance (w : Word) : Decidable (Own w) := by unfold Own; infer_instance

/-- none of them is an instruction of the plain specification -/
theorem own_illegal {w : Word} (h : Own w) : Step32.decode w = .illegal := by
  have t : ∀ c : Word, w = c → Step32.opcode w = Step32.opcode c ∧ Step32.funct3 w = Step32.funct3 c := fun c e => by rw [e]; exact ⟨rfl, rfl⟩
  have n1 : ∀ c ∈ ([0x00000073, 0x00100073, 0x30200073, 0x10500073] : List Word), w ≠ c := by
    intro c hc e
    obtain ⟨a, b⟩ := t c e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    unfold Own at h
    rw [a, b] at h
    rcases hc with rfl | rfl | rfl | rfl <;> revert h <;> decide
  have m1 : w ≠ 115#32 := n1 0x00000073 (by simp)
  have m2 : w ≠ 1048691#32 := n1 0x00100073 (by simp)
  have m3 : w ≠ 807403635#32 := n1 0x30200073 (by simp)
  have m4 : w ≠ 273678451#32 := n1 0x10500073 (by simp)
  unfold Step32.decode
  rcases h with h | h | ⟨h, f⟩ | ⟨h, f⟩ <;> rw [h]
  · simp [m1, m2, m3, m4]
  · simp [m1, m2, m3, m4]
  · simp [show ¬Step32.funct3 w = 0#3 from f.1, show ¬Step32.funct3 w = 1#3 from f.2]
  · simp [m1, m2, m3, m4]

theorem inst_not_own {w : Word} {i : Inst} (h : Step32.decode w = .inst i) : ¬Own w := fun o => by rw [own_illegal o] at h; exact absurd h (by simp)

end Chip
