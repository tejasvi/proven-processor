import Link.Regs

/-!
# The decoder

`decode_official`: for **every** 32-bit word the official decoder gives the instruction that `Step32.decode` gives, written in the
official model's own names; the words that `Step32.decode` calls illegal are `ILLEGAL` for the official decoder too (or `sret`, which is
an illegal instruction when executed on a processor without supervisor mode).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open extension Register instruction

namespace Link
open Step32 (opcode funct3 funct7 rd rs1 rs2 immI immS immB immU immJ)

/-! ## The official name of an instruction -/



def ofOp (op : Step32.Alu) (rd rs1 rs2 : BitVec 5) : instruction :=
  match op with
  | .add => RTYPE (rg rs2, rg rs1, rg rd, .ADD)
  | .sub => RTYPE (rg rs2, rg rs1, rg rd, .SUB)
  | .sll => RTYPE (rg rs2, rg rs1, rg rd, .SLL)
  | .slt => RTYPE (rg rs2, rg rs1, rg rd, .SLT)
  | .sltu => RTYPE (rg rs2, rg rs1, rg rd, .SLTU)
  | .xor => RTYPE (rg rs2, rg rs1, rg rd, .XOR)
  | .srl => RTYPE (rg rs2, rg rs1, rg rd, .SRL)
  | .sra => RTYPE (rg rs2, rg rs1, rg rd, .SRA)
  | .or => RTYPE (rg rs2, rg rs1, rg rd, .OR)
  | .and => RTYPE (rg rs2, rg rs1, rg rd, .AND)
  | .mul => MUL (rg rs2, rg rs1, rg rd, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })
  | .mulh => MUL (rg rs2, rg rs1, rg rd, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Signed })
  | .mulhsu => MUL (rg rs2, rg rs1, rg rd, { result_part := .High, signed_rs1 := .Signed, signed_rs2 := .Unsigned })
  | .mulhu => MUL (rg rs2, rg rs1, rg rd, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })
  | .div => DIV (rg rs2, rg rs1, rg rd, false)
  | .divu => DIV (rg rs2, rg rs1, rg rd, true)
  | .rem => REM (rg rs2, rg rs1, rg rd, false)
  | .remu => REM (rg rs2, rg rs1, rg rd, true)
  | .sh1add => ZBA_RTYPE (rg rs2, rg rs1, rg rd, 1#2)
  | .sh2add => ZBA_RTYPE (rg rs2, rg rs1, rg rd, 2#2)
  | .sh3add => ZBA_RTYPE (rg rs2, rg rs1, rg rd, 3#2)

def ofImm (op : Step32.Alu) (rd rs1 : BitVec 5) (imm : BitVec 12) : instruction :=
  match op with
  | .add => ITYPE (imm, rg rs1, rg rd, .ADDI)
  | .slt => ITYPE (imm, rg rs1, rg rd, .SLTI)
  | .sltu => ITYPE (imm, rg rs1, rg rd, .SLTIU)
  | .xor => ITYPE (imm, rg rs1, rg rd, .XORI)
  | .or => ITYPE (imm, rg rs1, rg rd, .ORI)
  | .and => ITYPE (imm, rg rs1, rg rd, .ANDI)
  | _ => ILLEGAL 0          -- does not come out of the decoder

def ofShift (op : Step32.Alu) (rd rs1 shamt : BitVec 5) : instruction :=
  match op with
  | .sll => SHIFTIOP (0#1 ++ shamt, rg rs1, rg rd, .SLLI)
  | .srl => SHIFTIOP (0#1 ++ shamt, rg rs1, rg rd, .SRLI)
  | .sra => SHIFTIOP (0#1 ++ shamt, rg rs1, rg rd, .SRAI)
  | _ => ILLEGAL 0          -- does not come out of the decoder

def ofCond : Step32.Cond → bop
  | .eq => .BEQ | .ne => .BNE | .lt => .BLT | .ge => .BGE | .ltu => .BLTU | .geu => .BGEU

/-- The official instruction for a word: the plain decoder's answer in the official names. -/
def official (w : BitVec 32) : instruction :=
  match Step32.decode w with
  | .inst i =>
    match i with
    | .lui rd imm => UTYPE (imm, rg rd, .LUI)
    | .auipc rd imm => UTYPE (imm, rg rd, .AUIPC)
    | .jal rd offset => JAL (offset, rg rd)
    | .jalr rd rs1 imm => JALR (imm, rg rs1, rg rd)
    | .branch c rs1 rs2 offset => BTYPE (offset, rg rs2, rg rs1, ofCond c)
    | .load wd unsigned rd rs1 imm => LOAD (imm, rg rs1, rg rd, unsigned, wd.bytes)
    | .store wd rs1 rs2 imm => STORE (imm, rg rs2, rg rs1, wd.bytes)
    | .opImm op rd rs1 imm => ofImm op rd rs1 imm
    | .shiftImm op rd rs1 shamt => ofShift op rd rs1 shamt
    | .op op rd rs1 rs2 => ofOp op rd rs1 rs2
    | .fence =>
      if w = 0x8330000F#32 then FENCE_TSO ()
      else if funct3 w = 0b001#3 then FENCEI (immI w, rg (rs1 w), rg (rd w))
      else FENCE (w.extractLsb' 28 4, w.extractLsb' 24 4, w.extractLsb' 20 4, rg (rs1 w), rg (rd w))
    | .ecall => ECALL ()
    | .ebreak => EBREAK ()
  | .illegal => if w = 0x10200073#32 then SRET () else ILLEGAL w
  | .outside => if w = 0x30200073#32 then MRET () else WFI ()

/-! ## Fields -/

section
variable (w : BitVec 32)

theorem f_opcode : Sail.BitVec.extractLsb w 6 0 = opcode w := rfl
theorem f_rd : Sail.BitVec.extractLsb w 11 7 = rd w := rfl
theorem f_funct3 : Sail.BitVec.extractLsb w 14 12 = funct3 w := rfl
theorem f_rs1 : Sail.BitVec.extractLsb w 19 15 = rs1 w := rfl
theorem f_rs2 : Sail.BitVec.extractLsb w 24 20 = rs2 w := rfl
theorem f_funct7 : Sail.BitVec.extractLsb w 31 25 = funct7 w := rfl
theorem f_immI : Sail.BitVec.extractLsb w 31 20 = immI w := rfl
theorem f_immU : Sail.BitVec.extractLsb w 31 12 = immU w := rfl

/-- A field inside a field. -/
theorem sub_field {n l k a b : Nat} (x : BitVec n) (h : a + b ≤ l) : (x.extractLsb' k l).extractLsb' a b = x.extractLsb' (k + a) b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have : a + i < l := by omega
  simp [hi, this, Nat.add_assoc]

theorem f_13_12 : Sail.BitVec.extractLsb w 13 12 = (funct3 w).extractLsb' 0 2 := (sub_field (k := 12) (l := 3) (a := 0) (b := 2) w (by omega)).symm
theorem f_14_13 : Sail.BitVec.extractLsb w 14 13 = (funct3 w).extractLsb' 1 2 := (sub_field (k := 12) (l := 3) (a := 1) (b := 2) w (by omega)).symm
theorem f_14_14 : Sail.BitVec.extractLsb w 14 14 = (funct3 w).extractLsb' 2 1 := (sub_field (k := 12) (l := 3) (a := 2) (b := 1) w (by omega)).symm
theorem f_12_12 : Sail.BitVec.extractLsb w 12 12 = (funct3 w).extractLsb' 0 1 := (sub_field (k := 12) (l := 3) (a := 0) (b := 1) w (by omega)).symm
theorem f_31_26 : Sail.BitVec.extractLsb w 31 26 = (funct7 w).extractLsb' 1 6 := (sub_field (k := 25) (l := 7) (a := 1) (b := 6) w (by omega)).symm

theorem f_shamt5 : BitVec.access (Sail.BitVec.extractLsb w 25 20) 5 = (funct7 w).extractLsb' 0 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst this
  simp [Sail.BitVec.access, Sail.BitVec.extractLsb, BitVec.extractLsb, funct7]

/-- The six shift bits when the sixth is 0. -/
theorem shamt6 (h : (funct7 w).extractLsb' 0 1 = 0#1) : Sail.BitVec.extractLsb w 25 20 = 0#1 ++ rs2 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h5 : w.getLsbD 25 = false := by
    have := congrArg (fun b => BitVec.getLsbD b 0) h
    simpa [funct7] using this
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_append, rs2, BitVec.getLsbD_extractLsb']
  by_cases hi5 : i < 5
  · simp [hi5]; omega
  · have : i = 5 := by omega
    subst this
    simpa using h5

theorem acc5 (r : BitVec 5) : BitVec.access (0#1 ++ r) 5 = 0#1 := by revert r; decide

theorem funct7_split (x : BitVec 7) : (x.extractLsb' 1 6 = 0#6 → x.extractLsb' 0 1 = 0#1 → x = 0b0000000#7) ∧
    (x.extractLsb' 1 6 = 0b010000#6 → x.extractLsb' 0 1 = 0#1 → x = 0b0100000#7) := by
  revert x; decide

theorem lit_ne (h : opcode w ≠ 0b1110011#7) :
    w ≠ 0x00000073#32 ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10200073#32 ∧ w ≠ 0x00100073#32 ∧
    w ≠ 0x10500073#32 ∧ Sail.BitVec.extractLsb w 14 0 ≠ 0b000000001110011#15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h'
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · have : opcode w = (Sail.BitVec.extractLsb w 14 0).extractLsb' 0 7 :=
      (sub_field (k := 0) (l := 15) (a := 0) (b := 7) w (by omega)).symm
    exact h (by rw [this, h']; decide)

theorem lit_ne3 (h : funct3 w ≠ 0b000#3) :
    w ≠ 0x00000073#32 ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10200073#32 ∧ w ≠ 0x00100073#32 ∧
    w ≠ 0x10500073#32 ∧ Sail.BitVec.extractLsb w 14 0 ≠ 0b000000001110011#15 ∧ w ≠ 0x8330000F#32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h'
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · exact h (by rw [h']; decide)
  · have : funct3 w = (Sail.BitVec.extractLsb w 14 0).extractLsb' 12 3 :=
      (sub_field (k := 0) (l := 15) (a := 12) (b := 3) w (by omega)).symm
    exact h (by rw [this, h']; decide)
  · exact h (by rw [h']; decide)

theorem cbo_ne (h : funct3 w ≠ 0b010#3) : Sail.BitVec.extractLsb w 14 0 ≠ 0b010000000001111#15 := by
  intro h'
  have : funct3 w = (Sail.BitVec.extractLsb w 14 0).extractLsb' 12 3 :=
    (sub_field (k := 0) (l := 15) (a := 12) (b := 3) w (by omega)).symm
  exact h (by rw [this, h']; decide)

theorem lit_ne' (h : opcode w ≠ 0b0001111#7) :
    w ≠ 0x8330000F#32 ∧ Sail.BitVec.extractLsb w 14 0 ≠ 0b010000000001111#15 := by
  refine ⟨?_, ?_⟩ <;> intro h'
  · exact h (by rw [h']; decide)
  · have : opcode w = (Sail.BitVec.extractLsb w 14 0).extractLsb' 0 7 :=
      (sub_field (k := 0) (l := 15) (a := 0) (b := 7) w (by omega)).symm
    exact h (by rw [this, h']; decide)

end

/-! ## The small tables -/

theorem reg_match (r : BitVec 5) : encdec_reg_backwards_matches r = true := by
  simp [encdec_reg_backwards_matches, Functions.base_E_enabled, Functions.not]

theorem reg_dec (r : BitVec 5) (s : OState) : run (encdec_reg_backwards r) s = .ok (rg r) s := by
  have : Sail.BitVec.extractLsb r 4 0 = r := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [encdec_reg_backwards, Functions.base_E_enabled]
  show run (pure (regidx.Regidx (Sail.BitVec.extractLsb r 4 0))) s = _
  rw [this]; rfl

theorem uop_other {c : BitVec 7} (h1 : c ≠ 0b0110111#7) (h2 : c ≠ 0b0010111#7) : encdec_uop_backwards_matches c = false := by
  unfold encdec_uop_backwards_matches
  split <;> simp_all

theorem bit_match (b : BitVec 1) : bool_bit_backwards_matches b = true := by revert b; decide

theorem width_match (b : BitVec 2) : width_enc_backwards_matches b = true := by revert b; decide

/-- The eight values of `funct3`. -/
theorem funct3_cases (x : BitVec 3) : x = 0b000#3 ∨ x = 0b001#3 ∨ x = 0b010#3 ∨ x = 0b011#3 ∨ x = 0b100#3 ∨ x = 0b101#3 ∨ x = 0b110#3 ∨ x = 0b111#3 := by
  revert x; decide

dsimproc_decl tableUop (encdec_uop_backwards_matches _) := fun e => evalBool e
dsimproc_decl tableBop (encdec_bop_backwards_matches _) := fun e => evalBool e
dsimproc_decl tableIop (encdec_iop_backwards_matches _) := fun e => evalBool e
dsimproc_decl tableMul (encdec_mul_op_backwards_matches _) := fun e => evalBool e
dsimproc_decl tableCsr (encdec_csrop_backwards_matches _) := fun e => evalBool e
dsimproc_decl tableBit (bool_bit_backwards _) := fun e => evalBool e
dsimproc_decl tableLoad (valid_load_encdec _ _) := fun e => evalBool e

theorem amoop_dec (x : BitVec 5) (s : OState) (h : encdec_amoop_backwards_matches x = true) :
    ∃ o, run (encdec_amoop_backwards x) s = .ok o s := by
  unfold encdec_amoop_backwards_matches at h
  unfold encdec_amoop_backwards
  split at h <;> first | exact ⟨_, rfl⟩ | cases h

theorem width_wide_dec (x : BitVec 3) (s : OState) (h : width_enc_wide_backwards_matches x = true) :
    ∃ n, run (width_enc_wide_backwards x) s = .ok n s := by
  unfold width_enc_wide_backwards_matches at h
  unfold width_enc_wide_backwards
  split at h <;> first | exact ⟨_, rfl⟩ | cases h

theorem cbop_dec (x : BitVec 12) (s : OState) (h : encdec_cbop_backwards_matches x = true) :
    ∃ o, run (encdec_cbop_backwards x) s = .ok o s := by
  unfold encdec_cbop_backwards_matches at h
  unfold encdec_cbop_backwards
  split at h <;> first | exact ⟨_, rfl⟩ | cases h

theorem xlen64 : ((32 : Nat) = 64) = False := by decide

attribute [local congr] bind_congr' bindE_congr'

/-- Evaluation of the official decoder; the facts about the fields of the word come as arguments. -/
macro "dec" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold encdec_backwards official Step32.decode;
             ev [f_opcode, f_rd, f_funct3, f_rs1, f_rs2, f_funct7, f_immI, f_immU, f_13_12, f_14_13, f_14_14, f_12_12, f_31_26, f_shamt5, acc5,
               reg_match, reg_dec, bit_match, width_match, tableUop, tableBop, tableIop, tableMul, tableCsr, tableBit, tableLoad,
               encdec_uop_backwards, encdec_bop_backwards, encdec_iop_backwards, encdec_mul_op_backwards, encdec_csrop_backwards,
               width_enc_backwards, Functions.xlen, Functions.xlen_bytes,
               beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true, and_false, false_and, and_true, true_and, or_false, false_or, or_true, true_or, not_true, not_false_iff,
               ne_eq, ite_self, BitVec.ofNat_eq_ofNat, BitVec.reduceEq, BitVec.reduceBEq, BitVec.reduceExtractLsb', Int.reduceEq, Int.reduceBEq, xlen64, $ls,*]))

/-! ## The cases -/

section
variable {s : OState} (h : Good s) (w : BitVec 32)
include h

theorem amo_no (n : Nat) (o : amoop) (a b : BitVec 5) : run (amo_encoding_valid n o (rg a) (rg b)) s = .ok false s := by
  unfold amo_encoding_valid rg amocas_odd_register_reserved_behavior
  by_cases c1 : (o == amoop.AMOCAS) = true <;> by_cases c2 : decide (n < 4) = true <;>
    by_cases c3 : (BitVec.access a 0 == 1#1 || BitVec.access b 0 == 1#1) = true <;>
    ev [c1, c2, c3, cE_Zacas h.full, cE_Zaamo h.full, cE_Zabha h.full]

theorem dec_lui (hop : opcode w = 0b0110111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  dec [cE_Zicfilp h, hop]

theorem dec_auipc (hop : opcode w = 0b0010111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  dec [cE_Zicfilp h, hop]

theorem dec_jal (hop : opcode w = 0b1101111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  dec [cE_Zicfilp h, hop]
  rfl

theorem dec_jalr (hop : opcode w = 0b1100111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  by_cases hf : funct3 w = 0b000#3
  · dec [cE_Zicfilp h, hop, hf]
  · dec [cE_Zicfilp h, hop, hf, l1, l2]

theorem dec_branch (hop : opcode w = 0b1100011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    dec [cE_Zicfilp h, hop, hf, l1, l2] <;> rfl

theorem dec_load (hop : opcode w = 0b0000011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    dec [cE_Zicfilp h, hop, hf, l1, l2] <;> rfl

theorem dec_store (hop : opcode w = 0b0100011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
    dec [cE_Zicfilp h, hop, hf, l1, l2] <;> rfl

theorem dec_imm (hop : opcode w = 0b0010011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  have hs := funct7_split (funct7 w)
  rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf
  · dec [cE_Zicfilp h, hop, hf]; rfl
  · by_cases h7 : funct7 w = 0b0000000#7
    · dec [cE_Zicfilp h, hop, hf, h7, shamt6 w (by rw [h7]; decide)]; rfl
    · by_cases h6 : (funct7 w).extractLsb' 1 6 = 0#6
      · have hb : ¬ (funct7 w).extractLsb' 0 1 = 0#1 := fun hb => h7 (hs.1 h6 hb)
        dec [cE_Zicfilp h, hop, hf, h7, h6, hb, l1, l2]
      · dec [cE_Zicfilp h, hop, hf, h7, h6, l1, l2]
  · dec [cE_Zicfilp h, hop, hf]; rfl
  · dec [cE_Zicfilp h, hop, hf]; rfl
  · dec [cE_Zicfilp h, hop, hf]; rfl
  · by_cases h7 : funct7 w = 0b0000000#7
    · dec [cE_Zicfilp h, hop, hf, h7, shamt6 w (by rw [h7]; decide)]; rfl
    · by_cases h7' : funct7 w = 0b0100000#7
      · dec [cE_Zicfilp h, hop, hf, h7', shamt6 w (by rw [h7']; decide)]; rfl
      · by_cases hb : (funct7 w).extractLsb' 0 1 = 0#1
        · have h6 : ¬ (funct7 w).extractLsb' 1 6 = 0#6 := fun h6 => h7 (hs.1 h6 hb)
          have h6' : ¬ (funct7 w).extractLsb' 1 6 = 0b010000#6 := fun h6 => h7' (hs.2 h6 hb)
          dec [cE_Zicfilp h, hop, hf, h7, h7', h6, h6', l1, l2]
        · dec [cE_Zicfilp h, hop, hf, h7, h7', hb, l1, l2]
  · dec [cE_Zicfilp h, hop, hf]; rfl
  · dec [cE_Zicfilp h, hop, hf]; rfl

theorem dec_op (hop : opcode w = 0b0110011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  by_cases h0 : funct7 w = 0b0000000#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      dec [cE_Zicfilp h, hop, hf, h0, Step32.decodeOp, ofOp] <;> rfl
  by_cases h1 : funct7 w = 0b0100000#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      dec [cE_Zicfilp h, hop, hf, h1, l1, l2, Step32.decodeOp, ofOp] <;> rfl
  by_cases h2 : funct7 w = 0b0000001#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      dec [cE_Zicfilp h, cE_M h, cE_Zmmul h, hop, hf, h2, l1, l2, Step32.decodeOp, ofOp] <;> rfl
  by_cases h3 : funct7 w = 0b0010000#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;>
      dec [cE_Zicfilp h, cE_Zba h.full, hop, hf, h3, l1, l2, Step32.decodeOp, ofOp] <;> rfl
  · dec [cE_Zicfilp h, hop, h0, h1, h2, h3, l1, l2, Step32.decodeOp]

theorem dec_fence (hop : opcode w = 0b0001111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  by_cases hf : funct3 w = 0b000#3
  · by_cases ht : w = 0x8330000F#32
    · dec [cE_Zicfilp h, hop, hf, eq_true ht]
    · dec [cE_Zicfilp h, hop, hf, ht]; rfl
  · have l3 := lit_ne3 w hf
    by_cases hf1 : funct3 w = 0b001#3
    · dec [cE_Zicfilp h, hop, hf1, cbo_ne w (by rw [hf1]; decide), l1, l3]
    by_cases hf2 : funct3 w = 0b010#3
    · by_cases hc : encdec_cbop_backwards_matches (immI w) = true
      · obtain ⟨o, ho⟩ := cbop_dec (immI w) s hc
        dec [cE_Zicfilp h, cE_Zicbom h.full, cE_Zicboz h.full, hop, hf2, hc, ho, l1, l3]
      · dec [cE_Zicfilp h, cE_Zicbom h.full, cE_Zicboz h.full, hop, hf2, hc, l1, l3]
    · dec [cE_Zicfilp h, hop, hf, hf1, cbo_ne w hf2, l1, l3]

theorem dec_amo (hop : opcode w = 0b0101111#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l1 := lit_ne w (by rw [hop]; decide)
  have l2 := lit_ne' w (by rw [hop]; decide)
  by_cases ha : encdec_amoop_backwards_matches (Sail.BitVec.extractLsb w 31 27) = true
  · by_cases hw : width_enc_wide_backwards_matches (funct3 w) = true
    · obtain ⟨o, ho⟩ := amoop_dec _ s ha
      obtain ⟨n, hn⟩ := width_wide_dec _ s hw
      dec [cE_Zicfilp h, hop, ha, hw, ho, hn, amo_no h, l1, l2]
    · dec [cE_Zicfilp h, hop, ha, hw, l1, l2]
  · dec [cE_Zicfilp h, hop, ha, l1, l2]

theorem dec_word (hop : opcode w = 0b0011011#7 ∨ opcode w = 0b0111011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  rcases hop with hop | hop
  · have l1 := lit_ne w (by rw [hop]; decide)
    have l2 := lit_ne' w (by rw [hop]; decide)
    dec [cE_Zicfilp h, cE_Zba h.full, cE_M h, cE_Zmmul h, hop, l1, l2]
  · have l1 := lit_ne w (by rw [hop]; decide)
    have l2 := lit_ne' w (by rw [hop]; decide)
    dec [cE_Zicfilp h, cE_Zba h.full, cE_M h, cE_Zmmul h, hop, l1, l2]

omit h in
theorem lit_two (e : w = 0x30200073#32) : ¬ w = 0x00100073#32 := by rw [e]; decide

omit h in
theorem lit_three (e : w = 0x10200073#32) : ¬ w = 0x00100073#32 ∧ ¬ w = 0x10500073#32 := by rw [e]; decide

theorem vm_no : run (virtual_memory_supported ()) s = .ok false s := by
  unfold virtual_memory_supported
  ev [cE_Sv32 h.full, cE_Sv39 h.full, cE_Sv48 h.full, cE_Sv57 h.full]

theorem dec_system (hop : opcode w = 0b1110011#7) : run (encdec_backwards w) s = .ok (official w) s := by
  have l2 := lit_ne' w (by rw [hop]; decide)
  by_cases hf : funct3 w = 0b000#3
  · by_cases e1 : w = 0x00000073#32
    · dec [cE_Zicfilp h, hop, hf, l2, eq_true e1]
    by_cases e2 : w = 0x30200073#32
    · dec [cE_Zicfilp h, hop, hf, l2, e1, eq_true e2, lit_two w e2]
    by_cases e3 : w = 0x10200073#32
    · dec [cE_Zicfilp h, hop, hf, l2, e1, e2, eq_true e3, lit_three w e3]
    by_cases e4 : w = 0x00100073#32
    · dec [cE_Zicfilp h, hop, hf, l2, e1, e2, e3, eq_true e4]
    by_cases e5 : w = 0x10500073#32
    · dec [cE_Zicfilp h, hop, hf, l2, e1, e2, e3, e4, eq_true e5]
    · dec [cE_Zicfilp h, vm_no h, hop, hf, l2, e1, e2, e3, e4, e5]
  · have l3 := lit_ne3 w hf
    rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf
    · contradiction
    all_goals dec [cE_Zicfilp h, cE_Zicsr h.full, cE_Zimop h.full, hop, hf, l2, l3]

/-- **The official decoder agrees with the plain one on every instruction word.** -/
theorem decode_official : run (encdec_backwards w) s = .ok (official w) s := by
  by_cases c1 : opcode w = 0b0110111#7
  · exact dec_lui h w c1
  by_cases c2 : opcode w = 0b0010111#7
  · exact dec_auipc h w c2
  by_cases c3 : opcode w = 0b1101111#7
  · exact dec_jal h w c3
  by_cases c4 : opcode w = 0b1100111#7
  · exact dec_jalr h w c4
  by_cases c5 : opcode w = 0b1100011#7
  · exact dec_branch h w c5
  by_cases c6 : opcode w = 0b0000011#7
  · exact dec_load h w c6
  by_cases c7 : opcode w = 0b0100011#7
  · exact dec_store h w c7
  by_cases c8 : opcode w = 0b0010011#7
  · exact dec_imm h w c8
  by_cases c9 : opcode w = 0b0110011#7
  · exact dec_op h w c9
  by_cases c10 : opcode w = 0b0001111#7
  · exact dec_fence h w c10
  by_cases c11 : opcode w = 0b1110011#7
  · exact dec_system h w c11
  by_cases c12 : opcode w = 0b0101111#7
  · exact dec_amo h w c12
  by_cases c13 : opcode w = 0b0011011#7
  · exact dec_word h w (.inl c13)
  by_cases c14 : opcode w = 0b0111011#7
  · exact dec_word h w (.inr c14)
  have l1 := lit_ne w c11
  have l2 := lit_ne' w c10
  dec [cE_Zicfilp h, uop_other c1 c2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, l1, l2]

end

end Link

#print axioms Link.decode_official
