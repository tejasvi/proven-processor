import Link.Arith
import Link.Decode

/-!
# Register instructions

`exec_op`, `exec_imm`, `exec_shift`, `exec_lui`, `exec_auipc`: the official `execute` writes the value of `Step32.alu` into the target register and
changes nothing else.  All values of all registers, no case left out: the division by zero and the one overflow are inside.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

section
variable {s : OState} (h : Good s)
include h

/-- What `execute` does for an instruction that puts one value into a register. -/
theorem put_run (rd : BitVec 5) (v v' : BitVec 32) (e : v = v') :
    run (wX_bits (rg rd) v >>= fun _ => pure RETIRE_SUCCESS) s = .ok (.Retire_Success ()) (wx s rd v') := by
  rw [run_bind, wX_run, bind_ok, e]; rfl

theorem exec_mul (rd a b : BitVec 5) (o : mul_op) (v : BitVec 32)
    (e : (mult_to_bits_half (l := 32) o.signed_rs1 o.signed_rs2 (xval s a) (xval s b) o.result_part : BitVec 32) = v) :
    run (execute_MUL (rg b) (rg a) (rg rd) o) s = .ok (.Retire_Success ()) (wx s rd v) := by
  unfold execute_MUL
  rw [run_bind, rX_run h.full, bind_ok, run_bind, rX_run h.full, bind_ok]
  exact put_run h rd _ v e

theorem exec_op (op : Step32.Alu) (rd a b : BitVec 5) :
    run (execute (ofOp op rd a b)) s = .ok (.Retire_Success ()) (wx s rd (Step32.alu op (xval s a) (xval s b))) := by
  cases op
  case mul => exact exec_mul h rd a b _ _ (mul_low _ _)
  case mulh => exact exec_mul h rd a b _ _ (mulh_eq _ _)
  case mulhsu => exact exec_mul h rd a b _ _ (mulhsu_eq _ _)
  case mulhu => exact exec_mul h rd a b _ _ (mulhu_eq _ _)
  all_goals
    unfold execute ofOp
    ev [execute_RTYPE, execute_DIV, execute_REM, execute_ZBA_RTYPE, rX_run h.full, wX_run, RETIRE_SUCCESS, Step32.alu, slt_eq, sltu_eq,
      bits_trunc]
  case sll => rw [← sll_eq]; rfl
  case srl => rw [← srl_eq]; rfl
  case sra => rw [← sra_eq]; rfl
  case sh1add => rfl
  case sh2add => rfl
  case sh3add => rfl
  case div =>
    congr 2
    by_cases hb : xval s b = 0#32
    · have : (xval s b).toInt = 0 := (toInt_zero_iff _).2 hb
      simp only [hb, Step32.ofInt, Functions.xlen]; rfl
    · have hb' : ¬ (xval s b).toInt = 0 := fun e => hb ((toInt_zero_iff _).1 e)
      have := quot_eq (xval s a) (xval s b)
      simp [hb, hb', Step32.ofInt, Functions.xlen]
      exact this
  case divu =>
    congr 2
    by_cases hb : xval s b = 0#32
    · simp [hb, Step32.ofInt, BitVec.toNatInt]
    · have hb' : ¬ (xval s b).toNat = 0 := fun e => hb ((toNat_zero_iff _).1 (by exact_mod_cast e))
      simp [hb, hb', Step32.ofInt, BitVec.toNatInt, Int.tdiv_eq_ediv_of_nonneg]
  case rem =>
    congr 2
    by_cases hb : xval s b = 0#32
    · simp [hb]
    · have hb' : ¬ (xval s b).toInt = 0 := fun e => hb ((toInt_zero_iff _).1 e)
      simp [hb, hb', Step32.ofInt]
  case remu =>
    congr 2
    by_cases hb : xval s b = 0#32
    · simp [hb, BitVec.toNatInt]
    · have hb' : ¬ (xval s b).toNat = 0 := fun e => hb ((toNat_zero_iff _).1 (by exact_mod_cast e))
      simp [hb, hb', Step32.ofInt, BitVec.toNatInt, Int.tmod_eq_emod_of_nonneg]

theorem exec_imm (op : Step32.Alu) (hop : op ∈ [Step32.Alu.add, .slt, .sltu, .xor, .or, .and]) (rd a : BitVec 5) (imm : BitVec 12) :
    run (execute (ofImm op rd a imm)) s = .ok (.Retire_Success ()) (wx s rd (Step32.alu op (xval s a) (imm.signExtend 32))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold execute ofImm
     ev [execute_ITYPE, rX_run h.full, wX_run, RETIRE_SUCCESS, Step32.alu, slt_eq, sltu_eq, sign_extend, Sail.BitVec.signExtend])

omit h in
theorem low5_shamt (r : BitVec 5) : Sail.BitVec.extractLsb (0#1 ++ r) 4 0 = r := by revert r; decide

omit h in
theorem shamt_mod (r : BitVec 5) : (r.setWidth 32).toNat % 32 = r.toNat := by revert r; decide

theorem exec_shift (op : Step32.Alu) (hop : op ∈ [Step32.Alu.sll, .srl, .sra]) (rd a : BitVec 5) (sh : BitVec 5) :
    run (execute (ofShift op rd a sh)) s = .ok (.Retire_Success ()) (wx s rd (Step32.alu op (xval s a) (sh.setWidth 32))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · unfold execute ofShift
    ev [execute_SHIFTIOP, rX_run h.full, wX_run, RETIRE_SUCCESS, Step32.alu, shamt_mod]
    show EStateM.Result.ok _ (wx s rd (shift_bits_left _ (Sail.BitVec.extractLsb (0#1 ++ sh) 4 0))) = _
    rw [low5_shamt, shift_bits_left, BitVec.shiftLeft_eq']
  · unfold execute ofShift
    ev [execute_SHIFTIOP, rX_run h.full, wX_run, RETIRE_SUCCESS, Step32.alu, shamt_mod]
    show EStateM.Result.ok _ (wx s rd (shift_bits_right _ (Sail.BitVec.extractLsb (0#1 ++ sh) 4 0))) = _
    rw [low5_shamt, shift_bits_right, BitVec.ushiftRight_eq']
  · unfold execute ofShift
    ev [execute_SHIFTIOP, rX_run h.full, wX_run, RETIRE_SUCCESS, Step32.alu, shamt_mod]
    show EStateM.Result.ok _ (wx s rd (shift_bits_right_arith _ (Sail.BitVec.extractLsb (0#1 ++ sh) 4 0))) = _
    rw [low5_shamt]; rfl

theorem exec_lui (rd : BitVec 5) (imm : BitVec 20) :
    run (execute (.UTYPE (imm, rg rd, .LUI))) s = .ok (.Retire_Success ()) (wx s rd (imm ++ 0#12)) := by
  unfold execute
  ev [execute_UTYPE, wX_run, RETIRE_SUCCESS]
  congr 2
  exact sext_self _

theorem exec_auipc (rd : BitVec 5) (imm : BitVec 20) :
    run (execute (.UTYPE (imm, rg rd, .AUIPC))) s = .ok (.Retire_Success ()) (wx s rd (val s PC + (imm ++ 0#12))) := by
  unfold execute
  ev [execute_UTYPE, get_arch_pc, run_read h.full, wX_run, RETIRE_SUCCESS]
  congr 3
  exact sext_self _

end

end Link

#print axioms Link.exec_op
#print axioms Link.exec_imm
#print axioms Link.exec_shift
#print axioms Link.exec_auipc
