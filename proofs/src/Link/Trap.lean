import Link.ExecStore

/-!
# Interrupt look-up and trap entry

With interrupts off no interrupt is taken.  An exception writes its code to `mcause`, the address of the instruction to `mepc` and goes to the trap vector;
`x1`..`x31` and the memory stay as they are.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

theorem cb_mip (v : BitVec 32) (s : OState) : run (csr_name_write_callback "mip" v) s = .ok () s := by rfl
theorem cb_mcause (v : BitVec 32) (s : OState) : run (csr_name_write_callback "mcause" v) s = .ok () s := by rfl
theorem cb_mtval (v : BitVec 32) (s : OState) : run (csr_name_write_callback "mtval" v) s = .ok () s := by rfl
theorem cb_mepc (v : BitVec 32) (s : OState) : run (csr_name_write_callback "mepc" v) s = .ok () s := by rfl

/-! Reading a register, one rule for each name: with the type written out the simplifier can use the rule on states that are still being built. -/
theorem rr_medeleg {s : OState} (h : Full s) : @run (BitVec 64) (readReg medeleg) s = .ok (val s medeleg) s := run_read h medeleg
theorem rr_hedeleg {s : OState} (h : Full s) : @run (BitVec 64) (readReg hedeleg) s = .ok (val s hedeleg) s := run_read h hedeleg
theorem rr_mcause {s : OState} (h : Full s) : @run (BitVec 32) (readReg mcause) s = .ok (val s mcause) s := run_read h mcause
theorem rr_mstatus {s : OState} (h : Full s) : @run (BitVec 64) (readReg mstatus) s = .ok (val s mstatus) s := run_read h mstatus
theorem rr_cur_privilege {s : OState} (h : Full s) : @run (Privilege) (readReg cur_privilege) s = .ok (val s cur_privilege) s := run_read h cur_privilege
theorem rr_mtval {s : OState} (h : Full s) : @run (BitVec 32) (readReg mtval) s = .ok (val s mtval) s := run_read h mtval
theorem rr_mepc {s : OState} (h : Full s) : @run (BitVec 32) (readReg mepc) s = .ok (val s mepc) s := run_read h mepc
theorem rr_mtvec {s : OState} (h : Full s) : @run (BitVec 32) (readReg mtvec) s = .ok (val s mtvec) s := run_read h mtvec
theorem rr_PC {s : OState} (h : Full s) : @run (BitVec 32) (readReg PC) s = .ok (val s PC) s := run_read h PC
theorem rr_nextPC {s : OState} (h : Full s) : @run (BitVec 32) (readReg nextPC) s = .ok (val s nextPC) s := run_read h nextPC
theorem rr_hart_state {s : OState} (h : Full s) : @run (HartState) (readReg hart_state) s = .ok (val s hart_state) s := run_read h hart_state
theorem rr_minstret_increment {s : OState} (h : Full s) : @run (Bool) (readReg minstret_increment) s = .ok (val s minstret_increment) s := run_read h minstret_increment
theorem rr_minstret {s : OState} (h : Full s) : @run (BitVec 64) (readReg minstret) s = .ok (val s minstret) s := run_read h minstret
theorem rr_mip {s : OState} (h : Full s) : @run (BitVec 32) (readReg mip) s = .ok (val s mip) s := run_read h mip
theorem rr_elp {s : OState} (h : Full s) : @run (BitVec 1) (readReg elp) s = .ok (val s elp) s := run_read h elp
theorem rr_misa {s : OState} (h : Full s) : @run (BitVec 32) (readReg misa) s = .ok (val s misa) s := run_read h misa

theorem cb_long (v : BitVec 64) (s : OState) : run (long_csr_write_callback "mstatus" "mstatush" v) s = .ok () s := by rfl

section
variable {s : OState} (h : Good s)
include h

theorem ext_int_run (x : BitVec 32) : ∃ v, run (external_interrupts_pending x) s = .ok v s := by
  have e2 : plat_have_sig = false := rfl
  unfold external_interrupts_pending
  ev [e2]
  exact ⟨_, rfl⟩

theorem read_mip_run : ∃ v, run (read_mip .IncludePlatformInterrupts) s = .ok v s := by
  obtain ⟨x, hx⟩ := ext_int_run h (val s hgeie)
  unfold read_mip
  ev [run_read h.full, cE_S h.full, hx]
  exact ⟨_, rfl⟩

theorem update_mip_run : ∃ v, run (update_mip ()) s = .ok () (wr s mip v) := by
  have e1 : plat_have_clint = false := rfl
  have e2 : plat_have_sig = false := rfl
  unfold update_mip get_mtime get_hart_mtimecmp machine_software_interrupt_pending
  ev [run_read h.full, cE_H h.full, cE_Sstc h.full, e1, e2]
  generalize supported_interrupts_mask _ = v
  refine ⟨v, ?_⟩
  have g : Good (wr s mip v) := Good.wr h (r := mip) v rfl
  obtain ⟨x, hx⟩ := read_mip_run g
  ev [run_read g.full, hx, cb_mip]
  split <;> rfl

theorem dispatch_run : run (dispatchInterrupt .Machine) s = .ok none s := by
  obtain ⟨x, hx⟩ := read_mip_run h
  have e : (_get_Mstatus_MIE (val s mstatus) == 1#1) = false := by rw [h.mie]; rfl
  have m1 : (Privilege.Machine == Privilege.Machine) = true := rfl
  have m2 : (bne Privilege.Machine Privilege.Machine) = false := rfl
  have m3 : (Privilege.Machine == Privilege.Supervisor) = false := rfl
  have m4 : (Privilege.Machine == Privilege.User) = false := rfl
  unfold dispatchInterrupt getPendingSet
  ev [run_read h.full, cE_S h.full, hx, e, m1, m2, m3, m4, mvs, mvu]

theorem inc_run : ∃ b, run (should_inc_minstret .Machine) s = .ok b s := by
  unfold should_inc_minstret
  ev [run_read h.full]
  exact ⟨_, rfl⟩

/-- The code that an exception leaves in `mcause`. -/
def codeOf (e : ExceptionType) : BitVec 32 := (exceptionType_bits_forwards e).setWidth 32

/-- What an exception leaves behind: cause, address, machine mode, the trap vector; the registers `x1`..`x31` and the memory are untouched. -/
structure Trapped (s s' : OState) (e : ExceptionType) (pc : BitVec 32) (vec : BitVec 32) : Prop where
  full : Full s'
  cause : val s' mcause = codeOf e
  epc : val s' mepc = pc
  priv : val s' cur_privilege = .Machine
  hart : val s' hart_state = val s hart_state
  vector : vec = _get_Mtvec_Base (val s mtvec) ++ 0b00#2
  x : ∀ r, xval s' r = xval s r
  mem : s'.mem = s.mem

omit h in
/-- Writing the interrupt bit (0) and the 31 bits below it leaves the code alone, whatever was there before. -/
theorem cause_bits (c : BitVec 32) (k : BitVec 6) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange c 31 31 (0#1)) 30 0 (k.setWidth 31) = k.setWidth 32 := by
  have m1 : ~~~(((BitVec.allOnes 1).zeroExtend 32) <<< 31) = 0x7FFFFFFF#32 := by decide
  have m2 : ~~~(((BitVec.allOnes 31).zeroExtend 32) <<< 0) = 0x80000000#32 := by decide
  have z : ((0#1).zeroExtend 32) <<< 31 = 0#32 := by decide
  have mm : (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 := by decide
  show (~~~(((BitVec.allOnes 31).zeroExtend 32) <<< 0) &&& ((~~~(((BitVec.allOnes 1).zeroExtend 32) <<< 31) &&& c) ||| ((0#1).zeroExtend 32) <<< 31))
    ||| ((k.setWidth 31).zeroExtend 32) <<< 0 = _
  rw [m1, m2, z, BitVec.or_zero, ← BitVec.and_assoc, mm, BitVec.zero_and, BitVec.zero_or, BitVec.shiftLeft_zero]
  revert k; decide

omit h in
theorem virt_run (hf : Full s) (hp : val s cur_privilege = .Machine) : run (inVirtualPrivilege ()) s = .ok false s := by
  unfold inVirtualPrivilege
  ev [run_read hf, hp, virt_no]

theorem trap_entry (e : ExceptionType) (i pc : BitVec 32) :
    ∃ s' vec, run (exception_handler .Machine (ctx e i) pc) s = .ok vec s' ∧ Trapped s s' e pc vec := by
  have p1 : get_config_print_exception () = false := rfl
  have p2 : get_config_print_interrupt () = false := rfl
  have z1 : hartSupports extension.Ext_Zicfilp = false := by simp [hartSupports]
  have c1 (c : BitVec 32) : tvec_addr (val s mtvec) c = some (_get_Mtvec_Base (val s mtvec) ++ 0b00#2) := by
    unfold tvec_addr; rw [h.tvec]
  unfold exception_handler exception_delegatee trap_handler track_trap prepare_trap_vector
  ev [rr_medeleg, rr_hedeleg, rr_mcause, rr_mstatus, rr_cur_privilege, rr_mtval, rr_mepc, rr_mtvec,
    h.full, Full.wr, @cE_S, @cE_H, h.priv, virt_run, p1, p2, z1, ite_self, cb_long, cb_mcause, cb_mtval, cb_mepc,
    val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true, c1]
  refine ⟨_, _, rfl, ?_⟩
  constructor
  · simp (config := { maxDischargeDepth := 60 }) only [Full.wr, h.full]
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    exact cause_bits _ _
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · rfl
  · intro r
    rw [xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl,
      xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl]
  · rfl

end

end Link
