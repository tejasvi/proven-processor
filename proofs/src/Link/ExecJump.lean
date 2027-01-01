import Link.ExecAlu

/-!
# Jumps, branches, fence, environment calls

A jump with an aligned target sets `nextPC` (and the link register); a jump with a target that is not a multiple of 4 raises the exception
"instruction address misaligned" and changes nothing.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

/-- The description that goes with an exception. -/
def ctx (e : ExceptionType) (info : BitVec 32) : ExceptionContext :=
  { trap := e, excinfo_is_gva := false, excinfo := info, excinfo2 := none, excinst := none, ext := none }

/-- Bit 0 and bit 1 of an address, as the official model reads them. -/
theorem access0 (a : BitVec 32) (h : a.getLsbD 0 = false) : BitVec.access a 0 = 0#1 := by
  unfold Sail.BitVec.access
  have : a[0]! = false := by simpa [BitVec.getLsbD_eq_getElem] using h
  rw [this]; rfl

theorem access1 (a : BitVec 32) : bit_to_bool (BitVec.access a 1) = a.getLsbD 1 := by
  unfold Sail.BitVec.access
  have : a[1]! = a.getLsbD 1 := by simp [BitVec.getLsbD_eq_getElem]
  rw [this]; cases a.getLsbD 1 <;> rfl

theorem mod4 (a : BitVec 32) (h : a.getLsbD 0 = false) : a.toNat % 4 = 0 ↔ a.getLsbD 1 = false := by
  have h0 : a.toNat % 2 = 0 := by
    have := BitVec.getLsbD (x := a) (i := 0)
    simp only [BitVec.getLsbD, Nat.testBit_zero] at h
    simpa using h
  constructor
  · intro h4
    simp only [BitVec.getLsbD, Nat.testBit_succ, Nat.testBit_zero]
    have : a.toNat / 2 % 2 = 0 := by omega
    simp [this]
  · intro h1
    simp only [BitVec.getLsbD, Nat.testBit_succ, Nat.testBit_zero] at h1
    have : a.toNat / 2 % 2 = 0 := by simpa using h1
    omega

section
variable {s : OState} (h : Good s)
include h

theorem excctx_run (e : ExceptionType) (info : BitVec 32) : run (exception_context e info) s = .ok (ctx e info) s := by
  unfold exception_context inVirtualPrivilege
  ev [run_read h.full, h.priv]
  rfl

theorem trap_run (c : ExceptionContext) : run (trap c) s = .ok (.Trap (.Machine, c, val s PC)) s := by
  unfold trap
  ev [run_read h.full, h.priv]

theorem setnext_run (t : BitVec 32) : run (set_next_pc t) s = .ok () (wr s nextPC t) := by
  unfold set_next_pc
  ev []

theorem jump_run (t : BitVec 32) (h0 : t.getLsbD 0 = false) :
    run (jump_to t) s = if t.toNat % 4 = 0 then .ok (.Retire_Success ()) (wr s nextPC t)
      else .ok (.Trap (.Machine, ctx (.E_Fetch_Addr_Align ()) t, val s PC)) s := by
  unfold jump_to ext_control_check_pc
  by_cases h1 : t.getLsbD 1 = false
  · have := (mod4 t h0).2 h1
    ev [access0 t h0, access1, h1, cE_Zca h.full, setnext_run h, RETIRE_SUCCESS, beq_self_eq_true, this]
  · have h4 : ¬ t.toNat % 4 = 0 := fun e => h1 ((mod4 t h0).1 e)
    have h1' : t.getLsbD 1 = true := by simpa using h1
    ev [access0 t h0, access1, h1', cE_Zca h.full, excctx_run h, trap_run h, beq_self_eq_true, h4]

theorem exec_jal (rd : BitVec 5) (off : BitVec 21) (h0 : (val s PC + off.signExtend 32).getLsbD 0 = false) :
    run (execute (.JAL (off, rg rd))) s =
      if (val s PC + off.signExtend 32).toNat % 4 = 0 then
        .ok (.Retire_Success ()) (wx (wr s nextPC (val s PC + off.signExtend 32)) rd (val s nextPC))
      else .ok (.Trap (.Machine, ctx (.E_Fetch_Addr_Align ()) (val s PC + off.signExtend 32), val s PC)) s := by
  unfold execute
  by_cases h4 : (val s PC + off.signExtend 32).toNat % 4 = 0
  · ev [execute_JAL, get_next_pc, run_read h.full, sign_extend, Sail.BitVec.signExtend, jump_run h _ h0, h4, wX_run]
  · ev [execute_JAL, get_next_pc, run_read h.full, sign_extend, Sail.BitVec.signExtend, jump_run h _ h0, h4, wX_run]

theorem elp_run (r : regidx) : run (update_elp_state r) s = .ok () s := by
  unfold update_elp_state
  ev [cE_Zicfilp h]

/-- Clearing bit 0. -/
theorem clear0 (t : BitVec 32) : BitVec.update t 0 0#1 = t &&& ~~~1#32 := by
  have m : ~~~((BitVec.allOnes 1).zeroExtend 32 <<< 0) = ~~~1#32 := by decide
  have z : ((0#1).zeroExtend 32 <<< 0) = 0#32 := by decide
  show (~~~((BitVec.allOnes 1).zeroExtend 32 <<< 0) &&& t) ||| ((0#1).zeroExtend 32 <<< 0) = _
  rw [m, z, BitVec.or_zero, BitVec.and_comm]

theorem clear0_bit (t : BitVec 32) : (t &&& ~~~1#32).getLsbD 0 = false := by simp

theorem exec_jalr (rd a : BitVec 5) (imm : BitVec 12) :
    run (execute (.JALR (imm, rg a, rg rd))) s =
      let t := (xval s a + imm.signExtend 32) &&& ~~~1#32
      if t.toNat % 4 = 0 then .ok (.Retire_Success ()) (wx (wr s nextPC t) rd (val s nextPC))
      else .ok (.Trap (.Machine, ctx (.E_Fetch_Addr_Align ()) t, val s PC)) s := by
  unfold execute
  have hb := clear0_bit h (xval s a + imm.signExtend 32)
  by_cases h4 : ((xval s a + imm.signExtend 32) &&& ~~~1#32).toNat % 4 = 0
  · ev [execute_JALR, elp_run h, get_next_pc, run_read h.full, rX_run h.full, sign_extend, Sail.BitVec.signExtend, clear0 h, jump_run h _ hb, h4, wX_run]
  · ev [execute_JALR, elp_run h, get_next_pc, run_read h.full, rX_run h.full, sign_extend, Sail.BitVec.signExtend, clear0 h, jump_run h _ hb, h4, wX_run]

theorem exec_branch (c : Step32.Cond) (a b : BitVec 5) (off : BitVec 13) (h0 : (val s PC + off.signExtend 32).getLsbD 0 = false) :
    run (execute (.BTYPE (off, rg b, rg a, ofCond c))) s =
      if Step32.cond c (xval s a) (xval s b) then
        if (val s PC + off.signExtend 32).toNat % 4 = 0 then .ok (.Retire_Success ()) (wr s nextPC (val s PC + off.signExtend 32))
        else .ok (.Trap (.Machine, ctx (.E_Fetch_Addr_Align ()) (val s PC + off.signExtend 32), val s PC)) s
      else .ok (.Retire_Success ()) s := by
  have e1 : (xval s a == xval s b) = Step32.cond .eq (xval s a) (xval s b) := by
    show _ = decide _
    by_cases e : xval s a = xval s b <;> simp [e]
  have e2 : (xval s a != xval s b) = Step32.cond .ne (xval s a) (xval s b) := by
    show _ = decide _
    by_cases e : xval s a = xval s b <;> simp [e]
  have e3 : zopz0zI_s (xval s a) (xval s b) = Step32.cond .lt (xval s a) (xval s b) := rfl
  have e4 : zopz0zKzJ_s (xval s a) (xval s b) = Step32.cond .ge (xval s a) (xval s b) := rfl
  have e5 : zopz0zI_u (xval s a) (xval s b) = Step32.cond .ltu (xval s a) (xval s b) := by
    show decide _ = decide _; simp [BitVec.toNatInt]
  have e6 : zopz0zKzJ_u (xval s a) (xval s b) = Step32.cond .geu (xval s a) (xval s b) := by
    show decide _ = decide _; simp [BitVec.toNatInt]
  unfold execute
  by_cases hc : Step32.cond c (xval s a) (xval s b) = true
  · by_cases h4 : (val s PC + off.signExtend 32).toNat % 4 = 0
    · cases c <;> unfold ofCond <;> ev [execute_BTYPE, run_read h.full, rX_run h.full, sign_extend, Sail.BitVec.signExtend, e1, e2, e3, e4, e5, e6, hc,
        jump_run h _ h0, h4]
    · cases c <;> unfold ofCond <;> ev [execute_BTYPE, run_read h.full, rX_run h.full, sign_extend, Sail.BitVec.signExtend, e1, e2, e3, e4, e5, e6, hc,
        jump_run h _ h0, h4]
  · cases c <;> unfold ofCond <;> ev [execute_BTYPE, run_read h.full, rX_run h.full, sign_extend, Sail.BitVec.signExtend, e1, e2, e3, e4, e5, e6, hc,
        RETIRE_SUCCESS]

theorem exec_ecall : run (execute (.ECALL ())) s = .ok (.Trap (.Machine, ctx (.E_M_EnvCall ()) 0#32, val s PC)) s := by
  unfold execute
  ev [execute_ECALL, run_read h.full, h.priv, trap_run h]
  rfl

theorem exec_ebreak : run (execute (.EBREAK ())) s =
    .ok (.Trap (.Machine, ctx (.E_Breakpoint .Brk_Software) (val s PC), val s PC)) s := by
  unfold execute
  ev [execute_EBREAK, run_read h.full, excctx_run h, trap_run h]

theorem exec_illegal (w : BitVec 32) : run (execute (.ILLEGAL w)) s = .ok (.Illegal_Instruction ()) s := by
  unfold execute
  ev [execute_ILLEGAL]

theorem exec_fence_tso : run (execute (.FENCE_TSO ())) s = .ok (.Retire_Success ()) s := by
  unfold execute
  ev [execute_FENCE_TSO]
  rfl

theorem fiom_run : run (is_fiom_active ()) s = .ok false s := by
  unfold is_fiom_active
  ev [run_read h.full, h.priv]

theorem exec_fence (fm pr su : BitVec 4) (a b : regidx) : run (execute (.FENCE (fm, pr, su, a, b))) s = .ok (.Retire_Success ()) s := by
  have two (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by revert x; decide
  show run (execute_FENCE fm pr su a b) s = _
  unfold execute_FENCE
  rw [run_bind, fiom_run h, bind_ok]
  simp only []
  generalize Sail.BitVec.extractLsb (effective_fence_set pr false) 1 0 = x
  generalize Sail.BitVec.extractLsb (effective_fence_set su false) 1 0 = y
  rcases two x with rfl | rfl | rfl | rfl <;> rcases two y with rfl | rfl | rfl | rfl <;> rfl

theorem exec_fencei (imm : BitVec 12) (a b : regidx) : run (execute (.FENCEI (imm, a, b))) s = .ok (.Retire_Success ()) s := by
  unfold execute
  ev [execute_FENCEI]
  rfl

theorem exec_sret : run (execute (.SRET ())) s = .ok (.Illegal_Instruction ()) s := by
  unfold execute
  ev [execute_SRET, run_read h.full, h.priv, cE_S h.full]

end

end Link

#print axioms Link.exec_jal
#print axioms Link.exec_jalr
#print axioms Link.exec_branch
#print axioms Link.exec_fence
