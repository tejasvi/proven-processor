import Link.Trap

/-!
# One step

`Rel σ s`: the official state `s` shows the plain state `σ`.  `official_step`: from related states the official step function does exactly what `Step32.step` says.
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

/-- The official state shows the plain state: same registers, same program counter, same bytes in the memory map. -/
structure Rel (σ : Step32.State) (s : OState) : Prop where
  good : Good s
  x : ∀ r, xval s r = σ.x r
  pc : val s PC = σ.pc
  mem : MemRel σ.mem s

theorem Rel.wr {σ : Step32.State} {s : OState} (h : Rel σ s) {r : Register} (v : RegisterType r) (hf : fixed r = false) (hx : xnum r = 0#5)
    (hp : r ≠ PC) : Rel σ (wr s r v) where
  good := h.good.wr v hf
  x q := by rw [xval_wr _ _ _ _ hx]; exact h.x q
  pc := by rw [val_wr_ne _ _ hp]; exact h.pc
  mem := h.mem

/-- The word at the program counter. -/
def cur (σ : Step32.State) : BitVec 32 := word σ.mem 4 σ.pc

theorem cur_eq (σ : Step32.State) : cur σ = σ.load32 σ.pc := rfl

theorem not_lpad (w : BitVec 32) : is_lpad_instruction (official w) = false := by
  unfold official
  split
  · split
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ => rfl
    case _ op _ _ _ _ => cases op <;> rfl
    case _ op _ _ _ _ => cases op <;> rfl
    case _ op _ _ _ _ => cases op <;> rfl
    case _ => split; · rfl
              split <;> rfl
    case _ => rfl
    case _ => rfl
  · split <;> rfl
  · split <;> rfl

section
variable {σ : Step32.State} {s : OState} (h : Rel σ s)
include h

theorem lp_run : run (is_landing_pad_expected ()) s = .ok false s := by
  unfold is_landing_pad_expected
  have e : (val s Register.elp == landing_pad_bits_backwards .LP_EXPECTED) = false := by rw [h.good.elp]; rfl
  ev [run_read h.good.full, e]

/-- What `run_hart_active` does at a program counter without an instruction. -/
theorem active_nofetch (n : Nat) (hc : ¬ (σ.pc.toNat % 4 = 0 ∧ Step32.isCode σ.pc = true)) :
    run (run_hart_active n) s = .ok (.Step_Fetch_Failure
      (ctx (if σ.pc.toNat % 4 = 0 then .E_Fetch_Access_Fault () else .E_Fetch_Addr_Align ()) σ.pc)) s := by
  have g := h.good
  have hf := fetch_run g h.mem
  rw [h.pc] at hf
  unfold run_hart_active
  by_cases hal : σ.pc.toNat % 4 = 0
  · have hcc : ¬ Step32.isCode σ.pc = true := fun e => hc ⟨hal, e⟩
    ev [run_read g.full, g.priv, dispatch_run g, hf, hal, hcc, ne_eq, not_true_eq_false, ext_fetch_hook]
  · ev [run_read g.full, g.priv, dispatch_run g, hf, hal, ne_eq, not_false_eq_true, ext_fetch_hook]

/-- What `run_hart_active` does with an instruction word. -/
theorem active_word (n : Nat) (hal : σ.pc.toNat % 4 = 0) (hc : Step32.isCode σ.pc = true) (hl : (cur σ).extractLsb' 0 2 = 0b11#2)
    (r : ExecutionResult) (s' : OState) (he : run (execute (official (cur σ))) (wr s nextPC (σ.pc + 4#32)) = .ok r s')
    (hr : ∀ i, r ≠ .ExecuteAs i) :
    run (run_hart_active n) s = .ok (.Step_Execute (r, cur σ)) s' := by
  have g := h.good
  have hf := fetch_run g h.mem
  rw [h.pc] at hf
  have hf' : fetched (word σ.mem 4 σ.pc) = .F_Base (cur σ) := by unfold fetched; exact ite_eq_left hl
  have p1 : get_config_print_instr () = false := rfl
  have lpad := not_lpad (cur σ)
  have e4 : BitVec.addInt (val s PC) 4 = σ.pc + 4#32 := by rw [h.pc]; rfl
  have ze : (zero_extend (m := 32) (cur σ) : BitVec 32) = cur σ := BitVec.setWidth_eq _
  unfold run_hart_active
  ev [run_read g.full, g.priv, dispatch_run g, hf, hf', hal, hc, ne_eq, not_true_eq_false, ext_fetch_hook, p1, ext_decode, decode_official g, lp_run h, lpad, e4, he, ze]

/-- A word whose two low bits are not 11 is taken for a 16-bit instruction and, without compressed instructions, is illegal. -/
theorem active_rvc (n : Nat) (hal : σ.pc.toNat % 4 = 0) (hc : Step32.isCode σ.pc = true) (hl : (cur σ).extractLsb' 0 2 ≠ 0b11#2) :
    ∃ bits, run (run_hart_active n) s = .ok (.Step_Execute (.Illegal_Instruction (), bits)) s := by
  have g := h.good
  have hf := fetch_run g h.mem
  rw [h.pc] at hf
  have hf' : fetched (word σ.mem 4 σ.pc) = .F_RVC ((cur σ).extractLsb' 0 16) := by unfold fetched; exact ite_eq_right hl
  have p1 : get_config_print_instr () = false := rfl
  unfold run_hart_active
  ev [run_read g.full, g.priv, dispatch_run g, hf, hf', hal, hc, ne_eq, not_true_eq_false, ext_fetch_hook, p1, lp_run h, cE_Zca g.full]
  exact ⟨_, rfl⟩

omit h in
/-- The end of a step whose instruction is done. -/
def done (s : OState) : OState :=
  if val s minstret_increment = true then wr (wr s PC (val s nextPC)) minstret (BitVec.addInt (val s minstret) 1) else wr s PC (val s nextPC)

omit h in
theorem try_retire (g : Good s) (n : Nat) (b : Bool) (w : BitVec 32) (v : BitVec 32) (c : Bool) (s3 : OState)
    (hu : run (update_mip ()) s = .ok () (wr s mip v)) (hi : run (should_inc_minstret .Machine) (wr s mip v) = .ok c (wr s mip v))
    (hact : run (run_hart_active n) (wr (wr s mip v) minstret_increment c) = .ok (.Step_Execute (.Retire_Success (), w)) s3) (g3 : Good s3) :
    run (try_step n b) s = .ok false (done s3) := by
  have g1 : Good (wr s mip v) := Good.wr g (r := mip) v rfl
  have g2 : Good (wr (wr s mip v) minstret_increment c) := Good.wr g1 (r := minstret_increment) c rfl
  have r1 : get_config_rvfi () = false := rfl
  unfold try_step tick_pc
  ev [hu, run_read g1.full, g1.priv, hi, run_read g2.full, g2.active, hact, run_read g3.full, g3.active, hart_is_active,
    rr_PC, rr_minstret_increment, rr_minstret, g3.full, Full.wr, r1, val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  unfold done
  split <;> rfl

omit h in
/-- The end of a step whose instruction trapped. -/
def trapped (s : OState) (vec : BitVec 32) : OState := wr (wr s nextPC vec) PC vec

omit h in
theorem try_trap (g : Good s) (n : Nat) (b : Bool) (w : BitVec 32) (v : BitVec 32) (c : Bool) (s3 s4 : OState) (e : ExceptionType) (i pc vec : BitVec 32)
    (hu : run (update_mip ()) s = .ok () (wr s mip v)) (hi : run (should_inc_minstret .Machine) (wr s mip v) = .ok c (wr s mip v))
    (hact : run (run_hart_active n) (wr (wr s mip v) minstret_increment c) = .ok (.Step_Execute (.Trap (.Machine, ctx e i, pc), w)) s3) (g3 : Good s3)
    (ht : run (exception_handler .Machine (ctx e i) pc) s3 = .ok vec s4) (h4 : Trapped s3 s4 e pc vec) :
    run (try_step n b) s = .ok false (trapped s4 vec) := by
  have g1 : Good (wr s mip v) := Good.wr g (r := mip) v rfl
  have g2 : Good (wr (wr s mip v) minstret_increment c) := Good.wr g1 (r := minstret_increment) c rfl
  have r1 : get_config_rvfi () = false := rfl
  have a4 : val s4 hart_state = .HART_ACTIVE () := by rw [h4.hart]; exact g3.active
  unfold try_step tick_pc set_next_pc
  ev [hu, run_read g1.full, g1.priv, hi, run_read g2.full, g2.active, hact, ht, a4,
    rr_PC, rr_nextPC, rr_minstret_increment, rr_hart_state, h4.full, Full.wr, r1, val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  rfl

omit h in
theorem try_illegal (g : Good s) (n : Nat) (b : Bool) (w : BitVec 32) (v : BitVec 32) (c : Bool) (s3 s4 : OState) (vec : BitVec 32)
    (hu : run (update_mip ()) s = .ok () (wr s mip v)) (hi : run (should_inc_minstret .Machine) (wr s mip v) = .ok c (wr s mip v))
    (hact : run (run_hart_active n) (wr (wr s mip v) minstret_increment c) = .ok (.Step_Execute (.Illegal_Instruction (), w)) s3) (g3 : Good s3)
    (pc : BitVec 32) (hp : val s3 PC = pc)
    (ht : run (exception_handler .Machine (ctx (.E_Illegal_Instr ()) w) pc) s3 = .ok vec s4)
    (h4 : Trapped s3 s4 (.E_Illegal_Instr ()) pc vec) :
    run (try_step n b) s = .ok false (trapped s4 vec) := by
  subst hp
  have g1 : Good (wr s mip v) := Good.wr g (r := mip) v rfl
  have g2 : Good (wr (wr s mip v) minstret_increment c) := Good.wr g1 (r := minstret_increment) c rfl
  have r1 : get_config_rvfi () = false := rfl
  have a4 : val s4 hart_state = .HART_ACTIVE () := by rw [h4.hart]; exact g3.active
  have cx : make_instr_exception_context (.E_Illegal_Instr ()) (zero_extend (m := 32) w) = ctx (.E_Illegal_Instr ()) w := by
    have z : (zero_extend (m := 32) w : BitVec 32) = w := BitVec.setWidth_eq w
    rw [z]; rfl
  unfold try_step tick_pc handle_exception set_next_pc
  ev [hu, run_read g1.full, g1.priv, hi, run_read g2.full, g2.active, hact, run_read g3.full, g3.priv, cx, ht, a4,
    rr_PC, rr_nextPC, rr_minstret_increment, rr_hart_state, h4.full, Full.wr, r1, val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  rfl

omit h in
theorem try_nofetch (g : Good s) (n : Nat) (b : Bool) (e : ExceptionType) (i : BitVec 32) (v : BitVec 32) (c : Bool) (s3 s4 : OState) (vec : BitVec 32)
    (hu : run (update_mip ()) s = .ok () (wr s mip v)) (hi : run (should_inc_minstret .Machine) (wr s mip v) = .ok c (wr s mip v))
    (hact : run (run_hart_active n) (wr (wr s mip v) minstret_increment c) = .ok (.Step_Fetch_Failure (ctx e i)) s3) (g3 : Good s3)
    (pc : BitVec 32) (hp : val s3 PC = pc)
    (ht : run (exception_handler .Machine (ctx e i) pc) s3 = .ok vec s4)
    (h4 : Trapped s3 s4 e pc vec) :
    run (try_step n b) s = .ok false (trapped s4 vec) := by
  subst hp
  have g1 : Good (wr s mip v) := Good.wr g (r := mip) v rfl
  have g2 : Good (wr (wr s mip v) minstret_increment c) := Good.wr g1 (r := minstret_increment) c rfl
  have r1 : get_config_rvfi () = false := rfl
  have a4 : val s4 hart_state = .HART_ACTIVE () := by rw [h4.hart]; exact g3.active
  unfold try_step tick_pc handle_exception set_next_pc
  ev [hu, run_read g1.full, g1.priv, hi, run_read g2.full, g2.active, hact, run_read g3.full, g3.priv, ht, a4,
    rr_PC, rr_nextPC, rr_minstret_increment, rr_hart_state, h4.full, Full.wr, r1, val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  rfl

end

end Link
