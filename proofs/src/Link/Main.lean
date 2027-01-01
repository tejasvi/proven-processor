import Link.Step

/-!
# The connection

`official_step`: for all related states, one step of the official model in our configuration is one step of `Step32`, faults included.
`official_run`: the same for any number of steps.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link
open Step32 (opcode funct3 funct7 rd rs1 rs2 immI immS immB immU immJ)

/-! ## What the plain decoder can give -/

/-- Facts about the instructions that come out of the decoder. -/
def Valid : Step32.Inst → Prop
  | .opImm op _ _ _ => op ∈ [Step32.Alu.add, .slt, .sltu, .xor, .or, .and]
  | .shiftImm op _ _ _ => op ∈ [Step32.Alu.sll, .srl, .sra]
  | .jal _ off => off.getLsbD 0 = false
  | .branch _ _ _ off => off.getLsbD 0 = false
  | _ => True

theorem immJ_even (w : BitVec 32) : (immJ w).getLsbD 0 = false := by
  unfold Step32.immJ; rw [BitVec.getLsbD_append]; rfl

theorem immB_even (w : BitVec 32) : (immB w).getLsbD 0 = false := by
  unfold Step32.immB; rw [BitVec.getLsbD_append]; rfl

def ValidD : Step32.Decoded → Prop
  | .inst i => Valid i
  | _ => True

theorem decode_validD (w : BitVec 32) : ValidD (Step32.decode w) := by
  unfold Step32.decode
  by_cases c1 : opcode w = 0b0110111#7
  · simp [c1, ValidD, Valid]
  by_cases c2 : opcode w = 0b0010111#7
  · simp [c2, ValidD, Valid]
  by_cases c3 : opcode w = 0b1101111#7
  · simp [c3, ValidD, Valid]; exact immJ_even w
  by_cases c4 : opcode w = 0b1100111#7
  · by_cases hf : funct3 w = 0b000#3 <;> simp [c4, hf, ValidD, Valid]
  by_cases c5 : opcode w = 0b1100011#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;> simp [c5, hf, ValidD, Valid] <;> exact immB_even w
  by_cases c6 : opcode w = 0b0000011#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;> simp [c6, hf, ValidD, Valid]
  by_cases c7 : opcode w = 0b0100011#7
  · rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;> simp [c7, hf, ValidD, Valid]
  by_cases c8 : opcode w = 0b0010011#7
  · by_cases h7 : funct7 w = 0b0000000#7 <;> by_cases h7' : funct7 w = 0b0100000#7 <;>
      rcases funct3_cases (funct3 w) with hf | hf | hf | hf | hf | hf | hf | hf <;> simp [c8, hf, h7, h7', ValidD, Valid]
  by_cases c9 : opcode w = 0b0110011#7
  · cases hd : Step32.decodeOp (funct7 w) (funct3 w) <;> simp [c9, hd, ValidD, Valid]
  by_cases c10 : opcode w = 0b0001111#7
  · by_cases hf : funct3 w = 0b000#3 <;> by_cases hf1 : funct3 w = 0b001#3 <;> simp [c10, hf, hf1, ValidD, Valid]
  by_cases e1 : w = 0x00000073#32
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, eq_true e1, ValidD, Valid]
  by_cases e2 : w = 0x00100073#32
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, e1, eq_true e2, ValidD, Valid]
  by_cases e3 : w = 0x30200073#32
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, e1, e2, eq_true e3, ValidD, Valid]
  by_cases e4 : w = 0x10500073#32
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, e1, e2, e3, eq_true e4, ValidD, Valid]
  · simp [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, e1, e2, e3, e4, ValidD]

theorem decode_valid (w : BitVec 32) (i : Step32.Inst) (h : Step32.decode w = .inst i) : Valid i := by
  have := decode_validD w
  rw [h] at this
  exact this

/-- A word whose two low bits are not 11 is illegal. -/
theorem decode_low (w : BitVec 32) (h : w.extractLsb' 0 2 ≠ 0b11#2) : Step32.decode w = .illegal := by
  have ho (c : BitVec 7) (hc : c.extractLsb' 0 2 = 0b11#2) : ¬ opcode w = c := by
    intro e
    apply h
    have : w.extractLsb' 0 2 = (opcode w).extractLsb' 0 2 := (sub_field (k := 0) (l := 7) (a := 0) (b := 2) w (by omega)).symm
    rw [this, e, hc]
  have hw (c : BitVec 32) (hc : c.extractLsb' 0 2 = 0b11#2) : ¬ w = c := by
    intro e; apply h; rw [e, hc]
  unfold Step32.decode
  simp [ho 0b0110111#7 (by decide), ho 0b0010111#7 (by decide), ho 0b1101111#7 (by decide), ho 0b1100111#7 (by decide), ho 0b1100011#7 (by decide),
    ho 0b0000011#7 (by decide), ho 0b0100011#7 (by decide), ho 0b0010011#7 (by decide), ho 0b0110011#7 (by decide), ho 0b0001111#7 (by decide),
    hw 0x00000073#32 (by decide), hw 0x00100073#32 (by decide), hw 0x30200073#32 (by decide), hw 0x10500073#32 (by decide)]

/-! ## Execution against the plain state -/

/-- After the official `execute`: everything but the program counter already is as in `σ'`, and `nextPC` holds the new program counter. -/
structure After (σ' : Step32.State) (s' : OState) : Prop where
  good : Good s'
  x : ∀ r, xval s' r = σ'.x r
  npc : val s' nextPC = σ'.pc
  mem : MemRel σ'.mem s'

theorem After.rel {σ' : Step32.State} {s' : OState} (h : After σ' s') : Rel σ' (done s') := by
  have g1 : Good (Link.wr s' PC (val s' nextPC)) := Good.wr h.good (r := PC) _ rfl
  unfold done
  split
  · exact ⟨Good.wr g1 (r := minstret) _ rfl, fun r => by rw [xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl]; exact h.x r,
      by rw [val_wr_ne _ _ (by decide), val_wr_same]; exact h.npc, h.mem⟩
  · exact ⟨g1, fun r => by rw [xval_wr _ _ _ _ rfl]; exact h.x r, by rw [val_wr_same]; exact h.npc, h.mem⟩

/-- Reading after writing in the plain state. -/
theorem x_setX (σ : Step32.State) (r q : BitVec 5) (v : BitVec 32) : (σ.setX r v).x q = if q = r ∧ r ≠ 0#5 then v else σ.x q := by
  unfold Step32.State.setX Step32.State.x
  by_cases hr : r = 0#5
  · simp [hr]
  · by_cases hq : q = 0#5
    · have : ¬ (0#5 = r) := fun e => hr e.symm
      simp [hr, hq, this]
    · by_cases e : q = r <;> simp [hr, hq, e]

/-- The state before `execute`: as `σ`, with `nextPC` already 4 further. -/
structure Before (σ : Step32.State) (t : OState) : Prop where
  good : Good t
  x : ∀ r, xval t r = σ.x r
  pc : val t PC = σ.pc
  npc : val t nextPC = σ.pc + 4#32
  mem : MemRel σ.mem t

/-- Writing a register on both sides, then going on with the next instruction. -/
theorem Before.put {σ : Step32.State} {t : OState} (h : Before σ t) (rd : BitVec 5) (v : BitVec 32) : After (σ.setX rd v).advance (wx t rd v) where
  good := h.good.wx rd v
  x r := by
    rw [xval_wx, h.x r]
    exact (x_setX σ rd r v).symm
  npc := by
    rw [val_wx _ _ _ _ rfl, h.npc]
    unfold Step32.State.setX Step32.State.advance
    split <;> rfl
  mem := by
    have e : (σ.setX rd v).advance.mem = σ.mem := by unfold Step32.State.setX Step32.State.advance; split <;> rfl
    rw [e]
    intro a ha
    rw [mem_wx]; exact h.mem a ha

/-- A jump on both sides, with a link register. -/
theorem Before.jump {σ : Step32.State} {t : OState} (h : Before σ t) (rd : BitVec 5) (target : BitVec 32) :
    After { σ.setX rd (σ.pc + 4#32) with pc := target } (wx (wr t nextPC target) rd (val t nextPC)) where
  good := (Good.wr h.good (r := nextPC) target rfl).wx _ _
  x r := by
    rw [xval_wx, xval_wr _ _ _ _ rfl, h.x r, h.npc]
    exact (x_setX σ rd r _).symm
  npc := by rw [val_wx _ _ _ _ rfl, val_wr_same]
  mem := by
    have e : ({ σ.setX rd (σ.pc + 4#32) with pc := target } : Step32.State).mem = σ.mem := by
      show (σ.setX rd (σ.pc + 4#32)).mem = _
      unfold Step32.State.setX; split <;> rfl
    rw [e]
    intro a ha
    rw [mem_wx]; exact h.mem a ha

theorem bit0 {n : Nat} (a : BitVec n) : a.getLsbD 0 = decide (a.toNat % 2 = 1) := by
  simp only [BitVec.getLsbD, Nat.testBit_zero]

theorem even_target (pc : BitVec 32) {n : Nat} (off : BitVec n) (hn : 0 < n) (hp : pc.toNat % 4 = 0) (ho : off.getLsbD 0 = false) :
    (pc + off.signExtend 32).getLsbD 0 = false := by
  have h1 : (off.signExtend 32).getLsbD 0 = false := by
    rw [BitVec.getLsbD_signExtend, ite_eq_left hn, ho]; rfl
  rw [bit0] at h1 ⊢
  rw [BitVec.toNat_add]
  simp only [decide_eq_false_iff_not] at h1 ⊢
  omega

/-- What the official `execute` has to do for the outcome of the plain `exec`. -/
def ExecAgrees (r : Res ExecutionResult) (t : OState) (pc : BitVec 32) : Step32.Outcome → Prop
  | .next σ' => ∃ s', r = .ok (.Retire_Success ()) s' ∧ After σ' s'
  | .fault f => ∃ e info, r = .ok (.Trap (.Machine, ctx e info, pc)) t ∧ codeOf e = BitVec.ofNat 32 f.code
  | .outside => True

theorem exec_inst {σ : Step32.State} {t : OState} (h : Before σ t) (hal : σ.pc.toNat % 4 = 0) (w : BitVec 32) (i : Step32.Inst)
    (hd : Step32.decode w = .inst i) : ExecAgrees (run (execute (official w)) t) t σ.pc (Step32.exec i σ) := by
  have hv := decode_valid w i hd
  have g := h.good
  unfold official
  rw [hd]
  cases i with
  | lui rd imm => exact ⟨_, exec_lui g rd imm, h.put rd _⟩
  | auipc rd imm =>
    refine ⟨_, exec_auipc g rd imm, ?_⟩
    rw [h.pc]; exact h.put rd _
  | jal rd off =>
    have he := exec_jal g rd off (by rw [h.pc]; exact even_target _ _ (by omega) hal hv)
    rw [h.pc] at he
    simp only [Step32.exec, Step32.jump]
    by_cases c : (σ.pc + off.signExtend 32).toNat % 4 = 0
    · rw [ite_eq_left c] at he ⊢
      exact ⟨_, he, h.jump rd _⟩
    · rw [ite_eq_right c] at he ⊢
      exact ⟨_, _, he, rfl⟩
  | jalr rd a imm =>
    have he := exec_jalr g rd a imm
    simp only [Step32.exec, Step32.jump]
    rw [h.pc, h.x a] at he
    simp only [] at he
    by_cases c : ((σ.x a + imm.signExtend 32) &&& ~~~1#32).toNat % 4 = 0
    · rw [ite_eq_left c] at he ⊢
      exact ⟨_, he, h.jump rd _⟩
    · rw [ite_eq_right c] at he ⊢
      exact ⟨_, _, he, rfl⟩
  | branch c a b off =>
    have he := exec_branch g c a b off (by rw [h.pc]; exact even_target _ _ (by omega) hal hv)
    rw [h.pc, h.x a, h.x b] at he
    simp only [Step32.exec, Step32.jump]
    by_cases c1 : Step32.cond c (σ.x a) (σ.x b) = true
    · rw [ite_eq_left c1] at he ⊢
      by_cases c2 : (σ.pc + off.signExtend 32).toNat % 4 = 0
      · rw [ite_eq_left c2] at he ⊢
        refine ⟨_, he, ⟨Good.wr g (r := nextPC) _ rfl, fun r => by rw [xval_wr _ _ _ _ rfl]; exact h.x r, by rw [val_wr_same], h.mem⟩⟩
      · rw [ite_eq_right c2] at he ⊢
        exact ⟨_, _, he, rfl⟩
    · rw [ite_eq_right c1] at he ⊢
      exact ⟨_, he, ⟨g, h.x, h.npc, h.mem⟩⟩
  | load wd u rd a imm =>
    by_cases out : Step32.exec (.load wd u rd a imm) σ = .outside
    · rw [out]; trivial
    have gap : Step32.aligned wd (σ.x a + imm.signExtend 32) = true → Step32.isGap (σ.x a + imm.signExtend 32) = false := fun al => by
      cases gp : Step32.isGap (σ.x a + imm.signExtend 32) with
      | false => rfl
      | true => exact absurd (by simp only [Step32.exec]; rw [al, isGap_not _ gp, gp]; rfl) out
    have he := exec_load g h.mem wd u rd a imm (by rw [h.x a]; exact gap)
    rw [h.pc, h.x a] at he
    simp only [] at he
    simp only [Step32.exec]
    by_cases c1 : (!Step32.aligned wd (σ.x a + imm.signExtend 32)) = true
    · rw [ite_eq_left c1] at he ⊢
      exact ⟨_, _, he, rfl⟩
    · rw [ite_eq_right c1] at he ⊢
      by_cases c2 : (Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32) || Step32.isText (σ.x a + imm.signExtend 32)) = true
      · rw [ite_eq_left c2] at he ⊢
        exact ⟨_, he, h.put rd _⟩
      · rw [ite_eq_right c2] at he ⊢
        rw [gap (by simpa using c1), ite_eq_right (by decide)]
        exact ⟨_, _, he, rfl⟩
  | store wd a b imm =>
    have he := exec_store g wd a b imm
    rw [h.pc, h.x a, h.x b] at he
    simp only [] at he
    simp only [Step32.exec]
    by_cases c1 : (!Step32.aligned wd (σ.x a + imm.signExtend 32)) = true
    · rw [ite_eq_left c1] at he ⊢
      exact ⟨_, _, he, rfl⟩
    · have c1' : (σ.x a + imm.signExtend 32).toNat % wd.bytes = 0 := by simpa [Step32.aligned] using c1
      rw [ite_eq_right c1] at he ⊢
      by_cases c2 : Step32.isRam (σ.x a + imm.signExtend 32) = true
      · rw [ite_eq_left c2] at he ⊢
        exact ⟨_, he, ⟨g.wbytes _ _ _, fun r => by rw [xval_wbytes]; exact h.x r, by rw [val_wbytes]; exact h.npc, store_rel h.mem wd _ _ c1' c2⟩⟩
      · rw [ite_eq_right c2] at he ⊢
        exact ⟨_, _, he, rfl⟩
  | opImm op rd a imm =>
    refine ⟨_, exec_imm g op hv rd a imm, ?_⟩
    rw [h.x a]; exact h.put rd _
  | shiftImm op rd a sh =>
    refine ⟨_, exec_shift g op hv rd a sh, ?_⟩
    rw [h.x a]; exact h.put rd _
  | op op rd a b =>
    refine ⟨_, exec_op g op rd a b, ?_⟩
    rw [h.x a, h.x b]; exact h.put rd _
  | fence =>
    simp only [Step32.exec]
    by_cases c : w = 0x8330000F#32
    · rw [ite_eq_left c]
      exact ⟨_, exec_fence_tso g, ⟨g, h.x, h.npc, h.mem⟩⟩
    · rw [ite_eq_right c]
      by_cases c1 : funct3 w = 0b001#3
      · rw [ite_eq_left c1]
        exact ⟨_, exec_fencei g _ _ _, ⟨g, h.x, h.npc, h.mem⟩⟩
      · rw [ite_eq_right c1]
        exact ⟨_, exec_fence g _ _ _ _ _, ⟨g, h.x, h.npc, h.mem⟩⟩
  | ecall =>
    have he := exec_ecall g
    rw [h.pc] at he
    exact ⟨_, _, he, rfl⟩
  | ebreak =>
    have he := exec_ebreak g
    rw [h.pc] at he
    exact ⟨_, _, he, rfl⟩

/-! ## The whole step -/

/-- What the official state shows after an exception: the code of the manual in `mcause`, the address of the instruction in `mepc`, machine mode, the program counter
outside the code memory (at the trap vector); the registers and the memory as before the instruction. -/
structure Faulted (f : Step32.Fault) (σ : Step32.State) (s' : OState) : Prop where
  cause : val s' mcause = BitVec.ofNat 32 f.code
  epc : val s' mepc = σ.pc
  priv : val s' cur_privilege = .Machine
  out : Step32.isCode (val s' PC) = false
  x : ∀ r, xval s' r = σ.x r
  mem : MemRel σ.mem s'

/-- The official state after one step against the plain outcome.  For what is left out (two privileged instructions, and loads from the 2 KB behind the text) nothing is said. -/
def Agrees (σ : Step32.State) (s' : OState) : Step32.Outcome → Prop
  | .next σ' => Rel σ' s'
  | .fault f => Faulted f σ s'
  | .outside => True

theorem faulted_of {σ : Step32.State} {s3 s4 : OState} {e : ExceptionType} {vec : BitVec 32} {f : Step32.Fault} (g : Good s3) (hx : ∀ r, xval s3 r = σ.x r)
    (hm : MemRel σ.mem s3) (h4 : Trapped s3 s4 e σ.pc vec) (hc : codeOf e = BitVec.ofNat 32 f.code) : Faulted f σ (trapped s4 vec) where
  cause := by unfold trapped; rw [val_wr_ne _ _ (by decide), val_wr_ne _ _ (by decide), h4.cause, hc]
  epc := by unfold trapped; rw [val_wr_ne _ _ (by decide), val_wr_ne _ _ (by decide), h4.epc]
  priv := by unfold trapped; rw [val_wr_ne _ _ (by decide), val_wr_ne _ _ (by decide), h4.priv]
  out := by unfold trapped; rw [val_wr_same, h4.vector]; exact g.tout
  x r := by unfold trapped; rw [xval_wr _ _ _ _ rfl, xval_wr _ _ _ _ rfl, h4.x, hx]
  mem a ha := by
    have : (trapped s4 vec).mem = s3.mem := h4.mem
    rw [this]; exact hm a ha

/-- **One step of the official model is one step of the plain semantics**, for every program, every content of registers and memory, faults included. -/
theorem official_step {σ : Step32.State} {s : OState} (h : Rel σ s) (n : Nat) (b : Bool) (ho : Step32.step σ ≠ .outside) :
    ∃ s', run (try_step n b) s = .ok false s' ∧ Agrees σ s' (Step32.step σ) := by
  obtain ⟨v, hu⟩ := update_mip_run h.good
  have h1 : Rel σ (Link.wr s mip v) := h.wr (r := mip) v rfl rfl (by decide)
  obtain ⟨c, hi⟩ := inc_run h1.good
  have h2 : Rel σ (Link.wr (Link.wr s mip v) minstret_increment c) := h1.wr (r := minstret_increment) c rfl rfl (by decide)
  by_cases hf : σ.pc.toNat % 4 = 0 ∧ Step32.isCode σ.pc = true
  · obtain ⟨hal, hc⟩ := hf
    have st : Step32.step σ = Step32.stepWord (cur σ) σ := by
      unfold Step32.step; simp [hal, hc, cur_eq]
    rw [st] at ho ⊢
    by_cases hl : (cur σ).extractLsb' 0 2 = 0b11#2
    · have hw := active_word h2 n hal hc hl
      have hb : Before σ (Link.wr (Link.wr (Link.wr s mip v) minstret_increment c) nextPC (σ.pc + 4#32)) :=
        ⟨Good.wr h2.good (r := nextPC) _ rfl, fun r => by rw [xval_wr _ _ _ _ rfl]; exact h2.x r, by rw [val_wr_ne _ _ (by decide)]; exact h2.pc,
          by rw [val_wr_same], h2.mem⟩
      unfold Step32.stepWord at ho ⊢
      cases hd : Step32.decode (cur σ) with
      | inst i =>
        rw [hd] at ho
        simp only [] at ho ⊢
        have he := exec_inst hb hal (cur σ) i hd
        cases ex : Step32.exec i σ with
        | next σ' =>
          rw [ex] at he
          obtain ⟨s', e1, e2⟩ := he
          exact ⟨_, try_retire h.good n b _ v c _ hu hi (hw _ _ e1 (by intro i; simp)) e2.good, e2.rel⟩
        | fault f =>
          rw [ex] at he
          obtain ⟨e, info, e1, e2⟩ := he
          obtain ⟨s4, vec, t1, t2⟩ := trap_entry hb.good e info σ.pc
          exact ⟨_, try_trap h.good n b _ v c _ _ e info σ.pc vec hu hi (hw _ _ e1 (by intro i; simp)) hb.good t1 t2, faulted_of hb.good hb.x hb.mem t2 e2⟩
        | outside => exact absurd ex ho
      | illegal =>
        simp only []
        have he : run (execute (official (cur σ))) (Link.wr (Link.wr (Link.wr s mip v) minstret_increment c) nextPC (σ.pc + 4#32)) =
            .ok (.Illegal_Instruction ()) (Link.wr (Link.wr (Link.wr s mip v) minstret_increment c) nextPC (σ.pc + 4#32)) := by
          unfold official
          rw [hd]
          simp only []
          split
          · exact exec_sret hb.good
          · exact exec_illegal hb.good _
        obtain ⟨s4, vec, t1, t2⟩ := trap_entry hb.good (.E_Illegal_Instr ()) (cur σ) σ.pc
        have := try_illegal h.good n b _ v c _ _ vec hu hi (hw _ _ he (by intro i; simp)) hb.good σ.pc hb.pc t1 t2
        exact ⟨_, this, faulted_of hb.good hb.x hb.mem t2 rfl⟩
      | outside => rw [hd] at ho; exact absurd rfl ho
    · obtain ⟨bits, hw⟩ := active_rvc h2 n hal hc hl
      have hd := decode_low (cur σ) hl
      unfold Step32.stepWord
      rw [hd]
      simp only []
      obtain ⟨s4, vec, t1, t2⟩ := trap_entry h2.good (.E_Illegal_Instr ()) bits σ.pc
      have := try_illegal h.good n b _ v c _ _ vec hu hi hw h2.good σ.pc h2.pc t1 t2
      exact ⟨_, this, faulted_of h2.good h2.x h2.mem t2 rfl⟩
  · have hw := active_nofetch h2 n hf
    obtain ⟨s4, vec, t1, t2⟩ := trap_entry h2.good (if σ.pc.toNat % 4 = 0 then .E_Fetch_Access_Fault () else .E_Fetch_Addr_Align ()) σ.pc σ.pc
    have := try_nofetch h.good n b _ _ v c _ _ vec hu hi hw h2.good σ.pc h2.pc t1 t2
    refine ⟨_, this, ?_⟩
    by_cases hal : σ.pc.toNat % 4 = 0
    · have hc : ¬ Step32.isCode σ.pc = true := fun e => hf ⟨hal, e⟩
      have st : Step32.step σ = .fault .fetchAccess := by unfold Step32.step; simp [hal, hc]
      rw [st]
      rw [ite_eq_left hal] at t2
      exact faulted_of h2.good h2.x h2.mem t2 rfl
    · have st : Step32.step σ = .fault .fetchMisaligned := by unfold Step32.step; simp [hal]
      rw [st]
      rw [ite_eq_right hal] at t2
      exact faulted_of h2.good h2.x h2.mem t2 rfl

/-! ## Any number of steps -/

/-- `n` calls of the official step function, numbered from `k`. -/
def officialRun : Nat → Nat → OState → Res Unit
  | 0, _, s => .ok () s
  | n + 1, k, s => Res.bind (run (try_step k true) s) (fun _ s' => officialRun n (k + 1) s')

/-- **Any number of steps**: as long as the plain run meets no fault, the official run goes the same way and shows the same registers, program counter and memory. -/
theorem official_run (n : Nat) {σ σ' : Step32.State} {s : OState} (k : Nat) (h : Rel σ s) (hr : Step32.run n σ = some σ') :
    ∃ s', officialRun n k s = .ok () s' ∧ Rel σ' s' := by
  induction n generalizing σ s k with
  | zero =>
    cases hr
    exact ⟨s, rfl, h⟩
  | succ n ih =>
    unfold Step32.run at hr
    cases hst : Step32.step σ with
    | next σ1 =>
      rw [hst] at hr
      obtain ⟨s1, e1, e2⟩ := official_step h k true (by rw [hst]; intro e; cases e)
      rw [hst] at e2
      obtain ⟨s', e3, e4⟩ := ih (k + 1) e2 hr
      refine ⟨s', ?_, e4⟩
      unfold officialRun
      rw [e1, bind_ok, e3]
    | fault f => rw [hst] at hr; cases hr
    | outside => rw [hst] at hr; cases hr

end Link

#print axioms Link.official_step
#print axioms Link.official_run
