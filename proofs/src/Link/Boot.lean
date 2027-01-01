import Link.Main

/-!
# The official start-up, part 1: the first values of the registers

`sail_model_init` writes the start value of every register that has one.  `init_run`: from any content of the registers it succeeds; `Inited` says what it leaves.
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

theorem rr_mseccfg {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg mseccfg) s = .ok (val s mseccfg) s := run_read h mseccfg
theorem rr_menvcfg {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg menvcfg) s = .ok (val s menvcfg) s := run_read h menvcfg
theorem rr_senvcfg {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg senvcfg) s = .ok (val s senvcfg) s := run_read h senvcfg
theorem rr_henvcfg {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg henvcfg) s = .ok (val s henvcfg) s := run_read h henvcfg
theorem rr_stvec {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg stvec) s = .ok (val s stvec) s := run_read h stvec
theorem rr_vstvec {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg vstvec) s = .ok (val s vstvec) s := run_read h vstvec
theorem rr_pc_reset_address {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg pc_reset_address) s = .ok (val s pc_reset_address) s := run_read h pc_reset_address
theorem rr_pmpcfg_n {s : OState} (h : Full s) : @run ((Vector (BitVec 8) 64)) (readReg pmpcfg_n) s = .ok (val s pmpcfg_n) s := run_read h pmpcfg_n
theorem rr_vcsr {s : OState} (h : Full s) : @run ((BitVec 3)) (readReg vcsr) s = .ok (val s vcsr) s := run_read h vcsr
theorem rr_vtype {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg vtype) s = .ok (val s vtype) s := run_read h vtype
theorem rr_pma_regions {s : OState} (h : Full s) : @run ((List PMA_Region)) (readReg pma_regions) s = .ok (val s pma_regions) s := run_read h pma_regions
theorem rr_mhartid {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg mhartid) s = .ok (val s mhartid) s := run_read h mhartid
theorem rr_vsstatus {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg vsstatus) s = .ok (val s vsstatus) s := run_read h vsstatus
theorem rr_hstatus {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg hstatus) s = .ok (val s hstatus) s := run_read h hstatus
theorem rr_mstateen0 {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg mstateen0) s = .ok (val s mstateen0) s := run_read h mstateen0
theorem rr_sstateen0 {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg sstateen0) s = .ok (val s sstateen0) s := run_read h sstateen0
theorem rr_hstateen0 {s : OState} (h : Full s) : @run ((BitVec 64)) (readReg hstateen0) s = .ok (val s hstateen0) s := run_read h hstateen0
theorem rr_satp {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg satp) s = .ok (val s satp) s := run_read h satp
theorem rr_vsatp {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg vsatp) s = .ok (val s vsatp) s := run_read h vsatp
theorem rr_hgatp {s : OState} (h : Full s) : @run ((BitVec 32)) (readReg hgatp) s = .ok (val s hgatp) s := run_read h hgatp
theorem rr_tlb {s : OState} (h : Full s) : @run ((Vector (Option TLB_Entry) (2 ^ 6))) (readReg tlb) s = .ok (val s tlb) s := run_read h tlb

theorem cE_Zkr {s : OState} (h : Full s) : run (currentlyEnabled extension.Ext_Zkr) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Svpbmt {s : OState} (h : Full s) : run (currentlyEnabled extension.Ext_Svpbmt) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Sv39 h]

theorem bits_checked0 (s : OState) : run (to_bits_checked (l := 32) 0) s = .ok 0#32 s := by rfl

/-- A part that only reads, then the rest. -/
theorem bind_ex {α : Type} {β : Type} {m : SailM α} {f : α → OState → Res β} {s : OState} {Q : β → OState → Prop} (hm : ∃ v, run m s = .ok v s)
    (hf : ∀ v, ∃ b s', f v s = .ok b s' ∧ Q b s') : ∃ b s', Res.bind (run m s) f = .ok b s' ∧ Q b s' := by
  obtain ⟨v, hv⟩ := hm
  rw [hv, bind_ok]; exact hf v

/-! ### Programs that only read

Four functions of the start-up bring a register value into its legal form; all that matters here is that they succeed and leave the state as it is.  This is shown by going through
the program piece by piece, without evaluating it. -/

section
variable {α β γ : Type} {s : OState}

/-- The program only reads: it succeeds and leaves the state as it is. -/
def Reads (m : SailM α) (s : OState) : Prop := ∃ x, run m s = .ok x s

theorem Reads.ret (a : α) : Reads (pure a) s := ⟨a, rfl⟩
theorem Reads.idf {m : SailM α} (h : Reads m s) : Reads (id m) s := h
theorem Reads.seq {m : SailM α} {f : α → SailM β} (hm : Reads m s) (hf : ∀ a, Reads (f a) s) : Reads (m >>= f) s := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hf a
  exact ⟨b, by rw [run_bind, ha, bind_ok, hb]⟩
theorem Reads.cond {c : Prop} [Decidable c] {a b : SailM α} (ha : Reads a s) (hb : Reads b s) : Reads (if c then a else b) s := by split <;> assumption
/-- A name for a continuation that is used twice. -/
theorem Reads.jp (s : OState) (j : α → SailM β) (body : (α → SailM β) → SailM γ) (hj : ∀ x, Reads (j x) s)
    (hb : ∀ i, (∀ x, Reads (i x) s) → Reads (body i) s) : Reads (body j) s := hb j hj
/-- A name for a value. -/
theorem Reads.val (s : OState) (a : α) (body : α → SailM β) (h : ∀ x, Reads (body x) s) : Reads (body a) s := h a
end

open Lean Elab Tactic Meta in
/-- A `let` at the head of a program: `Reads.jp` for a continuation, `Reads.val` for a value. -/
elab "reads_let" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let_expr Link.Reads _ m s := t | throwError "not a goal of the form Reads m s"
  let .letE n T V B _ := m | throwError "no let"
  let f := Lean.mkLambda n .default T B
  let e ← try mkAppM ``Reads.jp #[s, V, f] catch _ => mkAppM ``Reads.val #[s, V, f]
  replaceMainGoal (← g.apply e)

/-- Goes through a program that only reads; what it calls must be among the hypotheses. -/
macro "reads" : tactic => `(tactic| with_reducible repeat' first
  | intro _
  | reads_let
  | exact Reads.ret _
  | assumption
  | apply_assumption
  | refine Reads.idf ?_
  | refine Reads.cond ?_ ?_
  | refine Reads.seq ?_ (fun _ => ?_))

theorem reads_cbie (s : OState) (a b : BitVec 2) : Reads (legalize_xenvcfg_cbie a b) s := by
  unfold legalize_xenvcfg_cbie
  exact Reads.cond (Reads.ret _) ⟨_, rfl⟩

theorem leg_senv {s : OState} (h : Full s) (o v : BitVec 64) : ∃ x, run (legalize_senvcfg o v) s = .ok x s := by
  have h1 : Reads (currentlyEnabled extension.Ext_Zicboz) s := ⟨_, cE_Zicboz h⟩
  have h2 : Reads (currentlyEnabled extension.Ext_Zicbom) s := ⟨_, cE_Zicbom h⟩
  have h3 : Reads (currentlyEnabled extension.Ext_Ssnpm) s := ⟨_, cE_Ssnpm h⟩
  have h4 : Reads (currentlyEnabled extension.Ext_Svukte) s := ⟨_, cE_Svukte h⟩
  have h5 := reads_cbie s
  show Reads (legalize_senvcfg o v) s
  unfold legalize_senvcfg
  reads

theorem leg_msec {s : OState} (h : Full s) (o v : BitVec 64) : ∃ x, run (legalize_mseccfg o v) s = .ok x s := by
  have h1 : Reads (currentlyEnabled extension.Ext_S) s := ⟨_, cE_S h⟩
  have h2 : Reads (currentlyEnabled extension.Ext_U) s := ⟨_, cE_U h⟩
  have h3 : Reads (currentlyEnabled extension.Ext_Zkr) s := ⟨_, cE_Zkr h⟩
  have h4 : Reads (currentlyEnabled extension.Ext_Smmpm) s := ⟨_, cE_Smmpm h⟩
  show Reads (legalize_mseccfg o v) s
  unfold legalize_mseccfg
  reads

theorem leg_menv {s : OState} (h : Full s) (o v : BitVec 64) : ∃ x, run (legalize_menvcfg o v) s = .ok x s := by
  have h1 : Reads (currentlyEnabled extension.Ext_Zicboz) s := ⟨_, cE_Zicboz h⟩
  have h2 : Reads (currentlyEnabled extension.Ext_Zicbom) s := ⟨_, cE_Zicbom h⟩
  have h3 : Reads (currentlyEnabled extension.Ext_Sstc) s := ⟨_, cE_Sstc h⟩
  have h4 : Reads (currentlyEnabled extension.Ext_Smnpm) s := ⟨_, cE_Smnpm h⟩
  have h5 : Reads (currentlyEnabled extension.Ext_Svadu) s := ⟨_, cE_Svadu h⟩
  have h6 : Reads (currentlyEnabled extension.Ext_Svpbmt) s := ⟨_, cE_Svpbmt h⟩
  have h7 := reads_cbie s
  show Reads (legalize_menvcfg o v) s
  unfold legalize_menvcfg
  reads

theorem leg_henv {s : OState} (h : Full s) (o v : BitVec 64) : ∃ x, run (legalize_henvcfg o v) s = .ok x s := by
  have h1 : Reads (currentlyEnabled extension.Ext_Zicboz) s := ⟨_, cE_Zicboz h⟩
  have h2 : Reads (currentlyEnabled extension.Ext_Zicbom) s := ⟨_, cE_Zicbom h⟩
  have h3 : Reads (currentlyEnabled extension.Ext_Sstc) s := ⟨_, cE_Sstc h⟩
  have h4 : Reads (currentlyEnabled extension.Ext_Ssnpm) s := ⟨_, cE_Ssnpm h⟩
  have h5 : Reads (currentlyEnabled extension.Ext_Svadu) s := ⟨_, cE_Svadu h⟩
  have h6 : Reads (currentlyEnabled extension.Ext_Svpbmt) s := ⟨_, cE_Svpbmt h⟩
  have h7 : Reads (currentlyEnabled extension.Ext_Zicfiss) s := ⟨_, cE_Zicfiss h⟩
  have h8 : @Reads (BitVec 64) (readReg menvcfg) s := ⟨_, rr_menvcfg h⟩
  have h9 := reads_cbie s
  show Reads (legalize_henvcfg o v) s
  unfold legalize_henvcfg
  reads

/-- What the first part of the start-up fixes. -/
structure Inited (s s' : OState) : Prop where
  full : Full s'
  x : ∀ r, xval s' r = xval s r
  mem : s'.mem = s.mem
  pma : val s' pma_regions = regions
  htif : val s' htif_tohost_base = none
  mst : val s' mstatus = 0#64
  mi : val s' misa = 0x40000000#32
  pcr : val s' pc_reset_address = 0#32
  tv : val s' mtvec = val s mtvec

theorem init_run {s : OState} (h : Full s) : ∃ u s', run (sail_model_init ()) s = .ok u s' ∧ Inited s s' := by
  unfold sail_model_init
  ev [rr_menvcfg, h, Full.wr, bits_checked0]
  refine bind_ex (leg_senv (by simp (config := { maxDischargeDepth := 100 }) only [Full.wr, h]) _ _) fun v1 => ?_
  refine bind_ex (leg_msec (by simp (config := { maxDischargeDepth := 100 }) only [Full.wr, h]) _ _) fun v2 => ?_
  refine bind_ex (leg_menv (by simp (config := { maxDischargeDepth := 100 }) only [Full.wr, h]) _ _) fun v3 => ?_
  refine bind_ex (leg_henv (by simp (config := { maxDischargeDepth := 100 }) only [Full.wr, h]) _ _) fun v4 => ?_
  refine ⟨_, _, rfl, ?_⟩
  constructor
  · simp (config := { maxDischargeDepth := 100 }) only [Full.wr, h]
  · intro r
    repeat rw [xval_wr _ _ _ _ rfl]
  · rfl
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]; rfl
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]; decide
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]; decide
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]; rfl
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]

end Link
