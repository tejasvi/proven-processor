import Link.Check

/-!
# The official start-up, part 3: the reset

`reset_run`: after the first values the official reset succeeds and leaves a `Good` state with the program counter at 0; `x1`..`x31` and the memory are not touched.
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

/-- A loop whose body always succeeds and keeps `I`. -/
theorem loop_inv {β : Type} (range : IntRange) (I : β → OState → Prop) (f : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hf : ∀ i h b s, I b s → ∃ b' s', run (f i h b) s = .ok (.yield b') s' ∧ I b' s') (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    ∀ s, I b s → ∃ b' s', run (IntRange.forIn'.loop range f b i hs) s = .ok b' s' ∧ I b' s' := by
  induction b, i, hs using IntRange.forIn'.loop.induct (range := range) with
  | case1 b i hs hi ih =>
    intro s h
    obtain ⟨b1, s1, e1, h1⟩ := hf i hi b s h
    obtain ⟨b2, s2, e2, h2⟩ := ih b1 s1 h1
    refine ⟨b2, s2, ?_, h2⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hi, run_bind, e1, bind_ok]
    exact e2
  | case2 b i hs hi =>
    intro s h
    exact ⟨b, s, by rw [IntRange.forIn'.loop.eq_1, dite_eq_right hi]; rfl, h⟩

theorem for_inv {β : Type} (range : IntRange) (I : β → OState → Prop) (f : (i : Int) → β → SailM (ForInStep β))
    (hf : ∀ i b s, I b s → ∃ b' s', run (f i b) s = .ok (.yield b') s' ∧ I b' s') (b : β) (s : OState) (h : I b s) :
    ∃ b' s', run (forIn range b f) s = .ok b' s' ∧ I b' s' :=
  loop_inv range I (fun i _ b => f i b) (fun i _ b s h => hf i b s h) b range.start _ s h

/-- Everything but the register `r` is as before. -/
structure Only (r : Register) (s s' : OState) : Prop where
  full : Full s'
  same : ∀ q, q ≠ r → val s' q = val s q
  x : ∀ q, xval s' q = xval s q
  mem : s'.mem = s.mem

theorem reset_pmp_run {s : OState} (h : Full s) : ∃ s', run (reset_pmp ()) s = .ok () s' ∧ Only pmpcfg_n s s' := by
  have key := for_inv { start := 0, stop := 63, step_pos := by omega } (fun (_ : Unit) t => Only pmpcfg_n s t)
    (fun (i : Int) (_ : Unit) => do
      writeReg pmpcfg_n (vectorUpdate (← readReg pmpcfg_n) i.toNat
        (_update_Pmpcfg_ent_L (_update_Pmpcfg_ent_A (GetElem?.getElem! (← readReg pmpcfg_n) i) (pmpAddrMatchType_encdec_forwards PmpAddrMatchType.OFF)) 0#1))
      pure (ForInStep.yield ()))
    (by
      intro i b t ht
      ev [rr_pmpcfg_n ht.full]
      exact ⟨(), _, rfl, ht.full.wr _ _, fun q hq => by rw [val_wr_ne _ _ (Ne.symm hq)]; exact ht.same q hq,
        fun q => by rw [xval_wr _ _ _ _ rfl]; exact ht.x q, ht.mem⟩)
    () s ⟨h, fun _ _ => rfl, fun _ => rfl, rfl⟩
  obtain ⟨b', s', e, o⟩ := key
  refine ⟨s', ?_, o⟩
  unfold reset_pmp
  rw [show (() : Unit) = b' from rfl]
  ev []
  exact (congrArg (fun r => Res.bind r (fun a t => EStateM.Result.ok a t)) e).trans rfl

theorem assoc' {α β γ : Type} (r : Res α) (f : α → OState → Res β) (g : β → OState → Res γ) :
    Res.bind (Res.bind r f) g = Res.bind r (fun a s => Res.bind (f a s) g) := by
  unfold Res.bind; cases r <;> rfl

/-- A part that succeeds, then the rest. -/
theorem bind_ex2 {β : Type} {m : SailM Unit} {f : Unit → OState → Res β} {s : OState} {P : OState → Prop} {Q : β → OState → Prop}
    (hm : ∃ s', run m s = .ok () s' ∧ P s') (hf : ∀ s', P s' → ∃ b s'', f () s' = .ok b s'' ∧ Q b s'') :
    ∃ b s'', Res.bind (run m s) f = .ok b s'' ∧ Q b s'' := by
  obtain ⟨s', e, p⟩ := hm
  rw [e, bind_ok]; exact hf s' p

theorem direct_mode (m : BitVec 32) :
    trapVectorMode_forwards (_get_Mtvec_Mode (Sail.BitVec.updateSubrange m 1 0 (trapVectorMode_backwards .TV_Direct))) = .TV_Direct := by
  have e : _get_Mtvec_Mode (Sail.BitVec.updateSubrange m 1 0 (trapVectorMode_backwards .TV_Direct)) = 0b00#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with r | r <;> subst r <;>
      simp [_get_Mtvec_Mode, Sail.BitVec.updateSubrange, BitVec.updateSubrange', Sail.BitVec.extractLsb, trapVectorMode_backwards]
  rw [e]; rfl

/-- The mode bits do not change the address of the trap vector. -/
theorem base_kept (m : BitVec 32) (v : BitVec 2) : _get_Mtvec_Base (Sail.BitVec.updateSubrange m 1 0 v) = _get_Mtvec_Base m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have k : ∀ j < 30, (4294967292#32).getLsbD (2 + j) = true := by decide
  simp [_get_Mtvec_Base, Sail.BitVec.updateSubrange, BitVec.updateSubrange', Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb', k i (by omega)]

theorem cb_misa (v : BitVec 32) (s : OState) : run (csr_name_write_callback "misa" v) s = .ok () s := by rfl

theorem cancel_run (s : OState) : run (cancel_reservation ()) s = .ok () s := by rfl

/-- What the start-up reaches. -/
structure Ready (s0 s : OState) : Prop where
  good : Good s
  x : ∀ r, xval s r = xval s0 r
  mem : s.mem = s0.mem
  pc : val s PC = 0#32

/-- The official reset leaves the address of the trap vector as it is (the manual says: unspecified); it must lie outside the code memory. -/
def VectorOut (s : OState) : Prop := Step32.isCode (_get_Mtvec_Base (val s mtvec) ++ 0b00#2) = false

theorem reset_run {s0 s : OState} (h : Inited s0 s) (hv : VectorOut s0) : ∃ u s', run (reset ()) s = .ok u s' ∧ Ready s0 s' := by
  have hf := h.full
  unfold reset reset_sys reset_tvecs reset_misa
  ev [rr_mstatus, rr_misa, rr_mtvec, rr_stvec, rr_vstvec, rr_pc_reset_address, rr_mcause, hf, Full.wr, hartSupports, cb_long, cb_mcause, cancel_run,
    plat_mtvec_direct_mode_supported, plat_stvec_direct_mode_supported, plat_vstvec_direct_mode_supported, cb_misa,
    val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true, h.mst, h.mi, h.pcr]
  simp only [assoc']
  refine bind_ex2 (reset_pmp_run (by simp (config := { maxDischargeDepth := 100 }) only [Full.wr, hf])) fun t o => ?_
  have ht := o.full
  unfold reset_stateen reset_vmem reset_TLB reset_elp
  ev [rr_mseccfg, rr_vcsr, rr_vtype, ht, Full.wr, hartSupports, val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  refine ⟨_, _, rfl, ?_⟩
  have fr (q : Register) (hq : q ≠ pmpcfg_n) := o.same q hq
  constructor
  · constructor
    · simp (config := { maxDischargeDepth := 100 }) only [Full.wr, ht]
    all_goals
      simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
      try rw [fr _ (by simp)]
      try simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    · decide
    · decide
    · decide
    · rfl
    · exact h.htif
    · exact h.pma
    · exact direct_mode _
    · rw [base_kept, h.tv]; exact hv
  · intro r
    repeat rw [xval_wr _ _ _ _ rfl]
    rw [o.x r]
    repeat rw [xval_wr _ _ _ _ rfl]
    exact h.x r
  · exact o.mem.trans h.mem
  · simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [fr _ (by simp)]
    simp only [val_wr_same, val_wr_ne, ne_eq, reduceCtorEq, not_false_eq_true]

end Link
