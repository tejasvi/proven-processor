import Link.Reset

/-!
# From the official start-up to a loaded program

`boot_good`: the official start-up succeeds from any content of the registers and leaves a state the theorem speaks about.  `load` writes a plain state (memory, `x1`..`x31`,
program counter) into it; `official_from_start` puts the start-up, the loading and `n` steps together.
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

/-- The official start-up: the first values of the registers, then the check of the configuration and the reset. -/
def officialBoot : SailM Unit := do
  sail_model_init ()
  init_model ""

/-- **From any content of the registers the official start-up succeeds and leaves a state the theorem speaks about**, with the program counter at the reset address 0;
it does not touch `x1`..`x31` or the memory.  The one condition: the trap vector, which the official reset leaves as it is, lies outside the code memory. -/
theorem boot_good {s : OState} (h : Full s) (hv : VectorOut s) : ∃ s', run officialBoot s = .ok () s' ∧ Ready s s' := by
  obtain ⟨u1, s1, e1, h1⟩ := init_run h
  obtain ⟨u2, s2, e2, h2⟩ := reset_run h1 hv
  refine ⟨s2, ?_, h2⟩
  unfold officialBoot init_model
  ev [e1, valid_run h1.full h1.pma, e2]

/-- An official state with every register at a default value and an empty memory. -/
def blank : OState :=
  { regs := (List.range 207).foldl (fun m i => m.insert (Register.ofNat i) (zeroReg (Register.ofNat i))) ∅, choiceState := (), mem := ∅, tags := default, cycleCount := default,
    sailOutput := default }

theorem fold_has (l : List Nat) (m : Std.ExtDHashMap Register RegisterType) (r : Register) (h : (m.get? r).isSome = true ∨ ∃ i ∈ l, Register.ofNat i = r) :
    ((l.foldl (fun m i => m.insert (Register.ofNat i) (zeroReg (Register.ofNat i))) m).get? r).isSome = true := by
  induction l generalizing m with
  | nil => rcases h with h | ⟨i, hi, _⟩
           · exact h
           · cases hi
  | cons a l ih =>
    refine ih _ ?_
    by_cases e : Register.ofNat a = r
    · left; subst e; simp
    · rcases h with h | ⟨i, hi, hr⟩
      · left; simp [Std.ExtDHashMap.get?_insert, e, h]
      · rcases List.mem_cons.mp hi with q | q
        · exact absurd (q ▸ hr) e
        · right; exact ⟨i, q, hr⟩

theorem blank_full : Full blank := by
  intro r
  exact fold_has _ _ r (Or.inr ⟨r.ctorIdx, List.mem_range.mpr (by cases r <;> decide), Register.ofNat_ctorIdx r⟩)

theorem fold_val (l : List Nat) (m : Std.ExtDHashMap Register RegisterType) (r : Register) (h : m.get? r = none ∨ m.get? r = some (zeroReg r)) :
    (l.foldl (fun m i => m.insert (Register.ofNat i) (zeroReg (Register.ofNat i))) m).get? r = none ∨
      (l.foldl (fun m i => m.insert (Register.ofNat i) (zeroReg (Register.ofNat i))) m).get? r = some (zeroReg r) := by
  induction l generalizing m with
  | nil => exact h
  | cons a l ih =>
    refine ih _ ?_
    by_cases e : Register.ofNat a = r
    · right; subst e; simp
    · simpa [Std.ExtDHashMap.get?_insert, e] using h

theorem blank_val (r : Register) : val blank r = zeroReg r := by
  unfold val
  rcases fold_val (List.range 207) ∅ r (Or.inl (by simp)) with h | h
  · rw [show blank.regs.get? r = none from h]; rfl
  · rw [show blank.regs.get? r = some (zeroReg r) from h]; rfl

theorem blank_out : VectorOut blank := by
  unfold VectorOut; rw [blank_val]; decide

/-- The first `n` bytes of a memory are written into the official memory. -/
def loadBytes (m : BitVec 32 → BitVec 8) : Nat → OState → OState
  | 0, s => s
  | n + 1, s => wm (loadBytes m n s) n (m (BitVec.ofNat 32 n))

/-- The first `n` registers are written. -/
def loadRegs (σ : Step32.State) : Nat → OState → OState
  | 0, s => s
  | n + 1, s => wx (loadRegs σ n s) (BitVec.ofNat 5 n) (σ.x (BitVec.ofNat 5 n))

/-- Loading a plain state: the bytes of the memory map, `x1`..`x31` and the program counter; nothing else is written. -/
def load (σ : Step32.State) (s : OState) : OState := wr (loadRegs σ 32 (loadBytes σ.mem 0x80000 s)) PC σ.pc

theorem loadBytes_good (m : BitVec 32 → BitVec 8) (n : Nat) {s : OState} (h : Good s) : Good (loadBytes m n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.wm _ _

theorem loadBytes_get (m : BitVec 32 → BitVec 8) (n : Nat) (s : OState) (a : Nat) (h : a < n) : (loadBytes m n s).mem.get? a = some (m (BitVec.ofNat 32 a)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    show ((loadBytes m n s).mem.insert n (m (BitVec.ofNat 32 n))).get? a = _
    rw [get_ins]
    split
    · next e => subst e; rfl
    · next e => exact ih (by omega)

theorem loadRegs_good (σ : Step32.State) (n : Nat) {s : OState} (h : Good s) : Good (loadRegs σ n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.wx _ _

theorem loadRegs_mem (σ : Step32.State) (n : Nat) (s : OState) : (loadRegs σ n s).mem = s.mem := by
  induction n with
  | zero => rfl
  | succ n ih => exact (mem_wx _ _ _).trans ih

theorem loadRegs_x (σ : Step32.State) (n : Nat) (hn : n ≤ 32) (s : OState) (r : BitVec 5) (h : r.toNat < n) : xval (loadRegs σ n s) r = σ.x r := by
  induction n with
  | zero => omega
  | succ n ih =>
    show xval (wx (loadRegs σ n s) (BitVec.ofNat 5 n) (σ.x (BitVec.ofNat 5 n))) r = _
    rw [xval_wx]
    split
    · next e => rw [e.1]
    · next e =>
      by_cases hr : r = BitVec.ofNat 5 n
      · by_cases h0 : BitVec.ofNat 5 n = 0#5
        · rw [hr, h0]; rfl
        · exact absurd ⟨hr, h0⟩ e
      · refine ih (by omega) ?_
        have : r.toNat ≠ n := by
          intro e; apply hr; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact e
        omega

theorem load_rel (σ : Step32.State) {s : OState} (h : Good s) : Rel σ (load σ s) := by
  have g := loadRegs_good σ 32 (loadBytes_good σ.mem 0x80000 h)
  constructor
  · exact Good.wr g (r := PC) σ.pc rfl
  · intro r
    unfold load
    rw [xval_wr _ _ _ _ rfl]
    exact loadRegs_x σ 32 (Nat.le_refl _) _ r (by omega)
  · unfold load; rw [val_wr_same]
  · intro a ha
    unfold load
    rw [mem_wr, loadRegs_mem, loadBytes_get _ _ _ _ (isMem_lt a ha), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Every plain state is shown by an official state; so the theorems about `Rel` are not empty. -/
theorem rel_exists (σ : Step32.State) : ∃ s, Rel σ s := by
  obtain ⟨s, _, h⟩ := boot_good blank_full blank_out
  exact ⟨load σ s, load_rel σ h.good⟩

/-- **From the official start-up to the end of a program.**  The official model starts up from any register contents, the program, its registers and its start address are loaded,
and `n` steps are made: the official state shows the state that the plain semantics reaches. -/
theorem official_from_start (σ σ' : Step32.State) (n : Nat) (hr : Step32.run n σ = some σ') {s : OState} (h : Full s) (hv : VectorOut s) :
    ∃ s0 s1, run officialBoot s = .ok () s0 ∧ officialRun n 0 (load σ s0) = .ok () s1 ∧ Rel σ' s1 := by
  obtain ⟨s0, e0, h0⟩ := boot_good h hv
  obtain ⟨s1, e1, h1⟩ := official_run n 0 (load_rel σ h0.good) hr
  exact ⟨s0, s1, e0, e1, h1⟩

end Link

#print axioms Link.boot_good
#print axioms Link.rel_exists
#print axioms Link.official_from_start
