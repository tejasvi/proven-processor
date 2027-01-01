import Link.MemRead

/-!
# Loads and instruction fetch

`MemRel m s`: inside the memory map the official memory holds the bytes of `m`.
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

/-- The addresses of the memory map. -/
def isMem (a : BitVec 32) : Bool := Step32.isRam a || Step32.isText a || Step32.isRodata a || Step32.isCode a

def MemRel (m : BitVec 32 → BitVec 8) (s : OState) : Prop := ∀ a : BitVec 32, isMem a = true → s.mem.get? a.toNat = some (m a)

theorem isMem_lt (a : BitVec 32) (h : isMem a = true) : a.toNat < 0x80000 := by
  simp only [isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- A neighbour of an aligned address of the map is in the map. -/
theorem isMem_next (a : BitVec 32) (w i : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) (hi : i < w) (h : isMem a = true) :
    isMem (a + BitVec.ofNat 32 i) = true ∧ (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
  have hl := isMem_lt a h
  have e : (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, e⟩
  simp only [isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e] at *
  rcases hw with rfl | rfl | rfl <;> omega

/-- The bytes of `m` from `a`, lowest first. -/
def word (m : BitVec 32 → BitVec 8) (w : Nat) (a : BitVec 32) : BitVec (8 * w) :=
  if h1 : w = 1 then h1 ▸ (m a)
  else if h2 : w = 2 then h2 ▸ (m (a + 1#32) ++ m a)
  else if h4 : w = 4 then h4 ▸ (m (a + 3#32) ++ m (a + 2#32) ++ m (a + 1#32) ++ m a)
  else 0

theorem word_run {m : BitVec 32 → BitVec 8} {s : OState} (hm : MemRel m s) (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hal : a.toNat % w = 0) (h : isMem a = true) : run (PreSail.readBytes w a.toNat) s = .ok (word m w a, none) s := by
  have get (i : Nat) (hi : i < w) : s.mem.get? (a.toNat + i) = some (m (a + BitVec.ofNat 32 i)) := by
    have ⟨h1, h2⟩ := isMem_next a w i hw hal hi h
    rw [← h2]; exact hm _ h1
  have g0 : s.mem.get? a.toNat = some (m a) := hm a h
  rcases hw with rfl | rfl | rfl
  · exact bytes1 s _ _ g0
  · exact bytes2 s _ _ _ g0 (get 1 (by omega))
  · exact bytes4 s _ _ _ _ _ g0 (get 1 (by omega)) (get 2 (by omega)) (get 3 (by omega))

theorem allowed_mem {acc : MemoryAccessType mem_payload} (a : BitVec 32) (h : allowed acc a = true) (hg : Step32.isGap a = false) : isMem a = true := by
  unfold allowed at h
  unfold isMem
  split at h
  · simp [h]
  · rw [hg, Bool.or_false] at h; simp only [Bool.or_eq_true] at h; rcases h with (h | h) | h <;> simp [h]
  · simp [h]
  · cases h

section
variable {s : OState} (h : Good s)
include h

theorem fault_code (e : ExceptionType) (info : BitVec 32) : (ctx e info).trap = e := rfl

theorem exec_load {σ : Step32.State} (hm : MemRel σ.mem s) (wd : Step32.Width) (u : Bool) (rd r : BitVec 5) (imm : BitVec 12)
    (hg : Step32.aligned wd (xval s r + imm.signExtend 32) = true → Step32.isGap (xval s r + imm.signExtend 32) = false) :
    run (execute (.LOAD (imm, rg r, rg rd, u, wd.bytes))) s =
      let a := xval s r + imm.signExtend 32
      if !Step32.aligned wd a then .ok (.Trap (.Machine, ctx (.E_Load_Addr_Align ()) a, val s PC)) s
      else if Step32.isRam a || Step32.isRodata a || Step32.isText a then .ok (.Retire_Success ()) (wx s rd (σ.load wd u a))
      else .ok (.Trap (.Machine, ctx (.E_Load_Access_Fault ()) a, val s PC)) s := by
  have hw : wd.bytes = 1 ∨ wd.bytes = 2 ∨ wd.bytes = 4 := by cases wd <;> simp [Step32.Width.bytes]
  have hx : decide (wd.bytes ≤ Functions.xlen_bytes) = true := by cases wd <;> rfl
  have ext : extend_value u (word σ.mem wd.bytes (xval s r + imm.signExtend 32)) = σ.load wd u (xval s r + imm.signExtend 32) := by
    cases wd <;> cases u <;> first | rfl | exact BitVec.signExtend_eq _ | exact BitVec.setWidth_eq _
  have vr := vmem_read_run h r (imm.signExtend 32) wd.bytes hw (word σ.mem wd.bytes (xval s r + imm.signExtend 32))
    (fun hal ha => word_run hm _ _ hw hal (allowed_mem _ ha (hg (decide_eq_true hal))))
  show run (execute_LOAD imm (rg r) (rg rd) u wd.bytes) s = _
  by_cases hal : (xval s r + imm.signExtend 32).toNat % wd.bytes = 0
  · have al : Step32.aligned wd (xval s r + imm.signExtend 32) = true := decide_eq_true hal
    by_cases c : (Step32.isRam (xval s r + imm.signExtend 32) || Step32.isRodata (xval s r + imm.signExtend 32) || Step32.isText (xval s r + imm.signExtend 32)) = true
    · have c' : allowed (.Load .Data) (xval s r + imm.signExtend 32) = true := by unfold allowed; rw [hg al, Bool.or_false]; exact c
      ev [execute_LOAD, hx, sign_extend, Sail.BitVec.signExtend, vr, hal, c, c', al, wX_run, RETIRE_SUCCESS, ne_eq, not_true_eq_false, ext]
    · have c' : ¬ allowed (.Load .Data) (xval s r + imm.signExtend 32) = true := by unfold allowed; rw [hg al, Bool.or_false]; exact c
      ev [execute_LOAD, hx, sign_extend, Sail.BitVec.signExtend, vr, hal, c, c', al, ne_eq, not_true_eq_false]
  · have al : Step32.aligned wd (xval s r + imm.signExtend 32) = false := decide_eq_false hal
    ev [execute_LOAD, hx, sign_extend, Sail.BitVec.signExtend, vr, hal, al, ne_eq, not_false_eq_true]

end

end Link
