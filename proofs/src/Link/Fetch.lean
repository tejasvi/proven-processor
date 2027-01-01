import Link.ExecLoad

/-!
# Instruction fetch

At a program counter that is a multiple of 4 and inside the code region the official fetch gives the word that stands there (words whose two low bits are not 11 come
as a 16-bit instruction; without compressed instructions these are illegal).  Elsewhere it gives the exception of the manual.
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

section
variable {s : OState} (h : Good s)
include h

theorem fetch_bytes_run (a : BitVec 32) (hal : a.toNat % 4 = 0) (v : BitVec (8 * 4))
    (hv : Step32.isCode a = true → run (PreSail.readBytes 4 a.toNat) s = .ok (v, none) s) :
    run (fetch_bytes a a 4) s =
      if Step32.isCode a then .ok (.FetchBytes_Success v) s else .ok (.FetchBytes_Exception (ctx (.E_Fetch_Access_Fault ()) a)) s := by
  unfold fetch_bytes ext_fetch_check_pc
  have mr := mem_read_run h .fetch a 4 (by omega) hal v hv
  have e : (pa a == pa a) = true := by unfold pa; exact beq_self_eq_true (a.setWidth 34)
  by_cases c : Step32.isCode a = true
  · have c' : allowed (.InstructionFetch ()) a = true := c
    ev [run_read h.full, h.priv, eff_run h, translate_run h .fetch, mr, c, c']
    exact congrArg (fun x => EStateM.Result.ok (FetchBytes_Result.FetchBytes_Success x) s) (BitVec.setWidth_eq v)
  · have c' : ¬ allowed (.InstructionFetch ()) a = true := c
    ev [run_read h.full, h.priv, eff_run h, translate_run h .fetch, mr, c, c', excctx_run h, accFault, e]

/-- What a fetched word looks like to the step function. -/
def fetched (w : BitVec 32) : FetchResult :=
  if w.extractLsb' 0 2 = 0b11#2 then .F_Base w else .F_RVC (w.extractLsb' 0 16)

omit h in
/-- The two low bits of the program counter, as the official model asks for them. -/
theorem misal (a : BitVec 32) :
    ((BitVec.access a 0 != 0#1) || (BitVec.access a 1 != 0#1)) = decide (a.toNat % 4 ≠ 0) := by
  have b0 : (BitVec.access a 0 != 0#1) = a.getLsbD 0 := by
    unfold Sail.BitVec.access
    have : a[0]! = a.getLsbD 0 := by simp [BitVec.getLsbD_eq_getElem]
    rw [this]; cases a.getLsbD 0 <;> rfl
  have b1 : (BitVec.access a 1 != 0#1) = a.getLsbD 1 := by
    unfold Sail.BitVec.access
    have : a[1]! = a.getLsbD 1 := by simp [BitVec.getLsbD_eq_getElem]
    rw [this]; cases a.getLsbD 1 <;> rfl
  rw [b0, b1]
  cases e0 : a.getLsbD 0
  · have := mod4 a e0
    cases e1 : a.getLsbD 1
    · simp [this.2 e1]
    · have : ¬ a.toNat % 4 = 0 := fun e => by rw [this.1 e] at e1; cases e1
      simp [this]
  · have : ¬ a.toNat % 4 = 0 := by
      intro e
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_true_eq] at e0
      omega
    simp [this]

omit h in
theorem rvc_low (v : BitVec (8 * 4)) : isRVC (Sail.BitVec.extractLsb v 15 0) = !decide (BitVec.extractLsb' 0 2 (v : BitVec 32) = 0b11#2) := by
  unfold isRVC Functions.not
  have : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 15 0) 1 0 = BitVec.extractLsb' 0 2 (v : BitVec 32) :=
    sub_field (k := 0) (l := 16) (a := 0) (b := 2) (v : BitVec 32) (by omega)
  rw [this]
  rfl

theorem fetch_run {m : BitVec 32 → BitVec 8} (hm : MemRel m s) :
    run (fetch ()) s =
      if (val s PC).toNat % 4 ≠ 0 then .ok (.F_Error (ctx (.E_Fetch_Addr_Align ()) (val s PC))) s
      else if Step32.isCode (val s PC) then .ok (fetched (word m 4 (val s PC))) s
      else .ok (.F_Error (ctx (.E_Fetch_Access_Fault ()) (val s PC))) s := by
  unfold fetch get_config_rvfi ext_fetch_check_pc
  by_cases hal : (val s PC).toNat % 4 = 0
  · have fb := fetch_bytes_run h (val s PC) hal (word m 4 (val s PC))
      (fun hc => word_run hm _ 4 (by omega) hal (by unfold isMem; simp [hc]))
    by_cases c : Step32.isCode (val s PC) = true
    · ev [run_read h.full, cE_Zca h.full, cE_Ziccif h.full, misal, hal, aligned_va, fb, c, ne_eq, not_true_eq_false, decide_true, decide_false]
      unfold fetched
      by_cases l : BitVec.extractLsb' 0 2 (word m 4 (val s PC) : BitVec 32) = 0b11#2
      · ev [rvc_low, l, decide_true]
      · ev [rvc_low, l, decide_false]; rfl
    · ev [run_read h.full, cE_Zca h.full, cE_Ziccif h.full, misal, hal, aligned_va, fb, c, ne_eq, not_true_eq_false, decide_true, decide_false]
  · ev [run_read h.full, cE_Zca h.full, cE_Ziccif h.full, misal, hal, excctx_run h, ne_eq, not_false_eq_true, decide_true, decide_false]

end

end Link
