import Link.State

/-!
# The switched-off extensions

In our configuration every question "is extension X enabled now?" has a fixed answer: yes for M, Zmmul, Zba and Ziccif, no for the others.
The one register that matters is `misa`, whose bit M must be set.
-/

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open extension Register

set_option linter.unusedSectionVars false

namespace Link

/-- The rules for a run, applied from the outside, with Boolean clean-up; `ev [...]` adds more. -/
macro "ev" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false, maxDischargeDepth := 60 }) only [↓run_pure, ↓run_id, ↓run_bind, ↓run_map, ↓run_write, ↓run_assert, ↓run_ite, ↓run_early,
      run_pure, run_id, run_bind, run_map, run_write, run_assert, run_ite, run_early, bind_ok, bind_error, ↓reduceRunMatch, reduceRunMatch,
      ↓runE_pure, ↓runE_id, ↓runE_bind, ↓runE_lift, ↓runE_throw, ↓runE_ite,
      runE_pure, runE_id, runE_bind, runE_lift, runE_throw, runE_ite, ↓reduceRunEMatch, reduceRunEMatch, bindE_ok, bindE_ret, bindE_error, lift_ok, lift_error,
      finish_ok, finish_ret, finish_error,
      Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, Functions.not, $ls,*])

attribute [local congr] bind_congr' bindE_congr'

section
variable {s : OState} (h : Full s)
include h

theorem cE_Zicsr : run (currentlyEnabled Ext_Zicsr) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_S : run (currentlyEnabled Ext_S) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h, cE_Zicsr h]
theorem cE_U : run (currentlyEnabled Ext_U) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h, cE_Zicsr h]
theorem cE_Sv32 : run (currentlyEnabled Ext_Sv32) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_S h]
theorem cE_Sv39 : run (currentlyEnabled Ext_Sv39) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_S h]
theorem cE_Sv48 : run (currentlyEnabled Ext_Sv48) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_S h]
theorem cE_Sv57 : run (currentlyEnabled Ext_Sv57) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_S h]
theorem cE_H : run (currentlyEnabled Ext_H) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h, cE_S h, cE_Sv32 h, cE_Sv39 h]
theorem cE_C : run (currentlyEnabled Ext_C) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h]
theorem cE_Zca : run (currentlyEnabled Ext_Zca) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_C h]
theorem cE_Ziccif : run (currentlyEnabled Ext_Ziccif) s = .ok true s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_B : run (currentlyEnabled Ext_B) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h]
theorem cE_Zba : run (currentlyEnabled Ext_Zba) s = .ok true s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_B h]
theorem cE_Zihpm : run (currentlyEnabled Ext_Zihpm) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zicsr h]
theorem cE_Zicntr : run (currentlyEnabled Ext_Zicntr) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zicsr h]
theorem cE_Smcntrpmf : run (currentlyEnabled Ext_Smcntrpmf) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zicntr h]
theorem cE_Sscofpmf : run (currentlyEnabled Ext_Sscofpmf) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zihpm h]
theorem cE_Sstc : run (currentlyEnabled Ext_Sstc) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Zicbom : run (currentlyEnabled Ext_Zicbom) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Zicboz : run (currentlyEnabled Ext_Zicboz) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Zimop : run (currentlyEnabled Ext_Zimop) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_A : run (currentlyEnabled Ext_A) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h]
theorem cE_Zaamo : run (currentlyEnabled Ext_Zaamo) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_A h]
theorem cE_Zabha : run (currentlyEnabled Ext_Zabha) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zaamo h]
theorem cE_Zacas : run (currentlyEnabled Ext_Zacas) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zaamo h]
theorem cE_Zicfiss : run (currentlyEnabled Ext_Zicfiss) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Zicsr h, cE_Zimop h, cE_Zaamo h]
theorem cE_Svade : run (currentlyEnabled Ext_Svade) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Svadu : run (currentlyEnabled Ext_Svadu) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Svukte : run (currentlyEnabled Ext_Svukte) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_Sv39 h]
theorem cE_Ssnpm : run (currentlyEnabled Ext_Ssnpm) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_S h]
theorem cE_Smmpm : run (currentlyEnabled Ext_Smmpm) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
theorem cE_Smnpm : run (currentlyEnabled Ext_Smnpm) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports]
end

section
variable {s : OState} (h : Good s)
include h

theorem cE_M : run (currentlyEnabled Ext_M) s = .ok true s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h.full, h.misaM, beq_self_eq_true]
theorem cE_Zmmul : run (currentlyEnabled Ext_Zmmul) s = .ok true s := by
  rw [currentlyEnabled]; ev [hartSupports, cE_M h]
theorem cE_Zicfilp : run (currentlyEnabled Ext_Zicfilp) s = .ok false s := by
  rw [currentlyEnabled]; ev [hartSupports, run_read h.full, cE_Zicsr h.full, h.priv, get_xLPE]

end

end Link
