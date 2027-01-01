import Link.Main

/-!
# The clock between the steps

The official main loop (`loop`) calls the step function again and again and, after a number of steps that the platform chooses, lets the clock tick (`tick_clock`).
`tick_rel`: a tick changes nothing that a program of our instruction set can see.  `official_run_ticks`: any number of steps with ticks after any of them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

theorem rr_mcycle {s : OState} (h : Full s) : @run (BitVec 64) (readReg mcycle) s = .ok (val s mcycle) s := run_read h mcycle
theorem rr_mtime {s : OState} (h : Full s) : @run (BitVec 64) (readReg mtime) s = .ok (val s mtime) s := run_read h mtime

/-- One tick of the official clock: the cycle counter and the time go on, nothing else changes. -/
theorem tick_rel {σ : Step32.State} {s : OState} (h : Rel σ s) : ∃ s', run (tick_clock ()) s = .ok () s' ∧ Rel σ s' := by
  have hc : ∃ c, run (should_inc_mcycle (val s cur_privilege)) s = .ok c s := by
    unfold should_inc_mcycle
    ev [run_read h.good.full]
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := hc
  unfold tick_clock clint_tick_clock
  cases c with
  | true =>
    ev [rr_cur_privilege, rr_mcycle, rr_mtime, h.good.full, Full.wr, hc]
    exact ⟨_, rfl, Rel.wr (r := mtime) (Rel.wr (r := mcycle) h _ rfl rfl (by decide)) _ rfl rfl (by decide)⟩
  | false =>
    ev [rr_cur_privilege, rr_mcycle, rr_mtime, h.good.full, Full.wr, hc]
    exact ⟨_, rfl, Rel.wr (r := mtime) h _ rfl rfl (by decide)⟩

/-- `n` calls of the official step function, numbered from `k`; after step number `j` the clock ticks if `ticks j`. -/
def officialRunTicks (ticks : Nat → Bool) : Nat → Nat → OState → Res Unit
  | 0, _, s => .ok () s
  | n + 1, k, s =>
    Res.bind (run (try_step k true) s) (fun _ s' =>
      Res.bind (if ticks k then run (tick_clock ()) s' else .ok () s') (fun _ s'' => officialRunTicks ticks n (k + 1) s''))

/-- **Any number of steps, with the clock ticking after any of them.** -/
theorem official_run_ticks (ticks : Nat → Bool) (n : Nat) {σ σ' : Step32.State} {s : OState} (k : Nat) (h : Rel σ s) (hr : Step32.run n σ = some σ') :
    ∃ s', officialRunTicks ticks n k s = .ok () s' ∧ Rel σ' s' := by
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
      have ht : ∃ s2, (if ticks k then run (tick_clock ()) s1 else .ok () s1) = .ok () s2 ∧ Rel σ1 s2 := by
        split
        · exact tick_rel e2
        · exact ⟨s1, rfl, e2⟩
      obtain ⟨s2, e3, e4⟩ := ht
      obtain ⟨s', e5, e6⟩ := ih (k + 1) e4 hr
      refine ⟨s', ?_, e6⟩
      unfold officialRunTicks
      rw [e1, bind_ok, e3, bind_ok, e5]
    | fault f => rw [hst] at hr; cases hr
    | outside => rw [hst] at hr; cases hr

end Link

#print axioms Link.official_run_ticks
