/-
Chip.Call: environment calls.  The specification raises an exception at `ecall` and says nothing more; a system has to serve the call.  This processor serves it itself.
-/
import Chip.Follow

namespace Chip

open M (Word Tok)

/-- **What the processor does at an environment call.**  Register a7 holds the number of the call and register a0 its argument.  At the number 93, exit, the processor writes its end mark and nothing else;
the exit code stays in a0.  At any other number it writes the fault record with the number 7 and the address of the instruction.  (The call with the number 1 prints a character, and the run goes on
behind it; it is left out here.) -/
def served (a7 pc : Word) : List Tok := if a7 = 93 then [⟨M.fHALT, 0⟩] else faultToks 7 pc

theorem served_len (a7 pc : Word) : 1 ≤ (served a7 pc).length ∧ (served a7 pc).length ≤ 10 := by
  unfold served; split_ifs
  · simp
  · rw [faultToks_len]; norm_num

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536)
include R hc

/-- One environment call other than the one that prints: the machine writes what `served` says, and nothing follows. -/
theorem Same.calls (hn : s.n ≠ 63) (h : Step32.step σ = .fault .ecall) (h1 : σ.x 17 ≠ 1) :
    M.opOf (E.rom s.pc) ∈ runOps ∧ M.stepM E s = some ⟨served (σ.x 17) σ.pc, none⟩ := by
  rw [R.step_eq hc] at h
  have hd := fault_ecall h
  have w : E.rom s.pc = pack 39 0 17 10 0 := R.word hc hd (inst_not_own hd)
  have F := pack_fields (op := 39) (rd := 0) (a := 17) (b := 10) (spare := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [← w] at F
  refine ⟨by rw [F.op]; decide, ?_⟩
  have a7 : s.get 17 = σ.x 17 := (R.reg 17).symm
  have e : M.stepM E s = M.call s (σ.x 17) := by
    unfold M.stepM
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rs1, F.rs2, show M.mulAlu 39 (s.get 17) (s.get 10) = none from rfl, show M.divAlu 39 (s.get 17) (s.get 10) = none from rfl]
    show M.step E s = _
    unfold M.step
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rs1, F.rs2, a7]
    rfl
  rw [e]
  unfold M.call served
  by_cases h93 : σ.x 17 = 93
  · rw [ite_eq_left h93, ite_eq_left h93]
  · rw [ite_eq_right h93, ite_eq_right h93, ite_eq_right h1]
    unfold M.stop M.faultRec faultToks; rw [R.pc_nat hc]

end

/-- The end of a run on tokens at an environment call: behind a refresh, if one is due, the next record of the machine is the one of the call, and the machine makes no step after it. -/
theorem Said.calls {E : M.Env} {s0 s : M.State} {l : List Tok} (A : Said E s0 l s) {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536)
    (h : Step32.step σ = .fault .ecall) (h1 : σ.x 17 ≠ 1) :
    ∃ s', Said E s0 (l ++ refreshOf s) s' ∧ Same E s' σ ∧ M.opOf (E.rom s'.pc) ∈ runOps ∧ M.stepM E s' = some ⟨served (σ.x 17) σ.pc, none⟩ := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  by_cases h63 : s.n = 63
  · obtain ⟨op, e⟩ := (R.refresh hc).calls (by show s.pc + 0 < 65536; omega) (by show (0 : ℕ) ≠ 63; decide) h h1
    have pc1 : (s.jump s.pc).pc = s.pc := by show (s.pc + 0) % 65536 = s.pc; omega
    have e0 : M.stepM E s = some ⟨[⟨M.fR, s.pc⟩], some (s.jump s.pc)⟩ := by
      unfold M.stepM M.step; rw [ite_eq_left h63, ite_eq_left h63]
    refine ⟨_, ?_, R.refresh hc, op, e⟩
    unfold refreshOf; rw [ite_eq_left h63]
    exact A.step (by rw [pc1] at op; exact op) e0 rfl
  · obtain ⟨op, e⟩ := R.calls hc h63 h h1
    refine ⟨s, ?_, R, op, e⟩
    unfold refreshOf; rw [ite_eq_right h63, List.append_nil]; exact A

end Chip
