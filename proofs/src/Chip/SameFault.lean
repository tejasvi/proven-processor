/-
Chip.SameFault: where the plain specification stops with a fault, or leaves the code memory by a jump, the machine stops with its fault record.
-/
import Chip.SameStep

namespace Chip

open M (Word Tok)
open Step32 (Inst Decoded Alu Cond Width Fault)

/-- The machine has its own numbers for the causes of a fault.  All faults of a jump have the number 6. -/
def causeOf : Fault → ℕ
  | .illegal => 0 | .breakpoint => 1 | .loadMisaligned => 2 | .storeMisaligned => 3 | .loadAccess => 4 | .storeAccess => 5
  | .fetchMisaligned => 6 | .fetchAccess => 6 | .ecall => 8

/-- only an environment call gives the fault of an environment call -/
theorem fault_ecall {σ : Step32.State} {w : Word} (h : Step32.stepWord w σ = .fault .ecall) : Step32.decode w = .inst .ecall := by
  have j : ∀ (s : Step32.State) (t : Word), Step32.jump s t ≠ .fault .ecall := fun s t => by unfold Step32.jump; split_ifs <;> simp
  unfold Step32.stepWord at h
  cases hd : Step32.decode w with
  | illegal => rw [hd] at h; simp at h
  | outside => rw [hd] at h; simp at h
  | inst i =>
    rw [hd] at h
    simp only at h
    cases i <;> simp only [Step32.exec] at h <;> (try split_ifs at h) <;> first | rfl | exact absurd h (j _ _) | simp at h

/-- `Stops σ c`: at the instruction at the program counter the run ends with the machine's cause number `c`.  Either the specification faults there (environment calls
and the machine's own words left out), or it jumps out of the code memory. -/
def Stops (σ : Step32.State) (c : ℕ) : Prop :=
  (∃ f, Step32.step σ = .fault f ∧ f ≠ .ecall ∧ ¬Own (σ.load32 σ.pc) ∧ c = causeOf f) ∨
  (∃ σ', Step32.step σ = .next σ' ∧ Step32.isCode σ'.pc = false ∧ σ'.pc ≠ σ.pc + 4 ∧ c = 6)

/-- the tokens of a fault: the cause, the eight hexadecimal digits of the address of the instruction, the end mark -/
def faultToks (c : ℕ) (pc : Word) : List Tok :=
  ⟨M.fFLT, c⟩ :: ((List.range 8).map fun i => (⟨M.fHEX, pc.toNat / 16 ^ (7 - i) % 16⟩ : Tok)) ++ [⟨M.fHALT, 0⟩]

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536)
include R hc

/-- the address that a fault record names is the program counter of the specification -/
theorem Same.pc_nat : 262144 + 4 * s.pc = σ.pc.toNat := by
  rw [R.pc, codeAddr_nat hc.le, show s.pc = s.anchor + s.n from Nat.mod_eq_of_lt hc]

variable (hn : s.n ≠ 63)
include hn

/-- One step that ends with a fault.  If the plain specification stops at the instruction at the program counter with a fault that is not an environment call, and the
instruction is not one of the machine's own words, then the machine stops with the fault record of the same cause and address. -/
theorem Same.faults {f : Fault} (h : Step32.step σ = .fault f) (hf : f ≠ .ecall) (ho : ¬Own (σ.load32 σ.pc)) :
    M.opOf (E.rom s.pc) ∈ plainOps ∧ M.stepM E s = some (M.stop s (causeOf f)) := by
  rw [R.step_eq hc] at h
  unfold Step32.stepWord at h
  have w := R.word hc rfl ho
  have he : Step32.decode (σ.load32 σ.pc) ≠ .inst .ecall := fun e => by
    rw [e] at h; simp only [Step32.exec, Step32.Outcome.fault.injEq] at h; exact hf h.symm
  refine ⟨R.op_plain hc ho he, ?_⟩
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | outside => rw [hd] at h; simp at h
  | illegal =>
    rw [hd] at h w
    simp only [Step32.Outcome.fault.injEq] at h
    subst h
    have F : Fields (E.rom s.pc) 0 0 0 0 0 := by rw [w]; show Fields (0 : Word) 0 0 0 0 0; constructor <;> decide
    exact step_rest hn F (by simp)
  | inst i =>
    rw [hd] at h
    simp only at h
    cases i with
    | lui rd imm => simp [Step32.exec] at h
    | auipc rd imm => simp [Step32.exec] at h
    | jal rd o =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, bad⟩ := R.jal hn hc hd
      cases g : goodTarget (σ.pc + o.signExtend 32) with
      | true => rw [jump_good g] at h; simp at h
      | false =>
        rcases jump_bad (σ := σ.setX rd (σ.pc + 4)) g with e | ⟨e, _⟩
        · rw [e] at h; simp only [Step32.Outcome.fault.injEq] at h; subst h; exact bad g
        · rw [e] at h; simp at h
    | jalr rd a imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, bad⟩ := R.jalr hn hc hd
      cases g : goodTarget ((σ.x a + imm.signExtend 32) &&& ~~~1#32) with
      | true => rw [jump_good g] at h; simp at h
      | false =>
        rcases jump_bad (σ := σ.setX rd (σ.pc + 4)) g with e | ⟨e, _⟩
        · rw [e] at h; simp only [Step32.Outcome.fault.injEq] at h; subst h; exact bad g
        · rw [e] at h; simp at h
    | branch c a b o =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, _, bad⟩ := R.branch hn hc hd
      cases k : Step32.cond c (σ.x a) (σ.x b) with
      | false => rw [k] at h; simp at h
      | true =>
        rw [k] at h
        simp only [ite_true] at h
        cases g : goodTarget (σ.pc + o.signExtend 32) with
        | true => rw [jump_good g] at h; simp at h
        | false =>
          rcases jump_bad (σ := σ) g with e | ⟨e, _⟩
          · rw [e] at h; simp only [Step32.Outcome.fault.injEq] at h; subst h; exact bad k g
          · rw [e] at h; simp at h
    | load w u rd a imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, mis, _, acc⟩ := R.load hn hc hd rfl
      cases al : Step32.aligned w (σ.x a + imm.signExtend 32) with
      | false =>
        rw [al] at h; simp only [Bool.not_false, ite_true, Step32.Outcome.fault.injEq] at h
        subst h; exact mis al
      | true =>
        cases ar : Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32) || Step32.isText (σ.x a + imm.signExtend 32) with
        | false =>
          rw [al, ar] at h
          cases gp : Step32.isGap (σ.x a + imm.signExtend 32) with
          | true => rw [gp] at h; simp at h
          | false =>
            rw [gp] at h
            simp only [Bool.not_true, Bool.false_eq_true, ite_false, Step32.Outcome.fault.injEq] at h
            subst h; exact acc al ar
        | true => rw [al, ar] at h; simp at h
    | store w a b imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, mis, _, acc⟩ := R.store hn hc hd rfl
      cases al : Step32.aligned w (σ.x a + imm.signExtend 32) with
      | false =>
        rw [al] at h; simp only [Bool.not_false, ite_true, Step32.Outcome.fault.injEq] at h
        subst h; exact mis al
      | true =>
        cases ar : Step32.isRam (σ.x a + imm.signExtend 32) with
        | false =>
          rw [al, ar] at h
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, Step32.Outcome.fault.injEq] at h
          subst h; exact acc al ar
        | true => rw [al, ar] at h; simp at h
    | opImm op rd a imm => simp [Step32.exec] at h
    | shiftImm op rd a sh => simp [Step32.exec] at h
    | op op rd a b => simp [Step32.exec] at h
    | fence => simp [Step32.exec] at h
    | ecall => exact absurd hd he
    | ebreak =>
      simp only [Step32.exec, Step32.Outcome.fault.injEq] at h
      subst h
      have F : Fields (E.rom s.pc) 40 0 0 0 0 := by rw [w, hd]; exact pack_fields (by decide) (by decide) (by decide) (by decide) (by decide)
      exact step_rest hn F (by simp)

/-- A jump out of the code memory.  The specification makes the jump and faults at the next fetch; the machine stops at the jump itself, with cause 6 and the address of
the jump. -/
theorem Same.leaves {σ' : Step32.State} (h : Step32.step σ = .next σ') (hout : Step32.isCode σ'.pc = false) (hj : σ'.pc ≠ σ.pc + 4) :
    M.opOf (E.rom s.pc) ∈ plainOps ∧ M.stepM E s = some (M.stop s 6) := by
  rw [R.step_eq hc] at h
  unfold Step32.stepWord at h
  have adv : ∀ (rd : Step32.Reg) (v : Word), (σ.setX rd v).advance.pc = σ.pc + 4 := fun rd v => by unfold Step32.State.setX; split_ifs <;> rfl
  have no : ∀ t, Step32.isCode t = false → goodTarget t = false := fun t e => by unfold goodTarget; rw [e]; simp
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | illegal => rw [hd] at h; simp at h
  | outside => rw [hd] at h; simp at h
  | inst i =>
    rw [hd] at h
    simp only at h
    refine ⟨R.op_plain hc (inst_not_own hd) (fun e => by rw [hd] at e; simp only [Decoded.inst.injEq] at e; rw [e] at h; simp [Step32.exec] at h), ?_⟩
    cases i with
    | jal rd o =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, bad⟩ := R.jal hn hc hd
      unfold Step32.jump at h
      split_ifs at h with h4
      simp only [Step32.Outcome.next.injEq] at h; subst h
      exact bad (no _ hout)
    | jalr rd a imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, bad⟩ := R.jalr hn hc hd
      unfold Step32.jump at h
      split_ifs at h with h4
      simp only [Step32.Outcome.next.injEq] at h; subst h
      exact bad (no _ hout)
    | branch c a b o =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, _, bad⟩ := R.branch hn hc hd
      cases k : Step32.cond c (σ.x a) (σ.x b) with
      | false =>
        rw [k] at h; simp only [Bool.false_eq_true, ite_false, Step32.Outcome.next.injEq] at h; subst h
        exact absurd rfl hj
      | true =>
        rw [k] at h; simp only [ite_true] at h
        unfold Step32.jump at h
        split_ifs at h with h4
        simp only [Step32.Outcome.next.injEq] at h; subst h
        exact bad k (no _ hout)
    | load w u rd a imm =>
      simp only [Step32.exec] at h
      split_ifs at h
      simp only [Step32.Outcome.next.injEq] at h; subst h; exact absurd (adv _ _) hj
    | store w a b imm =>
      simp only [Step32.exec] at h
      split_ifs at h
      simp only [Step32.Outcome.next.injEq] at h; subst h; exact absurd rfl hj
    | ecall => simp [Step32.exec] at h
    | ebreak => simp [Step32.exec] at h
    | fence => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact absurd rfl hj
    | _ => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact absurd (adv _ _) hj

/-- both kinds of an end: the machine writes the fault record with the address of the instruction, and nothing follows -/
theorem Same.stops {c : ℕ} (h : Stops σ c) : M.opOf (E.rom s.pc) ∈ plainOps ∧ M.stepM E s = some ⟨faultToks c σ.pc, none⟩ := by
  have e : M.stop s c = ⟨faultToks c σ.pc, none⟩ := by
    unfold M.stop M.faultRec faultToks; rw [R.pc_nat hc]
  rcases h with ⟨f, h1, h2, h3, rfl⟩ | ⟨σ', h1, h2, h3, rfl⟩
  · rw [← e]; exact R.faults hc hn h1 h2 h3
  · rw [← e]; exact R.leaves hc hn h1 h2 h3

end

end Chip
