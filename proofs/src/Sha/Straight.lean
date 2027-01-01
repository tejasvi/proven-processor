/-
Sha.Straight: how the program is run by hand.  Instructions that only compute or load are taken together: a list of them changes the registers by one function (`effs`), when every load on the way is
allowed (`cans`).  Stores and branches are single steps.  The memory is read and written word by word.
-/
import Sha.Program
import Mathlib.Tactic

namespace Sha

open Step32 (Reg Inst State Alu Cond Width Outcome)

/-! ### registers -/

/-- the value of register `r` in the register file `ρ` -/
def get (ρ : Reg → Word) (r : Reg) : Word := if r = 0 then 0 else ρ r
/-- the register file with `v` in register `r` -/
def put (ρ : Reg → Word) (r : Reg) (v : Word) : Reg → Word := if r = 0 then ρ else fun q => if q = r then v else ρ q

/-- the word at address `a` -/
def word (m : Word → Byte) (a : Word) : Word := m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- what an instruction that computes or loads does to the registers -/
def eff (m : Word → Byte) (i : Inst) (ρ : Reg → Word) : Reg → Word :=
  match i with
  | .lui rd imm => put ρ rd (imm ++ 0#12)
  | .opImm op rd rs1 imm => put ρ rd (Step32.alu op (get ρ rs1) (imm.signExtend 32))
  | .shiftImm op rd rs1 sh => put ρ rd (Step32.alu op (get ρ rs1) (sh.setWidth 32))
  | .op op rd rs1 rs2 => put ρ rd (Step32.alu op (get ρ rs1) (get ρ rs2))
  | .load .word _ rd rs1 imm => put ρ rd (word m (get ρ rs1 + imm.signExtend 32))
  | .load .byte true rd rs1 imm => put ρ rd ((m (get ρ rs1 + imm.signExtend 32)).setWidth 32)
  | _ => ρ

/-- it is such an instruction, and its load is allowed -/
def can (i : Inst) (ρ : Reg → Word) : Prop :=
  match i with
  | .lui .. | .opImm .. | .shiftImm .. | .op .. => True
  | .load .word _ _ rs1 imm => (get ρ rs1 + imm.signExtend 32).toNat % 4 = 0 ∧
      ((get ρ rs1 + imm.signExtend 32).toNat < 0x8000 ∨ 0x20000 ≤ (get ρ rs1 + imm.signExtend 32).toNat ∧ (get ρ rs1 + imm.signExtend 32).toNat < 0x40000)
  | .load .byte true _ rs1 imm => (get ρ rs1 + imm.signExtend 32).toNat < 0x8000
  | _ => False

theorem exec_can {i : Inst} {ρ : Reg → Word} {pc : Word} {m : Word → Byte} (h : can i ρ) : Step32.exec i ⟨ρ, pc, m⟩ = .next ⟨eff m i ρ, pc + 4, m⟩ := by
  have set : ∀ (rd : Reg) (v : Word), ((⟨ρ, pc, m⟩ : State).setX rd v).advance = ⟨put ρ rd v, pc + 4, m⟩ := by
    intro rd v; unfold State.setX put State.advance; split_ifs <;> rfl
  cases i with
  | lui rd imm => exact congrArg Outcome.next (set _ _)
  | opImm op rd rs1 imm => exact congrArg Outcome.next (set _ _)
  | shiftImm op rd rs1 sh => exact congrArg Outcome.next (set _ _)
  | op op rd rs1 rs2 => exact congrArg Outcome.next (set _ _)
  | load w u rd rs1 imm =>
    cases w with
    | word =>
      obtain ⟨h1, h2⟩ := h
      have a : Step32.aligned .word (get ρ rs1 + imm.signExtend 32) = true := by simpa [Step32.aligned, Width.bytes] using h1
      have b : (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32)) = true := by
        simpa [Step32.isRam, Step32.isRodata] using h2
      show (if (!Step32.aligned .word (get ρ rs1 + imm.signExtend 32)) = true then _ else if (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32) ||
        Step32.isText (get ρ rs1 + imm.signExtend 32)) = true then _ else _) = _
      rw [a, b]; exact congrArg Outcome.next (set _ _)
    | byte =>
      cases u with
      | false => exact absurd h id
      | true =>
        have h : (get ρ rs1 + imm.signExtend 32).toNat < 0x8000 := h
        have a : Step32.aligned .byte (get ρ rs1 + imm.signExtend 32) = true := by simp [Step32.aligned, Width.bytes, Nat.mod_one]
        have b : (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32)) = true := by
          show (decide ((get ρ rs1 + imm.signExtend 32).toNat < 0x8000) || _) = true
          rw [decide_eq_true h]; rfl
        show (if (!Step32.aligned .byte (get ρ rs1 + imm.signExtend 32)) = true then _ else if (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32) ||
          Step32.isText (get ρ rs1 + imm.signExtend 32)) = true then _ else _) = _
        rw [a, b]; exact congrArg Outcome.next (set _ _)
    | half => exact absurd h (by cases u <;> exact id)
  | _ => exact absurd h id

/-- a list of such instructions -/
def effs (m : Word → Byte) : List Inst → (Reg → Word) → (Reg → Word)
  | [], ρ => ρ
  | i :: is, ρ => effs m is (eff m i ρ)
def cans (m : Word → Byte) : List Inst → (Reg → Word) → Prop
  | [], _ => True
  | i :: is, ρ => can i ρ ∧ cans m is (eff m i ρ)

/-! ### the program in the memory -/

/-- the address of word `i` of the program -/
def at' (i : ℕ) : Word := BitVec.ofNat 32 (0x40000 + 4 * i)

/-- the program stands in the code memory -/
def Code (m : Word → Byte) : Prop := ∀ i w, program[i]? = some w → word m (at' i) = w

/-- the decoded program -/
def insts : List Inst := program.map fun w => match Step32.decode w with
  | .inst i => i
  | _ => .fence

theorem all_decoded : (program.all fun w => match Step32.decode w with | .inst _ => true | _ => false) = true := by decide +kernel
theorem program_length : program.length = 136 := by decide +kernel

theorem decode_at {i : ℕ} {ins : Inst} (h : insts[i]? = some ins) : ∃ w, program[i]? = some w ∧ Step32.decode w = .inst ins := by
  unfold insts at h
  rw [List.getElem?_map] at h
  obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp h
  have := List.all_eq_true.mp all_decoded w (List.mem_of_getElem? hw)
  refine ⟨w, hw, ?_⟩
  cases hd : Step32.decode w with
  | inst i' => rw [hd] at e; simp only at e; rw [e]
  | illegal => rw [hd] at this; simp at this
  | outside => rw [hd] at this; simp at this

theorem at_toNat {i : ℕ} (h : i < 136) : (at' i).toNat = 0x40000 + 4 * i := by unfold at'; rw [BitVec.toNat_ofNat]; omega
theorem at_next (i : ℕ) : at' i + 4 = at' (i + 1) := by
  unfold at'; rw [show 0x40000 + 4 * (i + 1) = (0x40000 + 4 * i) + 4 by ring]; exact (BitVec.ofNat_add (0x40000 + 4 * i) 4).symm

/-- one step at word `i` of the program -/
theorem step_at {m : Word → Byte} (hc : Code m) {i : ℕ} {ins : Inst} (h : insts[i]? = some ins) (ρ : Reg → Word) :
    Step32.step ⟨ρ, at' i, m⟩ = Step32.exec ins ⟨ρ, at' i, m⟩ := by
  obtain ⟨w, hw, hd⟩ := decode_at h
  have hi : i < 136 := by rw [← program_length]; exact (List.getElem?_eq_some_iff.mp hw).1
  have t := at_toNat hi
  have l : (⟨ρ, at' i, m⟩ : State).load32 (at' i) = w := hc i w hw
  unfold Step32.step
  have a : ¬(at' i).toNat % 4 ≠ 0 := by rw [t]; omega
  have b : Step32.isCode (at' i) = true := by unfold Step32.isCode; rw [t]; simp; omega
  simp only [a, b, l, ite_false, Bool.not_true, Bool.false_eq_true]
  unfold Step32.stepWord; rw [hd]

theorem run_add (a b : ℕ) (s : State) : Step32.run (a + b) s = (Step32.run a s).bind (Step32.run b) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    show (match Step32.step s with | .next s' => Step32.run (a + b) s' | _ => none) = ((match Step32.step s with | .next s' => Step32.run a s' | _ => none).bind _)
    cases Step32.step s with
    | next s' => exact ih s'
    | fault f => rfl
    | outside => rfl
theorem run_then {a b : ℕ} {s t : State} (h : Step32.run a s = some t) : Step32.run (a + b) s = Step32.run b t := by rw [run_add, h]; rfl
theorem run_one {s t : State} (h : Step32.step s = .next t) : Step32.run 1 s = some t := by
  show (match Step32.step s with | .next s' => Step32.run 0 s' | _ => none) = _; rw [h]; rfl

/-- **Straight-line code.**  The instructions `is` stand at word `i` of the program; they run to their end. -/
theorem run_seg {m : Word → Byte} (hc : Code m) : ∀ (is : List Inst) (i : ℕ) (ρ : Reg → Word), (insts.drop i).take is.length = is → cans m is ρ →
    Step32.run is.length ⟨ρ, at' i, m⟩ = some ⟨effs m is ρ, at' (i + is.length), m⟩ := by
  intro is
  induction is with
  | nil => intro i ρ _ _; rfl
  | cons x is ih =>
    intro i ρ h hs
    have hx : insts[i]? = some x := by
      have := congrArg (·[0]?) h
      simpa [List.getElem?_take, List.getElem?_drop] using this
    have hd : (insts.drop (i + 1)).take is.length = is := by
      have := congrArg (·.drop 1) h
      rw [List.length_cons, List.drop_take, List.drop_drop] at this
      simpa using this
    have s1 := step_at hc hx ρ
    rw [exec_can hs.1, at_next] at s1
    have := ih (i + 1) (eff m x ρ) hd hs.2
    rw [List.length_cons, show is.length + 1 = 1 + is.length by ring, run_then (run_one s1), this, show i + 1 + is.length = i + (1 + is.length) by ring]
    rfl

end Sha
