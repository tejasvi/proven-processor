/-
Adder.Path: how the program is run by hand.  A path is a list of instructions with the way that each branch takes.  It changes registers and memory by one function (`effs`), when every load, store and branch on it is as the path says
(`oks`); that the path stands in the program is checked by the kernel (`follows`).
-/
import Adder.Program
import Sha.Memory

namespace Adder

open Step32 (Reg Inst State Alu Cond Width Outcome)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj exec_store word_far word_same run_add run_then run_one)

abbrev Word := BitVec 32
abbrev Byte := BitVec 8

/-- registers and memory -/
abbrev RM := (Reg → Word) × (Word → Byte)

/-- one instruction on a path: it goes on to the next word, or a branch is taken, or a jump is made, to word `q` -/
inductive Move
  | on (i : Inst)
  | jp (i : Inst) (q : ℕ)

/-- what the instruction does to registers and memory -/
def eff (s : RM) : Inst → RM
  | .lui rd imm => (put s.1 rd (imm ++ 0#12), s.2)
  | .opImm op rd rs1 imm => (put s.1 rd (Step32.alu op (get s.1 rs1) (imm.signExtend 32)), s.2)
  | .shiftImm op rd rs1 sh => (put s.1 rd (Step32.alu op (get s.1 rs1) (sh.setWidth 32)), s.2)
  | .op op rd rs1 rs2 => (put s.1 rd (Step32.alu op (get s.1 rs1) (get s.1 rs2)), s.2)
  | .load .word _ rd rs1 imm => (put s.1 rd (word s.2 (get s.1 rs1 + imm.signExtend 32)), s.2)
  | .store .word rs1 rs2 imm => (s.1, sto s.2 (get s.1 rs1 + imm.signExtend 32) (get s.1 rs2))
  | _ => s

/-- what has to hold, so that the instruction does this and goes this way -/
def ok (s : RM) : Move → Prop
  | .on (.lui ..) | .on (.opImm ..) | .on (.shiftImm ..) | .on (.op ..) => True
  | .on (.load .word _ _ rs1 imm) => (get s.1 rs1 + imm.signExtend 32).toNat % 4 = 0 ∧ (get s.1 rs1 + imm.signExtend 32).toNat < 0x8800
  | .on (.store .word rs1 _ imm) => (get s.1 rs1 + imm.signExtend 32).toNat % 4 = 0 ∧ (get s.1 rs1 + imm.signExtend 32).toNat < 0x8000
  | .on (.branch c rs1 rs2 _) => Step32.cond c (get s.1 rs1) (get s.1 rs2) = false
  | .jp (.branch c rs1 rs2 _) _ => Step32.cond c (get s.1 rs1) (get s.1 rs2) = true
  | .jp (.jal rd _) _ => rd = 0
  | _ => False

def Move.inst : Move → Inst
  | .on i => i
  | .jp i _ => i
def Move.next (i : ℕ) : Move → ℕ
  | .on _ => i + 1
  | .jp _ q => q

def effs : List Move → RM → RM
  | [], s => s
  | x :: xs, s => effs xs (eff s x.inst)
def oks : List Move → RM → Prop
  | [], _ => True
  | x :: xs, s => ok s x ∧ oks xs (eff s x.inst)
def ends : ℕ → List Move → ℕ
  | i, [] => i
  | i, x :: xs => ends (x.next i) xs

/-! ### the program in the memory -/

/-- the program stands in the code memory -/
def Code (m : Word → Byte) : Prop := ∀ i, i < 107 → word m (at' i) = program.getD i 0

/-- the target of a branch or a jump at word `i` is word `q` -/
def hits (i q : ℕ) : Inst → Bool
  | .branch _ _ _ off => at' i + off.signExtend 32 = at' q
  | .jal _ off => at' i + off.signExtend 32 = at' q
  | _ => false

/-- the path `xs` from word `i` on stands in the program -/
def follows : ℕ → List Move → Bool
  | _, [] => true
  | i, x :: xs => decide (i < 107) && decide (Step32.decode (program.getD i 0) = .inst x.inst) && (match x with | .on _ => true | .jp ins q => hits i q ins && decide (q < 107)) && follows (x.next i) xs

/-! ### the tokens of an instruction -/

/-- **The most tokens that the processor writes for an instruction**, by its kind: 12 for a division, 4 for a byte or a halfword that is stored, 1 for a branch, a jump or a stored word, and 3 for all others.  (That the processor keeps to
this is proven in `ChatTotal.lean`, `record_price`.) -/
def price : Inst → ℕ
  | .op .div _ _ _ | .op .divu _ _ _ | .op .rem _ _ _ | .op .remu _ _ _ => 12
  | .branch .. | .jal .. | .jalr .. | .store .word _ _ _ => 1
  | .store .. => 4
  | _ => 3
theorem price_pos (i : Inst) : 1 ≤ price i := by unfold price; split <;> norm_num

/-- the price of the instruction at the program counter -/
def toll (σ : State) : ℕ := match Step32.decode (σ.load32 σ.pc) with
  | .inst i => price i
  | _ => 0
/-- the price of the next `n` instructions together -/
def tolls : ℕ → State → ℕ
  | 0, _ => 0
  | n + 1, σ => toll σ + match Step32.step σ with
    | .next σ1 => tolls n σ1
    | _ => 0

/-- **The program goes from `σ` to `σ'`** in `n` instructions, and their price is at most `c` -/
structure Walk (n c : ℕ) (σ σ' : State) : Prop where
  run : Step32.run n σ = some σ'
  pays : tolls n σ ≤ c
theorem Walk.le {n c d : ℕ} {σ σ' : State} (h : Walk n c σ σ') (hd : c ≤ d) : Walk n d σ σ' := ⟨h.run, h.pays.trans hd⟩

/-- the price of a path -/
def cost : List Move → ℕ
  | [] => 0
  | x :: xs => price x.inst + cost xs

theorem at_toNat {i : ℕ} (h : i < 107) : (at' i).toNat = 0x40000 + 4 * i := Sha.at_toNat (by omega)

theorem step_at {m : Word → Byte} (hc : Code m) {i : ℕ} (hi : i < 107) {ins : Inst} (h : Step32.decode (program.getD i 0) = .inst ins) (ρ : Reg → Word) :
    Step32.step ⟨ρ, at' i, m⟩ = Step32.exec ins ⟨ρ, at' i, m⟩ := by
  have t := at_toNat hi
  have l : (⟨ρ, at' i, m⟩ : State).load32 (at' i) = program.getD i 0 := hc i hi
  unfold Step32.step
  have a : ¬(at' i).toNat % 4 ≠ 0 := by rw [t]; omega
  have b : Step32.isCode (at' i) = true := by unfold Step32.isCode; rw [t]; simp; omega
  simp only [a, b, l, ite_false, Bool.not_true, Bool.false_eq_true]
  unfold Step32.stepWord; rw [h]

theorem adr_self (a : Word) : adr a.toNat = a := by unfold adr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- a store into the data memory leaves the program alone -/
theorem Code.sto {m : Word → Byte} (hc : Code m) {a : Word} (v : Word) (h4 : a.toNat % 4 = 0) (h : a.toNat < 0x8000) : Code (sto m a v) := fun i hi => by
  rw [← adr_self a]; show word _ (adr (0x40000 + 4 * i)) = _
  rw [word_far v (by omega) (by omega) (by omega)]; exact hc i hi

/-- one instruction of a path -/
theorem step_ok {m : Word → Byte} (hc : Code m) {i : ℕ} (hi : i < 107) {x : Move} (h : Step32.decode (program.getD i 0) = .inst x.inst) (hq : ∀ ins q, x = .jp ins q → hits i q ins = true ∧ q < 107) {ρ : Reg → Word}
    (k : ok (ρ, m) x) : Step32.step ⟨ρ, at' i, m⟩ = .next ⟨(eff (ρ, m) x.inst).1, at' (x.next i), (eff (ρ, m) x.inst).2⟩ ∧ Code (eff (ρ, m) x.inst).2 := by
  rw [step_at hc hi h]
  have set : ∀ (rd : Reg) (v : Word), ((⟨ρ, at' i, m⟩ : State).setX rd v).advance = ⟨put ρ rd v, at' (i + 1), m⟩ := by
    intro rd v; unfold State.setX put State.advance; split_ifs <;> simp only [at_next]
  have jump : ∀ (q : ℕ), q < 107 → Step32.jump ⟨ρ, at' i, m⟩ (at' q) = .next ⟨ρ, at' q, m⟩ := fun q hq => by
    unfold Step32.jump; exact ite_eq_left (by rw [at_toNat hq]; omega)
  cases x with
  | on ins =>
    cases ins with
    | lui rd imm => exact ⟨congrArg Outcome.next (set _ _), hc⟩
    | opImm op rd rs1 imm => exact ⟨congrArg Outcome.next (set _ _), hc⟩
    | shiftImm op rd rs1 sh => exact ⟨congrArg Outcome.next (set _ _), hc⟩
    | op op rd rs1 rs2 => exact ⟨congrArg Outcome.next (set _ _), hc⟩
    | load w u rd rs1 imm =>
      cases w with
      | word =>
        obtain ⟨h1, h2⟩ := k
        simp only at h1 h2
        refine ⟨?_, hc⟩
        have a : Step32.aligned .word (get ρ rs1 + imm.signExtend 32) = true := by simpa [Step32.aligned, Width.bytes] using h1
        have b : (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32) || Step32.isText (get ρ rs1 + imm.signExtend 32)) = true := by
          simp only [Step32.isRam, Step32.isRodata, Step32.isText, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
        show (if (!Step32.aligned .word (get ρ rs1 + imm.signExtend 32)) = true then _ else if (Step32.isRam (get ρ rs1 + imm.signExtend 32) || Step32.isRodata (get ρ rs1 + imm.signExtend 32) ||
          Step32.isText (get ρ rs1 + imm.signExtend 32)) = true then _ else _) = _
        rw [a, b]; exact congrArg Outcome.next (set _ _)
      | byte => exact absurd k (by cases u <;> exact id)
      | half => exact absurd k (by cases u <;> exact id)
    | store w rs1 rs2 imm =>
      cases w with
      | word =>
        obtain ⟨h1, h2⟩ := k
        simp only at h1 h2
        have e : get ρ rs1 + imm.signExtend 32 = adr (get ρ rs1 + imm.signExtend 32).toNat := (adr_self _).symm
        refine ⟨?_, hc.sto _ h1 h2⟩
        rw [show (Move.on (.store .word rs1 rs2 imm)).inst = .store .word rs1 rs2 imm from rfl, exec_store e h1 h2, at_next]
        show _ = Outcome.next ⟨ρ, at' (i + 1), sto m (get ρ rs1 + imm.signExtend 32) (get ρ rs2)⟩
        rw [← e]
      | byte => exact absurd k id
      | half => exact absurd k id
    | branch c rs1 rs2 off =>
      refine ⟨?_, hc⟩
      have k : Step32.cond c (get ρ rs1) (get ρ rs2) = false := k
      show (if Step32.cond c (get ρ rs1) (get ρ rs2) = true then _ else Outcome.next (State.advance ⟨ρ, at' i, m⟩)) = _
      rw [k]; show Outcome.next (State.advance ⟨ρ, at' i, m⟩) = _
      unfold State.advance; rw [at_next]; rfl
    | _ => exact absurd k id
  | jp ins q =>
    obtain ⟨t, lt⟩ := hq ins q rfl
    cases ins with
    | branch c rs1 rs2 off =>
      refine ⟨?_, hc⟩
      have k : Step32.cond c (get ρ rs1) (get ρ rs2) = true := k
      have t : at' i + off.signExtend 32 = at' q := by simpa [hits] using t
      show (if Step32.cond c (get ρ rs1) (get ρ rs2) = true then Step32.jump ⟨ρ, at' i, m⟩ (at' i + off.signExtend 32) else _) = _
      rw [ite_eq_left k, t]; exact jump q lt
    | jal rd off =>
      have k : rd = 0 := k
      subst k
      refine ⟨?_, hc⟩
      have t : at' i + off.signExtend 32 = at' q := by simpa [hits] using t
      show Step32.jump ((⟨ρ, at' i, m⟩ : State).setX 0 (at' i + 4)) (at' i + off.signExtend 32) = _
      rw [t]; exact jump q lt
    | _ => exact absurd k id

/-- **A path.**  If it stands in the program and every load, store and branch is as it says, then the program runs along it, and pays its price. -/
theorem run_path : ∀ (xs : List Move) (i : ℕ) (ρ : Reg → Word) (m : Word → Byte), Code m → follows i xs = true → oks xs (ρ, m) →
    Walk xs.length (cost xs) ⟨ρ, at' i, m⟩ ⟨(effs xs (ρ, m)).1, at' (ends i xs), (effs xs (ρ, m)).2⟩ ∧ Code (effs xs (ρ, m)).2 := by
  intro xs
  induction xs with
  | nil => intro i ρ m hc _ _; exact ⟨⟨rfl, le_rfl⟩, hc⟩
  | cons x xs ih =>
    intro i ρ m hc hf hk
    unfold follows at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hf
    obtain ⟨s1, c1⟩ := step_ok hc h1 h2 (fun ins q e => by subst e; simpa using h3) hk.1
    obtain ⟨⟨r, k⟩, c2⟩ := ih (x.next i) _ _ c1 h4 hk.2
    refine ⟨⟨?_, ?_⟩, c2⟩
    · rw [List.length_cons, show xs.length + 1 = 1 + xs.length by ring, run_then (run_one s1)]
      exact r
    · have t : toll ⟨ρ, at' i, m⟩ = price x.inst := by
        unfold toll
        rw [show (⟨ρ, at' i, m⟩ : State).load32 (⟨ρ, at' i, m⟩ : State).pc = program.getD i 0 from hc i h1, h2]
      show toll _ + _ ≤ price x.inst + cost xs
      rw [t, s1]
      exact Nat.add_le_add_left k _

end Adder
