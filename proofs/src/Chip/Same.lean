/-
Chip.Same: when the machine on tokens and the plain specification hold the same state, and what keeps them equal.
-/
import Chip.Host

namespace Chip

open M (Word)
open Step32 (Inst Decoded Alu Cond Width)

/-- the address of word `i` of the code memory -/
def codeAddr (i : ℕ) : Word := BitVec.ofNat 32 (262144 + 4 * i)

theorem codeAddr_nat {i : ℕ} (h : i ≤ 65536) : (codeAddr i).toNat = 262144 + 4 * i := by
  unfold codeAddr; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
theorem codeAddr_succ (i : ℕ) : codeAddr i + 4 = codeAddr (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  unfold codeAddr; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show ((262144 + 4 * i) % 2 ^ 32 + 4) % 2 ^ 32 = _
  omega
theorem codeAddr_code {i : ℕ} (h : i < 65536) : Step32.isCode (codeAddr i) = true := by
  unfold Step32.isCode; rw [codeAddr_nat h.le]; simp; omega
/-- an address of the code memory that is a multiple of 4 is the address of a word -/
theorem codeAddr_of {t : Word} (h : goodTarget t = true) : ∃ i, i < 65536 ∧ t = codeAddr i ∧ (t.toNat - 262144) / 4 = i := by
  unfold goodTarget Step32.isCode at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h4, h1, h2⟩ := h
  refine ⟨(t.toNat - 262144) / 4, by omega, ?_, rfl⟩
  apply BitVec.eq_of_toNat_eq; rw [codeAddr_nat (by omega)]; omega

/-- The state `s` of the machine with the memories `E` and the state `σ` of the plain specification are the same: registers, program counter, the 32 KB of data memory,
the 128 KB of read-only data, the 2 KB of the text buffer, and in the code memory the words that the host stores for the program that stands there. -/
structure Same (E : M.Env) (s : M.State) (σ : Step32.State) : Prop where
  reg : ∀ r : Step32.Reg, σ.x r = s.get r.toNat
  pc : σ.pc = codeAddr (s.anchor + s.n)
  ram : ∀ i, i < 8192 → σ.load32 (BitVec.ofNat 32 (4 * i)) = s.ram i
  drom : ∀ i, i < 32768 → σ.load32 (BitVec.ofNat 32 (131072 + 4 * i)) = E.drom i
  text : ∀ i, i < 512 → σ.load32 (BitVec.ofNat 32 (32768 + 4 * i)) = E.text i
  rom : ∀ i, i < 65536 → ¬Own (σ.load32 (codeAddr i)) → E.rom i = romWord (codeAddr i) (Step32.decode (σ.load32 (codeAddr i)))

/-- what the host loads for a state of the specification: the predecoded program, the read-only data and the text buffer … -/
def hostEnv (σ : Step32.State) : M.Env where
  rom i := romWord (codeAddr i) (Step32.decode (σ.load32 (codeAddr i)))
  drom i := σ.load32 (BitVec.ofNat 32 (131072 + 4 * i))
  text i := σ.load32 (BitVec.ofNat 32 (32768 + 4 * i))
/-- … and the registers, the data memory and the program counter -/
def hostState (σ : Step32.State) : M.State where
  reg r := σ.reg (BitVec.ofNat 5 r)
  ram i := σ.load32 (BitVec.ofNat 32 (4 * i))
  anchor := (σ.pc.toNat - 262144) / 4
  n := 0

/-- The rows of the text buffer that the host leaves empty: a row has 16 bytes, and the host writes the rows 1 to 80 only. -/
def RowsEmpty (σ : Step32.State) : Prop := ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → σ.load32 (BitVec.ofNat 32 (32768 + 4 * i)) = 0

/-- `Same` can be met: every state of the specification whose program counter is a word address of the code memory is the state that the host loads for it -/
theorem same_host {σ : Step32.State} (h : goodTarget σ.pc = true) :
    Same (hostEnv σ) (hostState σ) σ ∧ (hostState σ).anchor < 65536 ∧ (hostState σ).n ≤ 63 := by
  obtain ⟨i, h1, h2, h3⟩ := codeAddr_of h
  have a : (hostState σ).anchor = i := h3
  refine ⟨⟨fun r => ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, by rw [a]; exact h1, Nat.zero_le _⟩
  · unfold Step32.State.x M.State.get
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, ite_eq_left (by rw [h0]; rfl)]
    · have : r.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right h0, ite_eq_right this]
      show σ.reg r = σ.reg (BitVec.ofNat 5 r.toNat)
      congr 1; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt]
  · rw [a]; exact h2

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ)
include R

/-- the word at the program counter -/
theorem Same.word (hc : s.anchor + s.n < 65536) {d : Decoded} (hw : Step32.decode (σ.load32 σ.pc) = d) (ho : ¬Own (σ.load32 σ.pc)) :
    E.rom s.pc = romWord σ.pc d := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  rw [p]
  have h := R.rom _ hc
  rw [← R.pc] at h
  rw [h ho, hw]

/-- the counter of instructions is refreshed: the state is still the same -/
theorem Same.refresh (hc : s.anchor + s.n < 65536) : Same E (s.jump s.pc) σ := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  exact ⟨R.reg, by rw [R.pc, ← p]; rfl, R.ram, R.drom, R.text, R.rom⟩

/-- the state after an instruction that writes the value `v` to register `rd`: a write to register 0 is lost -/
def putReg (s : M.State) (rd : ℕ) (v : Word) : M.State := if rd = 0 then s.next else (s.set rd v).next

/-- going on with the next instruction -/
theorem Same.next : Same E s.next σ.advance :=
  ⟨R.reg, by show σ.pc + 4 = codeAddr (s.anchor + (s.n + 1)); rw [R.pc, codeAddr_succ]; rfl, R.ram, R.drom, R.text, R.rom⟩

/-- the registers after a write -/
theorem Same.set_reg (rd : Step32.Reg) (v : Word) (r : Step32.Reg) : (σ.setX rd v).x r = if rd = 0 then s.get r.toNat else (s.set rd.toNat v).get r.toNat := by
  by_cases h : rd = 0
  · rw [ite_eq_left h]; unfold Step32.State.setX; rw [ite_eq_left h]; exact R.reg r
  · rw [ite_eq_right h]
    have e := R.reg r
    unfold Step32.State.setX; rw [ite_eq_right h]
    unfold Step32.State.x M.State.get at *
    by_cases h0 : r = 0
    · have : r.toNat = 0 := by rw [h0]; rfl
      rw [ite_eq_left h0, ite_eq_left this]
    · have : r.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      rw [ite_eq_right h0, ite_eq_right this] at e ⊢
      show (if r = rd then v else σ.reg r) = if r.toNat = rd.toNat then v else s.reg r.toNat
      by_cases h1 : r = rd
      · rw [ite_eq_left h1, ite_eq_left (by rw [h1])]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (BitVec.eq_of_toNat_eq h))]; exact e

/-- an instruction that writes a value and goes on -/
theorem Same.put (rd : Step32.Reg) (v : Word) : Same E (putReg s rd.toNat v) (σ.setX rd v).advance := by
  have hm : (σ.setX rd v).mem = σ.mem := by unfold Step32.State.setX; split_ifs <;> rfl
  have hp : (σ.setX rd v).pc = σ.pc := by unfold Step32.State.setX; split_ifs <;> rfl
  have hl : ∀ a, (σ.setX rd v).advance.load32 a = σ.load32 a := fun a => by simp only [Step32.State.load32, Step32.State.advance, hm]
  have z : rd.toNat = 0 ↔ rd = 0 := ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
  have a : (putReg s rd.toNat v).anchor = s.anchor ∧ (putReg s rd.toNat v).n = s.n + 1 ∧ (putReg s rd.toNat v).ram = s.ram := by
    unfold putReg; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun r => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show (σ.setX rd v).x r = _
    rw [R.set_reg]; unfold putReg
    by_cases h : rd = 0
    · rw [ite_eq_left h, ite_eq_left (z.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun e => h (z.mp e))]; rfl
  · show (σ.setX rd v).pc + 4 = _
    rw [hp, a.1, a.2.1, R.pc, codeAddr_succ]; rfl
  · rw [hl, a.2.2]; exact R.ram i hi
  · rw [hl]; exact R.drom i hi
  · rw [hl]; exact R.text i hi
  · rw [hl]; exact R.rom i hi

end

theorem finish_next (s : M.State) (rd : ℕ) (v : Word) : (M.finish s rd v).next = some (putReg s rd v) := by unfold M.finish putReg; split_ifs <;> rfl
theorem finishDiv_next (s : M.State) (op rd : ℕ) (a b v : Word) : (M.finishDiv s op rd a b v).next = some (putReg s rd v) := by
  unfold M.finishDiv putReg; split_ifs <;> rfl

/-! ### operations that write a value computed from registers and constants: RV32I, M and Zba -/

/-- where one of the three tables of results has a value for the operation, the machine writes this value -/
theorem step_value {E : M.Env} {s : M.State} (hn : s.n ≠ 63) {op rd a b sp : ℕ} (F : Fields (E.rom s.pc) op rd a b sp) {v : Word}
    (h : M.mulAlu op (s.get a) (s.get b) = some v ∨ (M.mulAlu op (s.get a) (s.get b) = none ∧ M.divAlu op (s.get a) (s.get b) = some v) ∨
      (M.mulAlu op (s.get a) (s.get b) = none ∧ M.divAlu op (s.get a) (s.get b) = none ∧ M.alu op (s.get a) (s.get b) (M.immOf (E.rom s.pc)) = some v)) :
    ∃ r, M.stepM E s = some r ∧ r.next = some (putReg s rd v) := by
  unfold M.stepM
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rd, F.rs1, F.rs2]
  rcases h with h | ⟨h1, h⟩ | ⟨h1, h2, h⟩
  · rw [h]; exact ⟨_, rfl, finish_next _ _ _⟩
  · rw [h1, h]; exact ⟨_, rfl, finishDiv_next _ _ _ _ _ _⟩
  · rw [h1, h2]
    show ∃ r, M.step E s = some r ∧ _
    unfold M.step
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rd, F.rs1, F.rs2, h]
    exact ⟨_, rfl, finish_next _ _ _⟩

/-- One instruction with two source registers: the machine makes the step of the plain specification, for all contents of the registers. -/
theorem Same.op {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hn : s.n ≠ 63) (hc : s.anchor + s.n < 65536) {op : Alu} {rd a b : Step32.Reg}
    (hw : Step32.decode (σ.load32 σ.pc) = .inst (.op op rd a b)) :
    M.opOf (E.rom s.pc) = opNum op ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (Step32.alu op (σ.x a) (σ.x b))).advance := by
  have w := R.word hc hw (inst_not_own hw)
  have n : opNum op < 128 := by cases op <;> decide
  have F := pack_fields n rd.isLt a.isLt b.isLt (show 0 < 1024 by norm_num)
  have w' : E.rom s.pc = pack (opNum op) rd.toNat a.toNat b.toNat 0 := w
  rw [← w'] at F
  refine ⟨F.op, ?_⟩
  have K := R.put rd (Step32.alu op (σ.x a) (σ.x b))
  rw [R.reg a, R.reg b] at K ⊢
  obtain ⟨r, h1, h2⟩ := step_value hn F (v := Step32.alu op (s.get a.toNat) (s.get b.toNat)) (by
    generalize s.get a.toNat = x
    generalize s.get b.toNat = y
    cases op
    case mul => exact Or.inl rfl
    case mulh => exact Or.inl rfl
    case mulhsu => exact Or.inl rfl
    case mulhu => exact Or.inl rfl
    case sh1add => exact Or.inl rfl
    case sh2add => exact Or.inl rfl
    case sh3add => exact Or.inl rfl
    case div => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    case divu => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    case rem => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    case remu => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    case slt =>
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      show some (if x.slt y then (1 : Word) else 0) = some (if x.toInt < y.toInt then 1 else 0)
      simp [BitVec.slt]
    case sltu =>
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      show some (if x.ult y then (1 : Word) else 0) = some (if x.toNat < y.toNat then 1 else 0)
      simp [BitVec.ult]
    all_goals exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  exact ⟨r, _, h1, h2, K⟩

end Chip
