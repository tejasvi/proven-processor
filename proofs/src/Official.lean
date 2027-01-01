/-
Official: the model against the official RISC-V model.  The official model is a function `try_step` on states with registers and memory; its text is generated from the
official source and is not touched here.
-/
import Chip.Call
import Link.Clock
import Link.Start

set_option linter.unusedSectionVars false

namespace Chip

open M (Word Tok)
open LeanRV32DExecutable.Functions (try_step tick_clock)
open Link (OState)

/-! ### the official state and the state that the host loads -/

/-- the program counter of the official state -/
def pcOf (o : OState) : Word := Link.val o .PC

/-- four bytes of the official memory at address `a`, the lowest first, are the word `w` -/
def WordAt (o : OState) (a : ℕ) (w : Word) : Prop := ∀ j, j < 4 → o.mem.get? (a + j) = some (BitVec.ofNat 8 (w.toNat / 256 ^ j))

/-- The official state `o` and the machine state `s` with the memories `E` are the same: `o` is a state of machine mode with interrupts off and with the memory map of the
machine (`Good`); registers, program counter, the 32 KB of data memory, the 128 KB of read-only data and the 2 KB of the text buffer are equal; and for each of the 65,536 words of the code memory the
machine has the word that the host stores for it.  Nothing is asked for the words of `Own`. -/
structure Shows (E : M.Env) (s : M.State) (o : OState) : Prop where
  good : Link.Good o
  reg : ∀ r : BitVec 5, Link.xval o r = s.get r.toNat
  pc : pcOf o = codeAddr (s.anchor + s.n)
  ram : ∀ i, i < 8192 → WordAt o (4 * i) (s.ram i)
  drom : ∀ i, i < 32768 → WordAt o (131072 + 4 * i) (E.drom i)
  text : ∀ i, i < 512 → WordAt o (32768 + 4 * i) (E.text i)
  code : ∀ i, i < 65536 → ∃ w, WordAt o (262144 + 4 * i) w ∧ (¬Own w → E.rom i = romWord (codeAddr i) (Step32.decode w))

/-- the plain state that an official state shows -/
def plainOf (o : OState) : Step32.State where
  reg r := Link.xval o r
  pc := pcOf o
  mem a := (o.mem.get? a.toNat).getD 0

/-- a word of the official memory, read by the plain load -/
theorem wordAt_load {σ : Step32.State} {o : OState} (h : Link.MemRel σ.mem o) {a : ℕ} (hm : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 (a + j)) = true) (ha : a < 1073741824)
    {w : Word} : WordAt o a w ↔ σ.load32 (BitVec.ofNat 32 a) = w := by
  have m : ∀ j, j < 4 → o.mem.get? (a + j) = some (σ.mem (BitVec.ofNat 32 a + BitVec.ofNat 32 j)) := fun j hj => by
    have := h _ (hm j hj)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rw [this]; congr 2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have b : ∀ j, j < 4 → (σ.mem (BitVec.ofNat 32 a + BitVec.ofNat 32 j)).toNat = _ := fun j hj => mem_byte σ _ hj
  constructor
  · intro H
    have e : ∀ j, j < 4 → (σ.load32 (BitVec.ofNat 32 a)).toNat / 256 ^ j % 256 = w.toNat / 256 ^ j % 256 := fun j hj => by
      have := H j hj
      rw [m j hj] at this
      rw [← b j hj, Option.some.inj this, BitVec.toNat_ofNat]
    have h1 := (σ.load32 (BitVec.ofNat 32 a)).isLt
    have h2 := w.isLt
    have e0 := e 0 (by norm_num)
    have e1 := e 1 (by norm_num)
    have e2 := e 2 (by norm_num)
    have e3 := e 3 (by norm_num)
    apply BitVec.eq_of_toNat_eq
    generalize (σ.load32 (BitVec.ofNat 32 a)).toNat = x at *
    generalize w.toNat = y at *
    norm_num at e0 e1 e2 e3
    have x1 : x / 65536 = 256 * (x / 16777216) + x / 65536 % 256 := by omega
    have x2 : x / 256 = 256 * (x / 65536) + x / 256 % 256 := by omega
    have y1 : y / 65536 = 256 * (y / 16777216) + y / 65536 % 256 := by omega
    have y2 : y / 256 = 256 * (y / 65536) + y / 256 % 256 := by omega
    omega
  · rintro rfl j hj
    rw [m j hj]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [b j hj, BitVec.toNat_ofNat]

theorem mem_ram {i j : ℕ} (hi : i < 8192) (hj : j < 4) : Link.isMem (BitVec.ofNat 32 (4 * i + j)) = true := by
  have : (BitVec.ofNat 32 (4 * i + j)).toNat = 4 * i + j := by rw [BitVec.toNat_ofNat]; omega
  simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
theorem mem_drom {i j : ℕ} (hi : i < 32768) (hj : j < 4) : Link.isMem (BitVec.ofNat 32 (131072 + 4 * i + j)) = true := by
  have : (BitVec.ofNat 32 (131072 + 4 * i + j)).toNat = 131072 + 4 * i + j := by rw [BitVec.toNat_ofNat]; omega
  simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
theorem mem_text {i j : ℕ} (hi : i < 512) (hj : j < 4) : Link.isMem (BitVec.ofNat 32 (32768 + 4 * i + j)) = true := by
  have : (BitVec.ofNat 32 (32768 + 4 * i + j)).toNat = 32768 + 4 * i + j := by rw [BitVec.toNat_ofNat]; omega
  simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
theorem mem_code {i j : ℕ} (hi : i < 65536) (hj : j < 4) : Link.isMem (BitVec.ofNat 32 (262144 + 4 * i + j)) = true := by
  have : (BitVec.ofNat 32 (262144 + 4 * i + j)).toNat = 262144 + 4 * i + j := by rw [BitVec.toNat_ofNat]; omega
  simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, this, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- the plain state in the middle -/
theorem Shows.mid {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) : Link.Rel (plainOf o) o ∧ Same E s (plainOf o) := by
  have M : Link.MemRel (plainOf o).mem o := by
    intro a ha
    have some_of : ∀ {b : ℕ} {w : Word}, WordAt o b w → b ≤ a.toNat → a.toNat < b + 4 → o.mem.get? a.toNat = some ((plainOf o).mem a) := by
      intro b w hw h1 h2
      have := hw (a.toNat - b) (by omega)
      rw [show b + (a.toNat - b) = a.toNat by omega] at this
      show _ = some ((o.mem.get? a.toNat).getD 0)
      rw [this]; rfl
    simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact some_of (h.ram (a.toNat / 4) (by omega)) (by omega) (by omega)
    · exact some_of (h.text ((a.toNat - 32768) / 4) (by omega)) (by omega) (by omega)
    · exact some_of (h.drom ((a.toNat - 131072) / 4) (by omega)) (by omega) (by omega)
    · obtain ⟨w, hw, _⟩ := h.code ((a.toNat - 262144) / 4) (by omega)
      exact some_of hw (by omega) (by omega)
  have x : ∀ r, Link.xval o r = (plainOf o).x r := by
    intro r
    unfold Step32.State.x
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, h0]; rfl
    · rw [ite_eq_right h0]; rfl
  refine ⟨⟨h.good, x, rfl, M⟩, ⟨fun r => by rw [← x]; exact h.reg r, h.pc, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · exact (wordAt_load M (fun j hj => mem_ram hi hj) (by omega)).mp (h.ram i hi)
  · exact (wordAt_load M (fun j hj => mem_drom hi hj) (by omega)).mp (h.drom i hi)
  · exact (wordAt_load M (fun j hj => mem_text hi hj) (by omega)).mp (h.text i hi)
  · obtain ⟨w, hw, hr⟩ := h.code i hi
    have := (wordAt_load M (fun j hj => mem_code hi hj) (by omega)).mp hw
    show ¬Own ((plainOf o).load32 (BitVec.ofNat 32 (262144 + 4 * i))) → E.rom i = romWord (codeAddr i) (Step32.decode ((plainOf o).load32 (BitVec.ofNat 32 (262144 + 4 * i))))
    rw [this]; exact hr

/-- … and back -/
theorem Shows.of {E : M.Env} {s : M.State} {o : OState} {σ : Step32.State} (h : Link.Rel σ o) (R : Same E s σ) : Shows E s o where
  good := h.good
  reg r := by rw [h.x]; exact R.reg r
  pc := h.pc.trans R.pc
  ram i hi := (wordAt_load h.mem (fun j hj => mem_ram hi hj) (by omega)).mpr (R.ram i hi)
  drom i hi := (wordAt_load h.mem (fun j hj => mem_drom hi hj) (by omega)).mpr (R.drom i hi)
  text i hi := (wordAt_load h.mem (fun j hj => mem_text hi hj) (by omega)).mpr (R.text i hi)
  code i hi := ⟨_, (wordAt_load h.mem (fun j hj => mem_code hi hj) (by omega)).mpr rfl, R.rom i hi⟩

/-- `Shows` can be met: for every official state in machine mode whose memory map is filled and whose program counter is a word address of the code memory there is the state that the
host loads for it. -/
theorem shows_host {o : OState} (g : Link.Good o) (m : ∀ a : Word, Link.isMem a = true → (o.mem.get? a.toNat).isSome = true) (pc : goodTarget (pcOf o) = true) :
    Shows (hostEnv (plainOf o)) (hostState (plainOf o)) o ∧ (hostState (plainOf o)).anchor < 65536 ∧ (hostState (plainOf o)).n ≤ 63 := by
  obtain ⟨R, a, n⟩ := same_host (σ := plainOf o) pc
  refine ⟨.of ⟨g, fun r => ?_, rfl, fun a ha => ?_⟩ R, a, n⟩
  · unfold Step32.State.x
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, h0]; rfl
    · rw [ite_eq_right h0]; rfl
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (m a ha)
    show o.mem.get? a.toNat = some ((o.mem.get? a.toNat).getD 0)
    rw [hb]; rfl

/-- **From the official start-up.**  The official model starts up from any register contents whose trap vector lies outside the code memory; then a program, its memories, its registers and
its first address in the code memory are written into the official state (`Link.load`).  The host's state for the same program is the same. -/
theorem shows_start (σ : Step32.State) (pc : goodTarget σ.pc = true) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧ Shows (hostEnv σ) (hostState σ) (Link.load σ o0) := by
  obtain ⟨o0, e, b⟩ := Link.boot_good full out
  exact ⟨o0, e, .of (Link.load_rel σ b.good) (same_host pc).1⟩

/-! ### one step of the official model -/

/-- The official model goes from `o` to `o'` by one step, as in its main loop: the clock may tick or not, then the step function runs.  (Its number `n` is only printed, and the flag
`b` matters only while the processor waits after `wfi`.) -/
def OfficialStep (o o' : OState) : Prop :=
  ∃ o1, (o1 = o ∨ Link.run (tick_clock ()) o = .ok () o1) ∧ ∃ n b r, Link.run (try_step n b) o1 = .ok r o'

/-- The instruction at the program counter loads from the 2 KB behind the text buffer, 0x8800 to 0x8FFF.  The machine has nothing there and raises an access fault; the official model lets such a load
through, because its memory regions are whole pages of 4 KB. -/
def GapLoad (σ : Step32.State) : Prop := ∃ w u rd a imm, Step32.decode (σ.load32 σ.pc) = .inst (.load w u rd a imm) ∧ Step32.isGap (σ.x a + imm.signExtend 32) = true

/-- What the theorems leave out at every step: the word at the program counter is neither `mret` nor `wfi`, the two privileged instructions that are legal in the official model with this configuration,
and the instruction does not load from the 2 KB behind the text buffer. -/
def NoPriv (o : OState) : Prop := ¬WordAt o (pcOf o).toNat 0x30200073 ∧ ¬WordAt o (pcOf o).toNat 0x10500073 ∧ ¬GapLoad (plainOf o)

/-- which words the plain decoder takes for these two and for `ecall` -/
def rareOk (w : Word) (d : Step32.Decoded) : Prop :=
  (d = .outside → w = 0x30200073#32 ∨ w = 0x10500073#32) ∧ (d = .inst .ecall → w = 0x00000073#32)

theorem rareOk_ite {w : Word} {c : Prop} [Decidable c] {a b : Step32.Decoded} (ha : c → rareOk w a) (hb : ¬c → rareOk w b) : rareOk w (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

theorem decode_rareOk (w : Word) : rareOk w (Step32.decode w) := by
  have t : ∀ d : Step32.Decoded, d ≠ .outside → d ≠ .inst .ecall → rareOk w d := fun d h1 h2 => ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have il : rareOk w .illegal := t _ (by simp) (by simp)
  unfold Step32.decode
  refine rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ => rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ => rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ =>
    rareOk_ite (fun _ => rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ => il) fun _ => rareOk_ite (fun _ => ?_) fun _ => rareOk_ite (fun _ => ?_) fun _ =>
    rareOk_ite (fun _ => ?_) fun _ => rareOk_ite (fun _ => ?_) fun _ => rareOk_ite (fun _ => ?_) fun _ =>
    rareOk_ite (fun _ => rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ => il) fun _ => rareOk_ite (fun h => ⟨fun e => absurd e (by simp), fun _ => h⟩) fun _ =>
    rareOk_ite (fun _ => t _ (by simp) (by simp)) fun _ => rareOk_ite (fun h => ⟨fun _ => Or.inl h, fun e => absurd e (by simp)⟩) fun _ =>
    rareOk_ite (fun h => ⟨fun _ => Or.inr h, fun e => absurd e (by simp)⟩) fun _ => il
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact t _ (by simp) (by simp)
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact t _ (by simp) (by simp)
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact t _ (by simp) (by simp)
  · have s : ∀ {c : Prop} [Decidable c] {a b : Step32.Decoded}, rareOk w a → rareOk w b → rareOk w (if c then a else b) := fun ha hb => rareOk_ite (fun _ => ha) fun _ => hb
    rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h]
    · exact t _ (by simp) (by simp)
    · exact s (t _ (by simp) (by simp)) il
    · exact t _ (by simp) (by simp)
    · exact t _ (by simp) (by simp)
    · exact t _ (by simp) (by simp)
    · exact s (t _ (by simp) (by simp)) (s (t _ (by simp) (by simp)) il)
    · exact t _ (by simp) (by simp)
    · exact t _ (by simp) (by simp)
  · cases Step32.decodeOp (Step32.funct7 w) (Step32.funct3 w) <;> exact t _ (by simp) (by simp)

theorem exec_outside {i : Step32.Inst} {σ : Step32.State} (h : Step32.exec i σ = .outside) : ∃ w u rd a imm, i = .load w u rd a imm ∧ Step32.isGap (σ.x a + imm.signExtend 32) = true := by
  have j : ∀ (s : Step32.State) (t : Word), Step32.jump s t ≠ .outside := fun s t => by unfold Step32.jump; split_ifs <;> simp
  cases i with
  | load w u rd a imm =>
    refine ⟨w, u, rd, a, imm, rfl, ?_⟩
    simp only [Step32.exec] at h
    split_ifs at h
    assumption
  | _ => simp only [Step32.exec] at h <;> (try split_ifs at h) <;> first | exact absurd h (j _ _) | simp at h

theorem step_outside {σ : Step32.State} (h : Step32.step σ = .outside) : Step32.decode (σ.load32 σ.pc) = .outside ∨ GapLoad σ := by
  unfold Step32.step at h
  split_ifs at h
  unfold Step32.stepWord at h
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | inst i =>
    rw [hd] at h
    obtain ⟨w, u, rd, a, imm, rfl, g⟩ := exec_outside h
    exact Or.inr ⟨w, u, rd, a, imm, hd, g⟩
  | illegal => rw [hd] at h; simp at h
  | outside => exact Or.inl rfl

section
variable {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536)
include h hc

/-- the word at the program counter, in the official memory and in the plain state -/
theorem Shows.word {w : Word} : WordAt o (pcOf o).toNat w ↔ (plainOf o).load32 (plainOf o).pc = w := by
  have p : (pcOf o).toNat = 262144 + 4 * (s.anchor + s.n) := by rw [h.pc, codeAddr_nat hc.le]
  have e : BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n)) = (plainOf o).pc := by
    show _ = pcOf o
    apply BitVec.eq_of_toNat_eq; rw [p, BitVec.toNat_ofNat]; omega
  rw [p, wordAt_load h.mid.1.mem (fun j hj => mem_code hc hj) (by omega), e]

/-- the plain step is not one of the two that are left out -/
theorem Shows.not_outside (np : NoPriv o) : Step32.step (plainOf o) ≠ .outside := by
  intro e
  rcases step_outside e with e | e
  · rcases (decode_rareOk _).1 e with w | w
    · exact np.1 ((h.word hc).mpr w)
    · exact np.2.1 ((h.word hc).mpr w)
  · exact np.2.2 e

/-- the official model always makes a step here, it never ends with an error of its own -/
theorem Shows.has_step (np : NoPriv o) : ∃ o', OfficialStep o o' := by
  obtain ⟨o', e, _⟩ := Link.official_step h.mid.1 0 true (h.not_outside hc np)
  exact ⟨o', o, Or.inl rfl, 0, true, false, e⟩

/-- what one step of the official model does -/
theorem Shows.step (np : NoPriv o) {o' : OState} (e : OfficialStep o o') : Link.Agrees (plainOf o) o' (Step32.step (plainOf o)) := by
  obtain ⟨o1, tick, n, b, r, e⟩ := e
  have R1 : Link.Rel (plainOf o) o1 := by
    rcases tick with rfl | tick
    · exact h.mid.1
    · obtain ⟨o2, t, R2⟩ := Link.tick_rel h.mid.1
      rw [tick] at t
      injection t with _ t2
      rw [t2]; exact R2
  obtain ⟨o2, e1, a⟩ := Link.official_step R1 n b (h.not_outside hc np)
  rw [e] at e1
  injection e1 with _ e2
  rw [e2]; exact a

/-- One step of the official model whose program counter stays in the code memory: no exception was raised, and the machine writes the record of this instruction. -/
theorem Shows.one (ha : s.anchor < 65536) (hn : s.n ≤ 63) (np : NoPriv o) {o' : OState} (e : OfficialStep o o') (hin : Step32.isCode (pcOf o') = true) :
    ∃ m s', OneStep E s m s' ∧ Said E s m s' ∧ (Shows E s' o' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63) ∧ m.length ≤ 13 := by
  have a := h.step hc np e
  obtain ⟨_, R⟩ := h.mid
  cases hs : Step32.step (plainOf o) with
  | next σ' =>
    rw [hs] at a
    have a : Link.Rel σ' o' := a
    have c0 : Step32.isCode (plainOf o).pc = true := by rw [R.pc]; exact codeAddr_code hc
    have pc' : pcOf o' = σ'.pc := a.pc
    obtain ⟨m, s', A, B, ⟨R', b1, b2⟩, len⟩ := R.one ha hn hs c0 (by rw [← pc']; exact hin)
    exact ⟨m, s', A, B, ⟨.of a R', b1, b2⟩, len⟩
  | fault f =>
    rw [hs] at a
    have a : Link.Faulted f (plainOf o) o' := a
    have := a.out
    rw [show Step32.isCode (Link.val o' .PC) = true from hin] at this
    simp at this
  | outside => exact absurd hs (h.not_outside hc np)

end

/-! ### any number of steps -/

/-- where the program counter is in the code memory, the word index has not run over its end -/
theorem Shows.inside {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (hin : Step32.isCode (pcOf o) = true) :
    s.anchor + s.n < 65536 := by
  unfold Step32.isCode at hin
  rw [h.pc] at hin; unfold codeAddr at hin
  simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq] at hin
  omega

/-- Any number of steps of the official model whose program counter stays in the code memory: there are the records of these instructions, and behind each of them the machine is in the same state as
the official model. -/
theorem Shows.records {E : M.Env} {s0 : M.State} {o : ℕ → OState} (h : Shows E s0 (o 0)) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (k : ℕ)
    (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1))) (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i)) :
    ∃ l s, Records E s0 k l s ∧ ∀ i, i ≤ k → (Shows E (s i) (o i) ∧ (s i).anchor < 65536 ∧ (s i).n ≤ 63) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i :=
  records_of (P := fun i s => Shows E s (o i) ∧ s.anchor < 65536 ∧ s.n ≤ 63) ⟨h, ha, hn⟩ k fun i hi _ ⟨R, a, n⟩ =>
    R.one (R.inside a n (inside i hi.le)) a n (plain i hi) (steps i hi) (inside (i + 1) hi)

/-! ### the end of a run -/

/-- **Why a run ends, and with which number.**  The step from `o` to `o'` is the last one of the official model.  Either it raised the exception `f`: then the official model has left the code of `f` in
`mcause` and the address of the instruction in `mepc`, and `c` is the number that the machine has for `f`.  Or it raised no exception and went to an address outside the code memory (a jump or a taken
branch): then `c` is 6. -/
def EndsWith (o o' : OState) (c : ℕ) : Prop :=
  (∃ f : Step32.Fault, Step32.step (plainOf o) = .fault f ∧ Link.val o' .mcause = BitVec.ofNat 32 f.code ∧ Link.val o' .mepc = pcOf o ∧ c = causeOf f) ∨
    (∃ σ', Step32.step (plainOf o) = .next σ' ∧ Link.Rel σ' o' ∧ Step32.isCode (pcOf o') = false ∧ c = 6)

/-- The official state `o` is the same as the machine state `s` that has been reached with the tokens `l`, and the next step of the official model takes the program counter out of the code memory: it
raises an exception, or it jumps out.  (Left out: `ecall`, the words of `Own`, running past the last word, and what `NoPriv` leaves out.)  Then the next record of the machine is its last
one, the fault record. -/
theorem Shows.ends {E : M.Env} {s0 s : M.State} {l : List Tok} (A : Said E s0 l s) {o o' : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536) (np : NoPriv o)
    (last : OfficialStep o o') (out : Step32.isCode (pcOf o') = false) (seq : pcOf o' ≠ pcOf o + 4)
    (own : ∀ w, WordAt o (pcOf o).toNat w → ¬Own w ∧ w ≠ 0x00000073#32) :
    ∃ s' c, EndsWith o o' c ∧ Said E s0 (l ++ refreshOf s) s' ∧ Shows E s' o ∧ M.opOf (E.rom s'.pc) ∈ runOps ∧ M.stepM E s' = some ⟨faultToks c (pcOf o), none⟩ := by
  have a := h.step hc np last
  obtain ⟨P, Q⟩ := h.mid
  obtain ⟨ow, ne⟩ := own _ ((h.word hc).mpr rfl)
  cases hs : Step32.step (plainOf o) with
  | next σ' =>
    rw [hs] at a
    have a : Link.Rel σ' o' := a
    have pc' : pcOf o' = σ'.pc := a.pc
    obtain ⟨s', K1, K2, K3⟩ := A.ends Q hc (c := 6) (Or.inr ⟨σ', hs, by rw [← pc']; exact out, by rw [← pc']; exact seq, rfl⟩)
    exact ⟨s', 6, Or.inr ⟨σ', hs, a, out, rfl⟩, K1, .of P K2, K3⟩
  | fault f =>
    rw [hs] at a
    have a : Link.Faulted f (plainOf o) o' := a
    have nf : f ≠ .ecall := by
      rintro rfl
      rw [Q.step_eq hc] at hs
      exact ne ((decode_rareOk _).2 (fault_ecall hs))
    obtain ⟨s', K1, K2, K3⟩ := A.ends Q hc (c := causeOf f) (Or.inl ⟨f, hs, nf, ow, rfl⟩)
    exact ⟨s', causeOf f, Or.inl ⟨f, hs, a.cause, a.epc, rfl⟩, K1, .of P K2, K3⟩
  | outside => exact absurd hs (h.not_outside hc np)

/-! ### going on behind the instruction that ended a run -/

/-- the official state `o` with its program counter at the next instruction: what a trap handler leaves that skips the instruction that raised the exception -/
def resume (o : OState) : OState := Link.wr o .PC (pcOf o + 4)

/-- Behind the end of a run the machine stands at the next instruction, with the same registers and the same memory; so does the official state that is resumed there. -/
theorem Shows.resume {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) : Shows E s.next (resume o) where
  good := Link.Good.wr h.good (r := .PC) _ rfl
  reg r := by show Link.xval (Link.wr o .PC _) r = _; rw [Link.xval_wr _ _ _ _ rfl]; exact h.reg r
  pc := by
    show Link.val (Link.wr o .PC _) .PC = codeAddr (s.anchor + (s.n + 1))
    rw [Link.val_wr_same, h.pc, codeAddr_succ]; rfl
  ram := h.ram
  drom := h.drom
  text := h.text
  code := h.code

/-- the bytes `b 0`, …, `b (n - 1)` are written into the official memory, from address `a` on -/
def putBytes (a : ℕ) (b : ℕ → BitVec 8) : ℕ → OState → OState
  | 0, o => o
  | n + 1, o => Link.wm (putBytes a b n o) (a + n) (b n)

/-- **The host fills the text buffer**, between two runs: the 2 KB at 0x8000 of the official memory become the 512 words `text 0`, `text 1`, …, the lowest byte of a word first; nothing else changes. -/
def putText (text : ℕ → Word) (o : OState) : OState := putBytes 32768 (fun i => BitVec.ofNat 8 ((text (i / 4)).toNat / 256 ^ (i % 4))) 2048 o

theorem putBytes_regs (a : ℕ) (b : ℕ → BitVec 8) (n : ℕ) (o : OState) : (putBytes a b n o).regs = o.regs := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem putBytes_good {a : ℕ} {b : ℕ → BitVec 8} (n : ℕ) {o : OState} (h : Link.Good o) : Link.Good (putBytes a b n o) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.wm _ _
theorem putBytes_mem (a : ℕ) (b : ℕ → BitVec 8) (n : ℕ) (o : OState) (k : ℕ) :
    (putBytes a b n o).mem.get? k = if a ≤ k ∧ k < a + n then some (b (k - a)) else o.mem.get? k := by
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    show ((putBytes a b n o).mem.insert (a + n) (b n)).get? k = _
    rw [Link.get_ins, ih]
    by_cases h : a + n = k
    · subst h; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right h]
      by_cases c : a ≤ k ∧ k < a + n
      · rw [ite_eq_left c, ite_eq_left (by omega)]
      · rw [ite_eq_right c, ite_eq_right (by omega)]

/-- Behind it the official state and the machine with the new text are the same again. -/
theorem Shows.putText {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (text : ℕ → Word) : Shows { E with text := text } s (putText text o) := by
  have v : ∀ r, Link.val (Chip.putText text o) r = Link.val o r := fun r => by unfold Link.val Chip.putText; rw [putBytes_regs]
  have x : ∀ r, Link.xval (Chip.putText text o) r = Link.xval o r := fun r => by unfold Link.xval; simp only [v]
  have out : ∀ {a : ℕ} {w : Word}, WordAt o a w → (a + 4 ≤ 32768 ∨ 34816 ≤ a) → WordAt (Chip.putText text o) a w := fun hw ha j hj => by
    unfold Chip.putText; rw [putBytes_mem, ite_eq_right (by omega)]; exact hw j hj
  refine ⟨putBytes_good _ h.good, fun r => (x r).trans (h.reg r), (v _).trans h.pc, fun i hi => out (h.ram i hi) (by omega), fun i hi => out (h.drom i hi) (by omega), fun i hi j hj => ?_,
    fun i hi => ?_⟩
  · unfold Chip.putText; rw [putBytes_mem, ite_eq_left (by omega)]
    show some (BitVec.ofNat 8 ((text ((32768 + 4 * i + j - 32768) / 4)).toNat / 256 ^ ((32768 + 4 * i + j - 32768) % 4))) = _
    rw [show (32768 + 4 * i + j - 32768) / 4 = i by omega, show (32768 + 4 * i + j - 32768) % 4 = j by omega]
  · obtain ⟨w, hw, e⟩ := h.code i hi
    exact ⟨w, out hw (by omega), e⟩

/-! ### environment calls -/

/-- **The official model at an environment call.**  From `o` to `t` it has raised the exception of a call from machine mode: the cause 11 stands in `mcause`, the address of the instruction in `mepc`, and
the program counter has gone to the trap vector, outside the code memory.  The registers and the memory are as before. -/
structure Raised (o t : OState) : Prop where
  cause : Link.val t .mcause = 11
  epc : Link.val t .mepc = pcOf o
  out : Step32.isCode (pcOf t) = false
  reg : ∀ r, Link.xval t r = Link.xval o r
  mem : ∀ a : Word, Link.isMem a = true → t.mem.get? a.toNat = o.mem.get? a.toNat

/-- **A host has served the call and returns.**  `t` is the official state at the trap vector.  In `o'` the program counter stands behind the instruction that raised the exception (`mepc + 4`), the
registers and the memory are those of `t`, and the processor is in machine mode with interrupts off, as before (`Good`). -/
structure Returned (t o' : OState) : Prop where
  good : Link.Good o'
  pc : pcOf o' = Link.val t .mepc + 4
  reg : ∀ r, Link.xval o' r = Link.xval t r
  mem : ∀ a : Word, Link.isMem a = true → o'.mem.get? a.toNat = t.mem.get? a.toNat

/-- there is always such a state -/
theorem Raised.returns {o t : OState} (h : Raised o t) (g : Link.Good o) : Returned t (resume o) where
  good := Link.Good.wr g (r := .PC) _ rfl
  pc := by rw [h.epc]; exact Link.val_wr_same _ _ _
  reg r := by rw [h.reg r]; exact Link.xval_wr _ _ _ _ rfl
  mem a ha := (h.mem a ha).symm

/-- Behind the call the machine and the official model are in the same state again: the machine stands at the next instruction, and so does every official state in which a host returns. -/
theorem Shows.returned {E : M.Env} {s : M.State} {o t o' : OState} (h : Shows E s o) (a : Raised o t) (b : Returned t o') : Shows E s.next o' := by
  obtain ⟨P, Q⟩ := h.mid
  have Q' := Q.next
  refine .of (σ := (plainOf o).advance) ⟨b.good, fun r => ?_, ?_, fun x hx => ?_⟩ ⟨Q'.reg, Q'.pc, Q'.ram, Q'.drom, Q'.text, Q'.rom⟩
  · rw [b.reg, a.reg]; exact P.x r
  · show pcOf o' = pcOf o + 4
    rw [b.pc, a.epc]
  · rw [b.mem x hx, a.mem x hx]; exact P.mem x hx

/-- The official state `o` is the same as the machine state `s` that has been reached with the tokens `l`, the word at the program counter is `ecall`, and its number in register a7 is not 1.  Then the
official model raises its exception, and the next record of the machine is its last one: what `served` says. -/
theorem Shows.calls {E : M.Env} {s0 s : M.State} {l : List Tok} (A : Said E s0 l s) {o t : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536)
    (call : WordAt o (pcOf o).toNat 0x00000073#32) (number : Link.xval o 17 ≠ 1) (last : OfficialStep o t) :
    Raised o t ∧ ∃ s', Said E s0 (l ++ refreshOf s) s' ∧ Shows E s' o ∧ M.opOf (E.rom s'.pc) ∈ runOps ∧ M.stepM E s' = some ⟨served (Link.xval o 17) (pcOf o), none⟩ := by
  obtain ⟨P, Q⟩ := h.mid
  have w := (h.word hc).mp call
  have np : NoPriv o := ⟨fun x => by have := (h.word hc).mp x; rw [w] at this; exact absurd this (by decide), fun x => by have := (h.word hc).mp x; rw [w] at this; exact absurd this (by decide),
    fun ⟨_, _, _, _, _, e, _⟩ => by rw [w, show Step32.decode 0x00000073#32 = .inst .ecall from by decide] at e; cases e⟩
  have hs : Step32.step (plainOf o) = .fault .ecall := by
    rw [Q.step_eq hc, w]; unfold Step32.stepWord
    rw [show Step32.decode 0x00000073#32 = .inst .ecall from by decide]; rfl
  have a := h.step hc np last
  rw [hs] at a
  have a : Link.Faulted .ecall (plainOf o) t := a
  have x17 : (plainOf o).x 17 = Link.xval o 17 := (P.x 17).symm
  obtain ⟨s', K1, K2, K3, K4⟩ := A.calls Q hc hs (by rw [x17]; exact number)
  rw [x17] at K4
  exact ⟨⟨a.cause, a.epc, a.out, fun r => by rw [a.x, ← P.x], fun x hx => by rw [a.mem x hx, P.mem x hx]⟩, s', K1, .of P K2, K3, K4⟩

end Chip
