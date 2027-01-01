/-
Chip.SameJump: branches and jumps.  To a target inside the code memory that is a multiple of 4 the machine goes as the plain specification says; at any other target it
stops with the fault record.
-/
import Chip.SameImm

namespace Chip

open M (Word)
open Step32 (Inst Decoded Alu Cond Width)

/-- the condition of a branch -/
theorem cond_num (c : Cond) (x y : Word) : M.cond (condNum c) x y = some (Step32.cond c x y) := by
  cases c
  case eq => show some (x == y) = some (decide (x = y)); rfl
  case ne => show some (x != y) = some (decide (x ≠ y)); congr 1
  case lt => rfl
  case ge =>
    show some (!x.slt y) = some (decide (y.toInt ≤ x.toInt)); congr 1
    unfold BitVec.slt; rw [← decide_not]; congr 1; exact propext not_lt
  case ltu => rfl
  case geu =>
    show some (!x.ult y) = some (decide (y.toNat ≤ x.toNat)); congr 1
    unfold BitVec.ult; rw [← decide_not]; congr 1; exact propext not_lt

/-- sixteen bits of a sign extension from 11 bits and thirty-two bits of one from 13 bits, as numbers -/
theorem sext11 (o : ℕ) (h : o < 2048) : ((BitVec.ofNat 11 o).signExtend 16).toNat = if o < 1024 then o else o + 63488 := by
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 11 by omega)]
  by_cases h1 : o < 1024
  · rw [ite_eq_left h1, ite_eq_right (by simp; omega)]; omega
  · rw [ite_eq_right h1, ite_eq_left (by simp; omega)]; omega
theorem sext13 (o : BitVec 13) : (o.signExtend 32).toNat = if o.toNat < 4096 then o.toNat else o.toNat + 4294959104 := by
  have h := o.isLt
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  by_cases h1 : o.toNat < 4096
  · rw [ite_eq_left h1, ite_eq_right (by simp; omega)]; omega
  · rw [ite_eq_right h1, ite_eq_left (by simp; omega)]; omega

/-- clearing the lowest bit -/
theorem even_nat (x : Word) : (x &&& ~~~1#32).toNat = x.toNat / 2 * 2 := by
  have e : x &&& ~~~1#32 = (x >>> 1) <<< 1 := by
    ext i hi
    rw [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_one, BitVec.getElem_shiftLeft]
    by_cases h : i = 0
    · subst h; simp
    · simp [h, show 1 + (i - 1) = i by omega, BitVec.getLsbD_eq_getElem, hi]
  have h := x.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- the word index of an address does not depend on its lowest bit -/
theorem even_word {m : ℕ} (h : 262144 ≤ m) (h4 : m % 4 < 2) : (m - 262144) / 4 = (m / 2 * 2 - 262144) / 4 := by
  obtain ⟨q, r, rfl, hr⟩ : ∃ q r, m = 4 * (65536 + q) + r ∧ r < 2 := ⟨m / 4 - 65536, m % 4, by omega, h4⟩
  have e : (4 * (65536 + q) + r) / 2 * 2 = 4 * (65536 + q) := by omega
  rw [e, show 4 * (65536 + q) + r - 262144 = 4 * q + r by omega, show 4 * (65536 + q) - 262144 = 4 * q by omega]
  omega

theorem spare6 {k : ℕ} (hk : k < 64) (t : Word) : (k + if goodTarget t then 0 else 64) < 1024 ∧ (k + if goodTarget t then 0 else 64) % 64 = k ∧
    (k + if goodTarget t then 0 else 64).testBit 6 = !goodTarget t := by
  cases goodTarget t
  · refine ⟨by simp; omega, by simp; omega, ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
  · refine ⟨by simp; omega, by simp; omega, ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega

/-- a jump of the plain specification to a good target -/
theorem jump_good {σ : Step32.State} {t : Word} (h : goodTarget t = true) : Step32.jump σ t = .next { σ with pc := t } := by
  unfold goodTarget at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Step32.jump; rw [ite_eq_left h.1]

/-- how a jump ends when the target is not good: a misaligned target is a fault at the jump, a target outside the code memory is a fault at the next fetch -/
theorem jump_bad {σ : Step32.State} {t : Word} (h : goodTarget t = false) : Step32.jump σ t = .fault .fetchMisaligned ∨
    (Step32.jump σ t = .next { σ with pc := t } ∧ Step32.isCode t = false) := by
  unfold goodTarget at h
  unfold Step32.jump
  by_cases h4 : t.toNat % 4 = 0
  · right; rw [ite_eq_left h4]; simpa [h4] using h
  · left; rw [ite_eq_right h4]

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ)
include R

/-- the state after a jump to word `i` that leaves the address behind it in register `rd` -/
theorem Same.linked (rd : Step32.Reg) {i : ℕ} : Same E ((s.set rd.toNat (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump i) { σ.setX rd (σ.pc + 4) with pc := codeAddr i } := by
  have hv : σ.pc + 4 = BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)) := by rw [R.pc, codeAddr_succ]; rfl
  have hm : (σ.setX rd (σ.pc + 4)).mem = σ.mem := by unfold Step32.State.setX; split_ifs <;> rfl
  have hl : ∀ a, Step32.State.load32 { σ.setX rd (σ.pc + 4) with pc := codeAddr i } a = σ.load32 a := fun a => by simp only [Step32.State.load32, hm]
  refine ⟨fun r => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show (σ.setX rd (σ.pc + 4)).x r = _
    rw [R.set_reg, ← hv]
    by_cases h : rd = 0
    · rw [ite_eq_left h]
      subst h
      show s.get r.toNat = (s.set 0 (σ.pc + 4)).get r.toNat
      unfold M.State.get M.State.set
      by_cases h0 : r.toNat = 0 <;> simp [h0]
    · rw [ite_eq_right h]; rfl
  · show codeAddr i = codeAddr (i + 0); rfl
  · rw [hl]; exact R.ram i hi
  · rw [hl]; exact R.drom i hi
  · rw [hl]; exact R.text i hi
  · rw [hl]; exact R.rom i hi

/-- the state after a jump to word `i` -/
theorem Same.jumped {i : ℕ} : Same E (s.jump i) { σ with pc := codeAddr i } := ⟨R.reg, by show codeAddr i = codeAddr (i + 0); rfl, R.ram, R.drom, R.text, R.rom⟩

variable (hn : s.n ≠ 63) (hc : s.anchor + s.n < 65536)
include hn hc

/-- `jal`: to a good target the machine makes the step of the specification, else it stops with cause 6 -/
theorem Same.jal {rd : Step32.Reg} {offset : BitVec 21} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.jal rd offset)) :
    M.opOf (E.rom s.pc) = M.oJAL ∧
    (goodTarget (σ.pc + offset.signExtend 32) = true → ∃ r i, i < 65536 ∧ M.stepM E s = some r ∧
      r.next = some ((s.set rd.toNat (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump i) ∧ σ.pc + offset.signExtend 32 = codeAddr i) ∧
    (goodTarget (σ.pc + offset.signExtend 32) = false → M.stepM E s = some (M.stop s 6)) := by
  have w := R.word hc hw (inst_not_own hw)
  obtain ⟨t, ht⟩ : ∃ t, t = σ.pc + offset.signExtend 32 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = (t - 0x40000#32).toNat / 4 % 65536 := ⟨_, rfl⟩
  rw [← ht]
  obtain ⟨k1, k2, k3⟩ := spare6 (k := i / 1024) (by omega) t
  have F := pack_fields (op := M.oJAL) (by decide) rd.isLt (show i % 32 < 32 by omega) (show i / 32 % 32 < 32 by omega) k1
  have w' : E.rom s.pc = pack M.oJAL rd.toNat (i % 32) (i / 32 % 32) (i / 1024 + if goodTarget t then 0 else 64) := by rw [w, hi, ht]; rfl
  rw [← w'] at F
  have bad : M.badOf (E.rom s.pc) = !goodTarget t := by unfold M.badOf; rw [F.spare]; exact k3
  have tgt : M.jtgtOf (E.rom s.pc) = i := by unfold M.jtgtOf; rw [F.rs1, F.rs2, F.spare, k2]; omega
  have h := step_rest hn F (by simp)
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, bad, tgt] at h
  refine ⟨F.op, fun g => ?_, fun g => ?_⟩
  · rw [g] at h
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    refine ⟨_, i, by omega, h, rfl, ?_⟩
    obtain ⟨i', h1, h2, h3⟩ := codeAddr_of g
    rw [h2] at hi ⊢
    have : (codeAddr i' - 0x40000#32).toNat = 4 * i' := by
      rw [BitVec.toNat_sub, codeAddr_nat h1.le]; simp; omega
    rw [this] at hi
    congr 1; omega
  · rw [g] at h
    simp only [Bool.not_false, ite_true] at h
    exact h

/-- `jalr`: to a good target the machine makes the step of the specification, else it stops with cause 6 -/
theorem Same.jalr {rd a : Step32.Reg} {imm : BitVec 12} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.jalr rd a imm)) :
    M.opOf (E.rom s.pc) = M.oJALR ∧
    (goodTarget ((σ.x a + imm.signExtend 32) &&& ~~~1#32) = true → ∃ r i, i < 65536 ∧ M.stepM E s = some r ∧
      r.next = some ((s.set rd.toNat (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump i) ∧ (σ.x a + imm.signExtend 32) &&& ~~~1#32 = codeAddr i) ∧
    (goodTarget ((σ.x a + imm.signExtend 32) &&& ~~~1#32) = false → M.stepM E s = some (M.stop s 6)) := by
  have w := R.word hc hw (inst_not_own hw)
  have F := pack_fields (op := M.oJALR) (by decide) rd.isLt a.isLt (imm_parts imm).1 (imm_parts imm).2
  have w' : E.rom s.pc = pack M.oJALR rd.toNat a.toNat (imm.toNat % 32) (imm.toNat / 32) := w
  rw [← w'] at F
  have h := step_rest hn F (by simp)
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, imm_of imm F] at h
  rw [R.reg a]
  obtain ⟨e, he⟩ : ∃ e, e = s.get a.toNat + imm.signExtend 32 := ⟨_, rfl⟩
  rw [← he] at h ⊢
  have ev := even_nat e
  have gt : goodTarget (e &&& ~~~1#32) = true ↔ 262144 ≤ e.toNat ∧ e.toNat < 524288 ∧ e.toNat % 4 < 2 := by
    unfold goodTarget Step32.isCode
    simp only [Bool.and_eq_true, decide_eq_true_eq, ev]
    omega
  refine ⟨F.op, fun g => ?_, fun g => ?_⟩
  · rw [ite_eq_left (gt.mp g)] at h
    obtain ⟨i', h1, h2, h3⟩ := codeAddr_of g
    have g' := gt.mp g
    refine ⟨_, (e.toNat - 262144) / 4, by omega, h, by rfl, ?_⟩
    rw [h2]; congr 1; rw [← h3, ev]; exact (even_word g'.1 g'.2.2).symm
  · rw [ite_eq_right (fun x => by rw [gt.mpr x] at g; exact absurd g (by simp))] at h
    exact h

omit R hc in
/-- what the machine does at a branch -/
theorem step_branch {c : Cond} {rd a b sp : ℕ} (F : Fields (E.rom s.pc) (condNum c) rd a b sp) :
    M.stepM E s = some (if Step32.cond c (s.get a) (s.get b) then
      (if M.badOf (E.rom s.pc) then M.stop s 6 else ⟨[⟨M.fJ, (s.pc + M.boffOf (E.rom s.pc)) % 65536⟩], some (s.jump ((s.pc + M.boffOf (E.rom s.pc)) % 65536))⟩)
      else ⟨[⟨M.fNT, 0⟩], some s.next⟩) := by
  have n0 : ∀ x y z, M.mulAlu (condNum c) x y = none ∧ M.divAlu (condNum c) x y = none ∧ M.alu (condNum c) x y z = none := fun x y z => by
    cases c <;> exact ⟨rfl, rfl, rfl⟩
  unfold M.stepM
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, (n0 _ _ 0).1, (n0 _ _ 0).2.1]
  show M.step E s = _
  unfold M.step
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, (n0 _ _ _).2.2, cond_num]

/-- a branch that is taken goes to its target if this is good, else the machine stops with cause 6; one that is not taken goes on -/
theorem Same.branch {c : Cond} {a b : Step32.Reg} {offset : BitVec 13} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.branch c a b offset)) :
    M.opOf (E.rom s.pc) = condNum c ∧
    (Step32.cond c (σ.x a) (σ.x b) = false → ∃ r, M.stepM E s = some r ∧ r.next = some s.next) ∧
    (Step32.cond c (σ.x a) (σ.x b) = true → goodTarget (σ.pc + offset.signExtend 32) = true → ∃ r i, i < 65536 ∧ M.stepM E s = some r ∧
      r.next = some (s.jump i) ∧ σ.pc + offset.signExtend 32 = codeAddr i) ∧
    (Step32.cond c (σ.x a) (σ.x b) = true → goodTarget (σ.pc + offset.signExtend 32) = false → M.stepM E s = some (M.stop s 6)) := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  have ho := offset.isLt
  have w := R.word hc hw (inst_not_own hw)
  have n : condNum c < 128 := by cases c <;> decide
  obtain ⟨t, ht⟩ : ∃ t, t = σ.pc + offset.signExtend 32 := ⟨_, rfl⟩
  obtain ⟨o, hod⟩ : ∃ o, o = offset.toNat / 4 := ⟨_, rfl⟩
  rw [← ht, R.reg a, R.reg b]
  obtain ⟨k1, k2, k3⟩ := spare6 (k := o / 32) (by omega) t
  have F := pack_fields n (show o % 32 < 32 by omega) a.isLt b.isLt k1
  have w' : E.rom s.pc = pack (condNum c) (o % 32) a.toNat b.toNat (o / 32 + if goodTarget t then 0 else 64) := by rw [w, hod, ht]; rfl
  rw [← w'] at F
  have bad : M.badOf (E.rom s.pc) = !goodTarget t := by unfold M.badOf; rw [F.spare]; exact k3
  have off : M.boffOf (E.rom s.pc) = if o < 1024 then o else o + 63488 := by
    unfold M.boffOf; rw [F.rd, F.spare, k2, show o % 32 + 32 * (o / 32) = o by omega]; exact sext11 o (by omega)
  have h := step_branch hn F
  rw [bad, off] at h
  refine ⟨F.op, fun f => ?_, fun f g => ?_, fun f g => ?_⟩
  · rw [f] at h; exact ⟨_, h, rfl⟩
  · rw [f, g] at h
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h
    refine ⟨_, _, Nat.mod_lt _ (by norm_num), h, rfl, ?_⟩
    obtain ⟨i', h1, h2, h3⟩ := codeAddr_of g
    have e : t.toNat = (262144 + 4 * (s.anchor + s.n) + (offset.signExtend 32).toNat) % 2 ^ 32 := by
      rw [ht, BitVec.toNat_add, R.pc, codeAddr_nat hc.le]
    rw [h2, codeAddr_nat h1.le, sext13] at e
    rw [h2, p]; congr 1
    split_ifs at e ⊢ <;> omega
  · rw [f, g] at h
    simp only [Bool.not_false, ite_true] at h
    exact h

end

end Chip
