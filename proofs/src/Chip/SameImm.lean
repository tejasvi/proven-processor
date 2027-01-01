/-
Chip.SameImm: the instructions with a constant, and `fence`: the machine makes the step of the plain specification.
-/
import Chip.Same

namespace Chip

open M (Word)
open Step32 (Inst Decoded Alu Cond Width)

/-- the 12-bit constant of a stored word -/
theorem imm_of {w : Word} {op rd a : ℕ} (imm : BitVec 12) (F : Fields w op rd a (imm.toNat % 32) (imm.toNat / 32)) : M.immOf w = imm.signExtend 32 := by
  have h := imm.isLt
  unfold M.immOf
  rw [F.rs2, F.spare]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]; omega

/-- the constant of a shift -/
theorem shamt_of {w : Word} {op rd a : ℕ} (sh : BitVec 5) (F : Fields w op rd a sh.toNat 0) : M.immOf w = sh.setWidth 32 := by
  unfold M.immOf
  rw [F.rs2, F.spare]
  clear F; revert sh; decide

theorem imm_parts (imm : BitVec 12) : imm.toNat % 32 < 32 ∧ imm.toNat / 32 < 1024 := by have := imm.isLt; omega

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hn : s.n ≠ 63) (hc : s.anchor + s.n < 65536)
include R hn hc

/-- one operation with a 12-bit constant -/
theorem Same.opImm {op : Alu} {rd a : Step32.Reg} {imm : BitVec 12} (hop : op ∈ [Alu.add, .slt, .sltu, .xor, .or, .and])
    (hw : Step32.decode (σ.load32 σ.pc) = .inst (.opImm op rd a imm)) :
    M.opOf (E.rom s.pc) = immNum op ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (Step32.alu op (σ.x a) (imm.signExtend 32))).advance := by
  have w := R.word hc hw (inst_not_own hw)
  have n : immNum op < 128 := by cases op <;> decide
  have F := pack_fields n rd.isLt a.isLt (imm_parts imm).1 (imm_parts imm).2
  have w' : E.rom s.pc = pack (immNum op) rd.toNat a.toNat (imm.toNat % 32) (imm.toNat / 32) := w
  rw [← w'] at F
  refine ⟨F.op, ?_⟩
  have K := R.put rd (Step32.alu op (σ.x a) (imm.signExtend 32))
  rw [R.reg a] at K ⊢
  obtain ⟨r, h1, h2⟩ := step_value hn F (v := Step32.alu op (s.get a.toNat) (imm.signExtend 32)) (by
    rw [imm_of imm F]
    generalize s.get a.toNat = x
    generalize s.get (imm.toNat % 32) = y
    generalize imm.signExtend 32 = z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inl =>
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      show some (if x.slt z then (1 : Word) else 0) = some (if x.toInt < z.toInt then 1 else 0)
      simp [BitVec.slt]
    case inr.inr.inl =>
      refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
      show some (if x.ult z then (1 : Word) else 0) = some (if x.toNat < z.toNat then 1 else 0)
      simp [BitVec.ult]
    all_goals exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  exact ⟨r, _, h1, h2, K⟩

/-- one shift by a constant -/
theorem Same.shiftImm {op : Alu} {rd a sh : Step32.Reg} (hop : op ∈ [Alu.sll, .srl, .sra])
    (hw : Step32.decode (σ.load32 σ.pc) = .inst (.shiftImm op rd a sh)) :
    M.opOf (E.rom s.pc) = immNum op ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (Step32.alu op (σ.x a) (sh.setWidth 32))).advance := by
  have w := R.word hc hw (inst_not_own hw)
  have n : immNum op < 128 := by cases op <;> decide
  have F := pack_fields n rd.isLt a.isLt sh.isLt (show 0 < 1024 by norm_num)
  have w' : E.rom s.pc = pack (immNum op) rd.toNat a.toNat sh.toNat 0 := w
  rw [← w'] at F
  refine ⟨F.op, ?_⟩
  have K := R.put rd (Step32.alu op (σ.x a) (sh.setWidth 32))
  rw [R.reg a] at K ⊢
  obtain ⟨r, h1, h2⟩ := step_value hn F (v := Step32.alu op (s.get a.toNat) (sh.setWidth 32)) (by
    rw [shamt_of sh F]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl <;> exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  exact ⟨r, _, h1, h2, K⟩

omit R hc in
/-- an operation outside all tables -/
theorem step_rest {op rd a b sp : ℕ} (F : Fields (E.rom s.pc) op rd a b sp) (h : op ∈ [M.oLUI, M.oAUIPC, M.oJAL, M.oJALR, M.oFENCE, 0, 40]) :
    M.stepM E s =
      if op = M.oLUI then some (M.finish s rd (BitVec.ofNat 32 (4096 * M.upperOf (E.rom s.pc))))
      else if op = M.oAUIPC then some (M.finish s rd (BitVec.ofNat 32 (4096 * M.upperOf (E.rom s.pc) + 4 * (s.pc % 1024))))
      else if op = M.oJAL then some (if M.badOf (E.rom s.pc) then M.stop s 6
        else ⟨[⟨M.fJ, M.jtgtOf (E.rom s.pc)⟩], some ((s.set rd (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (M.jtgtOf (E.rom s.pc)))⟩)
      else if op = M.oJALR then
        some (if 262144 ≤ (s.get a + M.immOf (E.rom s.pc)).toNat ∧ (s.get a + M.immOf (E.rom s.pc)).toNat < 524288 ∧ (s.get a + M.immOf (E.rom s.pc)).toNat % 4 < 2
          then ⟨[⟨M.fJ, ((s.get a + M.immOf (E.rom s.pc)).toNat - 262144) / 4⟩],
            some ((s.set rd (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (((s.get a + M.immOf (E.rom s.pc)).toNat - 262144) / 4))⟩
          else M.stop s 6)
      else if op = M.oFENCE then some ⟨[⟨M.fNT, 0⟩], some s.next⟩
      else if op = 0 then some (M.stop s 0) else some (M.stop s 1) := by
  unfold M.stepM
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · show M.step E s = _
    unfold M.step
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rd, F.rs1]
    rfl

/-- `lui` -/
theorem Same.lui {rd : Step32.Reg} {imm : BitVec 20} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.lui rd imm)) :
    M.opOf (E.rom s.pc) = M.oLUI ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (imm ++ 0#12)).advance := by
  have hi := imm.isLt
  have w := R.word hc hw (inst_not_own hw)
  have F := pack_fields (op := M.oLUI) (by decide) rd.isLt (show imm.toNat % 32 < 32 by omega) (show imm.toNat / 32 % 32 < 32 by omega) (show imm.toNat / 1024 < 1024 by omega)
  have w' : E.rom s.pc = pack M.oLUI rd.toNat (imm.toNat % 32) (imm.toNat / 32 % 32) (imm.toNat / 1024) := w
  rw [← w'] at F
  refine ⟨F.op, ?_⟩
  have e : BitVec.ofNat 32 (4096 * M.upperOf (E.rom s.pc)) = imm ++ 0#12 := by
    apply BitVec.eq_of_toNat_eq
    unfold M.upperOf
    rw [F.rs1, F.rs2, F.spare, BitVec.toNat_ofNat, BitVec.toNat_append]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq]
    omega
  have h := step_rest hn F (by simp)
  rw [ite_eq_left rfl, e] at h
  exact ⟨_, _, h, finish_next _ _ _, R.put rd _⟩

/-- `auipc` -/
theorem Same.auipc {rd : Step32.Reg} {imm : BitVec 20} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.auipc rd imm)) :
    M.opOf (E.rom s.pc) = M.oAUIPC ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (σ.pc + (imm ++ 0#12))).advance := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  have w := R.word hc hw (inst_not_own hw)
  have hu := (σ.pc + (imm ++ 0#12)).isLt
  obtain ⟨u, hud⟩ : ∃ u, u = (σ.pc + (imm ++ 0#12)).toNat / 4096 := ⟨_, rfl⟩
  have F := pack_fields (op := M.oAUIPC) (by decide) rd.isLt (show u % 32 < 32 by omega) (show u / 32 % 32 < 32 by omega) (show u / 1024 < 1024 by omega)
  have w' : E.rom s.pc = pack M.oAUIPC rd.toNat (u % 32) (u / 32 % 32) (u / 1024) := by rw [w, hud]; rfl
  rw [← w'] at F
  refine ⟨F.op, ?_⟩
  have e : BitVec.ofNat 32 (4096 * M.upperOf (E.rom s.pc) + 4 * (s.pc % 1024)) = σ.pc + (imm ++ 0#12) := by
    apply BitVec.eq_of_toNat_eq
    unfold M.upperOf
    rw [F.rs1, F.rs2, F.spare, BitVec.toNat_ofNat]
    have t : (σ.pc + (imm ++ 0#12)).toNat = (262144 + 4 * (s.anchor + s.n) + imm.toNat * 4096) % 2 ^ 32 := by
      rw [BitVec.toNat_add, R.pc, codeAddr_nat hc.le, BitVec.toNat_append]
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq]
    rw [t] at hud hu ⊢
    rw [p]
    omega
  have h := step_rest hn F (by simp)
  rw [ite_eq_right (by decide), ite_eq_left rfl, e] at h
  exact ⟨_, _, h, finish_next _ _ _, R.put rd _⟩

/-- `fence` does nothing -/
theorem Same.fence (hw : Step32.decode (σ.load32 σ.pc) = .inst .fence) :
    M.opOf (E.rom s.pc) = M.oFENCE ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' σ.advance := by
  have w := R.word hc hw (inst_not_own hw)
  have F := pack_fields (op := M.oFENCE) (rd := 0) (a := 0) (b := 0) (spare := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  have w' : E.rom s.pc = pack M.oFENCE 0 0 0 0 := w
  rw [← w'] at F
  have h := step_rest hn F (by simp)
  exact ⟨F.op, _, _, h, rfl, R.next⟩

end

end Chip
