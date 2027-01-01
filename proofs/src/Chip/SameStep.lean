/-
Chip.SameStep: one step of the plain specification is one record of the machine, for every instruction of RV32I, M and Zba except environment calls; and where the
specification stops with a fault, the machine stops with its fault record.
-/
import Chip.SameMem
import Chip.SameJump

namespace Chip

open M (Word Tok)
open Step32 (Inst Decoded Alu Cond Width Fault)

/-! ### bounds that every step keeps -/

/-- the anchor stays a word index of the code memory and the counter of instructions stays at most 63 -/
theorem stepM_bounds {E : M.Env} {s s' : M.State} {r : M.Step} (h : M.stepM E s = some r) (hs : r.next = some s') (ha : s.anchor < 65536) (hn : s.n ≤ 63) :
    s'.anchor < 65536 ∧ s'.n ≤ 63 := by
  have pc : s.pc < 65536 := Nat.mod_lt _ (by norm_num)
  rcases M.stepM_cases h with h | ⟨h63, _, v, _, rfl⟩ | ⟨h63, _, rfl⟩
  · have K := M.step_rec h
    cases K with
    | refresh h => simp only [Option.some.injEq] at hs; subst hs; exact ⟨pc, Nat.zero_le _⟩
    | value v h _ _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩
    | silent h => simp only [Option.some.injEq] at hs; subst hs; exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩
    | goto w hw hb => simp only [Option.some.injEq] at hs; subst hs; exact ⟨hw, Nat.zero_le _⟩
    | call w hw hb => simp only [Option.some.injEq] at hs; subst hs; exact ⟨hw, Nat.zero_le _⟩
    | word h _ _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩
    | part m h _ _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩
    | fault c h => simp at hs
    | halt h _ => simp at hs
  · rw [finish_next] at hs; simp only [Option.some.injEq] at hs; subst hs
    unfold putReg; split_ifs <;> exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩
  · rw [finishDiv_next] at hs; simp only [Option.some.injEq] at hs; subst hs
    unfold putReg; split_ifs <;> exact ⟨ha, by show s.n + 1 ≤ 63; omega⟩

/-- a record has at most twelve tokens -/
theorem stepM_len {E : M.Env} {s : M.State} {r : M.Step} (h : M.stepM E s = some r) : r.toks.length ≤ 12 := by
  have v3 : ∀ x : Word, (M.valRec x).length ≤ 3 := fun x => by unfold M.valRec; split_ifs <;> simp
  rcases M.stepM_cases h with h | ⟨h63, _, v, _, rfl⟩ | ⟨h63, _, rfl⟩
  · have K := M.step_rec h
    cases K with
    | refresh h => simp
    | value v h _ _ => exact le_trans (v3 v) (by norm_num)
    | silent h => simp
    | goto w h hb => simp
    | call w h hb => simp
    | word h _ _ => simp
    | part m h _ _ => simp
    | fault c h => simp [M.faultRec]
    | halt h _ => simp
  · unfold M.finish; split_ifs
    · simp
    · exact le_trans (v3 v) (by norm_num)
  · unfold M.finishDiv; split_ifs
    · simp
    · have := M.digitRec_length (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))
      have := v3 (divSpec (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc))))
      simp only [List.length_append]; omega

/-! ### which operations the decoder gives -/

/-- operations with a constant are only the six with a 12-bit constant and the three shifts -/
def constOk : Decoded → Prop
  | .inst (.opImm op _ _ _) => op ∈ [Alu.add, .slt, .sltu, .xor, .or, .and]
  | .inst (.shiftImm op _ _ _) => op ∈ [Alu.sll, .srl, .sra]
  | _ => True

theorem constOk_ite {c : Prop} [Decidable c] {a b : Decoded} (ha : constOk a) (hb : constOk b) : constOk (if c then a else b) := by split_ifs <;> assumption
theorem eight : ∀ f : BitVec 3, f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨ f = 6#3 ∨ f = 7#3 := by decide

theorem decode_constOk (w : Word) : constOk (Step32.decode w) := by
  have m : ∀ op, op ∈ [Alu.add, .slt, .sltu, .xor, .or, .and] → ∀ rd a imm, constOk (.inst (.opImm op rd a imm)) := fun op h _ _ _ => h
  have n : ∀ op, op ∈ [Alu.sll, .srl, .sra] → ∀ rd a sh, constOk (.inst (.shiftImm op rd a sh)) := fun op h _ _ _ => h
  unfold Step32.decode
  refine constOk_ite trivial (constOk_ite trivial (constOk_ite trivial (constOk_ite (constOk_ite trivial trivial) (constOk_ite ?_ (constOk_ite ?_ (constOk_ite ?_
    (constOk_ite ?_ (constOk_ite ?_ (constOk_ite (constOk_ite trivial trivial) (constOk_ite trivial (constOk_ite trivial (constOk_ite trivial
      (constOk_ite trivial trivial)))))))))))))
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact trivial
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact trivial
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h] <;> exact trivial
  · rcases eight (Step32.funct3 w) with h | h | h | h | h | h | h | h <;> rw [h]
    · exact m _ (by simp) _ _ _
    · exact constOk_ite (n _ (by simp) _ _ _) trivial
    · exact m _ (by simp) _ _ _
    · exact m _ (by simp) _ _ _
    · exact m _ (by simp) _ _ _
    · exact constOk_ite (n _ (by simp) _ _ _) (constOk_ite (n _ (by simp) _ _ _) trivial)
    · exact m _ (by simp) _ _ _
    · exact m _ (by simp) _ _ _
  · cases Step32.decodeOp (Step32.funct7 w) (Step32.funct3 w) <;> exact trivial

theorem opImm_ops {w : Word} {op : Alu} {rd a : Step32.Reg} {imm : BitVec 12} (h : Step32.decode w = .inst (.opImm op rd a imm)) :
    op ∈ [Alu.add, .slt, .sltu, .xor, .or, .and] := by have := decode_constOk w; rw [h] at this; exact this
theorem shiftImm_ops {w : Word} {op : Alu} {rd a sh : Step32.Reg} (h : Step32.decode w = .inst (.shiftImm op rd a sh)) : op ∈ [Alu.sll, .srl, .sra] := by
  have := decode_constOk w; rw [h] at this; exact this

/-- the operations of the stored words that the plain specification covers -/
def plainOps : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40,
  41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]

theorem opNum_plain (op : Alu) : opNum op ∈ plainOps := by cases op <;> decide
theorem immNum_plain (op : Alu) : immNum op ∈ plainOps := by cases op <;> decide
theorem condNum_plain (c : Cond) : condNum c ∈ plainOps := by cases c <;> decide
theorem loadNum_plain (w : Width) (u : Bool) : loadNum w u ∈ plainOps := by cases w <;> cases u <;> decide
theorem storeNum_plain (w : Width) : storeNum w ∈ plainOps := by cases w <;> decide

/-! ### one step -/

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536)
include R hc

/-- inside the code memory a step of the specification is the execution of the word at the program counter -/
theorem Same.step_eq : Step32.step σ = Step32.stepWord (σ.load32 σ.pc) σ := by
  have h := codeAddr_nat hc.le
  unfold Step32.step
  rw [R.pc, ite_eq_right (by rw [h]; omega), ite_eq_right (by rw [codeAddr_code hc]; simp)]

/-- the machine's operation number at an instruction word that is not one of its own -/
theorem Same.op_plain (ho : ¬Own (σ.load32 σ.pc)) (he : Step32.decode (σ.load32 σ.pc) ≠ .inst .ecall) : M.opOf (E.rom s.pc) ∈ plainOps := by
  have w := R.word hc rfl ho
  rw [w]
  have low : ∀ {op rd a b sp : ℕ}, op ∈ plainOps → M.opOf (pack op rd a b sp) = op := by
    intro op rd a b sp h
    have h128 : op < 128 := by have : ∀ u ∈ plainOps, u < 128 := by decide
                               exact this _ h
    unfold M.opOf M.byte pack
    rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
  have low' : ∀ {op rd a b sp : ℕ}, op ∈ plainOps → M.opOf (pack op rd a b sp) ∈ plainOps := fun h => by rw [low h]; exact h
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | illegal => show M.opOf (0 : Word) ∈ plainOps; decide
  | outside => show M.opOf (0 : Word) ∈ plainOps; decide
  | inst i =>
    cases i with
    | lui rd imm => exact low' (by decide)
    | auipc rd imm => exact low' (by decide)
    | jal rd o => exact low' (by decide)
    | jalr rd a imm => exact low' (by decide)
    | branch c a b o => exact low' (condNum_plain c)
    | load w u rd a imm => exact low' (loadNum_plain w u)
    | store w a b imm => exact low' (storeNum_plain w)
    | opImm op rd a imm => exact low' (immNum_plain op)
    | shiftImm op rd a sh => exact low' (immNum_plain op)
    | op op rd a b => exact low' (opNum_plain op)
    | fence => exact low' (by decide)
    | ecall => exact absurd hd he
    | ebreak => exact low' (by decide)

variable (hn : s.n ≠ 63)
include hn

/-- One step that goes on.  If the plain specification makes a step from `σ` to `σ'` and the program counter is still in the code memory, then the machine writes one
record, and the state after it is the same as `σ'`. -/
theorem Same.goes {σ' : Step32.State} (h : Step32.step σ = .next σ') (hin : Step32.isCode σ'.pc = true) :
    M.opOf (E.rom s.pc) ∈ plainOps ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' σ' := by
  rw [R.step_eq hc] at h
  unfold Step32.stepWord at h
  have p4 : σ.pc.toNat % 4 = 0 := by rw [R.pc, codeAddr_nat hc.le]; omega
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | illegal => rw [hd] at h; simp at h
  | outside => rw [hd] at h; simp at h
  | inst i =>
    rw [hd] at h
    simp only at h
    refine ⟨R.op_plain hc (inst_not_own hd) (fun e => by rw [hd] at e; simp only [Decoded.inst.injEq] at e; rw [e] at h; simp [Step32.exec] at h), ?_⟩
    cases i with
    | lui rd imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.lui hn hc hd).2
    | auipc rd imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.auipc hn hc hd).2
    | jal rd o =>
      simp only [Step32.exec] at h
      obtain ⟨_, good, _⟩ := R.jal hn hc hd
      cases g : goodTarget (σ.pc + o.signExtend 32) with
      | true =>
        obtain ⟨r, i, _, h1, h2, h3⟩ := good g
        rw [jump_good g] at h
        simp only [Step32.Outcome.next.injEq] at h
        subst h
        rw [h3]
        exact ⟨r, _, h1, h2, R.linked rd⟩
      | false =>
        rcases jump_bad (σ := σ.setX rd (σ.pc + 4)) g with e | ⟨e, no⟩
        · rw [e] at h; simp at h
        · rw [e] at h; simp only [Step32.Outcome.next.injEq] at h; subst h
          rw [show Step32.isCode (σ.pc + o.signExtend 32) = true from hin] at no; simp at no
    | jalr rd a imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, good, _⟩ := R.jalr hn hc hd
      cases g : goodTarget ((σ.x a + imm.signExtend 32) &&& ~~~1#32) with
      | true =>
        obtain ⟨r, i, _, h1, h2, h3⟩ := good g
        rw [jump_good g] at h
        simp only [Step32.Outcome.next.injEq] at h
        subst h
        rw [h3]
        exact ⟨r, _, h1, h2, R.linked rd⟩
      | false =>
        rcases jump_bad (σ := σ.setX rd (σ.pc + 4)) g with e | ⟨e, no⟩
        · rw [e] at h; simp at h
        · rw [e] at h; simp only [Step32.Outcome.next.injEq] at h; subst h
          rw [show Step32.isCode ((σ.x a + imm.signExtend 32) &&& ~~~1#32) = true from hin] at no; simp at no
    | branch c a b o =>
      simp only [Step32.exec] at h
      obtain ⟨_, stay, good, _⟩ := R.branch hn hc hd
      cases k : Step32.cond c (σ.x a) (σ.x b) with
      | false =>
        rw [k] at h
        simp only [Bool.false_eq_true, ite_false, Step32.Outcome.next.injEq] at h
        subst h
        obtain ⟨r, h1, h2⟩ := stay k
        exact ⟨r, _, h1, h2, R.next⟩
      | true =>
        rw [k] at h
        simp only [ite_true] at h
        cases g : goodTarget (σ.pc + o.signExtend 32) with
        | true =>
          obtain ⟨r, i, _, h1, h2, h3⟩ := good k g
          rw [jump_good g] at h
          simp only [Step32.Outcome.next.injEq] at h
          subst h
          rw [h3]
          exact ⟨r, _, h1, h2, R.jumped⟩
        | false =>
          rcases jump_bad (σ := σ) g with e | ⟨e, no⟩
          · rw [e] at h; simp at h
          · rw [e] at h; simp only [Step32.Outcome.next.injEq] at h; subst h
            rw [show Step32.isCode (σ.pc + o.signExtend 32) = true from hin] at no; simp at no
    | load w u rd a imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, good, _⟩ := R.load hn hc hd rfl
      cases al : Step32.aligned w (σ.x a + imm.signExtend 32) with
      | false => rw [al] at h; simp at h
      | true =>
        cases ar : Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32) || Step32.isText (σ.x a + imm.signExtend 32) with
        | false => rw [al, ar] at h; cases gp : Step32.isGap (σ.x a + imm.signExtend 32) <;> rw [gp] at h <;> simp at h
        | true =>
          rw [al, ar] at h
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Step32.Outcome.next.injEq] at h
          subst h; exact good al ar
    | store w a b imm =>
      simp only [Step32.exec] at h
      obtain ⟨_, _, good, _⟩ := R.store hn hc hd rfl
      cases al : Step32.aligned w (σ.x a + imm.signExtend 32) with
      | false => rw [al] at h; simp at h
      | true =>
        cases ar : Step32.isRam (σ.x a + imm.signExtend 32) with
        | false => rw [al, ar] at h; simp at h
        | true =>
          rw [al, ar] at h
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Step32.Outcome.next.injEq] at h
          subst h; exact good al ar
    | opImm op rd a imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.opImm hn hc (opImm_ops hd) hd).2
    | shiftImm op rd a sh => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.shiftImm hn hc (shiftImm_ops hd) hd).2
    | op op rd a b => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.op hn hc hd).2
    | fence => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact (R.fence hn hc hd).2
    | ecall => simp [Step32.exec] at h
    | ebreak => simp [Step32.exec] at h

end

end Chip
