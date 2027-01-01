/-
Calc.Sound: what the kernel computes in `fin` is a run of the specification `Step32`.
-/
import Calc.Sim

namespace Calc

open Step32 (Reg Inst State Outcome Width)
open Sha (adr adr_toNat adr_add adr_inj adr1 adr2 adr3)

/-- the numbers `pc`, `g` and `m` stand for the state `σ` -/
structure Rep (F : Fixed) (σ : State) (pc g m : ℕ) : Prop where
  pc : σ.pc = BitVec.ofNat 32 pc
  reg : ∀ r : Reg, σ.x r = rg g r
  ram : ∀ a, a < 0x8000 → σ.mem (adr a) = by8 m a
  text : ∀ a, 0x8000 ≤ a → a < 0x8800 → σ.mem (adr a) = by8 F.text (a - 0x8000)
  data : ∀ a, 0x20000 ≤ a → a < 0x40000 → σ.mem (adr a) = by8 F.data (a - 0x20000)
  code : ∀ a, 0x40000 ≤ a → a < 0x80000 → σ.mem (adr a) = by8 F.code (a - 0x40000)

theorem adr_self (a : Word) : adr a.toNat = a := by unfold adr; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ofNat_self (a : Word) : BitVec.ofNat 32 a.toNat = a := adr_self a

theorem x_set (σ : State) (rd q : Reg) (v : Word) : (σ.setX rd v).x q = if rd = 0 then σ.x q else if q = rd then (if q = 0 then 0 else v) else σ.x q := by
  unfold State.setX
  by_cases h : rd = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]; unfold State.x
    by_cases h0 : q = 0
    · rw [ite_eq_left h0]; split_ifs <;> rfl
    · rw [ite_eq_right h0]; show (if q = rd then v else σ.reg q) = _
      split_ifs <;> rfl

section
variable {F : Fixed} {σ : State} {pc g m : ℕ}

/-- a register is written, and the run goes on at `t` -/
theorem Rep.set (R : Rep F σ pc g m) (rd : Reg) (v t : Word) : Rep F { σ.setX rd v with pc := t } t.toNat (setg g rd v) m where
  pc := (ofNat_self t).symm
  reg q := by
    have x : ({ σ.setX rd v with pc := t } : State).x q = (σ.setX rd v).x q := rfl
    rw [x, x_set]; unfold setg
    by_cases h : rd = 0
    · rw [ite_eq_left h, ite_eq_left h]; exact R.reg q
    · rw [ite_eq_right h, ite_eq_right h, rg_put]
      by_cases e : q = rd
      · rw [ite_eq_left e, ite_eq_left e, ite_eq_right (by rw [e]; exact h)]
      · rw [ite_eq_right e, ite_eq_right e]; exact R.reg q
  ram a h := by have : ({ σ.setX rd v with pc := t } : State).mem = σ.mem := by show (σ.setX rd v).mem = _; unfold State.setX; split_ifs <;> rfl
                rw [this]; exact R.ram a h
  text a h h' := by have : ({ σ.setX rd v with pc := t } : State).mem = σ.mem := by show (σ.setX rd v).mem = _; unfold State.setX; split_ifs <;> rfl
                    rw [this]; exact R.text a h h'
  data a h h' := by have : ({ σ.setX rd v with pc := t } : State).mem = σ.mem := by show (σ.setX rd v).mem = _; unfold State.setX; split_ifs <;> rfl
                    rw [this]; exact R.data a h h'
  code a h h' := by have : ({ σ.setX rd v with pc := t } : State).mem = σ.mem := by show (σ.setX rd v).mem = _; unfold State.setX; split_ifs <;> rfl
                    rw [this]; exact R.code a h h'
theorem Rep.go (R : Rep F σ pc g m) (t : Word) : Rep F { σ with pc := t } t.toNat g m := ⟨(ofNat_self t).symm, R.reg, R.ram, R.text, R.data, R.code⟩

theorem set_pc (σ : State) (rd : Reg) (v : Word) : (σ.setX rd v).pc = σ.pc := by unfold State.setX; split_ifs <;> rfl

/-- the bytes that stand at an address -/
theorem Rep.bytes (R : Rep F σ pc g m) {a n k : ℕ} (h : area F m a = some (n, k)) {j : ℕ} (hj : j < 4) (al : j = 0 ∨ a % 4 = 0) : σ.mem (adr (a + j)) = by8 n (k + j) := by
  unfold area at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact R.ram _ (by omega)
  · rw [R.text _ (by omega) (by omega), show a + j - 0x8000 = a - 0x8000 + j by omega]
  · rw [R.data _ (by omega) (by omega), show a + j - 0x20000 = a - 0x20000 + j by omega]
theorem area_in {a : ℕ} {x : ℕ × ℕ} (h : area F m a = some x) : a < 0x8000 ∨ (0x8000 ≤ a ∧ a < 0x8800) ∨ (0x20000 ≤ a ∧ a < 0x40000) := by
  unfold area at h
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inr (Or.inr h3)

theorem Rep.load32 (R : Rep F σ pc g m) {a n k : ℕ} (h : area F m a = some (n, k)) (al : a % 4 = 0) : σ.load32 (adr a) = by32 n k := by
  unfold State.load32
  have b0 := R.bytes h (j := 0) (by norm_num) (Or.inl rfl)
  rw [Nat.add_zero, Nat.add_zero] at b0
  rw [adr1, adr2, adr3, b0, R.bytes h (by norm_num) (Or.inr al), R.bytes h (by norm_num) (Or.inr al), R.bytes h (by norm_num) (Or.inr al), by32_bytes]

/-- the readable addresses -/
theorem readable {e : Word} (h : e.toNat < 0x8000 ∨ (0x8000 ≤ e.toNat ∧ e.toNat < 0x8800) ∨ (0x20000 ≤ e.toNat ∧ e.toNat < 0x40000)) : (Step32.isRam e || Step32.isRodata e || Step32.isText e) = true := by
  simp only [Step32.isRam, Step32.isRodata, Step32.isText, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

/-- a store into the data memory -/
theorem Rep.store (R : Rep F σ pc g m) {w : Width} {k : ℕ} (hk : (w = .byte ∧ k = 1) ∨ (w = .word ∧ k = 4)) {e : Word} (al : e.toNat % k = 0) (h : e.toNat < 0x8000) (v : Word) (t : Word) :
    Rep F { σ.store w e v with pc := t } t.toNat g (put m (8 * e.toNat) (8 * k) v.toNat) := by
  have small : e.toNat + k ≤ 0x8000 := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have key : ∀ b, b < 2 ^ 32 → ({ σ.store w e v with pc := t } : State).mem (adr b) = if e.toNat ≤ b ∧ b < e.toNat + k then BitVec.ofNat 8 (v.toNat >>> (8 * (b - e.toNat))) else σ.mem (adr b) := by
    intro b hb
    have eq : ∀ j, j < 4 → ((adr b = adr (e.toNat + j)) ↔ b = e.toNat + j) := fun j hj => ⟨fun h => adr_inj hb (by omega) h, fun h => by rw [h]⟩
    have e0 := eq 0 (by norm_num); have e1 := eq 1 (by norm_num); have e2 := eq 2 (by norm_num); have e3 := eq 3 (by norm_num)
    rw [Nat.add_zero] at e0
    show (if adr b = e then _ else if adr b = e + 1 ∧ _ then _ else if adr b = e + 2 ∧ _ then _ else if adr b = e + 3 ∧ _ then _ else σ.mem (adr b)) = _
    rw [show (e : Word) = adr e.toNat from (adr_self e).symm, adr1, adr2, adr3, adr_toNat (by omega)]
    simp only [e0, e1, e2, e3]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases c : b = e.toNat
      · rw [ite_eq_left c, ite_eq_left (by omega), c, Nat.sub_self]; rfl
      · rw [ite_eq_right c, ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by omega)]
    · by_cases c0 : b = e.toNat
      · rw [ite_eq_left c0, ite_eq_left (by omega), c0, Nat.sub_self]; rfl
      rw [ite_eq_right c0]
      by_cases c1 : b = e.toNat + 1
      · rw [ite_eq_left ⟨c1, by simp⟩, ite_eq_left (by omega), c1, Nat.add_sub_cancel_left]; rfl
      rw [ite_eq_right fun h => c1 h.1]
      by_cases c2 : b = e.toNat + 2
      · rw [ite_eq_left ⟨c2, rfl⟩, ite_eq_left (by omega), c2, Nat.add_sub_cancel_left]; rfl
      rw [ite_eq_right fun h => c2 h.1]
      by_cases c3 : b = e.toNat + 3
      · rw [ite_eq_left ⟨c3, rfl⟩, ite_eq_left (by omega), c3, Nat.add_sub_cancel_left]; rfl
      rw [ite_eq_right fun h => c3 h.1, ite_eq_right (by omega)]
  exact { pc := (ofNat_self t).symm, reg := R.reg
          ram := fun a ha => by
            rw [key a (by omega), by8_put]
            by_cases c : e.toNat ≤ a ∧ a < e.toNat + k
            · rw [ite_eq_left c, ite_eq_left c]
            · rw [ite_eq_right c, ite_eq_right c]; exact R.ram a ha
          text := fun a h1 h2 => by rw [key a (by omega), ite_eq_right (by omega)]; exact R.text a h1 h2
          data := fun a h1 h2 => by rw [key a (by omega), ite_eq_right (by omega)]; exact R.data a h1 h2
          code := fun a h1 h2 => by rw [key a (by omega), ite_eq_right (by omega)]; exact R.code a h1 h2 }

/-- **One instruction.** -/
theorem next_sound (R : Rep F σ pc g m) {i : Inst} {t : Word} {g' m' : ℕ} (h : next F i (BitVec.ofNat 32 pc) g m = some (t, g', m')) : ∃ σ', Step32.exec i σ = .next σ' ∧ Rep F σ' t.toNat g' m' := by
  rw [← R.pc] at h
  have on : ∀ (rd : Reg) (v : Word), some (σ.pc + 4, setg g rd v, m) = some (t, g', m') → ∃ σ', Outcome.next (σ.setX rd v).advance = .next σ' ∧ Rep F σ' t.toNat g' m' := fun rd v h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, rfl, ?_⟩
    have := R.set rd v (σ.pc + 4)
    unfold State.advance; rw [set_pc]; exact this
  have jmp : ∀ (τ : State) (u : Word) (q : ℕ), (∀ u, Rep F { τ with pc := u } u.toNat q m) → (if u.toNat % 4 = 0 then some (u, q, m) else none) = some (t, g', m') → ∃ σ', Step32.jump τ u = .next σ' ∧ Rep F σ' t.toNat g' m' := fun τ u q H h => by
    split_ifs at h with h4
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, by unfold Step32.jump; exact ite_eq_left h4, H _⟩
  cases i with
  | lui rd imm => exact on _ _ h
  | auipc rd imm => exact on _ _ h
  | jal rd off => exact jmp _ _ _ (fun u => R.set rd _ u) h
  | jalr rd a imm =>
    have h : (if ((rg g a + imm.signExtend 32) &&& ~~~1#32).toNat % 4 = 0 then some ((rg g a + imm.signExtend 32) &&& ~~~1#32, setg g rd (σ.pc + 4), m) else none) = some (t, g', m') := h
    rw [← R.reg a] at h
    exact jmp _ _ _ (fun u => R.set rd _ u) h
  | branch c a b off =>
    have h : (if Step32.cond c (rg g a) (rg g b) = true then (if (σ.pc + off.signExtend 32).toNat % 4 = 0 then some (σ.pc + off.signExtend 32, g, m) else none) else some (σ.pc + 4, g, m)) = some (t, g', m') := h
    rw [← R.reg a, ← R.reg b] at h
    show ∃ σ', (if Step32.cond c (σ.x a) (σ.x b) = true then Step32.jump σ (σ.pc + off.signExtend 32) else .next σ.advance) = .next σ' ∧ _
    by_cases c : Step32.cond c (σ.x a) (σ.x b) = true
    · rw [ite_eq_left c] at h ⊢; exact jmp σ _ g (fun u => R.go u) h
    · rw [ite_eq_right c] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl, R.go _⟩
  | load w u rd a imm =>
    have sel : ∀ (x : ℕ × ℕ) (e : Word), area F m e.toNat = some x → (Step32.isRam e || Step32.isRodata e || Step32.isText e) = true := fun x e hx => readable (area_in hx)
    cases w with
    | word =>
      have h : (if (rg g a + imm.signExtend 32).toNat % 4 = 0 then (match area F m (rg g a + imm.signExtend 32).toNat with | some (n, k) => some (σ.pc + 4, setg g rd (by32 n k), m) | none => none) else none) = some (t, g', m') := h
      rw [← R.reg a] at h
      split_ifs at h with h4
      cases ha : area F m (σ.x a + imm.signExtend 32).toNat with
      | none => rw [ha] at h; simp at h
      | some x =>
        obtain ⟨n, k⟩ := x
        rw [ha] at h
        obtain ⟨σ', e1, e2⟩ := on rd (by32 n k) h
        refine ⟨σ', ?_, e2⟩
        have al : Step32.aligned .word (σ.x a + imm.signExtend 32) = true := by simpa [Step32.aligned, Width.bytes] using h4
        have l : σ.load .word u (σ.x a + imm.signExtend 32) = by32 n k := by
          have := R.load32 ha h4
          rw [adr_self] at this
          cases u <;> exact this
        show (if (!Step32.aligned .word (σ.x a + imm.signExtend 32)) = true then _ else if (Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32) || Step32.isText (σ.x a + imm.signExtend 32)) = true then _ else _) = _
        rw [al, sel _ _ ha, l]; exact e1
    | byte =>
      cases u with
      | false => simp [next] at h
      | true =>
        have h : (match area F m (rg g a + imm.signExtend 32).toNat with | some (n, k) => some (σ.pc + 4, setg g rd ((by8 n k).setWidth 32), m) | none => none) = some (t, g', m') := h
        rw [← R.reg a] at h
        cases ha : area F m (σ.x a + imm.signExtend 32).toNat with
        | none => rw [ha] at h; simp at h
        | some x =>
          obtain ⟨n, k⟩ := x
          rw [ha] at h
          obtain ⟨σ', e1, e2⟩ := on rd ((by8 n k).setWidth 32) h
          refine ⟨σ', ?_, e2⟩
          have al : Step32.aligned .byte (σ.x a + imm.signExtend 32) = true := by simp [Step32.aligned, Width.bytes, Nat.mod_one]
          have l : σ.load .byte true (σ.x a + imm.signExtend 32) = (by8 n k).setWidth 32 := by
            have := R.bytes ha (j := 0) (by norm_num) (Or.inl rfl)
            rw [Nat.add_zero, Nat.add_zero, adr_self] at this
            show (σ.mem _).setWidth 32 = _; rw [this]
          show (if (!Step32.aligned .byte (σ.x a + imm.signExtend 32)) = true then _ else if (Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32) || Step32.isText (σ.x a + imm.signExtend 32)) = true then _ else _) = _
          rw [al, sel _ _ ha, l]; exact e1
    | half => cases u <;> simp [next] at h
  | store w a b imm =>
    cases w with
    | word =>
      have h : (if (rg g a + imm.signExtend 32).toNat % 4 = 0 ∧ (rg g a + imm.signExtend 32).toNat < 0x8000 then some (σ.pc + 4, g, put m (8 * (rg g a + imm.signExtend 32).toNat) 32 (rg g b).toNat) else none) = some (t, g', m') := h
      rw [← R.reg a, ← R.reg b] at h
      split_ifs at h with h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have al : Step32.aligned .word (σ.x a + imm.signExtend 32) = true := by simpa [Step32.aligned, Width.bytes] using h4.1
      have ra : Step32.isRam (σ.x a + imm.signExtend 32) = true := by simpa [Step32.isRam] using h4.2
      refine ⟨{ σ.store .word (σ.x a + imm.signExtend 32) (σ.x b) with pc := σ.pc + 4 }, ?_, R.store (Or.inr ⟨rfl, rfl⟩) h4.1 h4.2 (σ.x b) _⟩
      show (if (!Step32.aligned .word (σ.x a + imm.signExtend 32)) = true then _ else if Step32.isRam (σ.x a + imm.signExtend 32) = true then _ else _) = _
      rw [al, ra]; rfl
    | byte =>
      have h : (if (rg g a + imm.signExtend 32).toNat < 0x8000 then some (σ.pc + 4, g, put m (8 * (rg g a + imm.signExtend 32).toNat) 8 (rg g b).toNat) else none) = some (t, g', m') := h
      rw [← R.reg a, ← R.reg b] at h
      split_ifs at h with h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have al : Step32.aligned .byte (σ.x a + imm.signExtend 32) = true := by simp [Step32.aligned, Width.bytes, Nat.mod_one]
      have ra : Step32.isRam (σ.x a + imm.signExtend 32) = true := by simpa [Step32.isRam] using h4
      refine ⟨{ σ.store .byte (σ.x a + imm.signExtend 32) (σ.x b) with pc := σ.pc + 4 }, ?_, R.store (Or.inl ⟨rfl, rfl⟩) (Nat.mod_one _) h4 (σ.x b) _⟩
      show (if (!Step32.aligned .byte (σ.x a + imm.signExtend 32)) = true then _ else if Step32.isRam (σ.x a + imm.signExtend 32) = true then _ else _) = _
      rw [al, ra]; rfl
    | half => simp [next] at h
  | opImm op rd a imm =>
    have h : some (σ.pc + 4, setg g rd (Step32.alu op (rg g a) (imm.signExtend 32)), m) = some (t, g', m') := h
    rw [← R.reg a] at h; exact on _ _ h
  | shiftImm op rd a sh =>
    have h : some (σ.pc + 4, setg g rd (Step32.alu op (rg g a) (sh.setWidth 32)), m) = some (t, g', m') := h
    rw [← R.reg a] at h; exact on _ _ h
  | op op rd a b =>
    have h : some (σ.pc + 4, setg g rd (Step32.alu op (rg g a) (rg g b)), m) = some (t, g', m') := h
    rw [← R.reg a, ← R.reg b] at h; exact on _ _ h
  | fence => simp [next] at h
  | ecall => simp [next] at h
  | ebreak => simp [next] at h

/-- the word at the program counter -/
theorem step_word (R : Rep F σ pc g m) {w : Word} (h : fetch F pc = some w) : Step32.isCode σ.pc = true ∧ σ.pc.toNat % 4 = 0 ∧ Step32.step σ = Step32.stepWord w σ := by
  unfold fetch at h
  split_ifs at h with c
  simp only [Option.some.injEq] at h
  have t : σ.pc.toNat = pc := by rw [R.pc, BitVec.toNat_ofNat]; omega
  have b : ∀ j, j < 4 → σ.mem (adr (pc + j)) = by8 F.code (pc - 0x40000 + j) := fun j hj => by rw [R.code _ (by omega) (by omega), show pc + j - 0x40000 = pc - 0x40000 + j by omega]
  have l : σ.load32 σ.pc = w := by
    have b0 := b 0 (by norm_num)
    rw [Nat.add_zero, Nat.add_zero] at b0
    rw [← h, R.pc]; show σ.load32 (adr pc) = by32 F.code (pc - 0x40000)
    unfold State.load32; rw [adr1, adr2, adr3, b0, b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), by32_bytes]
  have ic : Step32.isCode σ.pc = true := by unfold Step32.isCode; rw [t]; simp; omega
  refine ⟨ic, by rw [t]; exact c.1, ?_⟩
  unfold Step32.step
  rw [ite_eq_right (by rw [t]; omega), ite_eq_right (by rw [ic]; simp), l]

/-- **What `fin` computes is a run.**  If it gives the characters `l`, then the next instruction is a plain step, and behind it the same characters are left; or it is the call that prints the first of them; or it is the exit call, and none is
left. -/
theorem fin_sound (R : Rep F σ pc g m) {n : ℕ} {l : List ℕ} (h : fin F n pc g m = some l) : ∃ k, n = k + 1 ∧ Step32.isCode σ.pc = true ∧
    ((∃ σ' pc' g' m', Step32.step σ = .next σ' ∧ Rep F σ' pc' g' m' ∧ fin F k pc' g' m' = some l) ∨
      (Step32.step σ = .fault .ecall ∧ σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ ∃ l', l = (σ.x 10).toNat % 512 :: l' ∧ Rep F σ.advance (pc + 4) g m ∧ fin F k (pc + 4) g m = some l') ∨
      (Step32.step σ = .fault .ecall ∧ σ.x 17 = 93 ∧ l = [])) := by
  cases n with
  | zero => simp [fin] at h
  | succ k =>
    refine ⟨k, rfl, ?_⟩
    have h : (match fetch F pc with
      | none => none
      | some w => match Step32.decode w with
        | .inst .ecall => if rg g 17 = 1 then (if (rg g 10).toNat % 512 < 260 then force (pc + 4) fun pc' => (fin F k pc' g m).map fun l => (rg g 10).toNat % 512 :: l else none) else if rg g 17 = 93 then some [] else none
        | .inst i => (match next F i (BitVec.ofNat 32 pc) g m with
          | none => none
          | some (a, b, c) => force a.toNat fun a => force b fun b => force c fun c => fin F k a b c)
        | _ => none) = some l := h
    cases hw : fetch F pc with
    | none => rw [hw] at h; simp at h
    | some w =>
      rw [hw] at h
      obtain ⟨ic, _, st⟩ := step_word R hw
      refine ⟨ic, ?_⟩
      rw [st]; unfold Step32.stepWord
      have h : (match Step32.decode w with
        | .inst .ecall => if rg g 17 = 1 then (if (rg g 10).toNat % 512 < 260 then force (pc + 4) fun pc' => (fin F k pc' g m).map fun l => (rg g 10).toNat % 512 :: l else none) else if rg g 17 = 93 then some [] else none
        | .inst i => (match next F i (BitVec.ofNat 32 pc) g m with
          | none => none
          | some (a, b, c) => force a.toNat fun a => force b fun b => force c fun c => fin F k a b c)
        | _ => none) = some l := h
      cases hd : Step32.decode w with
      | illegal => rw [hd] at h; simp at h
      | outside => rw [hd] at h; simp at h
      | inst i =>
        rw [hd] at h
        have plain : (match next F i (BitVec.ofNat 32 pc) g m with | none => none | some (a, b, c) => force a.toNat fun a => force b fun b => force c fun c => fin F k a b c) = some l →
            ∃ σ' pc' g' m', Step32.exec i σ = .next σ' ∧ Rep F σ' pc' g' m' ∧ fin F k pc' g' m' = some l := fun h => by
          cases hn : next F i (BitVec.ofNat 32 pc) g m with
          | none => rw [hn] at h; simp at h
          | some x =>
            obtain ⟨a, b, c⟩ := x
            rw [hn] at h
            simp only [force_eq] at h
            obtain ⟨σ', e, R'⟩ := next_sound R hn
            exact ⟨σ', _, _, _, e, R', h⟩
        cases i with
        | ecall =>
          right
          have h : (if rg g 17 = 1 then (if (rg g 10).toNat % 512 < 260 then force (pc + 4) fun pc' => (fin F k pc' g m).map fun l => (rg g 10).toNat % 512 :: l else none) else if rg g 17 = 93 then some [] else none) = some l := h
          rw [← R.reg 17, ← R.reg 10] at h
          split_ifs at h with c1 c2 c3
          · left
            rw [force_eq] at h
            obtain ⟨l', e1, e2⟩ := Option.map_eq_some_iff.mp h
            have adv := R.go (σ.pc + 4)
            have p4 : (σ.pc + 4).toNat = pc + 4 := by
              have t : σ.pc.toNat = pc := by
                unfold fetch at hw; split_ifs at hw with c
                rw [R.pc, BitVec.toNat_ofNat]; omega
              unfold fetch at hw; split_ifs at hw with c
              rw [BitVec.toNat_add, t, show (4 : Word).toNat = 4 from rfl]; omega
            rw [p4] at adv
            exact ⟨rfl, c1, c2, l', e2.symm, adv, e1⟩
          · right; simp only [Option.some.injEq] at h; exact ⟨rfl, c3, h.symm⟩
        | _ => exact Or.inl (plain h)

end

end Calc
