/-
Chip.Records: the kinds of records that a step of the machine writes, and what each does to the state.
-/
import Chip.Machine
import Chip.Spell
import Chip.Known

namespace Chip.M

/-- the operations whose last token never writes a register -/
def noWrites : List ℕ := [oSB, oSH, oSW, oBEQ, oBNE, oBLT, oBGE, oBLTU, oBGEU]
/-- the operations without a record of a value -/
def noValues : List ℕ := noWrites ++ [oJAL, oJALR]

/-- the address of a load, store or JALR -/
def eaOf (E : Env) (s : State) : ℕ := (s.get (rs1Of (E.rom s.pc)) + immOf (E.rom s.pc)).toNat
/-- the return address of a jump -/
def linkOf (s : State) : ℕ := 262144 + 4 * (s.anchor + s.n + 1)

/-- the kinds of a record -/
inductive Rec (E : Env) (s : State) : Step → Prop
  /-- the counter is full: the target of the last jump is said anew -/
  | refresh (h : s.n = 63) : Rec E s ⟨[⟨fR, s.pc⟩], some (s.jump s.pc)⟩
  /-- a value for a register -/
  | value (v : Word) (h : s.n ≠ 63) (hw : opOf (E.rom s.pc) ∉ noValues) (hr : rdOf (E.rom s.pc) ≠ 0) :
      Rec E s ⟨valRec v, some (s.set (rdOf (E.rom s.pc)) v).next⟩
  /-- nothing changes but the program counter -/
  | silent (h : s.n ≠ 63) : Rec E s ⟨[⟨fNT, 0⟩], some s.next⟩
  /-- a taken branch -/
  | goto (w : ℕ) (h : w < 65536) (hb : opOf (E.rom s.pc) ∈ noWrites) : Rec E s ⟨[⟨fJ, w⟩], some (s.jump w)⟩
  /-- a jump with a return address -/
  | call (w : ℕ) (h : w < 65536) (hb : opOf (E.rom s.pc) = oJAL ∨ opOf (E.rom s.pc) = oJALR) :
      Rec E s ⟨[⟨fJ, w⟩], some ((s.set (rdOf (E.rom s.pc)) (BitVec.ofNat 32 (linkOf s))).jump w)⟩
  /-- a word is stored -/
  | word (h : s.n ≠ 63) (ho : opOf (E.rom s.pc) = oSW) (he : eaOf E s < 32768) :
      Rec E s ⟨[⟨if eaOf E s / 64 % 2 = 0 then fST0 else fST1, 0⟩],
        some ({ s with ram := fun i => if i = eaOf E s / 4 then s.get (rdOf (E.rom s.pc)) else s.ram i } : State).next⟩
  /-- a byte or halfword is stored: the new word `m` is written -/
  | part (m : Word) (h : s.n ≠ 63) (ho : opOf (E.rom s.pc) = oSB ∨ opOf (E.rom s.pc) = oSH) (he : eaOf E s < 32768) :
      Rec E s ⟨[⟨fV, m.toNat % 32768⟩, ⟨fV, m.toNat / 32768 % 32768⟩, ⟨fV, m.toNat / 1073741824⟩, ⟨if eaOf E s / 64 % 2 = 0 then fSS0 else fSS1, 0⟩],
        some ({ s with ram := fun i => if i = eaOf E s / 4 then m else s.ram i } : State).next⟩
  /-- a fault: the run ends -/
  | fault (c : ℕ) (h : c < 8) : Rec E s ⟨faultRec c s.pc, none⟩
  /-- the environment call that ends the run: the end mark alone -/
  | halt (h : s.n ≠ 63) (ho : opOf (E.rom s.pc) = oECALL) : Rec E s ⟨[⟨fHALT, 0⟩], none⟩

theorem byte_lt (w : Word) (k : ℕ) : byte w k < 256 := Nat.mod_lt _ (by norm_num)
theorem rdOf_lt (w : Word) : rdOf w < 32 := by have := byte_lt w 1; unfold rdOf; omega
theorem rs1Of_lt (w : Word) : rs1Of w < 32 := by have := byte_lt w 2; unfold rs1Of; omega
theorem rs2Of_lt (w : Word) : rs2Of w < 32 := by have := byte_lt w 3; unfold rs2Of; omega
theorem jtgtOf_lt (w : Word) : jtgtOf w < 65536 := by have := rs1Of_lt w; have := rs2Of_lt w; unfold jtgtOf; omega

theorem alu_none {op : ℕ} (h : op ∈ noValues) (a b c : Word) : alu op a b c = none := by
  simp only [noValues, noWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem load_none {op : ℕ} (h : op ∈ noValues) : loadSize op = none := by
  simp only [noValues, noWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
theorem cond_some {op : ℕ} {a b : Word} {t : Bool} (h : cond op a b = some t) : op ∈ noWrites := by
  unfold cond at h
  simp only [noWrites, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> simp_all
theorem store_some {op k : ℕ} (h : storeSize op = some k) : (op = oSW ∧ k = 4) ∨ ((op = oSB ∨ op = oSH) ∧ k ≠ 4) := by
  unfold storeSize at h
  split_ifs at h with h1 h2 h3 <;> simp_all <;> omega

/-- a word replaced as a whole -/
theorem putLane_four (w d : Word) : putLane w 0 4 d = d := by
  unfold putLane
  have h1 := w.isLt
  have h2 := d.isLt
  have e : w.toNat % 256 ^ 0 + 256 ^ 0 * (d.toNat % 256 ^ 4) + 256 ^ (0 + 4) * (w.toNat / 256 ^ (0 + 4)) = d.toNat := by
    norm_num; omega
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- finishing with a value -/
theorem finish_rec (E : Env) (s : State) (v : Word) (h : s.n ≠ 63) (hw : opOf (E.rom s.pc) ∉ noValues) : Rec E s (finish s (rdOf (E.rom s.pc)) v) := by
  unfold finish
  by_cases hr : rdOf (E.rom s.pc) = 0
  · rw [ite_eq_left hr]; exact .silent h
  · rw [ite_eq_right hr]; exact .value v h hw hr

/-- every record of a step is one of these kinds -/
theorem step_rec {E : Env} {s : State} {r : Step} (hr : step E s = some r) : Rec E s r := by
  unfold step at hr
  by_cases h : s.n = 63
  · rw [ite_eq_left h] at hr
    simp only [Option.some.injEq] at hr
    subst hr; exact .refresh h
  rw [ite_eq_right h] at hr
  dsimp only at hr
  split at hr
  · rename_i v hv
    simp only [Option.some.injEq] at hr
    subst hr
    exact finish_rec E s v h fun hw => by rw [alu_none hw] at hv; simp at hv
  split at hr
  · rename_i t ht
    simp only [Option.some.injEq] at hr
    subst hr
    have hw := cond_some ht
    split
    · split
      · exact .fault 6 (by norm_num)
      · exact .goto _ (Nat.mod_lt _ (by norm_num)) hw
    · exact .silent h
  split at hr
  · rename_i k signed hk
    have hw : opOf (E.rom s.pc) ∉ noValues := fun hw => by rw [load_none hw] at hk; simp at hk
    simp only [Option.some.injEq] at hr
    subst hr
    split
    · exact .fault 2 (by norm_num)
    · split
      · exact .fault 4 (by norm_num)
      · exact finish_rec E s _ h hw
  split at hr
  · rename_i k hk
    simp only [Option.some.injEq] at hr
    subst hr
    split
    · exact .fault 3 (by norm_num)
    · rename_i hk0
      split
      · exact .fault 5 (by norm_num)
      · rename_i he
        rcases store_some hk with ⟨ho, rfl⟩ | ⟨ho, hk4⟩
        · rw [ite_eq_left rfl]
          have h0 : (s.get (rs1Of (E.rom s.pc)) + immOf (E.rom s.pc)).toNat % 4 = 0 := by simpa using hk0
          rw [h0, putLane_four]
          exact .word h ho (by unfold eaOf; omega)
        · rw [ite_eq_right hk4]
          exact .part _ h ho (by unfold eaOf; omega)
  have nw : ∀ {o : ℕ}, o ∉ noValues → opOf (E.rom s.pc) = o → opOf (E.rom s.pc) ∉ noValues := fun h1 h2 => by rw [h2]; exact h1
  by_cases h1 : opOf (E.rom s.pc) = oLUI
  · rw [ite_eq_left h1] at hr
    simp only [Option.some.injEq] at hr; subst hr; exact finish_rec E s _ h (nw (by decide) h1)
  rw [ite_eq_right h1] at hr
  by_cases h2 : opOf (E.rom s.pc) = oAUIPC
  · rw [ite_eq_left h2] at hr
    simp only [Option.some.injEq] at hr; subst hr; exact finish_rec E s _ h (nw (by decide) h2)
  rw [ite_eq_right h2] at hr
  by_cases h3 : opOf (E.rom s.pc) = oJAL
  · rw [ite_eq_left h3] at hr
    simp only [Option.some.injEq] at hr; subst hr
    split
    · exact .fault 6 (by norm_num)
    · exact .call _ (jtgtOf_lt _) (Or.inl h3)
  rw [ite_eq_right h3] at hr
  by_cases h4 : opOf (E.rom s.pc) = oJALR
  · rw [ite_eq_left h4] at hr
    simp only [Option.some.injEq] at hr; subst hr
    split
    · rename_i he; exact .call _ (by omega) (Or.inr h4)
    · exact .fault 6 (by norm_num)
  rw [ite_eq_right h4] at hr
  by_cases h5 : opOf (E.rom s.pc) = oFENCE
  · rw [ite_eq_left h5] at hr
    simp only [Option.some.injEq] at hr; subst hr; exact .silent h
  rw [ite_eq_right h5] at hr
  by_cases h6 : opOf (E.rom s.pc) = 0
  · rw [ite_eq_left h6] at hr
    simp only [Option.some.injEq] at hr; subst hr; exact .fault 0 (by norm_num)
  rw [ite_eq_right h6] at hr
  by_cases h7 : opOf (E.rom s.pc) = 40
  · rw [ite_eq_left h7] at hr
    simp only [Option.some.injEq] at hr; subst hr; exact .fault 1 (by norm_num)
  rw [ite_eq_right h7] at hr
  by_cases h8 : opOf (E.rom s.pc) = oECALL
  · rw [ite_eq_left h8] at hr
    unfold call at hr
    by_cases a1 : s.get (rs1Of (E.rom s.pc)) = 93
    · rw [ite_eq_left a1] at hr
      simp only [Option.some.injEq] at hr; subst hr; exact .halt h h8
    rw [ite_eq_right a1] at hr
    by_cases a2 : s.get (rs1Of (E.rom s.pc)) = 1
    · rw [ite_eq_left a2] at hr; simp at hr
    · rw [ite_eq_right a2] at hr
      simp only [Option.some.injEq] at hr; subst hr; exact .fault 7 (by norm_num)
  rw [ite_eq_right h8] at hr
  simp at hr

/-- every token of a step exists -/
theorem step_known {E : Env} {s : State} {r : Step} (hr : step E s = some r) : ∀ t ∈ r.toks, Known t := by
  have one : ∀ {t0 : Tok}, Known t0 → ∀ t ∈ [t0], Known t := fun h t ht => by rw [List.mem_singleton.mp ht]; exact h
  have R := step_rec hr
  cases R with
  | refresh h => exact one (known_of (by decide) rfl (Nat.mod_lt _ (by norm_num)))
  | value v h hw hr => exact valRec_known v
  | silent h => exact one (by decide)
  | goto w h hb => exact one (known_of (by decide) rfl h)
  | call w h hb => exact one (known_of (by decide) rfl h)
  | word h ho he => exact one (by split_ifs <;> decide)
  | part m h ho he =>
    have hm := m.isLt
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact known_of (by decide) rfl (Nat.mod_lt _ (by norm_num))
    · exact known_of (by decide) rfl (Nat.mod_lt _ (by norm_num))
    · exact known_of (k := 32768) (by decide) rfl (by omega)
    · split_ifs <;> decide
  | fault c h => exact faultRec_known h s.pc
  | halt h ho => exact one (by decide)

/-! ### a record of a value spells the value -/

theorem ext_bits {k : ℕ} (hk : 0 < k) {v : Word} (h : (v.setWidth k).signExtend 32 = v) (i : ℕ) (hi : i < 32) :
    v.toNat.testBit i = v.toNat.testBit (min i (k - 1)) := by
  have e : ((v.setWidth k).signExtend 32).getLsbD i = v.getLsbD i := congrArg (fun x => x.getLsbD i) h
  rw [BitVec.getLsbD_signExtend] at e
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, ← e]
  by_cases hik : i < k
  · simp [hi, hik, show min i (k - 1) = i by omega]
  · simp [hi, hik, show min i (k - 1) = k - 1 by omega, BitVec.msb_eq_getLsbD_last, hk]

/-- the record of a value, as its tokens from the last one back -/
theorem valRec_cases (v : Word) :
    (∃ t0 : Tok, valRec v = [t0] ∧ t0.fam = fF0 ∧ ∀ t2 t1 i, i < 32 → spelled t2 t1 t0 i = v.toNat.testBit i) ∨
    (∃ t1 t0 : Tok, valRec v = [t1, t0] ∧ t1.fam = fV ∧ t0.fam = fF1 ∧ ∀ t2 i, i < 32 → spelled t2 t1 t0 i = v.toNat.testBit i) ∨
    (∃ t2 t1 t0 : Tok, valRec v = [t2, t1, t0] ∧ t2.fam = fV ∧ t1.fam = fV ∧ t0.fam = fF2 ∧ ∀ i, i < 32 → spelled t2 t1 t0 i = v.toNat.testBit i) := by
  have m15 : ∀ x i : ℕ, (x % 32768).testBit i = (decide (i < 15) && x.testBit i) := fun x i => by
    rw [show (32768 : ℕ) = 2 ^ 15 from rfl, Nat.testBit_mod_two_pow]
  have d15 : ∀ x i : ℕ, (x / 32768).testBit i = x.testBit (15 + i) := fun x i => by
    rw [show (32768 : ℕ) = 2 ^ 15 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
  have d30 : ∀ x i : ℕ, (x / 1073741824).testBit i = x.testBit (30 + i) := fun x i => by
    rw [show (1073741824 : ℕ) = 2 ^ 30 from rfl, Nat.testBit_div_two_pow, Nat.add_comm]
  unfold valRec
  by_cases a : (v.setWidth 15).signExtend 32 = v
  · left
    refine ⟨⟨fF0, v.toNat % 32768⟩, by rw [ite_eq_left a], rfl, fun t2 t1 i hi => ?_⟩
    unfold spelled
    rw [ite_eq_left (show fF0 = 1 from rfl), ext_bits (by norm_num) a i hi, m15]
    simp [show min i 14 < 15 by omega]
  · by_cases b : (v.setWidth 30).signExtend 32 = v
    · right; left
      refine ⟨⟨fV, v.toNat % 32768⟩, ⟨fF1, v.toNat / 32768 % 32768⟩, by rw [ite_eq_right a, ite_eq_left b], rfl, rfl, fun t2 i hi => ?_⟩
      unfold spelled
      rw [ite_eq_right (show ¬fF1 = 1 by decide), ite_eq_left (show fF1 = 2 from rfl)]
      by_cases h : i < 15
      · rw [ite_eq_left h, m15]; simp [h]
      · rw [ite_eq_right h, m15, d15, ext_bits (by norm_num) b i hi]
        simp [show min (i - 15) 14 < 15 by omega, show 15 + min (i - 15) 14 = min i (30 - 1) by omega]
    · right; right
      refine ⟨⟨fV, v.toNat % 32768⟩, ⟨fV, v.toNat / 32768 % 32768⟩, ⟨fF2, v.toNat / 1073741824⟩, by rw [ite_eq_right a, ite_eq_right b], rfl, rfl, rfl, fun i hi => ?_⟩
      unfold spelled
      rw [ite_eq_right (show ¬fF2 = 1 by decide), ite_eq_right (show ¬fF2 = 2 by decide)]
      by_cases h : i < 15
      · rw [ite_eq_left h, m15]; simp [h]
      · rw [ite_eq_right h]
        by_cases h' : i < 30
        · rw [ite_eq_left h', m15, d15, show 15 + (i - 15) = i by omega]; simp [show i - 15 < 15 by omega]
        · rw [ite_eq_right h', d30, show 30 + (i - 30) = i by omega]

end Chip.M
