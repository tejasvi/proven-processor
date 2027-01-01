/-
Chip.SameMem: loads and stores of 1, 2 and 4 bytes.  The machine reads and writes whole words and cuts out the bytes; the plain specification reads and writes bytes.
-/
import Chip.SameImm

namespace Chip

open M (Word)
open Step32 (Inst Decoded Alu Cond Width)

/-! ### words and bytes -/

theorem append_nat {n m : ℕ} (x : BitVec n) (y : BitVec m) : (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem load32_nat (σ : Step32.State) (a : Word) :
    (σ.load32 a).toNat = 16777216 * (σ.mem (a + 3)).toNat + 65536 * (σ.mem (a + 2)).toNat + 256 * (σ.mem (a + 1)).toNat + (σ.mem a).toNat := by
  unfold Step32.State.load32
  rw [append_nat, append_nat, append_nat]
  omega

theorem load16_nat (σ : Step32.State) (a : Word) : (σ.load16 a).toNat = 256 * (σ.mem (a + 1)).toNat + (σ.mem a).toNat := by
  unfold Step32.State.load16
  rw [append_nat]; omega

/-- the address of the word that holds byte `e` -/
def wordAddr (e : Word) : Word := BitVec.ofNat 32 (4 * (e.toNat / 4))

theorem wordAddr_add (e : Word) : e = wordAddr e + BitVec.ofNat 32 (e.toNat % 4) := by
  have h := e.isLt
  apply BitVec.eq_of_toNat_eq
  unfold wordAddr
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- the bytes of a word that is loaded -/
theorem mem_byte (σ : Step32.State) (b : Word) {l : ℕ} (hl : l < 4) : (σ.mem (b + BitVec.ofNat 32 l)).toNat = (σ.load32 b).toNat / 256 ^ l % 256 := by
  have b0 := (σ.mem b).isLt
  have b1 := (σ.mem (b + 1)).isLt
  have b2 := (σ.mem (b + 2)).isLt
  have b3 := (σ.mem (b + 3)).isLt
  rw [load32_nat]
  interval_cases l
  · rw [show b + BitVec.ofNat 32 0 = b by simp]; omega
  · show (σ.mem (b + 1)).toNat = _; omega
  · show (σ.mem (b + 2)).toNat = _; omega
  · show (σ.mem (b + 3)).toNat = _; omega

/-- whether a load extends the sign; a load of a whole word has nothing to extend -/
def signOf (w : Width) (u : Bool) : Bool := match w with | .word => false | _ => !u

/-- the value that a load of the specification brings, from the word that holds the bytes -/
theorem load_lane (σ : Step32.State) (e : Word) (w : Width) (u : Bool) (h : e.toNat % w.bytes = 0) :
    σ.load w u e = M.lane (σ.load32 (wordAddr e)) (e.toNat % 4) w.bytes (signOf w u) := by
  have l4 : e.toNat % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have he := wordAddr_add e
  have m0 : (σ.mem e).toNat = (σ.load32 (wordAddr e)).toNat / 256 ^ (e.toNat % 4) % 256 := by rw [← mem_byte σ (wordAddr e) l4, ← he]
  cases w with
  | byte =>
    have k : σ.load8 e = BitVec.ofNat (8 * 1) ((σ.load32 (wordAddr e)).toNat / 256 ^ (e.toNat % 4)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; exact m0
    unfold M.lane
    cases u
    · show (σ.load8 e).signExtend 32 = _; rw [k]; rfl
    · show (σ.load8 e).setWidth 32 = _; rw [k]; rfl
  | half =>
    have h2 : e.toNat % 2 = 0 := h
    have hl : e.toNat % 4 = 0 ∨ e.toNat % 4 = 2 := by omega
    have e1 : e + 1 = wordAddr e + BitVec.ofNat 32 (e.toNat % 4 + 1) := by
      conv_lhs => rw [he]
      rw [BitVec.add_assoc]; congr 1
      rcases hl with hl | hl <;> rw [hl] <;> rfl
    have m1 : (σ.mem (e + 1)).toNat = (σ.load32 (wordAddr e)).toNat / 256 ^ (e.toNat % 4 + 1) % 256 := by rw [← mem_byte σ (wordAddr e) (by omega), ← e1]
    have k : σ.load16 e = BitVec.ofNat (8 * 2) ((σ.load32 (wordAddr e)).toNat / 256 ^ (e.toNat % 4)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, load16_nat, m0, m1]
      generalize (σ.load32 (wordAddr e)).toNat = x
      rcases hl with hl | hl <;> rw [hl] <;> norm_num <;> omega
    unfold M.lane
    cases u
    · show (σ.load16 e).signExtend 32 = _; rw [k]; rfl
    · show (σ.load16 e).setWidth 32 = _; rw [k]; rfl
  | word =>
    have h4 : e.toNat % 4 = 0 := h
    have e0 : wordAddr e = e := by
      apply BitVec.eq_of_toNat_eq
      have := e.isLt
      unfold wordAddr; rw [BitVec.toNat_ofNat]; omega
    unfold M.lane
    show σ.load32 e = _
    rw [h4, e0]
    show _ = BitVec.setWidth 32 (BitVec.ofNat (8 * 4) ((σ.load32 e).toNat / 256 ^ 0))
    simp

/-- a store of the specification, seen in the words: the word that holds the bytes gets them, every other word stays -/
theorem store_word (σ : Step32.State) (e v : Word) (w : Width) (h : e.toNat % w.bytes = 0) (hr : e.toNat < 32768) {i : ℕ} (hi : i < 1073741824) :
    (σ.store w e v).load32 (BitVec.ofNat 32 (4 * i)) =
      if i = e.toNat / 4 then M.putLane (σ.load32 (BitVec.ofNat 32 (4 * i))) (e.toNat % 4) w.bytes v else σ.load32 (BitVec.ofNat 32 (4 * i)) := by
  have x0 : ∀ j, j < 4 → (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 j).toNat = 4 * i + j := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have y0 : ∀ j, j < 4 → (e + BitVec.ofNat 32 j).toNat = e.toNat + j := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eq : ∀ j k, j < 4 → k < 4 → (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 j = e + BitVec.ofNat 32 k ↔ 4 * i + j = e.toNat + k) := fun j k hj hk =>
    ⟨fun h => by rw [← x0 j hj, ← y0 k hk, h], fun h => BitVec.eq_of_toNat_eq (by rw [x0 j hj, y0 k hk, h])⟩
  have z : ∀ a : Word, a + BitVec.ofNat 32 0 = a := fun a => by simp
  -- the bytes that are written
  have mem : ∀ j, j < 4 → ((σ.store w e v).mem (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 j)).toNat =
      if 4 * i + j = e.toNat then v.toNat % 256
      else if 4 * i + j = e.toNat + 1 ∧ w ≠ .byte then v.toNat / 256 % 256
      else if 4 * i + j = e.toNat + 2 ∧ w = .word then v.toNat / 65536 % 256
      else if 4 * i + j = e.toNat + 3 ∧ w = .word then v.toNat / 16777216 % 256
      else (σ.load32 (BitVec.ofNat 32 (4 * i))).toNat / 256 ^ j % 256 := fun j hj => by
    have q0 := eq j 0 hj (by norm_num)
    rw [z] at q0
    have q1 : _ = e + 1 ↔ _ := eq j 1 hj (by norm_num)
    have q2 : _ = e + 2 ↔ _ := eq j 2 hj (by norm_num)
    have q3 : _ = e + 3 ↔ _ := eq j 3 hj (by norm_num)
    unfold Step32.State.store
    simp only [q0, q1, q2, q3, Nat.add_zero]
    split_ifs
    · rw [BitVec.extractLsb'_toNat]; simp
    · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    · exact mem_byte σ _ hj
  apply BitVec.eq_of_toNat_eq
  have m0 := mem 0 (by norm_num)
  have m1 : ((σ.store w e v).mem (BitVec.ofNat 32 (4 * i) + 1)).toNat = _ := mem 1 (by norm_num)
  have m2 : ((σ.store w e v).mem (BitVec.ofNat 32 (4 * i) + 2)).toNat = _ := mem 2 (by norm_num)
  have m3 : ((σ.store w e v).mem (BitVec.ofNat 32 (4 * i) + 3)).toNat = _ := mem 3 (by norm_num)
  rw [z] at m0
  rw [load32_nat, m0, m1, m2, m3]
  have hx := (σ.load32 (BitVec.ofNat 32 (4 * i))).isLt
  generalize σ.load32 (BitVec.ofNat 32 (4 * i)) = x at hx ⊢
  have hv := v.isLt
  clear m0 m1 m2 m3 mem
  have d0 : x.toNat / 256 = 256 * (x.toNat / 65536) + x.toNat / 256 % 256 := by omega
  have d1 : x.toNat / 65536 = 256 * (x.toNat / 16777216) + x.toNat / 65536 % 256 := by omega
  have d3 : x.toNat / 16777216 < 256 := by omega
  have l4 : e.toNat % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases hq : i = e.toNat / 4
  · rw [ite_eq_left hq]
    unfold M.putLane
    rw [BitVec.toNat_ofNat]
    generalize hl : e.toNat % 4 = l at l4 ⊢
    have hE : e.toNat = 4 * i + l := by omega
    cases w with
    | byte => interval_cases l <;> simp [hE, Nat.add_assoc, Step32.Width.bytes] <;> omega
    | half =>
      have h2 : e.toNat % 2 = 0 := h
      have : l = 0 ∨ l = 2 := by omega
      rcases this with rfl | rfl <;> simp [hE, Nat.add_assoc, Step32.Width.bytes] <;> omega
    | word =>
      have h4 : e.toNat % 4 = 0 := h
      have : l = 0 := by omega
      subst this
      simp [hE, Nat.add_assoc, Step32.Width.bytes]; omega
  · rw [ite_eq_right hq]
    have c0 : ∀ j, j < 4 → ¬(4 * i + j = e.toNat) := fun j hj => by omega
    have c1 : ∀ j, j < 4 → ¬(4 * i + j = e.toNat + 1 ∧ w ≠ .byte) := by
      rintro j hj ⟨h1, h2⟩
      cases w with
      | byte => exact h2 rfl
      | half => have h2 : e.toNat % 2 = 0 := h; omega
      | word => have h4 : e.toNat % 4 = 0 := h; omega
    have c2 : ∀ j, j < 4 → ¬(4 * i + j = e.toNat + 2 ∧ w = .word) := by
      rintro j hj ⟨h1, rfl⟩
      have h4 : e.toNat % 4 = 0 := h; omega
    have c3 : ∀ j, j < 4 → ¬(4 * i + j = e.toNat + 3 ∧ w = .word) := by
      rintro j hj ⟨h1, rfl⟩
      have h4 : e.toNat % 4 = 0 := h; omega
    rw [ite_eq_right (c0 3 (by norm_num)), ite_eq_right (c1 3 (by norm_num)), ite_eq_right (c2 3 (by norm_num)), ite_eq_right (c3 3 (by norm_num)),
      ite_eq_right (c0 2 (by norm_num)), ite_eq_right (c1 2 (by norm_num)), ite_eq_right (c2 2 (by norm_num)), ite_eq_right (c3 2 (by norm_num)),
      ite_eq_right (c0 1 (by norm_num)), ite_eq_right (c1 1 (by norm_num)), ite_eq_right (c2 1 (by norm_num)), ite_eq_right (c3 1 (by norm_num)),
      ite_eq_right (c0 0 (by norm_num)), ite_eq_right (c1 0 (by norm_num)), ite_eq_right (c2 0 (by norm_num)), ite_eq_right (c3 0 (by norm_num))]
    norm_num
    omega

/-! ### the two instructions -/

theorem load_size (w : Width) (u : Bool) : M.loadSize (loadNum w u) = some (w.bytes, signOf w u) := by cases w <;> cases u <;> rfl
theorem store_size (w : Width) : M.storeSize (storeNum w) = some w.bytes := by cases w <;> rfl

section
variable {E : M.Env} {s : M.State} (hn : s.n ≠ 63)
include hn

/-- what the machine does at a load -/
theorem step_load {w : Width} {u : Bool} {rd a b sp : ℕ} (F : Fields (E.rom s.pc) (loadNum w u) rd a b sp) {e : Word} (he : s.get a + M.immOf (E.rom s.pc) = e) :
    M.stepM E s = some (if e.toNat % w.bytes ≠ 0 then M.stop s 2 else match M.readWord E s e.toNat with
      | none => M.stop s 4
      | some m => M.finish s rd (M.lane m (e.toNat % 4) w.bytes (signOf w u))) := by
  have n0 : ∀ x y z, M.mulAlu (loadNum w u) x y = none ∧ M.divAlu (loadNum w u) x y = none ∧ M.alu (loadNum w u) x y z = none ∧
      M.cond (loadNum w u) x y = none := fun x y z => by
    cases w <;> cases u <;> exact ⟨rfl, rfl, rfl, rfl⟩
  unfold M.stepM
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, (n0 _ _ 0).1, (n0 _ _ 0).2.1]
  show M.step E s = _
  unfold M.step
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, F.rd, (n0 _ _ _).2.2.1, (n0 _ _ 0).2.2.2, load_size, he]
  rfl

/-- what the machine does at a store -/
theorem step_store {w : Width} {rd a b sp : ℕ} (F : Fields (E.rom s.pc) (storeNum w) rd a b sp) {e : Word} (he : s.get a + M.immOf (E.rom s.pc) = e) :
    (e.toNat % w.bytes ≠ 0 → M.stepM E s = some (M.stop s 3)) ∧ (e.toNat % w.bytes = 0 → 32768 ≤ e.toNat → M.stepM E s = some (M.stop s 5)) ∧
    (e.toNat % w.bytes = 0 → e.toNat < 32768 → ∃ r, M.stepM E s = some r ∧
      r.next = some (M.State.next { s with ram := fun i => if i = e.toNat / 4 then M.putLane (s.ram (e.toNat / 4)) (e.toNat % 4) w.bytes (s.get rd) else s.ram i })) := by
  have n0 : ∀ x y z, M.mulAlu (storeNum w) x y = none ∧ M.divAlu (storeNum w) x y = none ∧ M.alu (storeNum w) x y z = none ∧
      M.cond (storeNum w) x y = none ∧ M.loadSize (storeNum w) = none := fun x y z => by
    cases w <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h : M.stepM E s = some (if e.toNat % w.bytes ≠ 0 then M.stop s 3 else if 32768 ≤ e.toNat then M.stop s 5 else
      let m := M.putLane (s.ram (e.toNat / 4)) (e.toNat % 4) w.bytes (s.get rd)
      let s' : M.State := { s with ram := fun i => if i = e.toNat / 4 then m else s.ram i }
      if w.bytes = 4 then ⟨[⟨if e.toNat / 64 % 2 = 0 then M.fST0 else M.fST1, 0⟩], some s'.next⟩
      else ⟨[⟨M.fV, m.toNat % 32768⟩, ⟨M.fV, m.toNat / 32768 % 32768⟩, ⟨M.fV, m.toNat / 1073741824⟩, ⟨if e.toNat / 64 % 2 = 0 then M.fSS0 else M.fSS1, 0⟩],
        some s'.next⟩) := by
    unfold M.stepM
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rs1, F.rs2, (n0 _ _ 0).1, (n0 _ _ 0).2.1]
    show M.step E s = _
    unfold M.step
    rw [ite_eq_right hn]
    dsimp only
    rw [F.op, F.rs1, F.rs2, F.rd, (n0 _ _ _).2.2.1, (n0 _ _ 0).2.2.2.1, (n0 0 0 0).2.2.2.2, store_size, he]
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h, ite_eq_left h1]
  · rw [h, ite_eq_right (not_not.mpr h1), ite_eq_left h2]
  · rw [ite_eq_right (not_not.mpr h1), ite_eq_right (not_le.mpr h2)] at h
    refine ⟨_, h, ?_⟩
    split_ifs <;> rfl

end

section
variable {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hn : s.n ≠ 63) (hc : s.anchor + s.n < 65536)
include R

omit hn hc in
/-- the word that a load reads -/
theorem Same.read {e : Word} (h : (Step32.isRam e || Step32.isRodata e || Step32.isText e) = true) : M.readWord E s e.toNat = some (σ.load32 (wordAddr e)) := by
  unfold Step32.isRam Step32.isRodata Step32.isText at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold M.readWord wordAddr
  rcases h with (h | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · rw [ite_eq_left (by omega), R.ram _ (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ← R.drom _ (by omega)]
    congr 3; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ← R.text _ (by omega)]
    congr 3; omega

include hn hc

/-- A load.  Inside the data memory, the read-only data and the text buffer, at a multiple of its width, the machine makes the step of the specification.  Else it stops: cause 2 for the
alignment, cause 4 for the address. -/
theorem Same.load {w : Width} {u : Bool} {rd a : Step32.Reg} {imm : BitVec 12} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.load w u rd a imm)) {e : Word}
    (he : σ.x a + imm.signExtend 32 = e) :
    M.opOf (E.rom s.pc) = loadNum w u ∧ (Step32.aligned w e = false → M.stepM E s = some (M.stop s 2)) ∧
    (Step32.aligned w e = true → (Step32.isRam e || Step32.isRodata e || Step32.isText e) = true →
      ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.setX rd (σ.load w u e)).advance) ∧
    (Step32.aligned w e = true → (Step32.isRam e || Step32.isRodata e || Step32.isText e) = false → M.stepM E s = some (M.stop s 4)) := by
  have w0 := R.word hc hw (inst_not_own hw)
  have n : loadNum w u < 128 := by cases w <;> cases u <;> decide
  have F := pack_fields n rd.isLt a.isLt (imm_parts imm).1 (imm_parts imm).2
  have w' : E.rom s.pc = pack (loadNum w u) rd.toNat a.toNat (imm.toNat % 32) (imm.toNat / 32) := w0
  rw [← w'] at F
  have h := step_load hn F (e := e) (by rw [imm_of imm F, ← he, R.reg a])
  unfold Step32.aligned
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨F.op, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h, ite_eq_left h1]
  · rw [ite_eq_right (not_not.mpr h1), R.read h2] at h
    refine ⟨_, _, h, finish_next _ _ _, ?_⟩
    rw [← load_lane σ e w u h1]
    exact R.put rd _
  · unfold Step32.isRam Step32.isRodata Step32.isText at h2
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
    have : M.readWord E s e.toNat = none := by
      unfold M.readWord
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_right (not_not.mpr h1), this] at h
    exact h

/-- A store.  Inside the data memory, at a multiple of its width, the machine makes the step of the specification.  Else it stops: cause 3 for the alignment,
cause 5 for the address. -/
theorem Same.store {w : Width} {a b : Step32.Reg} {imm : BitVec 12} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.store w a b imm)) {e : Word}
    (he : σ.x a + imm.signExtend 32 = e) :
    M.opOf (E.rom s.pc) = storeNum w ∧ (Step32.aligned w e = false → M.stepM E s = some (M.stop s 3)) ∧
    (Step32.aligned w e = true → Step32.isRam e = true → ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ Same E s' (σ.store w e (σ.x b)).advance) ∧
    (Step32.aligned w e = true → Step32.isRam e = false → M.stepM E s = some (M.stop s 5)) := by
  have w0 := R.word hc hw (inst_not_own hw)
  have n : storeNum w < 128 := by cases w <;> decide
  have F := pack_fields n b.isLt a.isLt (imm_parts imm).1 (imm_parts imm).2
  have w' : E.rom s.pc = pack (storeNum w) b.toNat a.toNat (imm.toNat % 32) (imm.toNat / 32) := w0
  rw [← w'] at F
  obtain ⟨h1, h2, h3⟩ := step_store hn F (e := e) (by rw [imm_of imm F, ← he, R.reg a])
  unfold Step32.aligned Step32.isRam
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨F.op, h1, fun al hr => ?_, fun al hr => h2 al (by omega)⟩
  obtain ⟨r, k1, k2⟩ := h3 al hr
  refine ⟨r, _, k1, k2, ?_⟩
  rw [← R.reg b]
  have W : ∀ i, i < 1073741824 → (σ.store w e (σ.x b)).load32 (BitVec.ofNat 32 (4 * i)) = _ := fun i hi => store_word σ e (σ.x b) w al hr hi
  refine ⟨R.reg, by show σ.pc + 4 = codeAddr (s.anchor + (s.n + 1)); rw [R.pc, codeAddr_succ]; rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · show (σ.store w e (σ.x b)).load32 (BitVec.ofNat 32 (4 * i)) = if i = e.toNat / 4 then _ else _
    rw [W i (by omega), R.ram i hi]
    by_cases hq : i = e.toNat / 4
    · rw [ite_eq_left hq, ite_eq_left hq, hq]
    · rw [ite_eq_right hq, ite_eq_right hq]
  · show (σ.store w e (σ.x b)).load32 (BitVec.ofNat 32 (131072 + 4 * i)) = _
    rw [show 131072 + 4 * i = 4 * (32768 + i) by omega, W _ (by omega), ite_eq_right (by omega), show 4 * (32768 + i) = 131072 + 4 * i by omega]
    exact R.drom i hi
  · show (σ.store w e (σ.x b)).load32 (BitVec.ofNat 32 (32768 + 4 * i)) = _
    rw [show 32768 + 4 * i = 4 * (8192 + i) by omega, W _ (by omega), ite_eq_right (by omega), show 4 * (8192 + i) = 32768 + 4 * i by omega]
    exact R.text i hi
  · have c : (σ.store w e (σ.x b)).load32 (codeAddr i) = σ.load32 (codeAddr i) := by
      unfold codeAddr
      rw [show 262144 + 4 * i = 4 * (65536 + i) by omega, W _ (by omega), ite_eq_right (by omega)]
    show ¬Own ((σ.store w e (σ.x b)).load32 (codeAddr i)) → E.rom i = romWord (codeAddr i) (Step32.decode ((σ.store w e (σ.x b)).load32 (codeAddr i)))
    rw [c]; exact R.rom i hi

end

end Chip
