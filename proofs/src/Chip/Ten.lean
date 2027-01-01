/-
Chip.Ten: ten register instructions, for all pairs of 32-bit values, from the stored weights.

A run starts with the residual stream in front of the feed-forward part of the fifth layer (part 10) and ends behind that of the tenth
layer (part 20).  The stream holds the two operands in the columns of the register read ports and the mark of one operation in the columns
of the decoder; every other number that later parts read is 0 or 1.  The memory reads of the attention parts in between are arbitrary: any
bits from the two memories of bits, any bytes from the read-only memory.  Then the result columns hold the 32 bits of the result that the
RISC-V specification gives.
-/
import Chip.Check.L10
import Chip.Check.L12
import Chip.Check.L14
import Chip.Check.L16
import Chip.Check.L18
import Chip.Check.L20
import Chip.Check.Trans
import Chip.Choice
import Chip.Compare
import Chip.Targets
import Chip.Logic
import Chip.Shift
import Chip.Loads

open scoped BigOperators

namespace Chip

/-- the values that stand in the stream before part 10 and are read by a later feed-forward part up to part 20 -/
def early (v : ℕ) : Bool :=
  Nat.beq v 1 || (Nat.ble 120 v && Nat.ble v 131) || (Nat.ble 368 v && Nat.ble v 433) || (Nat.ble 521 v && Nat.ble v 536) ||
    (Nat.ble 566 v && Nat.ble v 649) || (Nat.ble 761 v && Nat.ble v 895)

/-- the stream before part 10 holds the operands `a` and `b` and the mark of operation `u`; every other number that is read later is 0 or 1 -/
structure Start (x : Col) (u : ℕ) (a b : BitVec 32) : Prop where
  regA : ∀ i, i < 32 → x (T0.slot (761 + i)) = B (a.getLsbD i = true)
  regB : ∀ i, i < 32 → x (T0.slot (793 + i)) = B (b.getLsbD i = true)
  mark : ∀ v, v < 59 → x (T0.slot (566 + v)) = B (v = u)
  rest : ∀ v, early v = true → x (T0.slot v) = 0 ∨ x (T0.slot v) = 1

/-- what the attention parts in between may write: bits from the data memory and from the text buffer, bytes (as fractions of 256) from the
read-only memory -/
structure Reads (x : ℕ → Col) : Prop where
  ram : ∀ i, i < 32 → x 16 (T0.slot (2689 + i)) = 0 ∨ x 16 (T0.slot (2689 + i)) = 1
  data : ∀ k, k < 4 → ∃ y : ℕ, y ≤ 255 ∧ x 18 (T0.slot (2721 + k)) = (y : ℚ) / 256
  text : ∀ i, i < 32 → x 20 (T0.slot (2757 + i)) = 0 ∨ x 20 (T0.slot (2757 + i)) = 1

/-- the ten operations -/
def tenOps : List ℕ := [uADD, uSUB, uAND, uOR, uXOR, uSLL, uSRL, uSRA, uSLT, uSLTU]

/-- their results as functions on 32-bit words (that the official RISC-V model writes exactly these values is proven in a separate module) -/
def result (u : ℕ) (a b : BitVec 32) : BitVec 32 :=
  if u = uADD then a + b
  else if u = uSUB then a - b
  else if u = uAND then a &&& b
  else if u = uOR then a ||| b
  else if u = uXOR then a ^^^ b
  else if u = uSLL then a <<< (b.toNat % 32)
  else if u = uSRL then a >>> (b.toNat % 32)
  else if u = uSRA then a.sshiftRight (b.toNat % 32)
  else if u = uSLT then (if a.slt b then 1 else 0)
  else (if a.ult b then 1 else 0)

/-! ### finite facts on the tables -/

theorem tabsOk : TabsOk T0 ff 10 21 where
  trans := by
    intro l h1 h2
    interval_cases l
    · exact Check.trans10
    · exact Check.trans11
    · exact Check.trans12
    · exact Check.trans13
    · exact Check.trans14
    · exact Check.trans15
    · exact Check.trans16
    · exact Check.trans17
    · exact Check.trans18
    · exact Check.trans19
    · exact Check.trans20
  outs := by
    intro l h1 h2 h3
    interval_cases l <;> first | (exfalso; omega) | skip
    · exact Check.outs10
    · exact Check.outs12
    · exact Check.outs14
    · exact Check.outs16
    · exact Check.outs18
    · exact Check.outs20
  far := T0_far
  lev := Check.level_none

/-- a check over the numbers `lo … lo + n - 1` -/
def allFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => p lo && allFrom p (lo + 1) n
theorem allFrom_sound {p : ℕ → Bool} {lo n : ℕ} (h : allFrom p lo n = true) (v : ℕ) (h1 : lo ≤ v) (h2 : v < lo + n) : p v = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases hv : v = lo
    · subst hv; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem level_early : allFrom (fun v => !early v || Nat.ble (T0.level v) 10) 0 900 = true := by decide +kernel
theorem level_ram : allFrom (fun v => Nat.beq (T0.level v) 16) 2689 32 = true := by decide +kernel
theorem level_data : allFrom (fun v => Nat.beq (T0.level v) 18) 2721 4 = true := by decide +kernel
theorem level_text : allFrom (fun v => Nat.beq (T0.level v) 20) 2757 32 = true := by decide +kernel
theorem level_val : allFrom (fun v => Nat.beq (T0.level v) 21) 2881 32 = true := by decide +kernel

theorem early_lt (v : ℕ) (h : early v = true) : v < 900 ∧ 0 < v := by
  simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · have := Nat.eq_of_beq_eq_true h; omega
  all_goals omega

theorem ten_lt : ∀ u ∈ tenOps, u < 59 := by decide
theorem ten_not : ∀ u ∈ tenOps, u ≠ uBLD ∧ u ≠ uBSCAN ∧ u ∉ opsMUL ∧ u ∉ [uREM, uREMU] ∧ u ∉ opsZBA := by decide
theorem ten_add : ∀ u ∈ tenOps, u ≠ uADD → u ∉ opsSUB → u ∉ uADD :: (opsADDI ++ opsSUB ++ opsSUBI) := by decide
theorem ten_cmp : ∀ u ∈ tenOps, u ∉ opsSUB → u ∉ opsSUB ++ opsSUBI := by decide
theorem in_addish : ∀ u ∈ [uADD, uSUB], u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧ (∀ us ∈ srcOps.drop 1, u ∉ us) ∧ u ∈ [uADD, uADDI, uSUB] := by decide
theorem in_logic : ∀ u ∈ [uAND, uOR, uXOR], u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧ (∀ us ∈ srcOps.take 4, u ∉ us) ∧ (∀ us ∈ srcOps.drop 5, u ∉ us) ∧
    u ∈ [uAND, uANDI, uOR, uORI, uXOR, uXORI] := by decide
theorem in_shift : ∀ u ∈ [uSLL, uSRL, uSRA], u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧ (∀ us ∈ srcOps.take 5, u ∉ us) ∧ (∀ us ∈ srcOps.drop 6, u ∉ us) ∧
    u ∈ [uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI] := by decide

/-! ### the theorem -/

variable {x : ℕ → Col} {u : ℕ} {a b : BitVec 32}

theorem sig_early (v : ℕ) (h : early v = true) : sig T0 x 10 v = x 10 (T0.slot v) := by
  obtain ⟨h1, h2⟩ := early_lt v h
  have := allFrom_sound level_early v (by omega) (by omega)
  rw [h] at this
  have hl : T0.level v ≤ 10 := by simpa [Nat.ble_eq] using this
  unfold sig
  rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_right hl]

theorem sig_late (v l : ℕ) (h0 : 0 < v) (h1 : v < 4095) (hl : T0.level v = l) (h : 10 ≤ l) : sig T0 x 10 v = x l (T0.slot v) := by
  unfold sig
  rw [ite_eq_right (by omega), ite_eq_right (by omega), hl, max_eq_left h]

/-- In exact arithmetic, the stored feed-forward parts of the layers 4 to 9 (counted from 0) turn two operands and one instruction mark in the stream
into the result bits of that instruction in the stream, for every pair of 32-bit values.  The hypotheses `Start` and `Reads` say what the other columns and
the memory reads may hold; fetch, register read and write-back are not part of this statement. -/
theorem ten_instructions (R : Run T0 ff x 10 21) (S : Start (x 10) u a b) (M : Reads x) (hu : u ∈ tenOps) :
    ∀ i, i < 32 → x 21 (T0.slot (valId i)) = B ((result u a b).getLsbD i = true) := by
  have E10 := run_eqns R tabsOk (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num) 0 nodes10 Check.stored10 Check.ids10
  have E12 := run_eqns R tabsOk (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num) 0 nodes12 Check.stored12 Check.ids12
  have E14 := run_eqns R tabsOk (by norm_num) 14 (by norm_num) (by norm_num) (by norm_num) 0 nodes14 Check.stored14 Check.ids14
  have E16 := run_eqns R tabsOk (by norm_num) 16 (by norm_num) (by norm_num) (by norm_num) 0 nodes16 Check.stored16 Check.ids16
  have E18 := run_eqns R tabsOk (by norm_num) 18 (by norm_num) (by norm_num) (by norm_num) 0 nodes18 Check.stored18 Check.ids18
  have E20 := run_eqns R tabsOk (by norm_num) 20 (by norm_num) (by norm_num) (by norm_num) 0 nodes20 Check.stored20 Check.ids20
  set σ := sig T0 x 10 with hσ
  have h0 : σ 0 = 1 := by simp [hσ, sig]
  have hu59 : u < 59 := ten_lt u hu
  -- the numbers that stand in the stream at the start
  have old : ∀ v, early v = true → Bool01 σ (dim v) := by
    intro v hv; unfold Bool01; rw [ev_dim, hσ, sig_early v hv]; exact S.rest v hv
  have hm : Mark σ u := by
    intro v hv
    unfold uf
    rw [ev_dim, hσ, sig_early _ (by simp only [early, uopId, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)]
    exact S.mark v hv
  have hA : Bits σ A 32 a.toNat := by
    intro i hi
    unfold A
    rw [ev_dim, hσ, sig_early _ (by simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega), S.regA i hi]; rfl
  have hB : Bits σ Bf 32 b.toNat := by
    intro i hi
    unfold Bf
    rw [ev_dim, hσ, sig_early _ (by simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega), S.regB i hi]; rfl
  have rom : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j)) := by
    intro k j h1 h2 h3
    apply old; simp only [early, rbId, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega
  have s0 : Bool01 σ (dim s0Id) := old _ (by decide)
  obtain ⟨c, hc, hC⟩ := exists_bits σ imm 32 fun i _ => imm_bool rom s0 i
  have hC' : Bits σ imm 32 (BitVec.ofNat 32 c).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; exact hC
  obtain ⟨q, hq, hQ⟩ := exists_bits σ quo 32 fun i hi => by
    unfold quo; apply old; simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega
  -- the memory reads
  obtain ⟨m, hm32, hM⟩ := exists_bits σ mem 32 fun i hi => by
    unfold mem Bool01
    rw [ev_dim, hσ, sig_late _ 16 (by omega) (by omega) (Nat.eq_of_beq_eq_true (allFrom_sound level_ram _ (by omega) (by omega))) (by norm_num)]
    exact M.ram i hi
  have hT : ∀ i, i < 32 → Bool01 σ (tmem i) := by
    intro i hi
    unfold tmem Bool01
    rw [ev_dim, hσ, sig_late _ 20 (by omega) (by omega) (Nat.eq_of_beq_eq_true (allFrom_sound level_text _ (by omega) (by omega))) (by norm_num)]
    exact M.text i hi
  have hD : ∀ i, i < 32 → Bool01 σ (dim (dbitId i)) := by
    intro i hi
    obtain ⟨y, hy, he⟩ := M.data (i / 8) (by omega)
    have hd : ev σ (dromB (i / 8)) = (y : ℚ) := by
      unfold dromB
      rw [ev_smul, ev_dim, hσ, sig_late _ 18 (by omega) (by omega)
        (Nat.eq_of_beq_eq_true (allFrom_sound level_data _ (by omega) (by omega))) (by norm_num), he]
      push_cast; ring
    have := dbit_byte h0 E18 (k := i / 8) (by omega) hd hy (i % 8) (by omega)
    rw [show 8 * (i / 8) + i % 8 = i by omega] at this
    exact bool_of_B (by rw [ev_dim]; exact this)
  -- the main adder
  obtain ⟨r, hr32, hR⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r := by
    have hz : ∀ i, i < 32 → Bool01 σ (rf i) := by
      by_cases h1 : u = uADD
      · subst h1; exact (word_ADD h0 E10 E12 hA hB hC' hm).bool'
      · by_cases h2 : u ∈ opsSUB
        · exact (word_SUB h0 E10 E12 E14 hA hB hC' hm h2).1.bool'
        · exact (adder_others h0 E10 E12 hA hB hC hm (ten_add u hu h1 h2)).1.bool'
    exact exists_bits σ rf 32 hz
  have hea : ∀ i, i ≤ 16 → σ (eabId i) = 0 := ea_others h0 E10 E12 hA (fun j hj => old _ (by
    simp only [early, jbinId, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)) hm (ten_not u hu).1 (ten_not u hu).2.1
  have hE : Bits σ EA 32 r := by
    intro i hi
    have : ev σ (EA i) = ev σ (rf i) := by
      unfold EA
      cases hb : Nat.blt i 15
      · rfl
      · rw [Bool.cond_true, ev_append, ev_dim, hea i (by have := blt_true hb; omega), add_zero]
    rw [this]; exact hR i hi
  have hs := sigma_bool h0 hm E10 hA hB
  have hSh := shift_bits h0 E12 E14 hm hA hB hC a.isLt
  have hLg := logic_bits h0 E12 hm hA hB hC
  have hMul := mulU_of h0 hm hA hB hQ
  have b0 : ∀ v, σ v = 0 → Bool01 σ (dim v) := fun v h => Or.inl (by rw [ev_dim]; exact h)
  have hCmp : Bool01 σ (dim sltId) ∧ Bool01 σ (dim sltuId) := by
    by_cases h2 : u ∈ opsSUB
    · obtain ⟨_, p, q, _⟩ := word_SUB h0 E10 E12 E14 hA hB hC' hm h2
      exact ⟨bool_of_B (by rw [ev_dim]; exact p), bool_of_B (by rw [ev_dim]; exact q)⟩
    · obtain ⟨p, q⟩ := compare_others h0 E10 E12 E14 a.isLt b.isLt hc hA hB hC hm (ten_cmp u hu h2)
      exact ⟨b0 _ p, b0 _ q⟩
  have hV : ValIn σ u :=
    { one := h0, mark := hm, rom := rom, s0 := s0
      w := fun i hi => old _ (by simp only [early, wId, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)
      r := hR.bool', ea := fun i hi => hE.bool (by omega), logic := hLg.bool', shift := hSh.bool'
      load := (ld_bits h0 E14 E16 hm hE hr32 hM).bool'
      mul := fun i hi => b0 _ (hMul.idle E10 E12 E14 E16 E18 hs (ten_not u hu).2.2.1 (ten_not u hu).2.2.2.1 i hi)
      zba := (zba_idle h0 E16 E18 hSh hB (by rw [ev_zbaF hm, B_false (ten_not u hu).2.2.2.2])).1.bool'
      data := hD, text := hT, quot := quot_bool h0 E12 hQ hs
      inRam := bool_of_B (by rw [ev_dim]; exact inRam_val h0 E14 hE hr32)
      inDrom := bool_of_B (by rw [ev_dim]; exact inDrom_val h0 E14 hE hr32)
      inText := bool_of_B (by rw [ev_dim]; exact inText_val h0 E14 hE hr32)
      slt := hCmp.1, sltu := hCmp.2 }
  have hL := hV.lit
  intro i hi
  have hval : x 21 (T0.slot (valId i)) = σ (valId i) := by
    rw [hσ, sig_late (valId i) 21 (by unfold valId; omega) (by unfold valId; omega)
      (Nat.eq_of_beq_eq_true (allFrom_sound level_val _ (by unfold valId; omega) (by unfold valId; omega))) (by norm_num)]
  rw [hval]
  have BB : ∀ (f : Form) (p : Prop) [Decidable p], ev σ f = B p → B (ev σ f = 1) = B p := by
    intro f p _ h; exact B_congr (by rw [h, B_eq_one])
  -- one source for each group of operations
  have src0 : u ∈ [uADD, uSUB] → σ (valId i) = B (ev σ (rf i) = 1) := fun h =>
    val_of_src h0 E20 hm hL (in_addish u h).1 0 ([addish], rf) rfl (by simp) (in_addish u h).2.1
      (by rw [all_cons]; exact ⟨by unfold addish; rw [ev_anyOf hm _ (by decide) (by decide), B_true (in_addish u h).2.2], all_nil σ⟩) i hi
  have src4 : u ∈ [uAND, uOR, uXOR] → σ (valId i) = B (ev σ (d1 logicId i) = 1) := fun h =>
    val_of_src h0 E20 hm hL (in_logic u h).1 4 ([logicops], d1 logicId) rfl (in_logic u h).2.1 (in_logic u h).2.2.1
      (by rw [all_cons]; exact ⟨by unfold logicops; rw [ev_anyOf hm _ (by decide) (by decide), B_true (in_logic u h).2.2.2], all_nil σ⟩) i hi
  have src5 : u ∈ [uSLL, uSRL, uSRA] → σ (valId i) = B (ev σ (d1 shiftId i) = 1) := fun h =>
    val_of_src h0 E20 hm hL (in_shift u h).1 5 ([shiftops], d1 shiftId) rfl (in_shift u h).2.1 (in_shift u h).2.2.1
      (by rw [all_cons]; exact ⟨by unfold shiftops; rw [ev_anyOf hm _ (by decide) (by decide), B_true (in_shift u h).2.2.2], all_nil σ⟩) i hi
  simp only [tenOps, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [src0 (by decide), BB _ _ (word_ADD h0 E10 E12 hA hB hC' hm i hi)]; rfl
  · rw [src0 (by decide), BB _ _ ((word_SUB h0 E10 E12 E14 hA hB hC' hm (by decide)).1 i hi)]; rfl
  · rw [src4 (by decide), BB _ _ (hLg i hi)]
    apply B_congr; rw [show logicVal uAND a.toNat b.toNat c = a.toNat &&& b.toNat from rfl, ← BitVec.toNat_and]; rfl
  · rw [src4 (by decide), BB _ _ (hLg i hi)]
    apply B_congr; rw [show logicVal uOR a.toNat b.toNat c = a.toNat ||| b.toNat from rfl, ← BitVec.toNat_or]; rfl
  · rw [src4 (by decide), BB _ _ (hLg i hi)]
    apply B_congr; rw [show logicVal uXOR a.toNat b.toNat c = a.toNat ^^^ b.toNat from rfl, ← BitVec.toNat_xor]; rfl
  · rw [src5 (by decide), BB _ _ (hSh i hi)]
    apply B_congr
    rw [show shiftVal uSLL a.toNat b.toNat c = a.toNat * 2 ^ (b.toNat % 32) % 2 ^ 32 from rfl,
      show result uSLL a b = a <<< (b.toNat % 32) from rfl]
    rw [← Nat.shiftLeft_eq, ← BitVec.toNat_shiftLeft]; rfl
  · rw [src5 (by decide), BB _ _ (hSh i hi)]
    apply B_congr
    rw [show shiftVal uSRL a.toNat b.toNat c = a.toNat / 2 ^ (b.toNat % 32) from rfl,
      show result uSRL a b = a >>> (b.toNat % 32) from rfl]
    rw [← Nat.shiftRight_eq_div_pow, ← BitVec.toNat_ushiftRight]; rfl
  · rw [src5 (by decide), BB _ _ (hSh i hi)]
    apply B_congr
    rw [show shiftVal uSRA a.toNat b.toNat c = sra a.toNat (b.toNat % 32) from rfl,
      show result uSRA a b = a.sshiftRight (b.toNat % 32) from rfl]
    rw [← sra_toNat a.isLt (by omega)]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · obtain ⟨_, p, _, _⟩ := word_SUB h0 E10 E12 E14 hA hB hC' hm (by decide)
    rw [val_of_slt h0 E20 hm hL (by decide) i hi]
    apply B_congr
    rw [ite_eq_left (Or.inl rfl), p, B_eq_one, show result uSLT a b = if a.slt b then 1 else 0 from rfl]
    by_cases h : a.slt b = true
    · simp only [h, ite_true, and_true]; interval_cases i <;> decide
    · simp [h]
  · obtain ⟨_, _, p, _⟩ := word_SUB h0 E10 E12 E14 hA hB hC' hm (by decide)
    rw [val_of_slt h0 E20 hm hL (by decide) i hi]
    apply B_congr
    rw [ite_eq_right (by decide), p, B_eq_one, show result uSLTU a b = if a.ult b then 1 else 0 from rfl]
    by_cases h : a.ult b = true
    · simp only [h, ite_true, and_true]; interval_cases i <;> decide
    · simp [h]

end Chip
