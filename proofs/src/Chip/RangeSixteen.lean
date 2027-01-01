/-
Chip.RangeSixteen: the values of parts 13 to 16, each in its range, at every position of a run: the shifter, the column sums of the multiplier and their carries, the comparisons of
the division, the memory reads, and the tests on the address.
-/
import Chip.RangeTwelve

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the largest column sums of the multiplier -/

/-- the largest sum of the digits in column `k` of a product: 15 for each low digit, 14 for each high digit -/
def colTop (k : ℕ) : ℕ := (∑ i ∈ Finset.range 8, if i ≤ k ∧ k - i < 8 then 15 else 0) + ∑ i ∈ Finset.range 8, if i + 1 ≤ k ∧ k - 1 - i < 8 then 14 else 0
theorem colN_top (x b k : ℕ) : colN x b k ≤ colTop k := by
  unfold colN colTop
  refine Nat.add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · split_ifs
    · exact lo_le _ _ _ _
    · exact le_rfl
  · split_ifs
    · exact hi_le _ _ _ _
    · exact le_rfl
theorem colMN_top (u a b q k : ℕ) : colMN u a b q k ≤ colTop k + (if 8 ≤ k then 30 else 0) + if k = 8 then 2 else 0 := by
  have h1 := colN_top (fac u a q) b k
  have h2 := Core.caN_le u a b (k - 8)
  have h3 := Core.cbN_le u a b (k - 8)
  have h4 := Core.p1N_le u a b
  unfold colMN
  split_ifs <;> omega

/-- the largest carries: 16 columns of the product, 8 of `a + q b`, 8 of `a - q b` with its offsets -/
def carryMax (i : ℕ) : ℕ := [0, 2, 4, 6, 8, 10, 11, 13, 15, 13, 11, 10, 8, 6, 4, 2, 1, 3, 5, 7, 9, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15].getD i 0
theorem carry_table : (∀ k, k < 16 → (colTop k + (if 8 ≤ k then 30 else 0) + if k = 8 then 2 else 0) / 16 ≤ carryMax k) ∧
    (∀ k, k < 8 → (15 + colTop k) / 16 ≤ carryMax (16 + k)) ∧ ∀ k, k < 8 → (rmOff k + 15) / 16 ≤ carryMax (24 + k) := by decide +kernel

/-- the largest values of the comparison of the division: ten carries for each multiple, and 20 marks -/
def cmpMax (i : ℕ) : ℕ := if i % 30 < 10 then [2, 3, 5, 7, 9, 11, 13, 15, 14, 12].getD (i % 30) 0 else 1
theorem cmp_table : ∀ k, k < 10 → cHi k / 16 ≤ [2, 3, 5, 7, 9, 11, 13, 15, 14, 12].getD k 0 := by decide

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

/-! ### the multiplier -/

theorem carryBlock : Block σ 1550 32 carryMax := by
  have hU := C.mulU
  intro i hi
  by_cases h1 : i < 16
  · refine ⟨_, ?_, hU.mc C.e10 C.e12 C.e14 i h1⟩
    exact (Nat.div_le_div_right (colMN_top _ _ _ _ _)).trans (carry_table.1 i h1)
  by_cases h2 : i < 24
  · have := hU.rpc C.e10 C.e12 C.e14 (i - 16) (by omega)
    unfold rpcId at this; rw [show 1566 + (i - 16) = 1550 + i by omega] at this
    refine ⟨_, ?_, this⟩
    have t := carry_table.2.1 (i - 16) (by omega)
    rw [show 16 + (i - 16) = i by omega] at t
    refine (Nat.div_le_div_right ?_).trans t
    unfold remPN
    exact Nat.add_le_add (by have := dg_lt a.toNat (i - 16); omega) (colN_top _ _ _)
  · have := hU.rmc C.e10 C.e12 C.e14 (i - 24) (by omega)
    unfold rmcId at this; rw [show 1574 + (i - 24) = 1550 + i by omega] at this
    refine ⟨_, ?_, this⟩
    have t := carry_table.2.2 (i - 24) (by omega)
    rw [show 24 + (i - 24) = i by omega] at t
    refine (Nat.div_le_div_right ?_).trans t
    unfold remMN
    have := dg_lt a.toNat (i - 24); omega

/-- at most one of the three sums of a digit place is open -/
theorem mulModes (j : ℕ) (hj : j < 16) : (∃ s, Sel σ 30 s (mulForms j)) ∨ Idle σ 30 (mulForms j) := by
  have hU := C.mulU
  have ent := hU.entries C.e10 C.e12 C.e14 C.sigma j hj
  refine sel_or_idle _ (fun e he => (ent e he).1) ?_
  have a1 : All σ [mulAny] → M.opOf w ∈ opsMUL := fun h => by have := all_one h; rwa [hU.evMulAny, B_eq_one] at this
  have a2 : ∀ l : List Form, All σ (remc :: l) → M.opOf w ∈ [uREM, uREMU] := fun l h => by
    have := h _ List.mem_cons_self; rwa [hU.evRemc, B_eq_one] at this
  have dj : ∀ u ∈ opsMUL, u ∉ [uREM, uREMU] := by decide
  rcases Nat.lt_or_ge j 8 with h8 | h8
  · rw [mulForms_low h8]
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨by simp, List.Pairwise.nil⟩⟩⟩ <;> intro e he <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl <;> rintro ⟨x, y⟩ <;> exact dj _ (a1 x) (a2 _ y)
    · subst he; rintro ⟨x, y⟩
      have p : ev σ (dim sigmaId) = 1 := x _ (by simp)
      have n : ev σ (neg (dim sigmaId)) = 1 := y _ (by simp)
      rw [ev_neg σ C.one, p] at n; norm_num at n
  · rw [mulForms_high h8]
    exact List.pairwise_singleton _ _
theorem mulBits : BitBlock σ 1582 96 := stage1_block C.one (eqns_mul1 C.e16) C.mulModes

/-! ### the shifter, the shifted addition, the branch target -/

theorem hShift : ∃ x, x < 2 ^ 32 ∧ Bits σ (d1 shiftId) 32 x :=
  ⟨_, shiftVal_lt a.isLt, shift_bits C.one C.e12 C.e14 C.mark C.regA C.regB C.hI a.isLt⟩
theorem shiftBits : BitBlock σ 1369 32 := by
  obtain ⟨_, _, h⟩ := C.hShift
  exact Block.of_bits h fun _ => rfl
theorem zbaBits : BitBlock σ 2567 48 := by
  obtain ⟨_, _, h⟩ := C.hShift
  refine stage1_block C.one (eqns_zba1 C.e16) fun j hj => sel_or_idle _ (fun e he => ?_) (List.pairwise_singleton _ _)
  rw [show zbaForms j = [(nib (d1 shiftId) j ++ nib Bf j, [zbaF])] from rfl] at he
  rw [List.mem_singleton.mp he]
  exact entry_plus h C.regB (bool_of_B (ev_zbaF C.mark)) (by omega) le_rfl
theorem btBits : BitBlock σ 2648 24 := by
  obtain ⟨_, _, h⟩ := C.index
  refine stage1_block C.one (eqns_bt1 C.e14) fun j hj => sel_or_idle _ (fun e he => ?_) (List.pairwise_singleton _ _)
  rw [show btForms j = [(nib (d1 wId) j ++ nib boff j, [branches])] from rfl] at he
  rw [List.mem_singleton.mp he]
  exact entry_plus h (boff_word C.one C.e8 C.rom) (bool_of_B (ev_branches C.mark)) (by omega) le_rfl
theorem btgtBits : BitBlock σ 2672 17 := by
  obtain ⟨x, hx, h⟩ := C.index
  have hO := boff_word C.one C.e8 C.rom
  have key : (∃ y, Bits σ (d1 btgtId) 16 y) ∧ Bit σ btcoutId := by
    by_cases hb : M.opOf w ∈ opsBR
    · obtain ⟨p, r⟩ := btgt_active C.one C.e14 C.e16 (by omega) (boffOf_lt w) h hO (by rw [ev_branches C.mark, B_true hb])
      exact ⟨⟨_, p⟩, Bit.of_B r⟩
    · obtain ⟨p, r⟩ := btgt_idle C.one C.e14 C.e16 h hO (by rw [ev_branches C.mark, B_false hb])
      exact ⟨⟨_, p⟩, Or.inl r⟩
  obtain ⟨⟨y, p⟩, r⟩ := key
  have p := Block.of_bits (a := 2672) p fun _ => rfl
  intro i hi
  by_cases h : i < 16
  · exact p i h
  · obtain rfl : i = 16 := by omega
    exact r

/-! ### the comparisons -/

theorem cmpBits : Bit σ sltId ∧ Bit σ sltuId := by
  by_cases a3 : M.opOf w ∈ opsSUB
  · obtain ⟨p, r, _⟩ := compare_opsSUB C.one C.e10 C.e12 C.e14 a.isLt b.isLt C.regA C.regB C.hI C.mark a3
    exact ⟨Bit.of_B p, Bit.of_B r⟩
  by_cases a4 : M.opOf w ∈ opsSUBI
  · obtain ⟨p, r, _⟩ := compare_opsSUBI C.one C.e10 C.e12 C.e14 a.isLt (M.immOf w).isLt C.regA C.regB C.hI C.mark a4
    exact ⟨Bit.of_B p, Bit.of_B r⟩
  · obtain ⟨p, r⟩ := compare_others C.one C.e10 C.e12 C.e14 a.isLt b.isLt (M.immOf w).isLt C.regA C.regB C.hI C.mark (by
      simp only [List.mem_append, not_or]; exact ⟨a3, a4⟩)
    exact ⟨Or.inl p, Or.inl r⟩
theorem eqBit : Bit σ eqId := by
  obtain ⟨r, _, hR, _, _⟩ := C.adder
  have m : (⟨eqId, tAnd (nots rf 0 32), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have := Says.eqns_get C.e14 m
  rw [Says.gate C.one (Says.nots C.one hR 0 32 (by norm_num))] at this
  exact Bit.of_B (this.trans (by push_cast; ring))

/-! ### the address: where it lies, what is loaded, what is stored, faults -/

theorem hMem : ∃ m, Bits σ Chip.mem 32 m := by
  obtain ⟨m, _, h⟩ := exists_bits σ Chip.mem 32 C.mem1
  exact ⟨m, h⟩
theorem insideBits : BitBlock σ 2789 3 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact Bit.of_B (inRam_val C.one C.e14 hE hr)
  · exact Bit.of_B (inDrom_val C.one C.e14 hE hr)
  · exact Bit.of_B (inText_val C.one C.e14 hE hr)
theorem loadBits : BitBlock σ 2792 32 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  obtain ⟨m, hM⟩ := C.hMem
  exact Block.of_bits (ld_bits C.one C.e14 C.e16 C.mark hE hr hM) fun _ => rfl
theorem nibZero : ∀ i, i < 5 → σ (2824 + i) = 0 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  obtain ⟨m, hM⟩ := C.hMem
  have h := C.ok.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have h0 := C.one
  have ib : Bool01 σ (dim inRamId) := (C.insideBits 0 (by norm_num)).bool
  intro i hi
  by_cases h4 : i < 4
  · have mm : (⟨bnibId i, cat 4 fun k => tAnd ([uf uBLD, Chip.mem (8 * k + i), dim inRamId] ++ lane k), 0⟩ : Node) ∈ nodes16 := by
      unfold nodes16; simp only [List.mem_append]
      repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, h4, List.mem_singleton.2 rfl⟩) | apply Or.inl)
    show σ (bnibId i) = 0
    rw [Says.eqns_get C.e16 mm, evS_cat, Finset.sum_eq_zero, zero_div]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Says.gate h0 (.append (.cons (Says.mark_at C.mark uBLD (by decide)) (.cons (hM (8 * k + i) (by omega)) (.one (bool_B ib))))
      (says_lane h0 hE k hk')), B_false fun h' => h.2.2.2.1 h'.1.1]
    ring
  · obtain rfl : i = 4 := by omega
    exact isdig_idle h0 C.mark C.e16 h.2.2.2.2.2.2 hE hM
theorem mergeBits : BitBlock σ 2837 32 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  obtain ⟨m, hM⟩ := C.hMem
  exact Block.of_bits (merge_bits C.one C.e16 C.mark hE hM C.regC) fun _ => rfl
theorem alignBits : BitBlock σ 2874 4 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact Bit.of_B (misld_val C.one C.e14 C.mark hE)
  · exact Bit.of_B (misst_val C.one C.e14 C.mark hE)
  · exact Bit.of_B (oorld_val C.one C.e14 C.e16 C.mark hE hr)
  · exact Bit.of_B (oorst_val C.one C.e14 C.e16 C.mark hE hr)
theorem takenIs : ∃ p : Prop, ∃ _ : Decidable p, σ takenId = B p ∧ (p → M.opOf w ∈ opsBR) := by
  have e := bool_B C.eqBit.bool
  have s := bool_B C.cmpBits.1.bool
  have t := bool_B C.cmpBits.2.bool
  rw [ev_dim] at e s t
  refine ⟨_, _, taken_val C.one C.e16 C.mark e s t, fun h => ?_⟩
  unfold Taken at h
  unfold opsBR
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto
theorem takenBit : Bit σ takenId := by
  obtain ⟨_, _, h, _⟩ := C.takenIs
  exact Bit.of_B h

/-! ### the digit product, and the first digit of a division -/

theorem prodBlock : Block σ 1159 1 fun _ => 135 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact bprod_val C.one C.e10 C.e12 C.regB C.e14 fun r i hr hi => C.dig 1 r i le_rfl (by norm_num) hr hi
theorem firstBits : BitBlock σ 1856 4 := fun _ hi => Bit.of_B (C.divIn.k0 hi)

/-! ### the comparisons of the division -/

theorem cmpBlock : Block σ 2085 450 cmpMax := by
  have D := C.divIn
  intro i hi
  have h1 : 1 ≤ i / 30 + 1 := by omega
  have h2 : i / 30 + 1 ≤ 15 := by omega
  have l := Nat.mod_lt i (show 0 < 30 by norm_num)
  by_cases h10 : i % 30 < 10
  · have := D.cc (m := i / 30 + 1) (k := i % 30) h1 h2 h10
    unfold ccId cBase at this; rw [show 2085 + 30 * (i / 30 + 1 - 1) + i % 30 = 2085 + i by omega] at this
    refine ⟨_, ?_, this⟩
    unfold cmpMax; rw [ite_eq_left h10]
    exact (Nat.div_le_div_right (cmpN_range h2 _ _ _ _ _ h10).2.1).trans (cmp_table _ h10)
  · unfold cmpMax; rw [ite_eq_right h10]
    apply Bit.up
    by_cases e10 : i % 30 = 10
    · have := D.cp (m := i / 30 + 1) (k := 0) h1 h2 (by norm_num)
      unfold cpId cBase at this; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, show 2085 + 30 * (i / 30 + 1 - 1) + 10 = 2085 + i by omega] at this
      exact Bit.of_B this
    by_cases h27 : i % 30 < 27
    · by_cases ho : i % 2 = 1
      · -- a generate mark
        have hk : (i % 30 - 11) / 2 + 1 < 9 := by omega
        have := D.cg (m := i / 30 + 1) (k := (i % 30 - 11) / 2 + 1) h1 h2 hk
        unfold cgF at this
        rw [show Nat.beq ((i % 30 - 11) / 2 + 1) 0 = false from beqF (by omega), Bool.cond_false, ev_dim] at this
        unfold cgId cBase at this
        rw [show 2085 + 30 * (i / 30 + 1 - 1) + 11 + 2 * ((i % 30 - 11) / 2 + 1 - 1) = 2085 + i by omega] at this
        exact Bit.of_B this
      · -- a propagate mark
        have hk : (i % 30 - 12) / 2 + 1 < 9 := by omega
        have := D.cp (m := i / 30 + 1) (k := (i % 30 - 12) / 2 + 1) h1 h2 hk
        unfold cpId cBase at this
        rw [show Nat.beq ((i % 30 - 12) / 2 + 1) 0 = false from beqF (by omega), Bool.cond_false,
          show 2085 + 30 * (i / 30 + 1 - 1) + 12 + 2 * ((i % 30 - 12) / 2 + 1 - 1) = 2085 + i by omega] at this
        exact Bit.of_B this
    · by_cases e29 : i % 30 = 29
      · have := D.neg_bit (m := i / 30 + 1) h1 h2
        unfold negId cBase at this; rw [show 2085 + 30 * (i / 30 + 1 - 1) + 29 = 2085 + i by omega] at this
        exact Bit.of_B this
      · have := D.cu (m := i / 30 + 1) (inc := i % 30 - 27) h1 h2 (by omega)
        unfold cuId cBase at this; rw [show 2085 + 30 * (i / 30 + 1 - 1) + 27 + (i % 30 - 27) = 2085 + i by omega] at this
        exact Bit.of_B this

end Core

end Chip
