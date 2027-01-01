/-
Chip.RangeTen: the values of parts 8 to 11, each in its range, at every position of a run: the decoded instruction word, the registers, and the first stages of the arithmetic.
-/
import Chip.RangeKit

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the operations of a run: none of them is one of the operations for long numbers or MISA -/
theorem runOps_ok : ∀ u ∈ runOps, u < 59 ∧ uCode u = u ∧ u ∉ [uMISA, uBMAC, uBMSB, uBLD, uBGET, uBPRD, uBSCAN] := by decide

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

theorem ok : M.opOf w < 59 ∧ uCode (M.opOf w) = M.opOf w ∧ M.opOf w ∉ [uMISA, uBMAC, uBMSB, uBLD, uBGET, uBPRD, uBSCAN] := runOps_ok _ C.op
theorem mark : Mark σ (M.opOf w) := mark_word C.one C.e8 C.rom C.ok.1 C.ok.2.1.symm
theorem hI : Bits σ imm 32 (M.immOf w).toNat := imm_word C.one C.e8 C.rom
theorem hS : Bits σ spare 10 (M.spareOf w) := spare_bits C.one C.e8 C.rom
omit C in
theorem h255 : ∀ k, k < 4 → M.byte w k ≤ 255 := fun k _ => byte_le _ k
theorem jInt : ∃ J : ℕ, J ≤ 66 ∧ ev σ Chip.jInt = (J : ℚ) := by
  obtain ⟨j, hj⟩ := C.place
  exact ⟨min j 66, Nat.min_le_right _ _, ev_marks jtId j 66 hj⟩

/-! ### the instruction word -/

/-- a byte of the instruction word, divided by 256 -/
theorem romByte (k : ℕ) (hk : k < 4) : ∃ y : ℕ, y ≤ 255 ∧ σ (562 + k) = (y : ℚ) / 256 := by
  refine ⟨M.byte w k, byte_le _ _, ?_⟩
  have := C.rom k hk
  unfold romB at this; rw [ev_smul, ev_dim] at this
  push_cast at this; linarith
/-- the marks of the operations: exactly one of them is 1 -/
theorem uop (v : ℕ) (hv : v < 59) : σ (566 + v) = B (v = M.opOf w) := by have := C.mark v hv; unfold uf uopId at this; rwa [ev_dim] at this
theorem uopBits : BitBlock σ 566 59 := fun i hi => Bit.of_B (C.uop i hi)
theorem uopOff : σ 569 = 0 ∧ ∀ i, i < 6 → σ (619 + i) = 0 := by
  have h := C.ok.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  refine ⟨?_, fun i hi => ?_⟩
  · have := C.uop 3 (by norm_num); rw [this]; exact B_false (Ne.symm h.1)
  · have := C.uop (53 + i) (by omega)
    rw [show 566 + (53 + i) = 619 + i by omega] at this
    rw [this]; apply B_false
    simp only [uMISA, uBMAC, uBMSB, uBLD, uBGET, uBPRD, uBSCAN] at h
    omega
theorem s0Bit : Bit σ 625 := Bit.of_B (s0_val C.one C.e8 C.rom h255)
theorem rbBits : BitBlock σ 626 24 := by
  intro i hi
  have := rb_val C.one C.e8 C.rom h255 (i / 8 + 1) (by omega) (by omega) (i % 8) (Nat.mod_lt _ (by norm_num))
  have e : rbId (i / 8 + 1) (i % 8) = 626 + i := by unfold rbId; omega
  rw [e] at this; exact Bit.of_B this
theorem slotBits : BitBlock σ 650 93 := by
  intro i hi
  by_cases h1 : i < 31
  · have := rd_word C.one C.e8 C.rom (i + 1) (by omega) (by omega)
    have e : rdId (i + 1) = 650 + i := by unfold rdId; omega
    rw [e] at this; exact Bit.of_B this
  by_cases h2 : i < 62
  · have := rs1_word C.one C.e8 C.rom (i - 31 + 1) (by omega) (by omega)
    have e : rs1Id (i - 31 + 1) = 650 + i := by unfold rs1Id; omega
    rw [e] at this; exact Bit.of_B this
  · have := rs2_word C.one C.e8 C.rom (i - 62 + 1) (by omega) (by omega)
    have e : rs2Id (i - 62 + 1) = 650 + i := by unfold rs2Id; omega
    rw [e] at this; exact Bit.of_B this
theorem linkBits {W : ℕ} (hW : Bits σ (d1 w1Id) 17 W) (h17 : W < 2 ^ 17) : BitBlock σ 743 18 := by
  intro i hi
  have := link_val C.one C.e8 C.rom h255 hW h17 (i + 2) (by omega) (by omega)
  have e : linkId (i + 2) = 743 + i := by unfold linkId; omega
  rw [e] at this; exact Bit.of_B this
theorem romBool : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j)) := fun k j h1 h2 h3 =>
  bool_of_B (by rw [ev_dim]; exact rb_val C.one C.e8 C.rom h255 k h1 (by omega) j h3)

/-! ### the registers -/

theorem regBits : BitBlock σ 761 128 := by
  have a := Block.of_bits (a := 761) C.regA fun _ => rfl
  have b := Block.of_bits (a := 793) C.regB fun _ => rfl
  have c := Block.of_bits (a := 825) C.regC fun _ => rfl
  have e := Block.of_bits (a := 857) C.quo fun _ => rfl
  intro i hi
  by_cases h1 : i < 32
  · exact a i h1
  by_cases h2 : i < 64
  · have := b (i - 32) (by omega); rwa [show 793 + (i - 32) = 761 + i by omega] at this
  by_cases h3 : i < 96
  · have := c (i - 64) (by omega); rwa [show 825 + (i - 64) = 761 + i by omega] at this
  · have := e (i - 96) (by omega); rwa [show 857 + (i - 96) = 761 + i by omega] at this

/-! ### the values of the operations for long numbers: rows, clamped digits, selections -/

theorem qrZero : ∀ i, i < 128 → σ (896 + i) = 0 := by
  obtain ⟨J, h66, hJ⟩ := C.jInt
  have h := C.ok.2.2
  exact qr_zero C.one C.e10 C.mark C.regB C.hS (slot_bits C.one C.e8 C.rom 3 (by norm_num) (by norm_num)).bool' hJ h66 fun hh => h (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh ⊢; tauto)
theorem nearBits : BitBlock σ 1024 22 := by
  obtain ⟨j, hj⟩ := C.place
  have h := C.ok.2.2
  obtain ⟨r1, r2⟩ := rows_bool C.one C.e10 C.regB hj
  have m := mcl_val C.one C.e10 C.regB
  have s := seld_val C.one C.mark C.e10 C.regB (fun hh => h (by rw [hh]; simp)) C.hS
  have t := sels_val C.one C.e10 C.regB
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 14) ∨ (14 ≤ i ∧ i < 22)) with rfl | rfl | h | h | h
  · exact Bit.of_bool r1
  · exact Bit.of_bool r2
  · have := m (i - 2) (by omega); unfold mclId at this; rw [show 1026 + (i - 2) = 1024 + i by omega] at this; exact Bit.of_B this
  · have := s (i - 6) (by omega); unfold seldId at this; rw [show 1030 + (i - 6) = 1024 + i by omega] at this; exact Bit.of_B this
  · have := t (i - 14) (by omega); unfold selsId at this; rw [show 1038 + (i - 14) = 1024 + i by omega] at this; exact Bit.of_B this
theorem eaZero : ∀ i, i < 41 → σ (1046 + i) = 0 := by
  have h0 := C.one
  have h := C.ok.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have hm := C.mark
  have e1 : ev σ (uf uBLD) = 0 := by rw [hm uBLD (by decide), B_false (Ne.symm h.2.2.2.1)]
  have e2 : ev σ (uf uBSCAN) = 0 := by rw [hm uBSCAN (by decide), B_false (Ne.symm h.2.2.2.2.2.2)]
  have hbeq : ∀ i, Nat.blt i 7 = true ↔ i < 7 := fun i => by rw [Nat.blt_eq]
  obtain ⟨x, _, hx⟩ := exists_bits σ notj 16 fun i _ => by
    unfold notj
    cases h : Nat.blt i 7
    · rw [Bool.cond_false]; exact Or.inr (by rw [ev_cst σ h0]; norm_num)
    · rw [Bool.cond_true]; exact (C.jbin i ((hbeq i).mp h)).neg h0
  obtain ⟨y, _, hy⟩ := exists_bits σ jj 16 fun i _ => by
    unfold jj
    cases h : Nat.blt i 7
    · rw [Bool.cond_false]; exact Or.inl (ev_nil σ)
    · rw [Bool.cond_true]; exact C.jbin i ((hbeq i).mp h)
  have hA' : Bits σ A 16 a.toNat := C.regA.mono (by norm_num)
  have z := stage1_zero h0 (eqns_ea1 C.e10) fun k hk =>
    Idle.cons (entry_plus hA' hx (Or.inl e1) (by omega) le_rfl) (not_all_single e1)
      (Idle.cons (entry_plus hA' hy (Or.inl e2) (by omega) le_rfl) (not_all_single e2) (Idle.nil _ _))
  have z2 := ea_idle h0 C.e10 C.e12 C.regA C.jbin e1 e2
  intro i hi
  by_cases h24 : i < 24
  · exact z i h24
  · have := z2 (i - 24) (by omega); unfold eabId at this; rwa [show 1070 + (i - 24) = 1046 + i by omega] at this
theorem digBits : BitBlock σ 1087 64 := by
  intro i hi
  have := C.dig (i / 32 + 1) (i % 32 / 4) (i % 4) (by omega) (by omega) (by omega) (by omega)
  unfold digF at this
  rw [show 1087 + 32 * (i / 32 + 1 - 1) + 4 * (i % 32 / 4) + i % 4 = 1087 + i by omega] at this
  exact Bit.of_bool this

/-! ### the first stage of the main adder -/

/-- at most one of the four operand modes is open -/
theorem addModes (k : ℕ) (hk : k < 8) : (∃ s, Sel σ 31 s (addForms k)) ∨ Idle σ 31 (addForms k) := by
  have h0 := C.one
  have hm := C.mark
  have a1 : All σ [mdADD] → M.opOf w = uADD := fun h => by have := all_one h; rwa [ev_mdADD hm, B_eq_one] at this
  have a2 : All σ [mdADDI] → M.opOf w ∈ opsADDI := fun h => by have := all_one h; rwa [ev_mdADDI hm, B_eq_one] at this
  have a3 : All σ [mdSUB] → M.opOf w ∈ opsSUB := fun h => by have := all_one h; rwa [ev_mdSUB hm, B_eq_one] at this
  have a4 : All σ [mdSUBI] → M.opOf w ∈ opsSUBI := fun h => by have := all_one h; rwa [ev_mdSUBI hm, B_eq_one] at this
  have dj := ops_disjoint.2.2.2
  refine sel_or_idle _ (fun e he => ?_) ?_
  · unfold addForms at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact entry_plus C.regA C.regB (bool_of_B (ev_mdADD hm)) (by omega) (by norm_num)
    · exact entry_plus C.regA C.hI (bool_of_B (ev_mdADDI hm)) (by omega) (by norm_num)
    · exact entry_minus h0 C.regA C.regB (bool_of_B (ev_mdSUB hm)) (by omega)
    · exact entry_minus h0 C.regA C.hI (bool_of_B (ev_mdSUBI hm)) (by omega)
  · unfold addForms
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨by simp, List.Pairwise.nil⟩⟩⟩⟩ <;> intro e he <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    · rcases he with rfl | rfl | rfl <;> rintro ⟨x, y⟩
      · exact (dj.1 _ (a2 y)).1 (a1 x)
      · exact (dj.2.1 _ (a3 y)).1 (a1 x)
      · exact (dj.2.2 _ (a4 y)).1 (a1 x)
    · rcases he with rfl | rfl <;> rintro ⟨x, y⟩
      · exact (dj.1 _ (a2 x)).2.1 (a3 y)
      · exact (dj.1 _ (a2 x)).2.2 (a4 y)
    · subst he; rintro ⟨x, y⟩
      exact (dj.2.1 _ (a3 x)).2.2 (a4 y)
theorem addBits : BitBlock σ 1160 48 := stage1_block C.one (eqns_add1 C.e10) C.addModes

/-! ### the digit products, the signs and the inverted operands -/

theorem mulU : MulU σ (M.opOf w) a.toNat b.toNat q.toNat := mulU_of C.one C.mark C.regA C.regB C.quo
theorem mpBlock : Block σ 1401 64 fun _ => 225 := by
  intro i hi
  have := C.mulU.inp.mp C.e10 (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
  unfold mpId at this; rw [show 1401 + 8 * (i / 8) + i % 8 = 1401 + i by omega] at this
  exact ⟨_, pr_le _ _ _ _, this⟩
omit C in
theorem caN_le (u a b j : ℕ) : caN u a b j ≤ 15 := by unfold caN; split_ifs <;> omega
omit C in
theorem cbN_le (u a b j : ℕ) : cbN u a b j ≤ 15 := by unfold cbN; split_ifs <;> omega
omit C in
theorem p1N_le (u a b : ℕ) : p1N u a b ≤ 2 := by unfold p1N; split_ifs <;> omega
theorem invBlock : Block σ 1465 17 fun i => if i < 16 then 15 else 2 := by
  intro i hi
  by_cases h1 : i < 8
  · have := C.mulU.ca C.e10 i h1
    exact ⟨_, (caN_le _ _ _ _).trans (by simp only [show i < 16 by omega, ite_true]; exact le_rfl), this⟩
  by_cases h2 : i < 16
  · have := C.mulU.cb C.e10 (i - 8) (by omega)
    unfold mcbId at this; rw [show 1473 + (i - 8) = 1465 + i by omega] at this
    exact ⟨_, (cbN_le _ _ _ _).trans (by simp only [h2, ite_true]; exact le_rfl), this⟩
  · obtain rfl : i = 16 := by omega
    exact ⟨_, p1N_le _ _ _, C.mulU.p1 C.e10⟩
theorem signBits : BitBlock σ 1546 4 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact Bit.of_B (sa_val C.one C.mark C.e10 C.regA)
  · exact Bit.of_B (sb_val C.one C.mark C.e10 C.regB)
  · exact Bit.of_B (bz_val C.one C.e10 C.regB b.isLt)
  · exact Bit.of_B (sigma_val C.one C.mark C.e10 C.regA C.regB b.isLt)
theorem sigma : Bool01 σ (dim sigmaId) := (C.signBits 3 (by norm_num)).bool
theorem sdBits (hV : Bool01 σ isV) : BitBlock σ 1743 32 := by
  intro i hi
  have m : (⟨sdId i, tAnd [Chip.C i, neg isV], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have := Says.eqns_get C.e10 m
  rw [Says.gate C.one (.cons (C.regC i hi) (.one (Says.ev_not C.one (bool_B hV))))] at this
  exact Bit.of_B (this.trans (by push_cast; ring))
theorem bpBits : BitBlock σ 1775 32 := Block.of_bits (bp_bits C.one C.mark C.e10 C.regB b.isLt) fun _ => rfl
theorem nzaBits : BitBlock σ 1807 8 := by
  intro i hi
  have m : (⟨nzaId i, tConst 1 ++ tAnd (nots A (4 * i) (32 - 4 * i)) (-1), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 8).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have := Says.eqns_get C.e10 m
  rw [evS_append, evS_tConst σ C.one, Says.gate C.one (Says.nots C.one C.regA (4 * i) (32 - 4 * i) (by omega))] at this
  refine Bit.of_B (p := ¬(a.toNat / 2 ^ (4 * i) % 2 ^ (32 - 4 * i) = 0)) (this.trans ?_)
  rw [B_not]; push_cast; ring
theorem testBits : BitBlock σ 2872 2 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact Bit.of_B (a7one_val C.one C.e10 C.regA a.isLt)
  · exact Bit.of_B (a7exit_val C.one C.e10 C.regA a.isLt)
theorem stopBits : BitBlock σ 2878 2 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact Bit.of_B (f0_val C.one C.e10 C.mark)
  · exact Bit.of_B (f1_val C.one C.e10 C.mark)

end Core

end Chip
