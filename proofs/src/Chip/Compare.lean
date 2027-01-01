/-
Chip.Compare: the three comparisons of the processor, for all values.

The main adder has subtracted the second operand `y` (the second register or the constant) from the first register `x`.  The carry says
whether `y ≤ x` without signs; the sign bits of the operands and of the difference give the signed comparison; the operands are equal
when all bits of the difference are 0.
-/
import Chip.Adder

open scoped BigOperators

namespace Chip

/-! ### the bits of a difference -/

/-- the top bit of a 32-bit number -/
theorem testBit_top {a : ℕ} (ha : a < 2 ^ 32) : a.testBit 31 = true ↔ 2 ^ 31 ≤ a := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  norm_num at ha ⊢; omega

/-- a 32-bit number read with a sign -/
theorem toInt_ofNat {a : ℕ} (ha : a < 2 ^ 32) : (BitVec.ofNat 32 a).toInt = (if 2 ^ 31 ≤ a then (a : ℤ) - 2 ^ 32 else (a : ℤ) : ℤ) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  norm_num at ha ⊢
  split_ifs <;> omega

/-- `x < y` with signs, from the sign bits of `x`, `y` and `x - y` -/
theorem slt_iff {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 32 x).slt (BitVec.ofNat 32 y) = true ↔
      (x.testBit 31 = true ∧ ¬y.testBit 31 = true) ∨
      ((x.testBit 31 = true ↔ y.testBit 31 = true) ∧ ((x + (2 ^ 32 - y)) % 2 ^ 32).testBit 31 = true) := by
  rw [BitVec.slt_iff_toInt_lt, toInt_ofNat hx, toInt_ofNat hy, testBit_top hx, testBit_top hy,
    testBit_top (Nat.mod_lt _ (by positivity))]
  norm_num at hx hy ⊢
  split_ifs <;> omega

/-- two 32-bit numbers are equal when their difference is 0 -/
theorem sub_eq_zero_iff {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (x + (2 ^ 32 - y)) % 2 ^ 32 = 0 ↔ x = y := by
  norm_num at hx hy ⊢; omega

/-! ### the nodes of the comparisons -/

theorem B_all_cons {σ : Val} {f : Form} {l : List Form} {p : Prop} [Decidable p] (h : ev σ f = B p) :
    B (All σ (f :: l)) = B p * B (All σ l) := by
  rw [← B_and]; apply B_congr; rw [all_cons, h, B_eq_one]

theorem eqn_slt {σ : Val} (h : Eqns σ nodes14) : Eqn σ ⟨sltId, tAnd [mdSUB, A 31, neg (Bf 31)] ++ tAnd [mdSUB, A 31, Bf 31, rf 31] ++
    tAnd [mdSUB, neg (A 31), neg (Bf 31), rf 31] ++ tAnd [mdSUBI, A 31, neg (imm 31)] ++ tAnd [mdSUBI, A 31, imm 31, rf 31] ++
    tAnd [mdSUBI, neg (A 31), neg (imm 31), rf 31], 0⟩ :=
  h _ (by simp only [nodes14, List.mem_append, List.mem_cons, true_or, or_true])

theorem eqn_sltu {σ : Val} (h : Eqns σ nodes14) : Eqn σ ⟨sltuId, tAnd [mdSUB ++ mdSUBI, neg (dim coutId)], 0⟩ :=
  h _ (by simp only [nodes14, List.mem_append, List.mem_cons, true_or, or_true])

theorem eqn_eq {σ : Val} (h : Eqns σ nodes14) : Eqn σ ⟨eqId, tAnd (nots rf 0 32), 0⟩ :=
  h _ (by simp only [nodes14, List.mem_append, List.mem_cons, true_or, or_true])

/-- the signed comparison from the sign bits; `P` and `Q` say which of the two subtracting modes is on -/
theorem slt_val {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) {P Q X Y Z R : Prop} [Decidable P] [Decidable Q] [Decidable X] [Decidable Y]
    [Decidable Z] [Decidable R] (hP : ev σ mdSUB = B P) (hQ : ev σ mdSUBI = B Q) (hX : ev σ (A 31) = B X) (hY : ev σ (Bf 31) = B Y)
    (hZ : ev σ (imm 31) = B Z) (hR : ev σ (rf 31) = B R) (hPQ : ¬(P ∧ Q)) :
    σ sltId = B ((P ∧ ((X ∧ ¬Y) ∨ ((X ↔ Y) ∧ R))) ∨ (Q ∧ ((X ∧ ¬Z) ∨ ((X ↔ Z) ∧ R)))) := by
  have hX' : ev σ (neg (A 31)) = B (¬X) := by rw [ev_neg σ h0, hX, B_not]
  have hY' : ev σ (neg (Bf 31)) = B (¬Y) := by rw [ev_neg σ h0, hY, B_not]
  have hZ' : ev σ (neg (imm 31)) = B (¬Z) := by rw [ev_neg σ h0, hZ, B_not]
  apply (eqn_slt h14).val
  simp only [evS_append]
  rw [evS_and1 h0, evS_and1 h0, evS_and1 h0, evS_and1 h0, evS_and1 h0, evS_and1 h0]
  · rw [B_all_cons hP, B_all_cons hX, B_all_single hY', B_all_cons hP, B_all_cons hX, B_all_cons hY, B_all_single hR, B_all_cons hP,
      B_all_cons hX', B_all_cons hY', B_all_single hR, B_all_cons hQ, B_all_cons hX, B_all_single hZ', B_all_cons hQ, B_all_cons hX,
      B_all_cons hZ, B_all_single hR, B_all_cons hQ, B_all_cons hX', B_all_cons hZ', B_all_single hR]
    by_cases p : P <;> by_cases q : Q
    · exact absurd ⟨p, q⟩ hPQ
    · by_cases x : X <;> by_cases y : Y <;> by_cases r : R <;> simp [B, p, q, x, y, r]
    · by_cases x : X <;> by_cases z : Z <;> by_cases r : R <;> simp [B, p, q, x, z, r]
    · simp [B, p, q]
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hP, hQ, hX, hY, hZ, hR, hX', hY', hZ']
    simp only [Lit.b, and_self]

/-- the unsigned comparison: 1 in a subtracting mode when the carry is 0 -/
theorem sltu_val {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) {M C : Prop} [Decidable M] [Decidable C]
    (hM : ev σ (mdSUB ++ mdSUBI) = B M) (hC : σ coutId = B C) : σ sltuId = B (M ∧ ¬C) := by
  have hC' : ev σ (neg (dim coutId)) = B (¬C) := by rw [ev_neg σ h0, ev_dim, hC, B_not]
  apply (eqn_sltu h14).val
  rw [evS_and1 h0, B_all_cons hM, B_all_single hC', B_and]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hM, hC']
  simp only [Lit.b, and_self]

/-- the equality test: 1 when the result of the main adder is 0 -/
theorem eq_val {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) {r : ℕ} (hr : r < 2 ^ 32) (hR : Bits σ rf 32 r) : σ eqId = B (r = 0) := by
  apply (eqn_eq h14).val
  have hb : ∀ i, i < 32 → ev σ (neg (rf i)) = B (¬r.testBit i = true) := fun i hi => by rw [ev_neg σ h0, hR i hi, B_not]
  unfold nots
  rw [evS_and1 h0]
  · congr 1; apply B_congr
    rw [all_row]
    simp only [Nat.zero_add]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      rcases Nat.lt_or_ge i 32 with hi | hi
      · have := h i hi
        rw [hb i hi, B_eq_one] at this
        simpa using this
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hi))
    · intro h i hi
      rw [hb i hi, B_eq_one, h]; simp
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := (mem_row _ _).mp hf
    rw [Nat.zero_add, hb i hi]; exact Lit.b _

/-! ### the comparisons in the modes of the main adder -/

/-- subtracting the second register: the signed, the unsigned and the equality comparison of the two registers -/
theorem compare_SUB {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {a b c : ℕ}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 1) (e4 : ev σ mdSUBI = 0) :
    σ sltId = B ((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = true) ∧ σ sltuId = B (a < b) ∧ σ eqId = B (a = b) := by
  obtain ⟨hR, hC⟩ := adder_SUB h0 h10 h12 ha hb hA hB hI e1 e2 e3 e4
  refine ⟨?_, ?_, ?_⟩
  · rw [slt_val h0 h14 (P := True) (Q := False) (by rw [e3, B_true trivial]) (by rw [e4, B_false id]) (hA 31 (by norm_num))
      (hB 31 (by norm_num)) (hI 31 (by norm_num)) (hR 31 (by norm_num)) (by simp)]
    apply B_congr; rw [slt_iff ha hb]; simp only [true_and, false_and, or_false]
  · rw [sltu_val h0 h14 (M := True) (by rw [ev_append, e3, e4, B_true trivial]; norm_num) hC]
    apply B_congr; simp only [true_and, not_le]
  · rw [eq_val h0 h14 (Nat.mod_lt _ (by positivity)) hR]
    exact B_congr (sub_eq_zero_iff ha hb)

/-- subtracting the constant: the signed, the unsigned and the equality comparison of the first register and the constant -/
theorem compare_SUBI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {a b c : ℕ}
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 1) :
    σ sltId = B ((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 c) = true) ∧ σ sltuId = B (a < c) ∧ σ eqId = B (a = c) := by
  obtain ⟨hR, hC⟩ := adder_SUBI h0 h10 h12 ha hc hA hB hI e1 e2 e3 e4
  refine ⟨?_, ?_, ?_⟩
  · rw [slt_val h0 h14 (P := False) (Q := True) (by rw [e3, B_false id]) (by rw [e4, B_true trivial]) (hA 31 (by norm_num))
      (hB 31 (by norm_num)) (hI 31 (by norm_num)) (hR 31 (by norm_num)) (by simp)]
    apply B_congr; rw [slt_iff ha hc]; simp only [true_and, false_and, false_or]
  · rw [sltu_val h0 h14 (M := True) (by rw [ev_append, e3, e4, B_true trivial]; norm_num) hC]
    apply B_congr; simp only [true_and, not_le]
  · rw [eq_val h0 h14 (Nat.mod_lt _ (by positivity)) hR]
    exact B_congr (sub_eq_zero_iff ha hc)

/-- without a subtracting mode the two order comparisons are 0 -/
theorem compare_none {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) {a b c r : ℕ} {C : Prop} [Decidable C]
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hR : Bits σ rf 32 r) (hC : σ coutId = B C)
    (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 0) : σ sltId = 0 ∧ σ sltuId = 0 := by
  constructor
  · rw [slt_val h0 h14 (P := False) (Q := False) (by rw [e3, B_false id]) (by rw [e4, B_false id]) (hA 31 (by norm_num))
      (hB 31 (by norm_num)) (hI 31 (by norm_num)) (hR 31 (by norm_num)) (by simp)]
    exact B_false (by simp)
  · rw [sltu_val h0 h14 (M := False) (by rw [ev_append, e3, e4, B_false id]; norm_num) hC]
    exact B_false (by simp)

/-! ### the comparisons for one operation -/

/-- SUB, SLT, SLTU and the branches compare the two registers -/
theorem compare_opsSUB {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {u a b c : ℕ}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u)
    (hu : u ∈ opsSUB) :
    σ sltId = B ((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = true) ∧ σ sltuId = B (a < b) ∧ σ eqId = B (a = b) :=
  have d := ops_disjoint.2.2.2.2.1 u hu
  compare_SUB h0 h10 h12 h14 ha hb hA hB hI (by rw [ev_mdADD hm, B_false d.1]) (by rw [ev_mdADDI hm, B_false d.2.1])
    (by rw [ev_mdSUB hm, B_true hu]) (by rw [ev_mdSUBI hm, B_false d.2.2])

/-- SLTI and SLTIU compare the first register with the constant -/
theorem compare_opsSUBI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {u a b c : ℕ}
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u)
    (hu : u ∈ opsSUBI) :
    σ sltId = B ((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 c) = true) ∧ σ sltuId = B (a < c) ∧ σ eqId = B (a = c) :=
  have d := ops_disjoint.2.2.2.2.2 u hu
  compare_SUBI h0 h10 h12 h14 ha hc hA hB hI (by rw [ev_mdADD hm, B_false d.1]) (by rw [ev_mdADDI hm, B_false d.2.1])
    (by rw [ev_mdSUB hm, B_false d.2.2]) (by rw [ev_mdSUBI hm, B_true hu])

/-- every operation that does not subtract: the two order comparisons are 0 -/
theorem compare_others {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {u a b c : ℕ}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (hm : Mark σ u) (hu : u ∉ opsSUB ++ opsSUBI) : σ sltId = 0 ∧ σ sltuId = 0 := by
  simp only [List.mem_append, not_or] at hu
  have e3 : ev σ mdSUB = 0 := by rw [ev_mdSUB hm, B_false hu.1]
  have e4 : ev σ mdSUBI = 0 := by rw [ev_mdSUBI hm, B_false hu.2]
  by_cases h1 : u = uADD
  · subst h1
    obtain ⟨hR, hC⟩ := adder_uADD h0 h10 h12 ha hb hA hB hI hm
    exact compare_none h0 h14 hA hB hI hR hC e3 e4
  by_cases h2 : u ∈ opsADDI
  · obtain ⟨hR, hC⟩ := adder_opsADDI h0 h10 h12 ha hc hA hB hI hm h2
    exact compare_none h0 h14 hA hB hI hR hC e3 e4
  · obtain ⟨hR, hC⟩ := adder_others h0 h10 h12 hA hB hI hm (by
      simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨h1, ⟨h2, hu.1⟩, hu.2⟩)
    exact compare_none h0 h14 hA hB hI hR (C := False) (by rw [hC, B_false id]) e3 e4

/-! ### the same for 32-bit words -/

/-- ADD on 32-bit words -/
theorem word_ADD {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : BitVec 32}
    (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hI : Bits σ imm 32 c.toNat) (hm : Mark σ uADD) :
    Bits σ rf 32 (a + b).toNat := by
  rw [BitVec.toNat_add]; exact (adder_uADD h0 h10 h12 a.isLt b.isLt hA hB hI hm).1

/-- the operations that add the constant, on 32-bit words -/
theorem word_ADDI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : BitVec 32} {u : ℕ}
    (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hI : Bits σ imm 32 c.toNat) (hm : Mark σ u) (hu : u ∈ opsADDI) :
    Bits σ rf 32 (a + c).toNat := by
  rw [BitVec.toNat_add]; exact (adder_opsADDI h0 h10 h12 a.isLt c.isLt hA hB hI hm hu).1

/-- the operations that subtract the second register, on 32-bit words: the difference and the three comparisons -/
theorem word_SUB {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {a b c : BitVec 32} {u : ℕ}
    (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hI : Bits σ imm 32 c.toNat) (hm : Mark σ u) (hu : u ∈ opsSUB) :
    Bits σ rf 32 (a - b).toNat ∧ σ sltId = B (a.slt b = true) ∧ σ sltuId = B (a.ult b = true) ∧ σ eqId = B (a = b) := by
  have h1 := adder_opsSUB h0 h10 h12 a.isLt b.isLt hA hB hI hm hu
  obtain ⟨h2, h3, h4⟩ := compare_opsSUB h0 h10 h12 h14 a.isLt b.isLt hA hB hI hm hu
  refine ⟨?_, ?_, h3.trans (B_congr ?_), h4.trans (B_congr BitVec.toNat_inj)⟩
  · rw [BitVec.toNat_sub, Nat.add_comm]; exact h1.1
  · rw [h2]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [BitVec.ult_iff_lt, BitVec.lt_def]

/-- the operations that subtract the constant, on 32-bit words: the difference and the three comparisons -/
theorem word_SUBI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) {a b c : BitVec 32} {u : ℕ}
    (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hI : Bits σ imm 32 c.toNat) (hm : Mark σ u) (hu : u ∈ opsSUBI) :
    Bits σ rf 32 (a - c).toNat ∧ σ sltId = B (a.slt c = true) ∧ σ sltuId = B (a.ult c = true) ∧ σ eqId = B (a = c) := by
  have h1 := adder_opsSUBI h0 h10 h12 a.isLt c.isLt hA hB hI hm hu
  obtain ⟨h2, h3, h4⟩ := compare_opsSUBI h0 h10 h12 h14 a.isLt c.isLt hA hB hI hm hu
  refine ⟨?_, ?_, h3.trans (B_congr ?_), h4.trans (B_congr BitVec.toNat_inj)⟩
  · rw [BitVec.toNat_sub, Nat.add_comm]; exact h1.1
  · rw [h2]; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [BitVec.ult_iff_lt, BitVec.lt_def]

end Chip
