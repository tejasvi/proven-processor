/-
Chip.MulRight: the four multiplications, for all pairs of 32-bit values.

The columns of the multiplier add up to the product of the operands as numbers without sign, plus the corrections of the signed operations: a
negative first operand `a` stands for `a - 2^32`, so `2^32 * b` has to be taken away; the circuit adds its complement in the high half.  The 64 result
bits are those of the product of the two numbers that the operation reads.
-/
import Chip.DigitSums
import Chip.Signs

open scoped BigOperators

namespace Chip

/-! ### the last adder of the multiplier -/

theorem eqns_mul1 {σ : Val} (I : Eqns σ nodes16) : ∀ k, k < 16 → Eqns σ (stage1 mulBase mulForms 30 k) :=
  Eqns.cat.mp (I.of_mem fun x hx => by simp only [nodes16, List.mem_append, hx, true_or])

theorem eqns_mul2 {σ : Val} (K : Eqns σ nodes18) : Eqns σ (stage2 mulBase mresId mcoutId 16) :=
  K.of_mem fun x hx => by simp only [nodes18, List.mem_append, hx, true_or]

/-- a column's own digit and the carry of the column below, as a form -/
def subF (e : Form) (c : ℕ → ℕ) (k : ℕ) : Form := e ++ smul (-16) (dim (c k)) ++ bif Nat.beq k 0 then [] else dim (c (k - 1))

theorem mulForms_low {k : ℕ} (hk : k < 8) : mulForms k = [(subF (colM k) mcId k, [mulAny]), (subF (remP k) rpcId k, [remc, dim sigmaId]),
    (subF (remM k) rmcId k, [remc, neg (dim sigmaId)])] := by
  have : Nat.blt k 8 = true := by rw [Nat.blt_eq]; exact hk
  unfold mulForms; rw [this]; rfl

theorem mulForms_high {k : ℕ} (hk : 8 ≤ k) : mulForms k = [(subF (colM k) mcId k, [mulAny])] := by
  have : Nat.blt k 8 = false := by
    cases h : Nat.blt k 8
    · rfl
    · rw [Nat.blt_eq] at h; omega
  unfold mulForms; rw [this]; rfl

/-- a multiplication chooses the columns of the product in every place -/
theorem MulU.sel_mul {σ : Val} {u a b q : ℕ} (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (hs : Bool01 σ (dim sigmaId)) (hu : u ∈ opsMUL) {k : ℕ} (hk : k < 16) : Sel σ 30 (digSum (colMN u a b q) k) (mulForms k) := by
  have ent := h.entries E F G hs k hk
  have hall : All σ [mulAny] := all_single (by rw [h.evMulAny, B_true hu])
  have hr : ev σ remc = 0 := by
    have : ∀ v ∈ opsMUL, v ∉ [uREM, uREMU] := by decide
    rw [h.evRemc, B_false (this u hu)]
  have hv : ev σ (subF (colM k) mcId k) = ((digSum (colMN u a b q) k : ℕ) : ℚ) :=
    ev_sub _ mcId k (colMN u a b q) (h.ev_colM E F k hk) fun j hj => h.mc E F G j (by omega)
  have off : ∀ (l : List Form), remc ∈ l → ¬All σ l := fun l hl => not_all_of σ hl (by rw [hr]; norm_num)
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · rw [mulForms_low h8] at ent ⊢
    refine Sel.head (ent _ (by simp)).1 hall hv ?_
    intro e he
    refine ⟨(ent e (List.mem_cons_of_mem _ he)).1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact off _ (by simp)
  · rw [mulForms_high h8] at ent ⊢
    exact Sel.head (ent _ (by simp)).1 hall hv (Idle.nil _ _)

/-! ### the sum of the columns -/

/-- the first operand counts as a signed number for MULH and MULHSU, the second one for MULH -/
def corrA (u a : ℕ) : Prop := a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU]
def corrB (u b : ℕ) : Prop := b.testBit 31 = true ∧ u = uMULH
instance (u a : ℕ) : Decidable (corrA u a) := by unfold corrA; infer_instance
instance (u b : ℕ) : Decidable (corrB u b) := by unfold corrB; infer_instance

theorem num_comp {b : ℕ} (hb : b < 2 ^ 32) (c : Prop) [Decidable c] :
    num (fun j => if c then 15 - dg b j else 0) 8 + (if c then 1 else 0) = if c then 2 ^ 32 - b else 0 := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
    have := num_hexInv b 8
    rw [Nat.mod_eq_of_lt (show b < 16 ^ 8 by norm_num at hb ⊢; exact hb)] at this
    have e : num (fun j => 15 - dg b j) 8 = num (fun k => 15 - hex b k) 8 := rfl
    rw [e]; norm_num at this ⊢; omega
  · simp only [h, ↓reduceIte, num_const_zero]

/-- all columns together: the product and the two corrections -/
theorem num_colMN {u a b q : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hq : q < 2 ^ 32) : num (colMN u a b q) 16 =
    fac u a q * b + 2 ^ 32 * ((if corrA u a then 2 ^ 32 - b else 0) + if corrB u b then 2 ^ 32 - a else 0) := by
  have hf : fac u a q < 2 ^ 32 := by unfold fac; split_ifs <;> assumption
  have e : num (colMN u a b q) 16 = num (colN (fac u a q) b) 16 +
      num (fun k => if 8 ≤ k ∧ k - 8 < 8 then caN u a b (k - 8) + cbN u a b (k - 8) else 0) 16 + num (fun k => if k = 8 then p1N u a b else 0) 16 := by
    rw [← num_add, ← num_add]
    apply num_congr
    intro k hk
    have h9 : (8 ≤ k ∧ k - 8 < 8) = (8 ≤ k) := propext (by omega)
    simp only [colMN, h9]
  have e2 : num (fun k => if k = 8 then p1N u a b else 0) 16 = 2 ^ 32 * p1N u a b := by
    simp [num]; ring
  rw [e, colN_sum hf hb, num_place (fun j => caN u a b j + cbN u a b j) (by norm_num), num_add, e2]
  have h1 := num_comp hb (corrA u a)
  have h2 := num_comp ha (corrB u b)
  have r1 : num (caN u a b) 8 = num (fun j => if corrA u a then 15 - dg b j else 0) 8 := rfl
  have r2 : num (cbN u a b) 8 = num (fun j => if corrB u b then 15 - dg a j else 0) 8 := rfl
  have r3 : p1N u a b = (if corrA u a then 1 else 0) + if corrB u b then 1 else 0 := rfl
  rw [← h1, ← h2, r1, r2, r3]; norm_num; ring

/-! ### the result -/

/-- the number that the operation reads from its first operand, and from its second -/
def readA (u : ℕ) (a : BitVec 32) : ℤ := if u ∈ [uMULH, uMULHSU] then a.toInt else a.toNat
def readB (u : ℕ) (b : BitVec 32) : ℤ := if u = uMULH then b.toInt else b.toNat

theorem testBit_msb (a : BitVec 32) : a.toNat.testBit 31 = a.msb := by rw [BitVec.testBit_toNat, BitVec.msb_eq_getLsbD_last]

/-- the signed reading of a 32-bit word -/
theorem toInt_msb (a : BitVec 32) : a.toInt = (a.toNat : ℤ) - if a.msb = true then 4294967296 else 0 := by
  have h := BitVec.toInt_eq_msb_cond a
  cases hm : a.msb
  · rw [hm] at h; simpa using h
  · rw [hm] at h; simpa using h

theorem readA_eq (u : ℕ) (a : BitVec 32) : readA u a = (a.toNat : ℤ) - if corrA u a.toNat then 4294967296 else 0 := by
  have e : corrA u a.toNat ↔ a.msb = true ∧ u ∈ [uMULH, uMULHSU] := by unfold corrA; rw [testBit_msb]
  unfold readA
  by_cases h2 : u ∈ [uMULH, uMULHSU]
  · rw [ite_eq_left h2, toInt_msb, if_congr (e.trans ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩) rfl rfl]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (e.mp h).2, sub_zero]

theorem readB_eq (u : ℕ) (b : BitVec 32) : readB u b = (b.toNat : ℤ) - if corrB u b.toNat then 4294967296 else 0 := by
  have e : corrB u b.toNat ↔ b.msb = true ∧ u = uMULH := by unfold corrB; rw [testBit_msb]
  unfold readB
  by_cases h2 : u = uMULH
  · rw [ite_eq_left h2, toInt_msb, if_congr (e.trans ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩) rfl rfl]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (e.mp h).2, sub_zero]

/-- the product with its corrections is the product of the two numbers that the operation reads, modulo `2 ^ 64` -/
theorem product_mod (u : ℕ) (a b : BitVec 32) :
    (a.toNat * b.toNat + 2 ^ 32 * ((if corrA u a.toNat then 2 ^ 32 - b.toNat else 0) + if corrB u b.toNat then 2 ^ 32 - a.toNat else 0)) % 2 ^ 64 =
      (BitVec.ofInt 64 (readA u a * readB u b)).toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_ofInt, readA_eq, readB_eq]
  generalize a.toNat = x at *
  generalize b.toNat = y at *
  have key : ∀ (T : ℕ) (z k : ℤ), (T : ℤ) = z + 2 ^ 64 * k → T % 2 ^ 64 = (z % ((2 ^ 64 : ℕ) : ℤ)).toNat := by
    intro T z k h
    have : z % ((2 ^ 64 : ℕ) : ℤ) = ((T % 2 ^ 64 : ℕ) : ℤ) := by
      rw [Int.natCast_mod, h]; push_cast; rw [Int.add_mul_emod_self_left]
    rw [this, Int.toNat_natCast]
  by_cases h1 : corrA u x <;> by_cases h2 : corrB u y <;> simp only [h1, h2, ↓reduceIte]
  · apply key _ _ 1; push_cast [Nat.cast_sub hb.le, Nat.cast_sub ha.le]; ring
  · apply key _ _ 1; push_cast [Nat.cast_sub hb.le]; ring
  · apply key _ _ 1; push_cast [Nat.cast_sub ha.le]; ring
  · apply key _ _ 0; push_cast; ring

/-- The 64 result bits of a multiplication are those of the product of the two numbers that the operation reads, for all operands. -/
theorem mul_bits {σ : Val} {u : ℕ} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q) (hm : Mark σ u)
    (hu : u ∈ opsMUL) : Bits σ (d1 mresId) 64 (BitVec.ofInt 64 (readA u a * readB u b)).toNat := by
  -- the quotient register is not used by a multiplication; its number may be taken below 2^32
  obtain ⟨q', hq', hQ'⟩ := exists_bits σ quo 32 fun i hi => hQ.bool hi
  have h := mulU_of h0 hm hA hB hQ'
  have hs : Bool01 σ (dim sigmaId) := by
    unfold Bool01; rw [ev_dim, sigma_val h0 hm E hA hB b.isLt]
    by_cases hh : negQ u a.toNat b.toNat = true
    · right; exact B_true hh
    · left; exact B_false hh
  have key := (adder_mixed h0 le_rfl (eqns_mul1 I) (eqns_mul2 K) fun k hk => Or.inl (h.sel_mul E F G hs hu hk)).1
  have hf : fac u a.toNat q' = a.toNat := by
    have : ∀ v ∈ opsMUL, v ∉ opsDIV := by decide
    unfold fac; rw [ite_eq_right (this u hu)]
  intro i hi
  unfold d1
  rw [ev_dim, key i (by omega)]
  apply B_congr
  rw [testBit_of_mod (n := 64) (b := (BitVec.ofInt 64 (readA u a * readB u b)).toNat) _ hi]
  have := num_digSum_mod (colMN u a.toNat b.toNat q') 16
  rw [show (16 : ℕ) ^ 16 = 2 ^ 64 by norm_num] at this
  rw [this, num_colMN a.isLt b.isLt hq', hf, product_mod, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- the low word of a 64-bit number -/
theorem ofInt_low (z : ℤ) {i : ℕ} (hi : i < 32) : (BitVec.ofInt 64 z).toNat.testBit i = (BitVec.ofInt 32 z).toNat.testBit i := by
  apply testBit_of_mod (n := 32) _ hi
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]; norm_num; omega

/-- the high word of a 64-bit number -/
theorem ofInt_high (z : ℤ) {i : ℕ} (hi : i < 32) :
    (BitVec.ofInt 64 z).toNat.testBit (i + 32) = (BitVec.ofInt 32 (z / 2 ^ 32)).toNat.testBit i := by
  rw [← Nat.testBit_div_two_pow]
  apply testBit_of_mod (n := 32) _ hi
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]; norm_num; omega

/-- MUL: the low word of the product, for all operands -/
theorem word_MUL {σ : Val} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q)
    (hm : Mark σ uMUL) : Bits σ (d1 mresId) 32 (a * b).toNat := by
  intro i hi
  rw [mul_bits h0 E F G I K hA hB hQ hm (by decide) i (by omega), ofInt_low _ hi]
  have : BitVec.ofInt 32 (readA uMUL a * readB uMUL b) = a * b := by
    have r : readA uMUL a * readB uMUL b = ((a.toNat * b.toNat : ℕ) : ℤ) := by
      unfold readA readB; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; push_cast; rfl
    rw [r, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_mul]
  rw [this]

/-- the high word of the multiplier -/
theorem mul_high {σ : Val} {u : ℕ} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q)
    (hm : Mark σ u) (hu : u ∈ opsMUL) :
    Bits σ (fun i => dim (mresId (i + 32))) 32 (BitVec.ofInt 32 (readA u a * readB u b / 2 ^ 32)).toNat := by
  intro i hi
  rw [← ofInt_high _ hi]
  exact mul_bits h0 E F G I K hA hB hQ hm hu (i + 32) (by omega)

/-- MULH: the high word of the product of the two signed numbers, for all operands -/
theorem word_MULH {σ : Val} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q)
    (hm : Mark σ uMULH) :
    Bits σ (fun i => dim (mresId (i + 32))) 32 (BitVec.ofInt 32 (a.toInt * b.toInt / 2 ^ 32)).toNat := by
  have r1 : readA uMULH a = a.toInt := by unfold readA; rw [ite_eq_left (by decide)]
  have r2 : readB uMULH b = b.toInt := by unfold readB; rw [ite_eq_left rfl]
  have key := mul_high h0 E F G I K hA hB hQ hm (by decide)
  rw [r1, r2] at key; exact key

/-- MULHSU: the high word of the product of the signed first and the unsigned second number, for all operands -/
theorem word_MULHSU {σ : Val} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q)
    (hm : Mark σ uMULHSU) :
    Bits σ (fun i => dim (mresId (i + 32))) 32 (BitVec.ofInt 32 (a.toInt * b.toNat / 2 ^ 32)).toNat := by
  have r1 : readA uMULHSU a = a.toInt := by unfold readA; rw [ite_eq_left (by decide)]
  have r2 : readB uMULHSU b = b.toNat := by unfold readB; rw [ite_eq_right (by decide)]
  have key := mul_high h0 E F G I K hA hB hQ hm (by decide)
  rw [r1, r2] at key; exact key

/-- MULHU: the high word of the product of the two unsigned numbers, for all operands -/
theorem word_MULHU {σ : Val} {a b : BitVec 32} {q : ℕ} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q)
    (hm : Mark σ uMULHU) :
    Bits σ (fun i => dim (mresId (i + 32))) 32 (BitVec.ofInt 32 (a.toNat * b.toNat / 2 ^ 32)).toNat := by
  have r1 : readA uMULHU a = a.toNat := by unfold readA; rw [ite_eq_right (by decide)]
  have r2 : readB uMULHU b = b.toNat := by unfold readB; rw [ite_eq_right (by decide)]
  have key := mul_high h0 E F G I K hA hB hQ hm (by decide)
  rw [r1, r2] at key; exact key

end Chip
