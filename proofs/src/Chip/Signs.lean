/-
Chip.Signs: the signs and the sizes of the operands of a division, for all values.

DIV and REM read their operands as signed numbers.  The circuit works with the sizes |a| and |b|: the complement of a negative number plus one.
The complement is made bit by bit; the one that is still missing is added later, in the lowest digit.
-/
import Chip.Says
import Chip.MulCols

open scoped BigOperators

namespace Chip

/-- DIV and REM read their operands as signed numbers -/
def sgn (u : ℕ) : Bool := decide (u ∈ [uDIV, uREM])
/-- the operation is signed and the 32-bit number is negative -/
def isNeg (u a : ℕ) : Bool := sgn u && a.testBit 31
/-- the quotient is negative: exactly one operand is negative, and the divisor is not 0 -/
def negQ (u a b : ℕ) : Bool := (isNeg u a != isNeg u b) && !decide (b = 0)
/-- the complement of a negative number, the number itself otherwise -/
def inv (s : Bool) (a : ℕ) : ℕ := if s then 2 ^ 32 - (a + 1) else a
/-- the size of a number: `2 ^ 32 - a` if it is negative -/
def mag (s : Bool) (a : ℕ) : ℕ := if s then 2 ^ 32 - a else a

theorem mag_eq (s : Bool) {a : ℕ} (ha : a < 2 ^ 32) : mag s a = inv s a + if s then 1 else 0 := by
  unfold mag inv; cases s
  · simp
  · simp only [↓reduceIte]; omega

theorem inv_lt (s : Bool) {a : ℕ} (ha : a < 2 ^ 32) : inv s a < 2 ^ 32 := by unfold inv; cases s <;> simp <;> omega
theorem mag_le (s : Bool) {a : ℕ} (ha : a < 2 ^ 32) : mag s a ≤ 2 ^ 32 := by unfold mag; split_ifs <;> omega

/-- a negative number is at least `2 ^ 31`, so its size is at most `2 ^ 31`; every size fits into 32 bits -/
theorem mag_lt (u : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : mag (isNeg u a) a < 2 ^ 32 := by
  unfold mag isNeg
  cases hs : sgn u
  · simpa using ha
  · cases h : a.testBit 31
    · simpa using ha
    · simp only [Bool.and_self, ↓reduceIte]
      rcases Nat.eq_zero_or_pos a with rfl | hp
      · simp at h
      · omega

theorem mag_eq_zero (u : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : mag (isNeg u a) a = 0 ↔ a = 0 := by
  unfold mag isNeg
  cases hs : sgn u
  · simp
  · cases h : a.testBit 31
    · simp
    · simp only [Bool.and_self, ↓reduceIte]
      constructor
      · intro hh; omega
      · rintro rfl; simp at h

theorem testBit_inv (s : Bool) {a i : ℕ} (ha : a < 2 ^ 32) (hi : i < 32) : (inv s a).testBit i = (a.testBit i != s) := by
  unfold inv; cases s
  · simp
  · simp only [↓reduceIte, Bool.bne_true]
    rw [Nat.testBit_two_pow_sub_succ ha, decide_eq_true hi, Bool.true_and]

variable {σ : Val} {u a b : ℕ}

theorem ev_signedF (hm : Mark σ u) : ev σ signedF = B (sgn u = true) := by
  unfold signedF; rw [ev_anyOf hm _ (by decide) (by decide)]; exact B_congr (by simp [sgn])

/-- the first operand is negative -/
theorem sa_val (h0 : σ 0 = 1) (hm : Mark σ u) (E : Eqns σ nodes10) (ha : Bits σ A 32 a) : σ saId = B (isNeg u a = true) := by
  have hn : (⟨saId, tAnd [signedF, A 31], 0⟩ : Node) ∈ nodes10 := by
    simp only [nodes10, List.mem_append, List.mem_cons, true_or, or_true]
  refine (E _ hn).val ?_
  rw [((Says.one (ha 31 (by norm_num))).cons (ev_signedF hm)).gate h0]
  rw [Int.cast_one, one_mul]; congr 1; apply B_congr; simp [isNeg]

/-- the divisor is negative -/
theorem sb_val (h0 : σ 0 = 1) (hm : Mark σ u) (E : Eqns σ nodes10) (hb : Bits σ Bf 32 b) : σ sbId = B (isNeg u b = true) := by
  have hn : (⟨sbId, tAnd [signedF, Bf 31], 0⟩ : Node) ∈ nodes10 := by
    simp only [nodes10, List.mem_append, List.mem_cons, true_or, or_true]
  refine (E _ hn).val ?_
  rw [((Says.one (hb 31 (by norm_num))).cons (ev_signedF hm)).gate h0]
  rw [Int.cast_one, one_mul]; congr 1; apply B_congr; simp [isNeg]

/-- the divisor is 0 -/
theorem bz_val (h0 : σ 0 = 1) (E : Eqns σ nodes10) (hb : Bits σ Bf 32 b) (hb32 : b < 2 ^ 32) : σ bzId = B (b = 0) := by
  have hn : (⟨bzId, tAnd (nots Bf 0 32), 0⟩ : Node) ∈ nodes10 := by
    simp only [nodes10, List.mem_append, List.mem_cons, true_or, or_true]
  refine (E _ hn).val ?_
  rw [(Says.nots h0 hb 0 32 (by norm_num)).gate h0, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb32]
  rw [Int.cast_one, one_mul]

/-- the sign of the quotient -/
theorem sigma_val (h0 : σ 0 = 1) (hm : Mark σ u) (E : Eqns σ nodes10) (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hb32 : b < 2 ^ 32) :
    σ sigmaId = B (negQ u a b = true) := by
  have hn : (⟨sigmaId, tAnd [signedF, A 31, neg (Bf 31)] ++ tAnd ([signedF, A 31] ++ nots Bf 0 32) (-1) ++
      tAnd [signedF, neg (A 31), Bf 31], 0⟩ : Node) ∈ nodes10 := by
    simp only [nodes10, List.mem_append, List.mem_cons, true_or, or_true]
  have hs := ev_signedF hm
  have h1 := ha 31 (by norm_num)
  have h2 := hb 31 (by norm_num)
  refine (E _ hn).val ?_
  rw [evS_append, evS_append, (((Says.one (Says.ev_not h0 h2)).cons h1).cons hs).gate h0,
    (((Says.one h1).cons hs).append (Says.nots h0 hb 0 32 (by norm_num))).gate h0,
    (((Says.one h2).cons (Says.ev_not h0 h1)).cons hs).gate h0, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hb32]
  unfold negQ isNeg
  by_cases hz : b = 0
  · subst hz
    cases sgn u <;> cases a.testBit 31 <;> simp [B]
  · cases sgn u <;> cases a.testBit 31 <;> cases b.testBit 31 <;> simp [B, hz]

/-- the complement of a negative divisor, bit by bit -/
theorem bp_bits (h0 : σ 0 = 1) (hm : Mark σ u) (E : Eqns σ nodes10) (hb : Bits σ Bf 32 b) (hb32 : b < 2 ^ 32) :
    Bits σ (d1 bpId) 32 (inv (isNeg u b) b) := by
  have hE : Eqns σ (cat 32 fun i => [⟨bpId i, tAnd [Bf i] ++ tAnd [Bf i, signedF, Bf 31] (-1) ++ tAnd [neg (Bf i), signedF, Bf 31], 0⟩]) :=
    E.of_mem fun x hx => by simp only [nodes10, List.mem_append, hx, true_or, or_true]
  intro i hi
  have hs := ev_signedF hm
  have h1 := hb i hi
  have h2 := hb 31 (by norm_num)
  unfold d1; rw [ev_dim]
  refine (Eqns.cat.mp hE i hi _ (List.mem_singleton.mpr rfl)).val ?_
  rw [evS_append, evS_append, (Says.one h1).gate h0, (((Says.one h2).cons hs).cons h1).gate h0,
    (((Says.one h2).cons hs).cons (Says.ev_not h0 h1)).gate h0, testBit_inv _ hb32 hi]
  unfold isNeg
  cases sgn u <;> cases b.testBit i <;> cases b.testBit 31 <;> simp [B]

end Chip
