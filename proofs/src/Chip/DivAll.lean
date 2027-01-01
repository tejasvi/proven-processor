/-
Chip.DivAll: division and remainder, from the digits to the results that the specification asks for, for all pairs of 32-bit values.

A division takes several tokens.  The first says with which digit it starts; each of the next ones says one digit of |a| / |b| (base 16), from the
highest to the lowest; then the result follows.  The first part of this file is about natural numbers only: which number the quotient register
holds after each digit.  The second part joins it with the circuit: with that number in the register the next digit is right, and after the last
digit the signed quotient and the remainder are those of the specification, also for a divisor 0 and for the largest negative number divided by -1.
-/
import Chip.DivDigit
import Chip.RemRight

open scoped BigOperators

namespace Chip

/-! ### the division as a calculation with natural numbers -/

/-- the quotient of `A` and `M` after its digits `0 … k - 1`, the highest first; every digit is 15 if `M` is 0 -/
def quotAt (A M k : ℕ) : ℕ := if M = 0 then 16 ^ k - 1 else A / (16 ^ (8 - k) * M)
/-- digit `k` of the quotient, counted from the highest of eight -/
def digAt (A M k : ℕ) : ℕ := if M = 0 then 15 else A / (16 ^ (7 - k) * M) % 16

theorem digAt_lt (A M k : ℕ) : digAt A M k < 16 := by
  unfold digAt; split_ifs
  · norm_num
  · exact Nat.mod_lt _ (by norm_num)

/-- one more digit -/
theorem quotAt_succ (A M : ℕ) {k : ℕ} (hk : k < 8) : quotAt A M (k + 1) = 16 * quotAt A M k + digAt A M k := by
  unfold quotAt digAt
  by_cases h : M = 0
  · simp only [h, ↓reduceIte]
    have : 0 < 16 ^ k := by positivity
    rw [pow_succ]; omega
  · simp only [h, ↓reduceIte]
    have e : A / (16 ^ (8 - k) * M) = A / (16 ^ (7 - k) * M) / 16 := by
      rw [Nat.div_div_eq_div_mul, show 8 - k = 7 - k + 1 by omega, pow_succ]; congr 1; ring
    rw [show 8 - (k + 1) = 7 - k by omega, e, Nat.div_add_mod]

/-- after `k` digits the number is below `16 ^ k` -/
theorem quotAt_lt {A : ℕ} (hA : A < 16 ^ 8) (M : ℕ) {k : ℕ} (hk : k ≤ 8) : quotAt A M k < 16 ^ k := by
  unfold quotAt; split_ifs with h
  · have : 0 < 16 ^ k := by positivity
    omega
  · rw [Nat.div_lt_iff_lt_mul (by have := Nat.pos_of_ne_zero h; positivity)]
    calc A < 16 ^ 8 := hA
      _ = 16 ^ k * (16 ^ (8 - k) * 1) := by rw [Nat.mul_one, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero h))

/-- the whole quotient -/
theorem quotAt_end (A M : ℕ) : quotAt A M 8 = if M = 0 then 2 ^ 32 - 1 else A / M := by
  unfold quotAt; norm_num

/-- the digits that a quotient does not have can be left out -/
theorem quotAt_zero {A M k0 : ℕ} (h : A < 16 ^ (8 - k0) * M) {k : ℕ} (hk : k ≤ k0) : quotAt A M k = 0 := by
  have hM : M ≠ 0 := by rintro rfl; simp at h
  unfold quotAt; rw [ite_eq_right hM]
  apply Nat.div_eq_of_lt
  exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The number whose digit `i` is the `i`-th last of the `n` digits so far, beginning with digit `k0`, is the quotient after `k0 + n` digits. -/
theorem quotAt_digits {A M k0 : ℕ} (h0 : quotAt A M k0 = 0) {n : ℕ} (hn : k0 + n ≤ 8) :
    num (fun i => if i < n then digAt A M (k0 + (n - 1 - i)) else 0) 8 = quotAt A M (k0 + n) := by
  induction n with
  | zero => simp only [Nat.not_lt_zero, ↓reduceIte, num_const_zero, Nat.add_zero, h0]
  | succ n ih =>
    have ih := ih (by omega)
    have e1 := num_split (fun i => if i < n + 1 then digAt A M (k0 + (n + 1 - 1 - i)) else 0) 1 7
    have e2 : num (fun k => (fun i => if i < n + 1 then digAt A M (k0 + (n + 1 - 1 - i)) else 0) (1 + k)) 7 =
        num (fun i => if i < n then digAt A M (k0 + (n - 1 - i)) else 0) 7 := by
      apply num_congr; intro k _
      by_cases hk : k < n
      · simp only [show 1 + k < n + 1 by omega, hk, ↓reduceIte]; congr 1; omega
      · simp only [show ¬1 + k < n + 1 by omega, hk, ↓reduceIte]
    have e3 : num (fun i => if i < n then digAt A M (k0 + (n - 1 - i)) else 0) 8 =
        num (fun i => if i < n then digAt A M (k0 + (n - 1 - i)) else 0) 7 :=
      num_ext (by norm_num) fun k h1 h2 => ite_eq_right (by omega)
    rw [show 1 + 7 = 8 by norm_num, e2, ← e3, ih] at e1
    rw [e1, ← Nat.add_assoc, quotAt_succ A M (by omega), num_succ, num_zero]
    simp only [Nat.zero_lt_succ, ↓reduceIte]
    rw [show n + 1 - 1 - 0 = n by omega]; ring

/-- the size of an operand of a division: its absolute value, for the signed and the unsigned operations -/
def absV (u a : ℕ) : ℕ := mag (isNeg u a) a

/-- before the first digit that is computed the quotient is 0, whatever the operands are -/
theorem quotAt_start (u : ℕ) {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : quotAt (absV u a) (absV u b) (startK u a b) = 0 := by
  by_cases h : b = 0
  · have h1 : absV u b = 0 := (mag_eq_zero u hb).mpr h
    have h2 : startK u a b = 0 := by unfold startK; rw [ite_eq_left h]
    rw [h1, h2]; simp [quotAt]
  · exact quotAt_zero (startK_right u ha hb h) le_rfl

/-! ### the results of the specification -/

/-- the four operations as the RISC-V specification defines them: rounding towards 0; a divisor 0 gives -1 and the remainder `a` -/
def divSpec (u : ℕ) (a b : BitVec 32) : BitVec 32 :=
  if u = uDIV then (if b = 0 then BitVec.ofInt 32 (-1) else BitVec.ofInt 32 (a.toInt.tdiv b.toInt))
  else if u = uDIVU then (if b = 0 then BitVec.ofInt 32 (-1) else BitVec.ofInt 32 (a.toNat / b.toNat))
  else if u = uREM then (if b = 0 then a else BitVec.ofInt 32 (a.toInt.tmod b.toInt))
  else (if b = 0 then a else BitVec.ofInt 32 (a.toNat % b.toNat))

/-- the whole quotient with its sign -/
def quotW (u : ℕ) (a b : BitVec 32) : BitVec 32 :=
  signedQ (negQ u a.toNat b.toNat) (BitVec.ofNat 32 (quotAt (absV u a.toNat) (absV u b.toNat) 8))

theorem toNat_eq_zero (b : BitVec 32) : b.toNat = 0 ↔ b = 0 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  · rintro rfl; rfl

/-- a divisor 0 -/
theorem quotW_zero (u : ℕ) (a : BitVec 32) : quotW u a 0 = BitVec.ofInt 32 (-1) := by
  have h1 : absV u (0 : BitVec 32).toNat = 0 := (mag_eq_zero u (by norm_num)).mpr rfl
  have h2 : negQ u a.toNat (0 : BitVec 32).toNat = false := by unfold negQ; simp
  unfold quotW
  rw [h1, h2, quotAt_end]
  rfl

/-- the quotient of numbers without sign -/
theorem quotW_unsigned {u : ℕ} (hu : sgn u = false) {a b : BitVec 32} (hb : b ≠ 0) : quotW u a b = BitVec.ofInt 32 (a.toNat / b.toNat) := by
  have hb' : b.toNat ≠ 0 := fun h => hb ((toNat_eq_zero b).mp h)
  have h1 : ∀ x, isNeg u x = false := fun x => by unfold isNeg; rw [hu]; rfl
  have h2 : ∀ x, absV u x = x := fun x => by unfold absV; rw [h1]; simp [mag]
  have h3 : negQ u a.toNat b.toNat = false := by unfold negQ; rw [h1, h1]; rfl
  unfold quotW
  rw [h2, h2, h3, quotAt_end, ite_eq_right hb', ← Int.natCast_ediv, BitVec.ofInt_natCast]
  simp [signedQ]

/-- a signed operand is its size with its sign -/
theorem toInt_size {u : ℕ} (hu : sgn u = true) (a : BitVec 32) :
    a.toInt = if isNeg u a.toNat = true then -((absV u a.toNat : ℕ) : ℤ) else ((absV u a.toNat : ℕ) : ℤ) := by
  have h1 : isNeg u a.toNat = a.msb := by unfold isNeg; rw [hu, Bool.true_and, testBit_msb]
  have hlt := a.isLt
  unfold absV
  rw [toInt_msb, h1]
  cases a.msb
  · simp [mag]
  · simp only [mag, ↓reduceIte]; rw [Nat.cast_sub hlt.le]; push_cast; ring

/-- the signed quotient, rounded towards 0 -/
theorem quotW_signed {u : ℕ} (hu : sgn u = true) {a b : BitVec 32} (hb : b ≠ 0) : quotW u a b = BitVec.ofInt 32 (a.toInt.tdiv b.toInt) := by
  have hb' : b.toNat ≠ 0 := fun h => hb ((toNat_eq_zero b).mp h)
  have hM : absV u b.toNat ≠ 0 := fun h => hb' ((mag_eq_zero u b.isLt).mp h)
  have h3 : negQ u a.toNat b.toNat = (isNeg u a.toNat != isNeg u b.toNat) := by unfold negQ; simp [hb']
  unfold quotW
  rw [h3, quotAt_end, ite_eq_right hM, toInt_size hu a, toInt_size hu b]
  generalize absV u a.toNat = x
  generalize absV u b.toNat = y
  have e : ((x : ℤ)).tdiv (y : ℤ) = ((x / y : ℕ) : ℤ) := (Int.ofNat_tdiv x y)
  cases isNeg u a.toNat <;> cases isNeg u b.toNat <;>
    simp only [↓reduceIte, Bool.false_eq_true, Int.neg_tdiv, Int.tdiv_neg, neg_neg, e, signedQ, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_false]

/-- DIV and DIVU: the quotient is the one of the specification -/
theorem quotW_right {u : ℕ} (hu : u ∈ [uDIV, uDIVU]) (a b : BitVec 32) : quotW u a b = divSpec u a b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · unfold divSpec; rw [ite_eq_left rfl]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, hb, quotW_zero]
    · rw [ite_eq_right hb, quotW_signed (by decide) hb]
  · unfold divSpec; rw [ite_eq_right (by decide), ite_eq_left rfl]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, hb, quotW_zero]
    · rw [ite_eq_right hb, quotW_unsigned (by decide) hb]

theorem ofInt_sub_mul (x y z : ℤ) : BitVec.ofInt 32 (x - y * z) = BitVec.ofInt 32 x - BitVec.ofInt 32 z * BitVec.ofInt 32 y := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul, sub_eq_add_neg, mul_comm (BitVec.ofInt 32 y)]

/-- REM and REMU: `a` minus the quotient times `b` is the remainder of the specification -/
theorem remW_right {u : ℕ} (hu : u ∈ [uREM, uREMU]) (a b : BitVec 32) : a - quotW u a b * b = divSpec u a b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · unfold divSpec; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, hb]; simp
    · rw [ite_eq_right hb, quotW_signed (by decide) hb, Int.tmod_def, ofInt_sub_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  · unfold divSpec; rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, hb]; simp
    · rw [ite_eq_right hb, quotW_unsigned (by decide) hb, Int.emod_def, ofInt_sub_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
        BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

/-- The whole division, as a calculation with natural numbers.  With `A = |a|`, `M = |b|` and the first digit `k0`: the quotient before digit `k0` is 0, each
digit is below 16 and extends the quotient so far, and the quotient after the last digit gives the result of the specification. -/
theorem division_by_digits {u : ℕ} (hu : u ∈ opsDIV) (a b : BitVec 32) :
    startK u a.toNat b.toNat ≤ 8 ∧ quotAt (absV u a.toNat) (absV u b.toNat) (startK u a.toNat b.toNat) = 0 ∧
    (∀ k, k < 8 → digAt (absV u a.toNat) (absV u b.toNat) k < 16 ∧ quotAt (absV u a.toNat) (absV u b.toNat) (k + 1) =
      16 * quotAt (absV u a.toNat) (absV u b.toNat) k + digAt (absV u a.toNat) (absV u b.toNat) k) ∧
    divSpec u a b = if u ∈ [uDIV, uDIVU] then quotW u a b else a - quotW u a b * b := by
  refine ⟨startK_le _ _ _, quotAt_start u a.isLt b.isLt, fun k hk => ⟨digAt_lt _ _ _, quotAt_succ _ _ hk⟩, ?_⟩
  by_cases h : u ∈ [uDIV, uDIVU]
  · rw [ite_eq_left h, quotW_right h]
  · have h' : u ∈ [uREM, uREMU] := by
      have : ∀ v ∈ opsDIV, v ∉ [uDIV, uDIVU] → v ∈ [uREM, uREMU] := by decide
      exact this u hu h
    rw [ite_eq_right h, remW_right h']

/-! ### the circuit -/

theorem absV_lt (u : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : absV u a < 16 ^ 8 := by
  have := mag_lt u ha; unfold absV; norm_num at this ⊢; exact this

namespace DivIn
variable {σ : Val} {u a b q t : ℕ}

/-- One step of the division: with the quotient so far in the register, the four bits are those of the next digit. -/
theorem digit_step (h : DivIn σ u a b q t) (ht : t < 8) (hq : q = quotAt (absV u a) (absV u b) t) (bit : ℕ) :
    ev σ (digitF bit) = B ((digAt (absV u a) (absV u b) t).testBit bit = true) := by
  have hA := absV_lt u h.a_lt
  have hq7 : q % 16 ^ 7 = q := by
    apply Nat.mod_eq_of_lt
    rw [hq]
    exact lt_of_lt_of_le (quotAt_lt hA _ (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have top : topA u a t = absV u a / 16 ^ (7 - t) := by unfold topA absV; rw [ite_eq_left ht]
  have key : 16 * (q * absV u b) ≤ topA u a t ∧ digOf (topA u a t - 16 * (q * absV u b)) (absV u b) = digAt (absV u a) (absV u b) t := by
    rw [top]
    generalize absV u a = x at *
    generalize absV u b = M at *
    by_cases hM : M = 0
    · subst hM; simp [digOf, digAt]
    · have hp : 0 < M := Nat.pos_of_ne_zero hM
      set H := x / 16 ^ (7 - t) with hH
      have e1 : q = H / (16 * M) := by
        rw [hq]; unfold quotAt; rw [ite_eq_right hM, hH, Nat.div_div_eq_div_mul, show 8 - t = 7 - t + 1 by omega, pow_succ]; congr 1; ring
      have e2 : 16 * (q * M) = 16 * M * (H / (16 * M)) := by rw [e1]; ring
      have e3 : H - 16 * M * (H / (16 * M)) = H % (16 * M) := by have := Nat.div_add_mod H (16 * M); omega
      rw [e2, e3]
      refine ⟨Nat.mul_div_le _ _, ?_⟩
      unfold digOf digAt
      rw [ite_eq_right hM, ite_eq_right hM, Nat.mod_mul_left_div_self, hH, Nat.div_div_eq_div_mul]
      have := Nat.mod_lt (x / (16 ^ (7 - t) * M)) (show 0 < 16 by norm_num)
      omega
  have := h.digit_right (by rw [hq7]; exact key.1) bit
  rw [hq7] at this
  rw [this]
  exact B_congr (by rw [show mag (isNeg u b) b = absV u b from rfl, key.2])

/-- without a digit mark and with an empty register the four bits are those of 0, or of 15 if the divisor is 0 -/
theorem digit_none (h : DivIn σ u a b q t) (ht : 8 ≤ t) (hq : q % 16 ^ 7 = 0) (bit : ℕ) :
    ev σ (digitF bit) = B ((if b = 0 then 15 else 0).testBit bit = true) := by
  have top : topA u a t = 0 := by unfold topA; rw [ite_eq_right (by omega)]
  have := h.digit_right (by rw [hq, Nat.zero_mul, Nat.mul_zero]; exact Nat.zero_le _) bit
  rw [this, hq, top]
  apply B_congr
  unfold digOf
  by_cases hb : b = 0
  · rw [ite_eq_left ((mag_eq_zero u h.b_lt).mpr hb), ite_eq_left hb]
  · rw [ite_eq_right (fun x => hb ((mag_eq_zero u h.b_lt).mp x)), ite_eq_right hb]; simp

/-- the bits of the digit's place, as the last part reads them -/
theorem place (h : DivIn σ u a b q t) (bit : ℕ) : ev σ (digitNo bit) = B (t < 8 ∧ t.testBit bit = true) := by
  unfold digitNo
  rw [ev_cat]
  have term : ∀ k ∈ Finset.range 8, ev σ (bif Nat.beq (k / 2 ^ bit % 2) 1 then kk k else []) = B (k = t ∧ k / 2 ^ bit % 2 = 1) := by
    intro k hk
    by_cases hh : k / 2 ^ bit % 2 = 1
    · rw [beqT hh, Bool.cond_true, h.digit k (Finset.mem_range.mp hk)]; apply B_congr; simp [hh]
    · rw [beqF hh, Bool.cond_false, ev_nil, B_false fun x => hh x.2]
  rw [Finset.sum_congr rfl term, sum_mark (fun k => k / 2 ^ bit % 2 = 1)]
  apply B_congr
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]

/-- whether a digit is computed -/
theorem has_digit (h : DivIn σ u a b q t) : ev σ digitNext = B (t < 8) := by
  unfold digitNext
  rw [ev_sum_row]
  have term : ∀ k ∈ Finset.range 8, ev σ (kk (0 + k)) = B (k = t ∧ True) := by
    intro k hk; rw [Nat.zero_add, h.digit k (Finset.mem_range.mp hk)]; exact B_congr (by simp)
  rw [Finset.sum_congr rfl term, sum_mark (fun _ => True)]; exact B_congr (by simp)

end DivIn

/-- a register that holds one digit in each of its eight places holds the number that they make -/
theorem bits_of_digits {σ : Val} {f d : ℕ → _} (hd : ∀ i, i < 8 → d i < 16)
    (h : ∀ i, i < 8 → ∀ bit, bit < 4 → ev σ (f (4 * i + bit)) = B ((d i).testBit bit = true)) : Bits σ f 32 (num d 8) := by
  have lt : ∀ k, k ≤ 8 → num d k < 16 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [num_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Nat.mul_le_mul_right (16 ^ k) (show d k ≤ 15 by have := hd k (by omega); omega)
      rw [num_succ, pow_succ]; omega
  intro i hi
  have e : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have := h (i / 4) (by omega) (i % 4) (Nat.mod_lt _ (by norm_num))
  rw [e] at this
  rw [this]; apply B_congr
  conv_rhs => rw [← e, testBit_digit _ _ (Nat.mod_lt _ (by norm_num)), num_digit d (show i / 4 < 8 by omega),
    Nat.div_eq_of_lt (lt _ (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hd _ (by omega))]

/-- DIV and DIVU: with the whole quotient in the register, the signed quotient is the result of the specification, for all operands. -/
theorem word_DIV {σ : Val} {u q t : ℕ} {a b : BitVec 32} (h : DivIn σ u a.toNat b.toNat q t) (hu : u ∈ [uDIV, uDIVU])
    (hq : q = quotAt (absV u a.toNat) (absV u b.toNat) 8) : Bits σ (d1 qsId) 32 (divSpec u a b).toNat := by
  have hlt : q < 2 ^ 32 := by
    have := quotAt_lt (absV_lt u a.isLt) (absV u b.toNat) (le_refl 8)
    rw [hq]; norm_num at this ⊢; exact this
  have hQ : Bits σ quo 32 (BitVec.ofNat 32 q).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h.quot
  have key := quot_bits h.one h.e10 h.e12 h.opA h.opB hQ h.mark
  rw [← quotW_right hu a b]
  unfold quotW; rw [← hq]; exact key

/-- REM and REMU: with the whole quotient in the register, the multiplier gives the remainder of the specification, for all operands. -/
theorem word_REM {σ : Val} {u q t : ℕ} {a b : BitVec 32} (h : DivIn σ u a.toNat b.toNat q t) (hu : u ∈ [uREM, uREMU])
    (hq : q = quotAt (absV u a.toNat) (absV u b.toNat) 8) : Bits σ (d1 mresId) 32 (divSpec u a b).toNat := by
  have hlt : q < 2 ^ 32 := by
    have := quotAt_lt (absV_lt u a.isLt) (absV u b.toNat) (le_refl 8)
    rw [hq]; norm_num at this ⊢; exact this
  have hQ : Bits σ quo 32 (BitVec.ofNat 32 q).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h.quot
  have key := rem_bits h.one h.e10 h.e12 h.e14 h.e16 h.e18 h.opA h.opB hQ h.mark hu
  rw [← remW_right hu a b]
  unfold quotW; rw [← hq]; exact key

end Chip
