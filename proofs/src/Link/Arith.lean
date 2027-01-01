import Link.Regs

/-!
# The arithmetic of the two sides

The official model computes with integers of any size and cuts out bits; `Step32.alu` uses 32-bit operations.  Here are the equalities.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1

namespace Link

/-- Cutting the low bits out of an integer. -/
theorem slice_int {v : Nat} (n : Int) : get_slice_int v n 0 = BitVec.ofInt v n := by
  unfold get_slice_int
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.zero_add]
  have h2 : ((2 ^ (v + 1) : Nat) : Int) = 2 ^ v * 2 := by rw [Nat.pow_succ]; norm_cast
  have hv : (0 : Int) < 2 ^ v := by exact_mod_cast Nat.two_pow_pos v
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [h2]; omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by push_cast; omega))]
  exact Int.emod_emod_of_dvd n (by rw [h2]; push_cast; exact Int.dvd_mul_right _ _)

theorem bits_trunc {v : Nat} (n : Int) : to_bits_truncate (l := v) n = BitVec.ofInt v n := slice_int n

theorem wide_low (n : Int) : Sail.BitVec.extractLsb (BitVec.ofInt 64 n) 31 0 = BitVec.ofInt 32 n := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.extractLsb' 0 32 (BitVec.ofInt 64 n)).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  omega

theorem wide_high (n : Int) : Sail.BitVec.extractLsb (BitVec.ofInt 64 n) 63 32 = BitVec.ofInt 32 (n / 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.extractLsb' 32 32 (BitVec.ofInt 64 n)).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  omega

theorem low5 (b : BitVec 32) : (Sail.BitVec.extractLsb b 4 0).toNat = b.toNat % 32 := by
  show (BitVec.extractLsb' 0 5 b).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem sll_eq (a b : BitVec 32) : shift_bits_left a (Sail.BitVec.extractLsb b 4 0) = a <<< (b.toNat % 32) := by
  unfold shift_bits_left; rw [BitVec.shiftLeft_eq', low5]

theorem srl_eq (a b : BitVec 32) : shift_bits_right a (Sail.BitVec.extractLsb b 4 0) = a >>> (b.toNat % 32) := by
  unfold shift_bits_right; rw [BitVec.ushiftRight_eq', low5]

theorem sra_eq (a b : BitVec 32) : shift_bits_right_arith a (Sail.BitVec.extractLsb b 4 0) = a.sshiftRight (b.toNat % 32) := by
  unfold shift_bits_right_arith; simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, Int.toNat_natCast, low5]

theorem flag (c : Prop) [Decidable c] (d : Bool) (h : d = decide c) : (zero_extend (m := 32) (bool_to_bit d) : BitVec 32) = if c then 1 else 0 := by
  subst h; by_cases hc : c <;> simp [hc] <;> rfl

theorem slt_eq (a b : BitVec 32) : (zero_extend (m := 32) (bool_to_bit (zopz0zI_s a b)) : BitVec 32) = if a.toInt < b.toInt then 1 else 0 :=
  flag _ _ rfl

theorem sltu_eq (a b : BitVec 32) : (zero_extend (m := 32) (bool_to_bit (zopz0zI_u a b)) : BitVec 32) = if a.toNat < b.toNat then 1 else 0 :=
  flag _ _ (by simp [zopz0zI_u, BitVec.toNatInt])

theorem mul_eq (a b : BitVec 32) : BitVec.ofInt 32 (a.toInt * b.toInt) = a * b := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem div_bound (a b : BitVec 32) : a.toInt.tdiv b.toInt ≤ 2 ^ 31 := by
  have h1 : (a.toInt.tdiv b.toInt).natAbs ≤ a.toInt.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt a
  omega

/-- The signed quotient with the official treatment of the one overflow. -/
theorem quot_eq (a b : BitVec 32) :
    BitVec.ofInt 32 (if (2 : Int) ^ 31 ≤ a.toInt.tdiv b.toInt then -(2 ^ 31) else a.toInt.tdiv b.toInt) = BitVec.ofInt 32 (a.toInt.tdiv b.toInt) := by
  split
  · next h' =>
    have : a.toInt.tdiv b.toInt = 2 ^ 31 := by have := div_bound a b; omega
    rw [this]; decide
  · rfl

theorem toInt_zero_iff (b : BitVec 32) : b.toInt = 0 ↔ b = 0#32 := by
  constructor
  · intro h; exact BitVec.eq_of_toInt_eq (by rw [h]; rfl)
  · rintro rfl; rfl

theorem toNat_zero_iff (b : BitVec 32) : (b.toNat : Int) = 0 ↔ b = 0#32 := by
  constructor
  · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)
  · rintro rfl; rfl

theorem sext_self (v : BitVec 32) : (sign_extend (m := 32) v : BitVec 32) = v := by
  unfold sign_extend Sail.BitVec.signExtend; exact BitVec.signExtend_eq v

theorem mul_low (a b : BitVec 32) : (mult_to_bits_half (l := 32) .Signed .Signed a b .Low : BitVec 32) = a * b := by
  rw [← mul_eq, ← wide_low]
  show BitVec.setWidth 32 (Sail.BitVec.extractLsb (to_bits_truncate (l := 64) (a.toInt * b.toInt)) 31 0) = _
  rw [bits_trunc, BitVec.setWidth_eq]

theorem mulh_eq (a b : BitVec 32) : (mult_to_bits_half (l := 32) .Signed .Signed a b .High : BitVec 32) = BitVec.ofInt 32 (a.toInt * b.toInt / 2 ^ 32) := by
  rw [← wide_high]
  show BitVec.setWidth 32 (Sail.BitVec.extractLsb (to_bits_truncate (l := 64) (a.toInt * b.toInt)) 63 32) = _
  rw [bits_trunc, BitVec.setWidth_eq]

theorem mulhsu_eq (a b : BitVec 32) :
    (mult_to_bits_half (l := 32) .Signed .Unsigned a b .High : BitVec 32) = BitVec.ofInt 32 (a.toInt * b.toNat / 2 ^ 32) := by
  rw [← wide_high]
  show BitVec.setWidth 32 (Sail.BitVec.extractLsb (to_bits_truncate (l := 64) (a.toInt * (b.toNat : Int))) 63 32) = _
  rw [bits_trunc, BitVec.setWidth_eq]

theorem mulhu_eq (a b : BitVec 32) :
    (mult_to_bits_half (l := 32) .Unsigned .Unsigned a b .High : BitVec 32) = BitVec.ofInt 32 (a.toNat * b.toNat / 2 ^ 32) := by
  rw [← wide_high]
  show BitVec.setWidth 32 (Sail.BitVec.extractLsb (to_bits_truncate (l := 64) ((a.toNat : Int) * (b.toNat : Int))) 63 32) = _
  rw [bits_trunc, BitVec.setWidth_eq]

end Link
