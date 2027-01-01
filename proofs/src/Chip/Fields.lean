/-
Chip.Fields: the fields of a predecoded instruction word.  From the four bytes that the code memory delivers, the forms that the later parts read hold
the operation, the register numbers and the constants, as the machine on tokens defines them.
-/
import Chip.Decode8
import Chip.Targets
import Chip.Machine

open scoped BigOperators

namespace Chip

/-- two runs of bits, one behind the other, spell the sum of the lower number and the shifted upper number -/
theorem Says.join {σ : Val} {f g h : ℕ → Form} {n m a b : ℕ} (hf : Bits σ f n a) (ha : a < 2 ^ n) (hg : Bits σ g m b)
    (e1 : ∀ i, i < n → h i = f i) (e2 : ∀ i, i < m → h (n + i) = g i) : Bits σ h (n + m) (a + 2 ^ n * b) := by
  intro i hi
  rw [Nat.add_comm a, Nat.testBit_two_pow_mul_add _ ha]
  by_cases hh : i < n
  · rw [ite_eq_left hh, e1 i hh, hf i hh]
  · rw [ite_eq_right hh]
    have := hg (i - n) (by omega)
    rw [← e2 (i - n) (by omega), show n + (i - n) = i by omega] at this
    exact this

/-- fewer bits spell the remainder -/
theorem Says.low {σ : Val} {f : ℕ → Form} {n a : ℕ} (h : Bits σ f n a) (m : ℕ) (hm : m ≤ n) : Bits σ f m (a % 2 ^ m) := by
  intro i hi
  rw [h i (by omega), Nat.testBit_mod_two_pow]; simp [hi]

section
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes8) {w : M.Word} (hy : ∀ k, k < 4 → ev σ (romB k) = (M.byte w k : ℚ))
include h0 E hy

omit h0 E hy in
theorem byte_le (w : M.Word) (k : ℕ) : M.byte w k ≤ 255 := by
  have : M.byte w k < 256 := Nat.mod_lt _ (by norm_num)
  omega

/-- the mark of the operation -/
theorem mark_word {u : ℕ} (hu : u < 59) (hc : M.opOf w = uCode u) : Mark σ u :=
  mark_val h0 E hy (fun k _ => byte_le w k) hu hc

theorem rd_word : ∀ r, 1 ≤ r → r ≤ 31 → σ (rdId r) = B (M.rdOf w = r) := rd_val h0 E hy fun k _ => byte_le w k
theorem rs1_word : ∀ r, 1 ≤ r → r ≤ 31 → σ (rs1Id r) = B (M.rs1Of w = r) := rs1_val h0 E hy fun k _ => byte_le w k
theorem rs2_word : ∀ r, 1 ≤ r → r ≤ 31 → σ (rs2Id r) = B (M.rs2Of w = r) := rs2_val h0 E hy fun k _ => byte_le w k

/-- the five bits of a register slot -/
theorem slot_bits (k : ℕ) (h1 : 1 ≤ k) (h4 : k < 4) : Bits σ (fun i => dim (rbId k (i + 3))) 5 (M.byte w k / 8) := by
  intro i hi
  rw [ev_dim, rb_val h0 E hy (fun k _ => byte_le w k) k h1 h4 (i + 3) (by omega)]
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow]

/-- the ten spare bits -/
theorem spare_bits : Bits σ spare 10 (M.spareOf w) := by
  intro i hi
  have rb := fun k h1 h4 j hj => rb_val h0 E hy (fun k _ => byte_le w k) k h1 h4 j hj
  have s0 := s0_val h0 E hy fun k _ => byte_le w k
  have b0 := byte_le w 0
  unfold M.spareOf
  generalize M.byte w 0 = y0 at *
  have key : ∀ (d j : ℕ) (y : ℕ), σ d = B (y.testBit j = true) → spare i = dim d →
      (y / 2 ^ j % 2 = 1 ↔ (y0 / 128 + 2 * (M.byte w 1 % 8) + 16 * (M.byte w 2 % 8) + 128 * (M.byte w 3 % 8)) / 2 ^ i % 2 = 1) →
      ev σ (spare i) = B ((y0 / 128 + 2 * (M.byte w 1 % 8) + 16 * (M.byte w 2 % 8) + 128 * (M.byte w 3 % 8)).testBit i = true) := by
    intro d j y h e hh
    rw [e, ev_dim, h]; apply B_congr
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_true_eq]; exact hh
  interval_cases i
  · exact key _ _ _ s0 rfl (by omega)
  · exact key _ _ _ (rb 1 (by norm_num) (by norm_num) 0 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 1 (by norm_num) (by norm_num) 1 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 1 (by norm_num) (by norm_num) 2 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 2 (by norm_num) (by norm_num) 0 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 2 (by norm_num) (by norm_num) 1 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 2 (by norm_num) (by norm_num) 2 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 3 (by norm_num) (by norm_num) 0 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 3 (by norm_num) (by norm_num) 1 (by norm_num)) rfl (by omega)
  · exact key _ _ _ (rb 3 (by norm_num) (by norm_num) 2 (by norm_num)) rfl (by omega)

/-- the mark of a bad target -/
theorem bad_word : ev σ (spare 6) = B (M.badOf w = true) := spare_bits h0 E hy 6 (by norm_num)

omit h0 E hy in
theorem slot_lt (w : M.Word) (k : ℕ) : M.byte w k / 8 < 2 ^ 5 := by have := byte_le w k; omega

/-- the constant of an instruction, extended with its sign -/
theorem imm_word : Bits σ imm 32 (M.immOf w).toNat := by
  have s := Says.low (spare_bits h0 E hy) 7 (by norm_num)
  have j : Bits σ imm 12 (M.rs2Of w + 2 ^ 5 * (M.spareOf w % 2 ^ 7)) :=
    Says.join (n := 5) (m := 7) (slot_bits h0 E hy 3 (by norm_num) (by norm_num)) (slot_lt w 3) s
      (fun i hi => by interval_cases i <;> rfl) (fun i hi => by interval_cases i <;> rfl)
  have lt : M.rs2Of w + 32 * (M.spareOf w % 128) < 2 ^ 12 := by have := slot_lt w 3; unfold M.rs2Of; omega
  have := imm_bits (x := BitVec.ofNat 12 (M.rs2Of w + 32 * (M.spareOf w % 128))) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact j) 32
  exact this

/-- the word offset of a branch, extended with its sign to 16 bits -/
theorem boff_word : Bits σ boff 16 (M.boffOf w) := by
  have s := Says.low (spare_bits h0 E hy) 6 (by norm_num)
  have j : Bits σ boff 11 (M.rdOf w + 2 ^ 5 * (M.spareOf w % 2 ^ 6)) :=
    Says.join (n := 5) (m := 6) (slot_bits h0 E hy 1 (by norm_num) (by norm_num)) (slot_lt w 1) s
      (fun i hi => by interval_cases i <;> rfl) (fun i hi => by interval_cases i <;> rfl)
  have lt : M.rdOf w + 32 * (M.spareOf w % 64) < 2 ^ 11 := by have := slot_lt w 1; unfold M.rdOf; omega
  exact boff_bits (x := BitVec.ofNat 11 (M.rdOf w + 32 * (M.spareOf w % 64))) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]; exact j) 16

/-- the two register slots that a jump target and an upper constant share -/
theorem low10 (h : ℕ → Form) (e1 : ∀ i, i < 5 → h i = dim (rbId 2 (i + 3))) (e2 : ∀ i, i < 5 → h (5 + i) = dim (rbId 3 (i + 3))) :
    Bits σ h 10 (M.rs1Of w + 2 ^ 5 * M.rs2Of w) :=
  Says.join (n := 5) (m := 5) (slot_bits h0 E hy 2 (by norm_num) (by norm_num)) (slot_lt w 2) (slot_bits h0 E hy 3 (by norm_num) (by norm_num)) e1 e2

/-- the target word of a jump -/
theorem jtgt_word : Bits σ jtgt 16 (M.jtgtOf w) := by
  have a := slot_lt w 2
  have b := slot_lt w 3
  have s := Says.low (spare_bits h0 E hy) 6 (by norm_num)
  have l := low10 h0 E hy jtgt (fun i hi => by interval_cases i <;> rfl) (fun i hi => by interval_cases i <;> rfl)
  have j := Says.join (n := 10) (m := 6) (h := jtgt) l (by unfold M.rs1Of M.rs2Of; omega) s (fun i _ => rfl) (fun i hi => by interval_cases i <;> rfl)
  have e : M.jtgtOf w = M.rs1Of w + 2 ^ 5 * M.rs2Of w + 2 ^ 10 * (M.spareOf w % 2 ^ 6) := by unfold M.jtgtOf; norm_num
  rw [e]; exact j

/-- the upper twenty bits of a constant -/
theorem upper_word : Bits σ upper 20 (M.upperOf w) := by
  have a := slot_lt w 2
  have b := slot_lt w 3
  have l := low10 h0 E hy upper (fun i hi => by interval_cases i <;> rfl) (fun i hi => by interval_cases i <;> rfl)
  have j := Says.join (n := 10) (m := 10) (h := upper) l (by unfold M.rs1Of M.rs2Of; omega) (spare_bits h0 E hy) (fun i _ => rfl)
    (fun i hi => by interval_cases i <;> rfl)
  have e : M.upperOf w = M.rs1Of w + 2 ^ 5 * M.rs2Of w + 2 ^ 10 * M.spareOf w := by unfold M.upperOf; norm_num
  rw [e]; exact j

end

/-- the numbers of the constants fit into their widths -/
theorem spareOf_lt (w : M.Word) : M.spareOf w < 2 ^ 10 := by
  have := byte_le w 0; unfold M.spareOf; omega
theorem jtgtOf_lt (w : M.Word) : M.jtgtOf w < 2 ^ 16 := by
  have := slot_lt w 2; have := slot_lt w 3; unfold M.jtgtOf M.rs1Of M.rs2Of; omega
theorem upperOf_lt (w : M.Word) : M.upperOf w < 2 ^ 20 := by
  have := slot_lt w 2; have := slot_lt w 3; have := spareOf_lt w; unfold M.upperOf M.rs1Of M.rs2Of; omega
theorem boffOf_lt (w : M.Word) : M.boffOf w < 2 ^ 16 := BitVec.isLt _

end Chip
