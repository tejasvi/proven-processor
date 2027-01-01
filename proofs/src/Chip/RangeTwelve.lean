/-
Chip.RangeTwelve: the values of part 12, each in its range, at every position of a run: sums, logic, the first stage of the shifter, high digits, and the parts of the division.
-/
import Chip.RangeTen

open scoped BigOperators

namespace Chip

open M (Tok Word)

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

/-- all that the division reads -/
theorem divIn : DivIn σ (M.opOf w) a.toNat b.toNat q.toNat k :=
  ⟨C.one, C.mark, C.regA, C.regB, C.quo, C.digit, a.isLt, b.isLt, C.e10, C.e12, C.e14, C.e16, C.e18, C.e20⟩

/-! ### the main adder and the address -/

/-- the main adder gives some number, and it is the address -/
theorem adder : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r ∧ Bits σ EA 32 r ∧ Bit σ coutId := by
  have h0 := C.one
  have hm := C.mark
  have m : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
  have h := C.ok.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  have ez := ea_others h0 C.e10 C.e12 C.regA C.jbin hm h.2.2.2.1 h.2.2.2.2.2.2
  obtain ⟨r, h1, h2, h3⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r ∧ Bit σ coutId := by
    by_cases a1 : M.opOf w = uADD
    · have hm' := hm; rw [a1] at hm'
      obtain ⟨x, y⟩ := adder_uADD h0 C.e10 C.e12 a.isLt b.isLt C.regA C.regB C.hI hm'
      exact ⟨_, m _, x, Bit.of_B y⟩
    by_cases a2 : M.opOf w ∈ opsADDI
    · obtain ⟨x, y⟩ := adder_opsADDI h0 C.e10 C.e12 a.isLt (M.immOf w).isLt C.regA C.regB C.hI hm a2
      exact ⟨_, m _, x, Bit.of_B y⟩
    by_cases a3 : M.opOf w ∈ opsSUB
    · obtain ⟨x, y⟩ := adder_opsSUB h0 C.e10 C.e12 a.isLt b.isLt C.regA C.regB C.hI hm a3
      exact ⟨_, m _, x, Bit.of_B y⟩
    by_cases a4 : M.opOf w ∈ opsSUBI
    · obtain ⟨x, y⟩ := adder_opsSUBI h0 C.e10 C.e12 a.isLt (M.immOf w).isLt C.regA C.regB C.hI hm a4
      exact ⟨_, m _, x, Bit.of_B y⟩
    · obtain ⟨x, y⟩ := adder_others h0 C.e10 C.e12 C.regA C.regB C.hI hm (by
        simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a1, ⟨a2, a3⟩, a4⟩)
      exact ⟨0, by norm_num, x, Or.inl y⟩
  exact ⟨r, h1, h2, ea_bits h2 ez, h3⟩

theorem rBits : BitBlock σ 1208 33 := by
  obtain ⟨r, _, hR, _, hc⟩ := C.adder
  have a := Block.of_bits (a := 1208) hR fun _ => rfl
  intro i hi
  by_cases h : i < 32
  · exact a i h
  · obtain rfl : i = 32 := by omega
    exact hc

/-! ### logic, the first stage of the shifter, digits that are read -/

theorem logicBits : BitBlock σ 1241 32 := Block.of_bits (logic_bits C.one C.e12 C.mark C.regA C.regB C.hI) fun _ => rfl
theorem shiftOne : BitBlock σ 1273 96 := by
  have l := Block.of_bits (a := 1273) (shL_bits C.one C.e12 C.mark C.regA C.regB C.hI) fun _ => rfl
  have r := Block.of_bits (a := 1305) (shR_bits C.one C.e12 C.mark C.regA C.regB C.hI a.isLt) fun _ => rfl
  have s := Block.of_bits (a := 1337) (shA_bits C.one C.e12 C.mark C.regA C.regB C.hI a.isLt) fun _ => rfl
  intro i hi
  by_cases h1 : i < 32
  · exact l i h1
  by_cases h2 : i < 64
  · have := r (i - 32) (by omega); rwa [show 1305 + (i - 32) = 1273 + i by omega] at this
  · have := s (i - 64) (by omega); rwa [show 1337 + (i - 64) = 1273 + i by omega] at this
theorem readBits : BitBlock σ 1151 8 := by
  have h := C.ok.2.2
  have s := sdig_bool C.one C.e10 C.e12 C.regB fun r i hr hi => C.dig 1 r i le_rfl (by norm_num) hr hi
  have t := ddig_bool C.one C.mark C.e10 C.e12 C.regB (fun hh => h (by rw [hh]; simp)) C.hS fun r i hr hi => C.dig 2 r i (by norm_num) le_rfl hr hi
  intro i hi
  by_cases h4 : i < 4
  · exact Bit.of_bool (s i h4)
  · have := Bit.of_bool (t (i - 4) (by omega)); unfold ddigId at this; rwa [show 1155 + (i - 4) = 1151 + i by omega] at this

/-! ### high digits of the products -/

theorem mhiBlock : Block σ 1482 64 fun _ => 14 := by
  intro i hi
  have := C.mulU.inp.mhi C.e10 C.e12 (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
  unfold mhiId at this; rw [show 1482 + 8 * (i / 8) + i % 8 = 1482 + i by omega] at this
  exact ⟨_, hi_le _ _ _ _, this⟩

/-! ### the parts of the division -/

theorem ahiBits : BitBlock σ 1815 33 := by
  have a := Block.of_bits (a := 1815) C.divIn.ahi fun _ => rfl
  intro i hi
  by_cases h : i < 32
  · exact a i h
  · obtain rfl : i = 32 := by omega
    have c := C.divIn.ca
    unfold topOne at c
    show Bit σ caId
    split_ifs at c
    · right; rw [c]; norm_num
    · left; rw [c]; norm_num
theorem nzbBits : BitBlock σ 1848 8 := by
  intro i hi
  have m : (⟨nzbId i, tConst 1 ++ tAnd (nots (d1 bpId) (4 * i) (32 - 4 * i)) (-1), 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 8).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have := Says.eqns_get C.e12 m
  have hb := bp_bits C.one C.mark C.e10 C.regB b.isLt
  rw [evS_append, evS_tConst σ C.one, Says.gate C.one (Says.nots C.one hb (4 * i) (32 - 4 * i) (by omega))] at this
  refine Bit.of_B (p := ¬(inv (isNeg (M.opOf w) b.toNat) b.toNat / 2 ^ (4 * i) % 2 ^ (32 - 4 * i) = 0)) (this.trans ?_)
  rw [B_not]; push_cast; ring

/-- the largest digit product and the largest high digit of the division: nibble 0 of a negative divisor can be 16 -/
def dpMax (i : ℕ) : ℕ := if i % 2 = 0 then (if i % 16 = 0 then 240 else 225) else if i % 16 = 1 then 15 else 14
theorem dpBlock : Block σ 1860 112 dpMax := by
  intro i hi
  have hj : i % 16 / 2 < 8 := by omega
  by_cases h2 : i % 2 = 0
  · have := C.divIn.dp (i := i / 16) (j := i % 16 / 2) (by omega) hj
    unfold dpId at this; rw [show 1860 + 16 * (i / 16) + 2 * (i % 16 / 2) = 1860 + i by omega] at this
    refine ⟨_, (DivIn.dp_le _ _ _ _ _).trans ?_, this⟩
    unfold dpMax; rw [ite_eq_left h2]
    split_ifs <;> omega
  · have := C.divIn.dhi (i := i / 16) (j := i % 16 / 2) (by omega) hj
    unfold dhiId at this; rw [show 1861 + 16 * (i / 16) + 2 * (i % 16 / 2) = 1860 + i by omega] at this
    refine ⟨_, (bd_high _ _ _ _ _).trans ?_, this⟩
    unfold dpMax; rw [ite_eq_right h2]
    split_ifs <;> omega

/-- the largest carry of nibble `b` of `m` times the divisor -/
def himMax (i : ℕ) : ℕ := if i = 0 then 1 else if (i - 1) % 8 = 0 then (i - 1) / 8 + 2 else (i - 1) / 8 + 1
omit C in
theorem mult_carry {m : ℕ} (h1 : 1 ≤ m) (u b j : ℕ) : m * bd u b j / 16 ≤ if j = 0 then m else m - 1 := by
  have h := Nat.mul_le_mul_left m (bd_le u b j)
  split_ifs at h ⊢ <;> omega
theorem himBlock : Block σ 1972 113 himMax := by
  intro i hi
  by_cases i0 : i = 0
  · subst i0
    have := C.divIn.him (m := 1) (j := 0) le_rfl (by norm_num) (by norm_num)
    have e : himF 1 0 = dim 1972 := by unfold himF himId; rfl
    rw [e, ev_dim] at this
    exact ⟨_, mult_carry le_rfl _ _ _, this⟩
  · have hm1 : 1 ≤ (i - 1) / 8 + 2 := by omega
    have := C.divIn.him (m := (i - 1) / 8 + 2) (j := (i - 1) % 8) hm1 (by omega) (Nat.mod_lt _ (by norm_num))
    have e : himF ((i - 1) / 8 + 2) ((i - 1) % 8) = dim (1972 + i) := by
      unfold himF himId
      rw [show Nat.beq ((i - 1) / 8 + 2) 1 = false from beqF (by omega), Bool.false_and, Bool.cond_false, Bool.cond_false]
      congr 1; omega
    rw [e, ev_dim] at this
    refine ⟨_, (mult_carry hm1 _ _ _).trans ?_, this⟩
    unfold himMax; rw [ite_eq_right i0]
    split_ifs <;> omega

theorem qsBits : BitBlock σ 2535 32 := Block.of_bools (quot_bool C.one C.e12 C.quo C.sigma) fun _ => rfl
theorem f7Bit : Bit σ 2880 := Bit.of_B (f7_val C.one C.e10 C.e12 C.mark C.regA a.isLt)

end Core

end Chip
