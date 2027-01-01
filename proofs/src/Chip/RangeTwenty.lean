/-
Chip.RangeTwenty: the values of parts 17 to 20, each in its range, at every position of a run: the results of the adders, the read-only data, and the result with its size.
-/
import Chip.RangeSixteen

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the places of an address that a load can meet: nowhere, or in one of the three memories -/
def regions : List (Bool × Bool × Bool) := [(false, false, false), (true, false, false), (false, true, false), (false, false, true)]

/-- at every operation of a run that is no comparison, at most one source of the result is chosen -/
theorem pick_table : ∀ u ∈ runOps, u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] → ∀ p ∈ regions, ∀ e0 e1 : Bool,
    chkNone srcIdx (srcK u p.1 p.2.1 p.2.2 e0 e1) = true ∨ ∃ k, k < 38 ∧ chkPick srcIdx (srcK u p.1 p.2.1 p.2.2 e0 e1) k = true := by decide +kernel
theorem srcs_length : srcs.length = 38 := by decide
theorem region_of (e : ℕ) : (decide (e < 32768), decide (131072 ≤ e ∧ e < 262144), decide (32768 ≤ e ∧ e < 34816)) ∈ regions := by
  unfold regions
  by_cases h1 : e < 32768
  · rw [decide_eq_true h1, decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  by_cases h2 : 131072 ≤ e ∧ e < 262144
  · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false (by omega)]; simp
  by_cases h3 : 32768 ≤ e ∧ e < 34816
  · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_true h3]; simp
  · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]; simp

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

/-! ### memory and read-only data as they are read -/

theorem memBits : BitBlock σ 2689 32 := Block.of_bools C.mem1 fun _ => rfl
theorem textBits : BitBlock σ 2757 32 := Block.of_bools C.text1 fun _ => rfl
/-- a byte of the read-only data, divided by 256 -/
theorem dataByte (k : ℕ) (hk : k < 4) : ∃ y : ℕ, y ≤ 255 ∧ σ (2721 + k) = (y : ℚ) / 256 := by
  obtain ⟨y, hy, h⟩ := C.data1 k hk
  refine ⟨y, hy, ?_⟩
  unfold dromB at h; rw [ev_smul, ev_dim] at h
  push_cast at h; linarith
theorem dataBits : BitBlock σ 2725 32 := by
  intro i hi
  obtain ⟨y, hy, he⟩ := C.data1 (i / 8) (by omega)
  have := dbit_byte C.one C.e18 (k := i / 8) (by omega) he hy (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  exact Bit.of_B this

/-! ### the results of the adders -/

theorem mresBits : BitBlock σ 1678 65 := by
  obtain ⟨p, r⟩ := adder_bits C.one le_rfl (eqns_mul1 C.e16) (eqns_mul2 C.e18) C.mulModes
  intro i hi
  by_cases h : i < 64
  · exact p i (by omega)
  · obtain rfl : i = 64 := by omega
    exact r
theorem zresBits : BitBlock σ 2615 33 := by
  obtain ⟨_, _, h⟩ := C.hShift
  obtain ⟨p, r⟩ := adder_bits C.one le_rfl (eqns_zba1 C.e16) (eqns_zba2 C.e18) fun j hj => sel_or_idle _ (fun e he => by
    rw [show zbaForms j = [(nib (d1 shiftId) j ++ nib Bf j, [zbaF])] from rfl] at he
    rw [List.mem_singleton.mp he]
    exact entry_plus h C.regB (bool_of_B (ev_zbaF C.mark)) (by omega) le_rfl) (List.pairwise_singleton _ _)
  intro i hi
  by_cases h : i < 32
  · exact p i (by omega)
  · obtain rfl : i = 32 := by omega
    exact r

/-! ### the two result digits of the operations for long numbers, and the fault of a jump -/

theorem digitZero : ∀ i, i < 8 → σ (2829 + i) = 0 := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  obtain ⟨m, hM⟩ := C.hMem
  have h := C.ok.2.2
  have ib : Bool01 σ (dim inRamId) := (C.insideBits 0 (by norm_num)).bool
  have hR := bool_B ib
  rw [ev_dim] at hR
  have key := bd_idle C.one C.mark C.e10 C.e12 C.e16 C.e18 C.regB C.e14 (fun hh => h (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hh ⊢; tauto)) C.hS hE hM hR C.dig C.carry1
  intro i hi
  by_cases h4 : i < 4
  · exact (key i h4).1
  · have := (key (i - 4) (by omega)).2; unfold bdCarId at this; rwa [show 2833 + (i - 4) = 2829 + i by omega] at this
theorem jumpBit : Bit σ f6Id := by
  obtain ⟨r, hr, _, hE, _⟩ := C.adder
  obtain ⟨t, _, ht, hb⟩ := C.takenIs
  have s6 := bool_B (C.hS.bool (i := 6) (by norm_num))
  exact Bit.of_B (f6_val C.one C.e18 C.mark hE hr s6 ht fun h => by
    have : ∀ u ∈ opsBR, u ≠ uJAL ∧ u ≠ uJALR := by decide
    exact this _ (hb h))

/-! ### the result -/

/-- everything that the choice of the result reads is 0 or 1 -/
theorem valIn : ValIn σ (M.opOf w) := by
  obtain ⟨_, _, hW⟩ := C.index
  obtain ⟨r, hr, hR, hE, _⟩ := C.adder
  have ib := C.insideBits
  have lo := C.logicBits
  have sh := C.shiftBits
  have ld := C.loadBits
  have mu := C.mresBits
  have zb := C.zresBits
  have da := C.dataBits
  have qs := C.qsBits
  exact
    { one := C.one, mark := C.mark, rom := C.romBool, s0 := C.s0Bit.bool, w := hW.bool'
      r := hR.bool', ea := fun i hi => hE.bool (by omega)
      logic := fun i hi => (lo i hi).bool, shift := fun i hi => (sh i hi).bool, load := fun i hi => (ld i hi).bool
      mul := fun i hi => (mu i (by omega)).bool, zba := fun i hi => (zb i (by omega)).bool, data := fun i hi => (da i hi).bool, text := C.text1
      quot := fun i hi => (qs i hi).bool
      inRam := (ib 0 (by norm_num)).bool, inDrom := (ib 1 (by norm_num)).bool, inText := (ib 2 (by norm_num)).bool
      slt := C.cmpBits.1.bool, sltu := C.cmpBits.2.bool }

/-- what selects a source, for the address `e` -/
theorem srcSees {e : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) :
    SrcSees σ (M.opOf w) (decide (e < 32768)) (decide (131072 ≤ e ∧ e < 262144)) (decide (32768 ≤ e ∧ e < 34816)) (decide (e % 2 = 1)) (decide (e / 2 % 2 = 1)) :=
  { one := C.one, mark := C.mark
    ram := by rw [inRam_val C.one C.e14 he h32]; exact B_congr (by simp)
    data := by rw [inDrom_val C.one C.e14 he h32]; exact B_congr (by simp)
    text := by rw [inText_val C.one C.e14 he h32]; exact B_congr (by simp)
    e0 := by
      rw [he 0 (by norm_num)]; apply B_congr
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_true_eq, pow_zero, Nat.div_one]
    e1 := by
      rw [he 1 (by norm_num)]; apply B_congr
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_one] }

/-- the 32 result bits and the two marks of its size -/
theorem resBits : BitBlock σ 2881 34 := by
  have V := C.valIn
  have E := C.e20
  obtain ⟨e, h32, _, hE, _⟩ := C.adder
  have hs := C.srcSees hE h32
  have fromRes : (∃ v, Res σ v) → BitBlock σ 2881 34 := by
    rintro ⟨v, R⟩ i hi
    by_cases h : i < 32
    · exact Block.of_bits (a := 2881) R.val (fun _ => rfl) i h
    rcases (by omega : i = 32 ∨ i = 33) with rfl | rfl
    · exact Bit.of_B R.s15
    · exact Bit.of_B R.s30
  by_cases hu : M.opOf w ∈ [uSLT, uSLTI, uSLTU, uSLTIU]
  · have nos : ∀ u ∈ [uSLT, uSLTI, uSLTU, uSLTIU], u ∈ noSrc := by decide
    have t : ∃ p : Prop, ∃ _ : Decidable p, (if M.opOf w = uSLT ∨ M.opOf w = uSLTI then σ sltId else σ sltuId) = B p := by
      have s := bool_B C.cmpBits.1.bool
      have t := bool_B C.cmpBits.2.bool
      rw [ev_dim] at s t
      split_ifs
      · exact ⟨_, _, s⟩
      · exact ⟨_, _, t⟩
    obtain ⟨p, _, ht⟩ := t
    exact fromRes ⟨_, res_slt V E hu (hs.idle (nos _ hu)) ht⟩
  · rcases pick_table _ C.op hu _ (region_of e) (decide (e % 2 = 1)) (decide (e / 2 % 2 = 1)) with hn | ⟨j, hj, hp⟩
    · obtain ⟨z, z1, z2⟩ := res_none V E hu (hs.shut hn)
      intro i hi
      by_cases h : i < 32
      · exact Or.inl (z i h)
      rcases (by omega : i = 32 ∨ i = 33) with rfl | rfl
      · exact Or.inl z1
      · exact Or.inl z2
    · have hx : srcs[j]? = some (srcs[j]'(by rw [srcs_length]; exact hj)) := List.getElem?_eq_getElem _
      obtain ⟨v, hv, hb⟩ := exists_bits σ (srcs[j]'(by rw [srcs_length]; exact hj)).2 32 (V.bits _ (List.getElem_mem _)).2
      exact fromRes ⟨v, hs.active V E hu j hp hx hv hb⟩

end Core

end Chip
