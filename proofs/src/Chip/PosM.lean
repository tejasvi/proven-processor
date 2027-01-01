/-
Chip.PosM: one position of a run at a multiplication, a division or a shifted addition.  From the control state, the registers that are read, the
quotient register and the mark of the next digit follow all values that the choice of the next token depends on.
-/
import Chip.Position
import Chip.MachineM

open scoped BigOperators

namespace Chip

open M (Tok Word)
open PosIn (word oper opA opB opC)

/-- the operations of this file -/
def mOps : List ℕ := opsMUL ++ opsDIV ++ opsZBA

theorem mOps_ok : ∀ u ∈ mOps, u < 59 ∧ uCode u = u ∧ u ≠ uBLD ∧ u ≠ uBSCAN ∧ u ≠ uECALL ∧ u ∉ uADD :: (opsADDI ++ opsSUB ++ opsSUBI) ∧ u ∉ opsSUB ++ opsSUBI ∧
    u ∉ opsBR ∧ u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧ u ∉ [uBMAC, uBMSB, uBLD, uBPRD] ∧ u ≠ uBPRD ∧ 42 ≤ u ∧ u ≤ 52 := by decide

/-- One position of a run at place `j` of the record that starts in state `s`, at an operation of this file: `v` tokens stand behind the last quotient
token, the next token is quotient digit `t` (none if `t` is not below 8), and the quotient register holds `q`. -/
structure PosM (σ : Val) (E : M.Env) (s : M.State) (j v t q : ℕ) : Prop where
  one : σ 0 = 1
  e8 : Eqns σ nodes8
  e10 : Eqns σ nodes10
  e12 : Eqns σ nodes12
  e14 : Eqns σ nodes14
  e16 : Eqns σ nodes16
  e18 : Eqns σ nodes18
  e20 : Eqns σ nodes20
  own : σ ownerId = 1
  full : σ (cntId 62) = B (s.n = 63)
  j : ∀ m, m < 66 → σ (jtId m) = B (m < j)
  v : ∀ m, m < 3 → σ (vtId m) = B (m < v)
  jbin : ∀ i, i < 7 → Bool01 σ (dim (jbinId i))
  w : Bits σ (d1 wId) 16 s.pc
  rom : ∀ k, k < 4 → ev σ (romB k) = (M.byte (E.rom s.pc) k : ℚ)
  op : M.opOf (E.rom s.pc) ∈ mOps
  regA : Bits σ A 32 (s.get (M.rs1Of (E.rom s.pc))).toNat
  regB : Bits σ Bf 32 (s.get (M.rs2Of (E.rom s.pc))).toNat
  regC : Bits σ C 32 (s.get (M.rdOf (E.rom s.pc))).toNat
  mem1 : ∀ i, i < 32 → Bool01 σ (Chip.mem i)
  data1 : ∀ k, k < 4 → ∃ y : ℕ, y ≤ 255 ∧ ev σ (dromB k) = y
  text1 : ∀ i, i < 32 → Bool01 σ (tmem i)
  quo : Bits σ Chip.quo 32 q
  quo_lt : q < 2 ^ 32
  dig : ∀ p r b, 1 ≤ p → p ≤ 2 → r < 8 → b < 4 → Bool01 σ (digF p r b)
  digit : Digit σ t
  tok : ev σ isBYTE = 0 ∧ ev σ isHALT = 0 ∧ ev σ isTCC = 0
  byte1 : ∀ i, i < 9 → Bool01 σ (pBYTE i)
  carry1 : ∀ i, 4 ≤ i → i < 8 → Bool01 σ (pBD i)

/-- the 64 result bits of the multiplier are bits, whatever the operation is -/
theorem mres_bool {σ : Val} {u : ℕ} {a b q : BitVec 32} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q.toNat) (hm : Mark σ u) :
    ∀ i, i < 64 → Bool01 σ (dim (mresId i)) := by
  intro i hi
  have h := mulU_of h0 hm hA hB hQ
  have hs := sigma_bool h0 hm E hA hB
  by_cases h1 : u ∈ opsMUL
  · exact (mul_bits h0 E F G I K hA hB hQ hm h1).bool hi
  by_cases h2 : u ∈ [uREM, uREMU]
  · have hv : σ sigmaId = B (negQ u a.toNat b.toNat = true) := sigma_val h0 hm E hA hB b.isLt
    have key := (adder_mixed h0 le_rfl (eqns_mul1 I) (eqns_mul2 K) fun k hk => h.sel_rem E F G hv h2 hk).1
    exact bool_of_B (by rw [ev_dim]; exact key i (by omega))
  · exact Or.inl (by rw [ev_dim]; exact h.idle E F G I K hs h1 h2 i hi)

namespace PosM
variable {σ : Val} {E : M.Env} {s : M.State} {j v t q : ℕ} (P : PosM σ E s j v t q)
include P

theorem ok : oper E s < 59 ∧ uCode (oper E s) = oper E s ∧ oper E s ≠ uBLD ∧ oper E s ≠ uBSCAN ∧ oper E s ≠ uECALL ∧
    oper E s ∉ uADD :: (opsADDI ++ opsSUB ++ opsSUBI) ∧ oper E s ∉ opsSUB ++ opsSUBI ∧ oper E s ∉ opsBR ∧ oper E s ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧
    oper E s ∉ [uBMAC, uBMSB, uBLD, uBPRD] ∧ oper E s ≠ uBPRD ∧ 42 ≤ oper E s ∧ oper E s ≤ 52 := mOps_ok _ P.op
theorem mark : Mark σ (oper E s) := mark_word P.one P.e8 P.rom P.ok.1 P.ok.2.1.symm
theorem hA : Bits σ A 32 (opA E s).toNat := P.regA
theorem hB : Bits σ Bf 32 (opB E s).toNat := P.regB
theorem hC : Bits σ imm 32 (opC E s).toNat := imm_word P.one P.e8 P.rom

theorem romBits : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j)) := fun k j h1 h2 h3 =>
  bool_of_B (by rw [ev_dim]; exact rb_val P.one P.e8 P.rom (fun k _ => byte_le _ k) k h1 (by omega) j h3)
theorem s0Bit : Bool01 σ (dim s0Id) := bool_of_B (by rw [ev_dim]; exact s0_val P.one P.e8 P.rom fun k _ => byte_le _ k)

/-- the main adder and the address are 0 -/
theorem adder0 : Bits σ rf 32 0 ∧ Bits σ EA 32 0 := by
  have h := (adder_others P.one P.e10 P.e12 P.hA P.hB P.hC P.mark P.ok.2.2.2.2.2.1).1
  exact ⟨h, ea_bits h (ea_others P.one P.e10 P.e12 P.hA P.jbin P.mark P.ok.2.2.1 P.ok.2.2.2.1)⟩

theorem cmp0 : σ sltId = 0 ∧ σ sltuId = 0 :=
  compare_others P.one P.e10 P.e12 P.e14 (opA E s).isLt (opB E s).isLt (opC E s).isLt P.hA P.hB P.hC P.mark P.ok.2.2.2.2.2.2.1

theorem dataBits : ∀ i, i < 32 → Bool01 σ (dim (dbitId i)) := by
  intro i hi
  obtain ⟨y, hy, he⟩ := P.data1 (i / 8) (by omega)
  have := dbit_byte P.one P.e18 (k := i / 8) (by omega) he hy (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  exact bool_of_B (by rw [ev_dim]; exact this)

/-- the quotient register as a word -/
theorem hQ : Bits σ Chip.quo 32 (BitVec.ofNat 32 q).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt P.quo_lt]; exact P.quo

/-- everything that the division reads -/
theorem divIn : DivIn σ (oper E s) (opA E s).toNat (opB E s).toNat q t :=
  ⟨P.one, P.mark, P.hA, P.hB, P.quo, P.digit, (opA E s).isLt, (opB E s).isLt, P.e10, P.e12, P.e14, P.e16, P.e18, P.e20⟩

/-- the shifter's output is some number, and the shifted addition gives bits -/
theorem zba : ∃ x, x < 2 ^ 32 ∧ Bits σ (d1 shiftId) 32 x ∧ Bits σ (d1 zresId) 32 (if oper E s ∈ opsZBA then (x + (opB E s).toNat) % 2 ^ 32 else 0) := by
  have hSh := shift_bits P.one P.e12 P.e14 P.mark P.hA P.hB P.hC (opA E s).isLt
  exact ⟨_, shiftVal_lt (opA E s).isLt, hSh, zba_ops P.one P.e16 P.e18 (shiftVal_lt (opA E s).isLt) (opB E s).isLt hSh P.hB P.mark⟩

/-- everything that the choice of the result reads is 0 or 1 -/
theorem valIn : ValIn σ (oper E s) := by
  obtain ⟨hR, hE⟩ := P.adder0
  obtain ⟨m, _, hM⟩ := exists_bits σ Chip.mem 32 P.mem1
  have hs := sigma_bool P.one P.mark P.e10 P.hA P.hB
  have hSh := shift_bits P.one P.e12 P.e14 P.mark P.hA P.hB P.hC (opA E s).isLt
  have hLg := logic_bits P.one P.e12 P.mark P.hA P.hB P.hC
  obtain ⟨_, _, _, hZ⟩ := P.zba
  exact
    { one := P.one, mark := P.mark, rom := P.romBits, s0 := P.s0Bit, w := P.w.bool'
      r := hR.bool', ea := fun i hi => hE.bool (by omega), logic := hLg.bool', shift := hSh.bool'
      load := (ld_bits P.one P.e14 P.e16 P.mark hE (by norm_num) hM).bool'
      mul := mres_bool P.one P.e10 P.e12 P.e14 P.e16 P.e18 P.hA P.hB P.hQ P.mark
      zba := hZ.bool'
      data := P.dataBits, text := P.text1, quot := quot_bool P.one P.e12 P.quo hs
      inRam := bool_of_B (by rw [ev_dim]; exact inRam_val P.one P.e14 hE (by norm_num))
      inDrom := bool_of_B (by rw [ev_dim]; exact inDrom_val P.one P.e14 hE (by norm_num))
      inText := bool_of_B (by rw [ev_dim]; exact inText_val P.one P.e14 hE (by norm_num))
      slt := Or.inl (by rw [ev_dim]; exact P.cmp0.1), sltu := Or.inl (by rw [ev_dim]; exact P.cmp0.2) }

/-- what selects a source: the address is 0 -/
theorem srcSees : SrcSees σ (oper E s) true false false false false := by
  have he := P.adder0.2
  exact
    { one := P.one, mark := P.mark
      ram := by rw [inRam_val P.one P.e14 he (by norm_num)]; exact B_congr (by simp)
      data := by rw [inDrom_val P.one P.e14 he (by norm_num)]; exact B_congr (by simp)
      text := by rw [inText_val P.one P.e14 he (by norm_num)]; exact B_congr (by simp)
      e0 := by rw [he 0 (by norm_num)]; exact B_congr (by simp)
      e1 := by rw [he 1 (by norm_num)]; exact B_congr (by simp) }

/-! ### the results -/

/-- the result of a multiplication or a shifted addition -/
theorem res_mul {x : Word} (hx : M.mulAlu (oper E s) (opA E s) (opB E s) = some x) : Res σ x.toNat := by
  have hu : oper E s ∈ M.mulOps := (M.mulAlu_isSome _ _ _).mp ⟨x, hx⟩
  have S := P.srcSees
  have V := P.valIn
  have hm := P.mark
  have hA := P.hA
  have hB := P.hB
  have c : ∀ k ∈ [(uMUL, 7), (uMULH, 8), (uMULHSU, 8), (uMULHU, 8), (uSH1ADD, 9), (uSH2ADD, 9), (uSH3ADD, 9)],
      chkPick srcIdx (srcK k.1 true false false false false) k.2 = true ∧ k.1 ∉ [uSLT, uSLTI, uSLTU, uSLTIU] := by decide +kernel
  have hSh := shift_bits P.one P.e12 P.e14 P.mark P.hA P.hB P.hC (opA E s).isLt
  have hsl := shiftVal_lt (u := oper E s) (b := (opB E s).toNat) (c := (opC E s).toNat) (opA E s).isLt
  have zz : ∀ k : ℕ, shiftVal (oper E s) (opA E s).toNat (opB E s).toNat (opC E s).toNat = (opA E s).toNat * 2 ^ k % 2 ^ 32 → oper E s ∈ opsZBA →
      Bits σ (d1 zresId) 32 ((opA E s <<< k) + opB E s).toNat := by
    intro k hk hz
    have := zba_ops P.one P.e16 P.e18 hsl (opB E s).isLt hSh P.hB P.mark
    rw [ite_eq_left hz, hk] at this
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact this
  simp only [M.mulOps, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h <;> rw [h] at hx S V hm zz hSh <;> simp only [M.mulAlu] at hx
  · have hx : some (opA E s * opB E s) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uMUL, 7) (by decide)).2 7 (c (uMUL, 7) (by decide)).1 (x := ([uf uMUL], d1 mresId)) rfl (BitVec.isLt _)
      (word_MUL P.one P.e10 P.e12 P.e14 P.e16 P.e18 hA hB P.hQ hm)
  · have hx : some (BitVec.ofInt 32 ((opA E s).toInt * (opB E s).toInt / 2 ^ 32)) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uMULH, 8) (by decide)).2 8 (c (uMULH, 8) (by decide)).1 (x := ([mulhs], fun i => dim (mresId (i + 32)))) rfl (BitVec.isLt _)
      (word_MULH P.one P.e10 P.e12 P.e14 P.e16 P.e18 hA hB P.hQ hm)
  · have hx : some (BitVec.ofInt 32 ((opA E s).toInt * (opB E s).toNat / 2 ^ 32)) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uMULHSU, 8) (by decide)).2 8 (c (uMULHSU, 8) (by decide)).1 (x := ([mulhs], fun i => dim (mresId (i + 32)))) rfl (BitVec.isLt _)
      (word_MULHSU P.one P.e10 P.e12 P.e14 P.e16 P.e18 hA hB P.hQ hm)
  · have hx : some (BitVec.ofInt 32 ((opA E s).toNat * (opB E s).toNat / 2 ^ 32)) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uMULHU, 8) (by decide)).2 8 (c (uMULHU, 8) (by decide)).1 (x := ([mulhs], fun i => dim (mresId (i + 32)))) rfl (BitVec.isLt _)
      (word_MULHU P.one P.e10 P.e12 P.e14 P.e16 P.e18 hA hB P.hQ hm)
  · have hx : some ((opA E s <<< 1) + opB E s) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uSH1ADD, 9) (by decide)).2 9 (c (uSH1ADD, 9) (by decide)).1 (x := ([zbaF], d1 zresId)) rfl (BitVec.isLt _)
      (zz 1 rfl (by decide))
  · have hx : some ((opA E s <<< 2) + opB E s) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uSH2ADD, 9) (by decide)).2 9 (c (uSH2ADD, 9) (by decide)).1 (x := ([zbaF], d1 zresId)) rfl (BitVec.isLt _)
      (zz 2 rfl (by decide))
  · have hx : some ((opA E s <<< 3) + opB E s) = some x := hx
    simp only [Option.some.injEq] at hx; subst hx
    exact S.active V P.e20 (c (uSH3ADD, 9) (by decide)).2 9 (c (uSH3ADD, 9) (by decide)).1 (x := ([zbaF], d1 zresId)) rfl (BitVec.isLt _)
      (zz 3 rfl (by decide))

/-- what a division gives for any number in the quotient register -/
def quotRes (u : ℕ) (a b q : Word) : Word :=
  if u ∈ [uDIV, uDIVU] then signedQ (negQ u a.toNat b.toNat) q else a - signedQ (negQ u a.toNat b.toNat) q * b

theorem res_div_any (hu : oper E s ∈ opsDIV) : Res σ (quotRes (oper E s) (opA E s) (opB E s) (BitVec.ofNat 32 q)).toNat := by
  have S := P.srcSees
  have c : ∀ u ∈ opsDIV, u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] ∧ (u ∈ [uDIV, uDIVU] → chkPick srcIdx (srcK u true false false false false) 36 = true) ∧
      (u ∉ [uDIV, uDIVU] → u ∈ [uREM, uREMU] ∧ chkPick srcIdx (srcK u true false false false false) 37 = true) := by decide +kernel
  obtain ⟨c1, c2, c3⟩ := c _ hu
  unfold quotRes
  by_cases h : oper E s ∈ [uDIV, uDIVU]
  · rw [ite_eq_left h]
    exact S.active P.valIn P.e20 c1 36 (c2 h) (x := ([anyOf [uDIV, uDIVU]], d1 qsId)) rfl (BitVec.isLt _)
      (quot_bits P.one P.e10 P.e12 P.hA P.hB P.hQ P.mark)
  · rw [ite_eq_right h]
    exact S.active P.valIn P.e20 c1 37 (c3 h).2 (x := ([remc], d1 mresId)) rfl (BitVec.isLt _)
      (rem_bits P.one P.e10 P.e12 P.e14 P.e16 P.e18 P.hA P.hB P.hQ P.mark (c3 h).1)

/-- the result of a division, when the register holds the whole quotient -/
theorem res_div (hu : oper E s ∈ opsDIV) (hq : q = quotAt (absV (oper E s) (opA E s).toNat) (absV (oper E s) (opB E s).toNat) 8) :
    Res σ (divSpec (oper E s) (opA E s) (opB E s)).toNat := by
  have h := P.res_div_any hu
  have e : quotRes (oper E s) (opA E s) (opB E s) (BitVec.ofNat 32 q) = divSpec (oper E s) (opA E s) (opB E s) := by
    have c : ∀ u ∈ opsDIV, u ∉ [uDIV, uDIVU] → u ∈ [uREM, uREMU] := by decide
    unfold quotRes
    by_cases h : oper E s ∈ [uDIV, uDIVU]
    · rw [ite_eq_left h, ← quotW_right h, hq]; rfl
    · rw [ite_eq_right h, ← remW_right (c _ hu h), hq]; rfl
  rw [← e]; exact h

/-- the result values are bits at every position -/
theorem some_res : ∃ x, Res σ x := by
  have c : ∀ u ∈ mOps, u ∈ opsDIV ∨ u ∈ M.mulOps := by decide
  rcases c _ P.op with h | h
  · exact ⟨_, P.res_div_any h⟩
  · obtain ⟨x, hx⟩ := (M.mulAlu_isSome (oper E s) (opA E s) (opB E s)).mpr h
    exact ⟨_, P.res_mul hx⟩

end PosM

end Chip
