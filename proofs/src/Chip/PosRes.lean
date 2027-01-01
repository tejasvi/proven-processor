/-
Chip.PosRes: the result values of one position are the number that the machine on tokens computes, for every covered operation.
-/
import Chip.Faults

open scoped BigOperators

namespace Chip

open M (Tok Word)

variable {σ : Val}

/-! ### register and constant operations -/

/-- the operations of `M.alu` -/
def aluOps : List ℕ := [uADD, uADDI, uSUB, uAND, uANDI, uOR, uORI, uXOR, uXORI, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSLT, uSLTI, uSLTU, uSLTIU]

/-- the result of a register or constant operation -/
theorem res_alu {u : ℕ} {a b c : Word} (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) (h20 : Eqns σ nodes20)
    (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hC : Bits σ imm 32 c.toNat) (V : ValIn σ u) {ram data text e0 e1 : Bool}
    (S : SrcSees σ u ram data text e0 e1) (hu : u ∈ aluOps) : ∃ v, M.alu u a b c = some v ∧ Res σ v.toNat := by
  have h0 := V.one
  have hm := V.mark
  have hL := logic_bits h0 h12 hm hA hB hC
  have hS := shift_bits h0 h12 h14 hm hA hB hC a.isLt
  have src : ∀ {k : ℕ} (x : Src) (v : Word), k ∈ [0, 1, 2, 3, 4, 5] → u ∈ srcOp k → srcs[k]? = some x → Bits σ x.2 32 v.toNat → Res σ v.toNat :=
    fun x v hk hu hx hb => S.simple V h20 hk hu hx v.isLt hb
  have cmp : ∀ (t : Bool), u ∈ [uSLT, uSLTI, uSLTU, uSLTIU] → (if u = uSLT ∨ u = uSLTI then σ sltId else σ sltuId) = B (t = true) →
      Res σ (if t then (1 : Word) else 0).toNat := by
    intro t hu ht
    have n : ∀ u ∈ [uSLT, uSLTI, uSLTU, uSLTIU], u ∈ noSrc := by decide
    have := res_slt V h20 hu (S.idle (n u hu)) ht
    cases t
    · exact this
    · exact this
  simp only [aluOps, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨a + b, rfl, src ([addish], rf) _ (k := 0) (by decide) (by decide) rfl (word_ADD h0 h10 h12 hA hB hC hm)⟩
  · exact ⟨a + c, rfl, src ([addish], rf) _ (k := 0) (by decide) (by decide) rfl (word_ADDI h0 h10 h12 hA hB hC hm (by decide))⟩
  · exact ⟨a - b, rfl, src ([addish], rf) _ (k := 0) (by decide) (by decide) rfl (word_SUB h0 h10 h12 h14 hA hB hC hm (by decide)).1⟩
  · exact ⟨a &&& b, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_and]; exact hL)⟩
  · exact ⟨a &&& c, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_and]; exact hL)⟩
  · exact ⟨a ||| b, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_or]; exact hL)⟩
  · exact ⟨a ||| c, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_or]; exact hL)⟩
  · exact ⟨a ^^^ b, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_xor]; exact hL)⟩
  · exact ⟨a ^^^ c, rfl, src ([logicops], d1 logicId) _ (k := 4) (by decide) (by decide) rfl (by rw [BitVec.toNat_xor]; exact hL)⟩
  · exact ⟨a <<< (b.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact hS)⟩
  · exact ⟨a <<< (c.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact hS)⟩
  · exact ⟨a >>> (b.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact hS)⟩
  · exact ⟨a >>> (c.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact hS)⟩
  · have e := sra_toNat (a := a.toNat) (s := b.toNat % 32) a.isLt (by omega)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    exact ⟨a.sshiftRight (b.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by rw [e]; exact hS)⟩
  · have e := sra_toNat (a := a.toNat) (s := c.toNat % 32) a.isLt (by omega)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    exact ⟨a.sshiftRight (c.toNat % 32), rfl, src ([shiftops], d1 shiftId) _ (k := 5) (by decide) (by decide) rfl (by rw [e]; exact hS)⟩
  · exact ⟨if a.slt b then 1 else 0, rfl, cmp _ (by decide) (by
      rw [ite_eq_left (Or.inl rfl)]; exact (word_SUB h0 h10 h12 h14 hA hB hC hm (by decide)).2.1)⟩
  · exact ⟨if a.slt c then 1 else 0, rfl, cmp _ (by decide) (by
      rw [ite_eq_left (Or.inr rfl)]; exact (word_SUBI h0 h10 h12 h14 hA hB hC hm (by decide)).2.1)⟩
  · exact ⟨if a.ult b then 1 else 0, rfl, cmp _ (by decide) (by
      rw [ite_eq_right (by decide)]; exact (word_SUB h0 h10 h12 h14 hA hB hC hm (by decide)).2.2.1)⟩
  · exact ⟨if a.ult c then 1 else 0, rfl, cmp _ (by decide) (by
      rw [ite_eq_right (by decide)]; exact (word_SUBI h0 h10 h12 h14 hA hB hC hm (by decide)).2.2.1)⟩

/-! ### constants -/

/-- the bits of an upper constant, with ten bits of the word index below it or without -/
theorem upper_bits {U p : ℕ} (hU : Bits σ upper 20 U) (hp : p < 1024) {f : ℕ → Form} (hf : ∀ i, i < 32 → ev σ (f i) =
    if i < 2 then 0 else if i < 12 then B (p.testBit (i - 2) = true) else ev σ (upper (i - 12))) : Bits σ f 32 (4096 * U + 4 * p) := by
  intro i hi
  rw [hf i hi]
  have e : 4096 * U + 4 * p = 2 ^ 12 * U + 2 ^ 2 * p := by norm_num
  have lt : 2 ^ 2 * p < 2 ^ 12 := by omega
  rw [e, Nat.testBit_two_pow_mul_add _ lt]
  by_cases h1 : i < 2
  · rw [ite_eq_left h1, ite_eq_left (by omega), Nat.testBit_two_pow_mul]; simp [B]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : i < 12
    · rw [ite_eq_left h2, ite_eq_left h2, Nat.testBit_two_pow_mul]; apply B_congr; simp; omega
    · rw [ite_eq_right h2, ite_eq_right h2, hU _ (by omega)]

/-- LUI and AUIPC -/
theorem res_const {u : ℕ} {w : Word} {pc : ℕ} (h20 : Eqns σ nodes20) (hU : Bits σ upper 20 (M.upperOf w)) (hW : Bits σ (d1 wId) 16 pc) (V : ValIn σ u)
    {ram data text e0 e1 : Bool} (S : SrcSees σ u ram data text e0 e1) :
    (u = uLUI → Res σ (BitVec.ofNat 32 (4096 * M.upperOf w)).toNat) ∧
    (u = uAUIPC → Res σ (BitVec.ofNat 32 (4096 * M.upperOf w + 4 * (pc % 1024))).toNat) := by
  have lt := upperOf_lt w
  constructor
  · rintro rfl
    have e : (BitVec.ofNat 32 (4096 * M.upperOf w)).toNat = 4096 * M.upperOf w + 4 * 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; ring
    refine S.simple V h20 (k := 1) (by decide) (by decide) (x := ([uf uLUI], fun i => bif Nat.blt i 12 then [] else upper (i - 12))) rfl (BitVec.isLt _) ?_
    rw [e]
    refine upper_bits hU (by norm_num) fun i hi => ?_
    show ev σ (bif Nat.blt i 12 then [] else upper (i - 12)) = _
    cases h : Nat.blt i 12
    · have := blt_false h
      rw [Bool.cond_false, ite_eq_right (by omega), ite_eq_right this]
    · have := blt_true h
      rw [Bool.cond_true, ev_nil, ite_eq_left this, Nat.zero_testBit]; simp [B]
  · rintro rfl
    have e : (BitVec.ofNat 32 (4096 * M.upperOf w + 4 * (pc % 1024))).toNat = 4096 * M.upperOf w + 4 * (pc % 1024) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine S.simple V h20 (k := 2) (by decide) (by decide)
      (x := ([uf uAUIPC], fun i => bif Nat.blt i 2 then [] else bif Nat.blt i 12 then dim (wId (i - 2)) else upper (i - 12))) rfl (BitVec.isLt _) ?_
    rw [e]
    refine upper_bits hU (Nat.mod_lt _ (by norm_num)) fun i hi => ?_
    show ev σ (bif Nat.blt i 2 then [] else bif Nat.blt i 12 then dim (wId (i - 2)) else upper (i - 12)) = _
    cases h : Nat.blt i 2
    · have n2 := blt_false h
      rw [Bool.cond_false, ite_eq_right n2]
      cases h' : Nat.blt i 12
      · rw [Bool.cond_false, ite_eq_right (blt_false h')]
      · have n12 := blt_true h'
        rw [Bool.cond_true, ite_eq_left n12]
        have := hW (i - 2) (by omega)
        rw [show dim (wId (i - 2)) = d1 wId (i - 2) from rfl, this]
        apply B_congr
        rw [show (1024 : ℕ) = 2 ^ 10 from rfl, Nat.testBit_mod_two_pow]; simp; omega
    · rw [Bool.cond_true, ev_nil, ite_eq_left (blt_true h)]

/-! ### loads -/

/-- the word that a load reads, spelled as the machine on tokens does -/
theorem lane_eq {u e : ℕ} {m : Word} {k : ℕ} {sg : Bool} (hu : M.loadSize u = some (k, sg)) (ha : e % k = 0) :
    loadVal u e m.toNat = (M.lane m (e % 4) k sg).toNat := by
  have hm := m.isLt
  have f8 := field_lt m.toNat (8 * (e % 4)) 8
  have f16 := field_lt m.toNat (8 * (e % 4)) 16
  have p : ∀ l, (256 : ℕ) ^ l = 2 ^ (8 * l) := fun l => by rw [pow_mul]; norm_num
  unfold M.loadSize at hu
  split_ifs at hu with h1 h2 h3 h4 h5 <;> simp only [Option.some.injEq, Prod.mk.injEq] at hu <;> obtain ⟨rfl, rfl⟩ := hu
  · subst h1
    show sext 8 (field m.toNat (8 * (e % 4)) 8) = _
    unfold M.lane
    rw [ite_eq_left rfl, p]
    have := sext_bitVec (n := 8) (by norm_num) (by norm_num) f8
    have e2 : BitVec.ofNat (8 * 1) (m.toNat / 2 ^ (8 * (e % 4))) = BitVec.ofNat 8 (field m.toNat (8 * (e % 4)) 8) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold field; norm_num
    rw [e2, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sext_lt (by norm_num) f8)]
  · subst h2
    have hz : e % 2 = 0 := ha
    show (if e % 2 = 0 then sext 16 (field m.toNat (8 * (e % 4)) 16) else 0) = _
    rw [ite_eq_left hz]
    unfold M.lane
    rw [ite_eq_left rfl, p]
    have := sext_bitVec (n := 16) (by norm_num) (by norm_num) f16
    have e2 : BitVec.ofNat (8 * 2) (m.toNat / 2 ^ (8 * (e % 4))) = BitVec.ofNat 16 (field m.toNat (8 * (e % 4)) 16) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold field; norm_num
    rw [e2, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sext_lt (by norm_num) f16)]
  · subst h3
    have hz : e % 4 = 0 := ha
    show (if e % 4 = 0 then m.toNat else 0) = _
    rw [ite_eq_left hz, hz]
    unfold M.lane
    rw [ite_eq_right (by simp), BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    norm_num
    rw [Nat.mod_eq_of_lt hm]
  · subst h4
    show field m.toNat (8 * (e % 4)) 8 = _
    unfold M.lane
    rw [ite_eq_right (by simp), BitVec.toNat_setWidth, BitVec.toNat_ofNat, p]
    unfold field
    rw [Nat.mod_eq_of_lt (a := _ % 2 ^ (8 * 1))]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)
  · subst h5
    have hz : e % 2 = 0 := ha
    show (if e % 2 = 0 then field m.toNat (8 * (e % 4)) 16 else 0) = _
    rw [ite_eq_left hz]
    unfold M.lane
    rw [ite_eq_right (by simp), BitVec.toNat_setWidth, BitVec.toNat_ofNat, p]
    unfold field
    rw [Nat.mod_eq_of_lt (a := _ % 2 ^ (8 * 2))]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)

end Chip
