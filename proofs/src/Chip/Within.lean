/-
Chip.Within: inside a record, the states hold the machine state; from this follows everything that the choice of the next token depends on.
-/
import Chip.HeadsRest
import Chip.Records
import Chip.PosIn

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the families of the tokens that a run of the base instructions is made of, except the last token of a fault -/
def baseFams : List ℕ := [M.fV, M.fF0, M.fF1, M.fF2, M.fJ, M.fR, M.fFLT, M.fHEX, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1, M.fGO]

theorem baseFams_ok : ∀ f ∈ baseFams, f ≠ 6 ∧ f ≠ 9 ∧ f ≠ 10 ∧ f ≠ 11 ∧ f ≠ 17 ∧ f ≠ 19 := by decide

/-- After position `n` the states hold the machine state `s`, and `j` tokens of the present record have been read. -/
structure Inv (E : M.Env) (tok : ℕ → Tok) (σ : Vals) (S : States) (n : ℕ) (s : M.State) (j : ℕ) : Prop where
  pos : 3 ≤ n
  fam : (tok n).fam ∈ baseFams
  jump0 : Tok.jr (tok n) → s.n = 0
  begin0 : Tok.begins (tok n) → j = 0
  piece0 : j = 0 → (tok n).fam ≠ M.fV
  anchor : s.anchor < 65536
  count : s.n ≤ 63
  ctrl : Ctrl σ S n ⟨s.anchor, s.n, j, j, true⟩
  front : FrontVals (σ n) ⟨s.anchor, s.n, j, j, true⟩
  regs : ∀ p, p < 3 → RegRows (S 9 p 0 n) s.reg
  ram1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (s.ram (ramIdx h x r))
  ram2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (s.ram (ramIdx (16 + h) x r))
  rest : Rest S n

/-- the content of a register as a number -/
theorem get_toNat (s : M.State) (r : ℕ) : (if r = 0 then 0 else (s.reg r).toNat) = (s.get r).toNat := by
  unfold M.State.get; by_cases h : r = 0
  · simp [h]
  · simp [h]

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} {s : M.State} {j : ℕ}

/-! ### the counters and the instruction word -/

section
variable (hn : 3 ≤ n) (F : FrontVals (σ n) ⟨s.anchor, s.n, j, j, true⟩) (jump0 : Tok.jr (tok n) → s.n = 0) (begin0 : Tok.begins (tok n) → j = 0)
  (h9 : (tok n).fam ≠ 9) (h10 : (tok n).fam ≠ 10) (ha : s.anchor < 65536) (hc : s.n ≤ 63)
include T hn F

include jump0 in
theorem count_n : Count (σ n) xn isJR s.n := by
  by_cases h : Tok.jr (tok n)
  · exact Or.inl ⟨by rw [T.jr hn, B_true h], jump0 h⟩
  · have z : ev (σ n) isJR = 0 := by rw [T.jr hn, B_false h]
    exact Or.inr ⟨z, F.n z⟩
include begin0 in
theorem count_j : Count (σ n) xj recStart j := by
  by_cases h : Tok.begins (tok n)
  · exact Or.inl ⟨by rw [T.recStart hn, B_true h], begin0 h⟩
  · have z : ev (σ n) recStart = 0 := by rw [T.recStart hn, B_false h]
    exact Or.inr ⟨z, F.j z⟩
include begin0 h9 h10 in
theorem count_v : Count (σ n) xv vReset j := by
  have nq : ¬Tok.quot (tok n) := by rintro (h | h); exacts [h9 h, h10 h]
  by_cases h : Tok.begins (tok n)
  · exact Or.inl ⟨by rw [T.vReset hn, B_true (Or.inl h)], begin0 h⟩
  · have z : ev (σ n) vReset = 0 := by rw [T.vReset hn, B_false (by tauto)]
    exact Or.inr ⟨z, F.v z⟩

include jump0 ha hc in
/-- the word index of the instruction -/
theorem word_index : Bits (σ n) (d1 wId) 16 s.pc := by
  have h0 := T.one hn
  have e : ev (σ n) nInt = (s.n : ℚ) := by
    rw [nInt_val h0 (T.ff n hn 2) (count_n T hn F jump0), Nat.min_eq_left hc]
  exact w_bits h0 F.anchor (by simpa using ha) e hc (T.ff n hn 4)

include L jump0 ha hc in
/-- the four bytes of the instruction word -/
theorem word_bytes : ∀ k, k < 4 → ev (σ n) (romB k) = (M.byte (E.rom s.pc) k : ℚ) := fun k hk =>
  rom_bytes T L hn (word_index T hn F jump0 ha hc) (Nat.mod_lt _ (by norm_num)) k hk
end

/-! ### what is read at any position -/

section
variable (hn : 3 ≤ n) (hw : ∀ k, k < 4 → ev (σ n) (romB k) = (M.byte (E.rom s.pc) k : ℚ))
include T hn hw

/-- the three registers of the instruction -/
theorem ports (hS : ∀ p, p < 3 → RegRows (S 9 p 0 n) s.reg) :
    Bits (σ n) A 32 (s.get (M.rs1Of (E.rom s.pc))).toNat ∧ Bits (σ n) Bf 32 (s.get (M.rs2Of (E.rom s.pc))).toNat ∧
      Bits (σ n) C 32 (s.get (M.rdOf (E.rom s.pc))).toNat := by
  have h0 := T.one hn
  have h8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have := port_read T hn hS (M.rs1Of_lt (E.rom s.pc)) (M.rs2Of_lt (E.rom s.pc)) (M.rdOf_lt (E.rom s.pc))
    (fun k h1 h2 => by rw [rs1_word h0 h8 hw k h1 (by omega)]; exact B_congr eq_comm)
    (fun k h1 h2 => by rw [rs2_word h0 h8 hw k h1 (by omega)]; exact B_congr eq_comm)
    (fun k h1 h2 => by rw [rd_word h0 h8 hw k h1 (by omega)]; exact B_congr eq_comm)
  simpa only [get_toNat] using this

/-- the mark of a digit register is 0 or 1, whatever the instruction is -/
theorem seld_bool {b : ℕ} (hB : Bits (σ n) Bf 32 b) : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r)) := by
  intro r hr
  have h0 := T.one hn
  have h8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have h10 : Eqns (σ n) nodes10 := T.ff n hn 10
  have m : (⟨seldId r, tAnd (litsOf (row Bf 0 3) r ++ [neg (uf uBPRD)]) ++ tAnd (litsOf (row spare 7 3) r ++ [uf uBPRD]), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 8).2 ⟨r, hr, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have p := uop_val h0 h8 hw (fun k _ => byte_le _ k) uBPRD (by decide)
  have hS := spare_bits h0 h8 hw
  unfold Bool01
  rw [ev_dim, Says.eqns_get h10 m, evS_append, Says.gate h0 (.append (.spell h0 hB 0 3 r (by norm_num) hr) (.one (Says.ev_not h0 p))),
    Says.gate h0 (.append (.spell h0 hS 7 3 r (by norm_num) hr) (.one p))]
  by_cases hp : M.byte (E.rom s.pc) 0 % 128 = uCode uBPRD
  · rw [B_false (fun h => h.2 hp)]
    by_cases h2 : M.spareOf (E.rom s.pc) / 2 ^ 7 % 2 ^ 3 = r
    · rw [B_true ⟨h2, hp⟩]; right; norm_num
    · rw [B_false (fun h => h2 h.1)]; left; norm_num
  · rw [B_false (p := _ ∧ _) (fun h => hp h.2)]
    by_cases h2 : b / 2 ^ 0 % 2 ^ 3 = r
    · rw [B_true ⟨h2, hp⟩]; right; norm_num
    · rw [B_false (fun h => h2 h.1)]; left; norm_num

end

/-- the digit rows are not read by an instruction that is no digit operation -/
theorem qr_zero {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) {u b i J : ℕ} (hm : Mark σ u) (hB : Bits σ Bf 32 b) (hI : Bits σ spare 10 i)
    (hr : ∀ k, k < 5 → Bool01 σ (slotRs2 k)) (hJ : ev σ jInt = J) (h66 : J ≤ 66)
    (h1 : u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD]) : ∀ r, r < 128 → σ (qrId r) = 0 := by
  intro r hr'
  have m : (⟨qrId r, tEq (jInt ++ fromBits (row Bf 13 7)) r 0 193 1 [bnrow ++ uf uBGET] ++
      tEq (fromBits (row k7 0 7)) r 0 127 1 [uf uBPRD], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inl ((mem_cat 128).2 ⟨r, hr', List.mem_singleton.2 rfl⟩) | apply Or.inl)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  have e1 : ev σ (bnrow ++ uf uBGET) = 0 := by
    rw [ev_append, bnrow, ev_anyOf hm _ (by decide) (by decide), hm uBGET (by decide), B_false (by simp; tauto), B_false (by tauto)]; norm_num
  have e2 : ev σ (uf uBPRD) = 0 := by rw [hm uBPRD (by decide), B_false (by tauto)]
  obtain ⟨c, hc⟩ : ∃ c, c = b / 2 ^ 13 % 2 ^ 7 := ⟨_, rfl⟩
  have z1 : ev σ (jInt ++ fromBits (row Bf 13 7)) = ((J + c : ℕ) : ℤ) := by
    rw [ev_append, hJ, ev_fromBits_row σ Bf b 7 13 fun i hi => hB _ (by omega), ← hc]; push_cast; ring
  have hk7 : ∀ k, k < 7 → Bool01 σ (k7 k) := by
    intro k hk
    unfold k7
    by_cases h5 : k < 5
    · rw [show Nat.blt k 5 = true by simpa [Nat.blt_eq] using h5, Bool.cond_true]; exact hr k h5
    · rw [blt_no h5, Bool.cond_false]; exact hI.bool (by omega)
  obtain ⟨y, hy, hY⟩ := exists_bits σ k7 7 hk7
  have z2 : ev σ (fromBits (row k7 0 7)) = ((y : ℕ) : ℤ) := by
    rw [ev_fromBits_row σ k7 y 7 0 fun i hi => hY _ (by omega)]
    rw [show y / 2 ^ 0 % 2 ^ 7 = y by rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt hy]]; push_cast; ring
  rw [Says.eqns_get h10 m, evS_append,
    evS_tEq σ h0 _ r 0 193 1 [bnrow ++ uf uBGET] (by intro f hf; rw [List.mem_singleton.mp hf, e1]; exact Lit.zero) _ z1 (by omega) (by omega),
    evS_tEq σ h0 _ r 0 127 1 [uf uBPRD] (by intro f hf; rw [List.mem_singleton.mp hf, e2]; exact Lit.zero) _ z2 (by omega) (by norm_num at hy ⊢; omega)]
  have n1 : ¬All σ [bnrow ++ uf uBGET] := fun h => by have := h _ (List.mem_singleton.mpr rfl); rw [e1] at this; norm_num at this
  have n2 : ¬All σ [uf uBPRD] := fun h => by have := h _ (List.mem_singleton.mpr rfl); rw [e2] at this; norm_num at this
  rw [B_false (fun h => n1 h.2), B_false (fun h => n2 h.2)]; norm_num

end

/-! ### from the invariant to everything that a position gives -/

/-- the main adder gives some number, and it is the address -/
theorem any_address {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {u a b c : ℕ} (hu : u ∈ baseOps) (hm : Mark σ u)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (hj : ∀ i, i < 7 → Bool01 σ (dim (jbinId i))) : ∃ r, r < 2 ^ 32 ∧ Bits σ EA 32 r := by
  have m : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
  obtain ⟨_, _, n1, n2, _⟩ := baseOps_ok u hu
  obtain ⟨r, h1, h2⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r := by
    by_cases a1 : u = uADD
    · rw [a1] at hm; exact ⟨_, m _, (adder_uADD h0 h10 h12 ha hb hA hB hI hm).1⟩
    by_cases a2 : u ∈ opsADDI
    · exact ⟨_, m _, (adder_opsADDI h0 h10 h12 ha hc hA hB hI hm a2).1⟩
    by_cases a3 : u ∈ opsSUB
    · exact ⟨_, m _, (adder_opsSUB h0 h10 h12 ha hb hA hB hI hm a3).1⟩
    by_cases a4 : u ∈ opsSUBI
    · exact ⟨_, m _, (adder_opsSUBI h0 h10 h12 ha hc hA hB hI hm a4).1⟩
    · exact ⟨0, by norm_num, (adder_others h0 h10 h12 hA hB hI hm (by
        simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a1, ⟨a2, a3⟩, a4⟩)).1⟩
  exact ⟨r, h1, ea_bits h2 (ea_others h0 h10 h12 hA hj hm n1 n2)⟩

/-- the marks of a token that belongs to the records of the base instructions -/
theorem feat_zero {t : Tok} (ht : t.fam ∈ baseFams) : (∀ k, k < 8 → Chip.feat t (124 + k) = 0) := by
  intro k hk
  obtain ⟨_, h9, h10, _, _, _⟩ := baseFams_ok _ ht
  unfold Chip.feat
  simp only [show ¬(124 + k = 0) by omega, show ¬(124 + k ≤ 20) by omega, show ¬(124 + k < 36) by omega, show ¬(124 + k < 51) by omega,
    show ¬(124 + k < 66) by omega, show ¬(124 + k < 68) by omega, show ¬(124 + k < 84) by omega, show ¬(124 + k < 100) by omega,
    show ¬(124 + k < 109) by omega, show ¬(124 + k < 116) by omega, show ¬(124 + k < 124) by omega, show 124 + k < 132 by omega, ite_true, ite_false]
  exact B_false (by rintro (h | h); exacts [h9 h.1, h10 h.1])

/-- the payload marks of the embedding are 0 or 1 -/
theorem feat_bool (t : Tok) (v : ℕ) (h1 : 100 ≤ v) (h2 : v < 124) : Chip.feat t v = 0 ∨ Chip.feat t v = 1 := by
  unfold Chip.feat
  simp only [show ¬(v = 0) by omega, show ¬(v ≤ 20) by omega, show ¬(v < 36) by omega, show ¬(v < 51) by omega, show ¬(v < 66) by omega,
    show ¬(v < 68) by omega, show ¬(v < 84) by omega, show ¬(v < 100) by omega, ite_false, h2, ite_true]
  split_ifs <;> (unfold B; split_ifs <;> simp)

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} {s : M.State} {j : ℕ}
include T L

/-- Everything that the choice of the next token depends on, at a position inside a record. -/
theorem Inv.posIn (I : Inv E tok σ S n s j) (hop : M.opOf (E.rom s.pc) ∈ baseOps) : PosIn (σ n) E s j := by
  have hn := I.pos
  have h0 := T.one hn
  obtain ⟨h6, h9, h10, h11, h17, h19⟩ := baseFams_ok _ I.fam
  have F := I.front
  have e2 : Eqns (σ n) nodes2 := T.ff n hn 2
  have e4 : Eqns (σ n) nodes4 := T.ff n hn 4
  have e8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have e10 : Eqns (σ n) nodes10 := T.ff n hn 10
  have e12 : Eqns (σ n) nodes12 := T.ff n hn 12
  have cj := count_j T hn F I.begin0
  have cv := count_v T hn F I.begin0 h9 h10
  have hw := word_index T hn F I.jump0 I.anchor I.count
  have hb := word_bytes T L hn F I.jump0 I.anchor I.count
  obtain ⟨pA, pB, pC⟩ := ports T hn hb I.regs
  have hm : Mark (σ n) (M.opOf (E.rom s.pc)) := mark_word h0 e8 hb (baseOps_ok _ hop).1 (baseOps_ok _ hop).2.1.symm
  have hI := imm_word h0 e8 hb
  have jv := jInt_val h0 e2 cj
  have jb := jbin_bits h0 e4 jv (Nat.min_le_right j 66)
  have jbool : ∀ i, i < 7 → Bool01 (σ n) (dim (jbinId i)) := fun i hi => jb.bool hi
  obtain ⟨ea, hea, hEA⟩ := any_address h0 e10 e12 hop hm (s.get _).isLt (s.get _).isLt (M.immOf _).isLt pA pB hI jbool
  have hrs2 : ∀ k, k < 5 → Bool01 (σ n) (slotRs2 k) := (slot_bits h0 e8 hb 3 (by norm_num) (by norm_num)).bool'
  have hqr := qr_zero h0 e10 hm pB (spare_bits h0 e8 hb) hrs2 jv (Nat.min_le_right j 66) (by
    have : ∀ u ∈ baseOps, u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD] := by decide
    exact this _ hop)
  have hmem := fun e he => mem_read T hn I.ram1 I.ram2 (e := e) he
  have ht := text_read T L hn I.rest hEA hea
  refine
    { one := h0, e8 := e8, e10 := e10, e12 := e12, e14 := T.ff n hn 14, e16 := T.ff n hn 16, e18 := T.ff n hn 18, e20 := T.ff n hn 20
      own := ?_, full := ?_, j := jt_val h0 e2 cj, v := ?_, jbin := jbool, w := hw, rom := hb, op := hop, regA := pA, regB := pB, regC := pC
      mem := ?_, mem1 := (hmem _ hEA).bool', data := ?_, data1 := ?_, text := ?_, text1 := ht.1, quo := ?_, dig := ?_, dig1 := ?_, digit := ?_, tok := ?_
      byte1 := ?_, carry1 := ?_ }
  · have := owner_val h0 e2 (r := True) (h := False) (t := False) (by rw [F.run]; simp) (by
      rw [show isHALT = dim (17 + 1) from rfl, T.fam hn 17 (by norm_num)]; exact B_congr (by simp [h17])) (by rw [T.tcc0 hn]; simp [B]) (by simp) (by simp)
    rw [this]; simp [B]
  · rw [cnt_val h0 e2 (count_n T hn F I.jump0) 62 (by norm_num)]
    have := I.count
    exact B_congr (by omega)
  · intro m hm'
    exact bool_of_B (by rw [ev_dim]; exact vt_val h0 e2 cv m hm')
  · intro e he h15
    have := hmem e he
    rwa [Nat.mod_eq_of_lt h15] at this
  · intro e he h1 h2 k hk
    rw [drom_bytes T L hn he k hk, show e / 4 % 32768 = (e - 131072) / 4 by omega]
  · intro k hk
    exact ⟨_, byte_le _ _, drom_bytes T L hn hEA k hk⟩
  · intro e he h1 h2
    exact (text_read T L hn I.rest he (by omega)).2 h1 h2
  · intro i hi
    exact quo_bits T hn I.rest (nd_val h0 e4 jv (Nat.min_le_right j 66) (vInt_val h0 e2 cv) (Nat.min_le_right j 3)) i hi
  · intro r b hr hb'
    left; exact dig_zero T L hn I.rest hqr r b hr hb'
  · exact dig1_bool T hn (jt_val h0 e2 cj) fun h hh x hx r hr => by
      obtain ⟨a, ha⟩ := L.dig h (by omega) x hx r hr
      exact ⟨a, fun c => by rw [I.rest.dig h (by omega) x hx]; exact ha c⟩
  · intro k hk
    unfold kk; rw [ev_dim, T.feat n hn (124 + k) ⟨by omega, by omega, by omega⟩]; exact feat_zero I.fam k hk
  · refine ⟨?_, ?_, T.tcc0 hn⟩
    · rw [show isBYTE = dim (6 + 1) from rfl, T.fam hn 6 (by norm_num), B_false h6]
    · rw [show isHALT = dim (17 + 1) from rfl, T.fam hn 17 (by norm_num), B_false h17]
  · intro i hi
    unfold Bool01 pBYTE; rw [ev_dim, T.feat n hn (100 + i) ⟨by omega, by omega, by omega⟩]; exact feat_bool _ _ (by omega) (by omega)
  · intro i h1 h2
    unfold Bool01 pBD; rw [ev_dim, T.feat n hn (116 + i) ⟨by omega, by omega, by omega⟩]; exact feat_bool _ _ (by omega) (by omega)

end

end Chip
