/-
Chip.Writes: the last token of a record writes a register or a word of the memory.
-/
import Chip.Across

open scoped BigOperators

namespace Chip

open M (Tok Word)

theorem noWrite_val {σ : Val} {u : ℕ} (hm : Mark σ u) : ev σ noWrite = B (u ∈ M.noWrites) :=
  ev_anyOf hm [uSB, uSH, uSW, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU] (by decide) (by decide)
theorem stores_val {σ : Val} {u : ℕ} (hm : Mark σ u) : ev σ storesF = B (u ∈ [M.oSB, M.oSH, M.oSW]) :=
  ev_anyOf hm [uSB, uSH, uSW] (by decide) (by decide)

/-- the data of a word store -/
theorem sd_val {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) {c : ℕ} (hC : Bits σ C 32 c) {v : Prop} [Decidable v] (hV : ev σ isV = B v) (i : ℕ) (hi : i < 32) :
    σ (sdId i) = B (c.testBit i = true ∧ ¬v) := by
  have m : (⟨sdId i, tAnd [C i, neg isV], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  rw [Says.eqns_get h10 m, Says.gate h0 (.cons (hC i hi) (.one (Says.ev_not h0 hV)))]; push_cast; ring

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
  {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hop : M.opOf (E.rom s.pc) ∈ baseOps)
include T L I hop

theorem Inv.marks : Mark (σ n) (M.opOf (E.rom s.pc)) ∧ (∀ k, 1 ≤ k → k < 32 → ev (σ n) (dim (rdId k)) = B (M.rdOf (E.rom s.pc) = k)) ∧
    ∀ i, 2 ≤ i → i < 20 → ev (σ n) (dim (linkId i)) =
      B ((M.opOf (E.rom s.pc) = M.oJAL ∨ M.opOf (E.rom s.pc) = M.oJALR) ∧ (M.linkOf s).testBit i = true) := by
  have hn := I.pos
  have h0 := T.one hn
  have e8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have hb := word_bytes T L hn I.front I.jump0 I.anchor I.count
  have b1 := (baseOps_ok _ hop).1
  have b2 := (baseOps_ok _ hop).2.1
  refine ⟨mark_word h0 e8 hb b1 b2.symm, fun k h1 h2 => by rw [ev_dim]; exact rd_word h0 e8 hb k h1 (by omega), fun i h1 h2 => ?_⟩
  have e : ev (σ n) nInt = (s.n : ℚ) := by rw [nInt_val h0 (T.ff n hn 2) (count_n T hn I.front I.jump0), Nat.min_eq_left I.count]
  have hW := w1_bits h0 I.front.anchor (by simpa using I.anchor) e I.count (T.ff n hn 4)
  have := link_mark h0 e8 hb (fun k _ => byte_le _ k) b1 b2.symm hW (by have := I.anchor; have := I.count; simp only; omega) i h1 h2
  rw [ev_dim, this]
  exact B_congr Iff.rfl

/-- what chooses the row of the register file at the next token -/
theorem Inv.rows (k : ℕ) (h1 : 1 ≤ k) (h2 : k < 32) :
    ev (σ n) (dim (rdId k) ++ smul (-1) noWrite) = B (M.rdOf (E.rom s.pc) = k) - B (M.opOf (E.rom s.pc) ∈ M.noWrites) := by
  obtain ⟨hm, hr, _⟩ := I.marks T L hop
  rw [ev_append, ev_smul, hr k h1 h2, noWrite_val hm]; push_cast; ring

/-- a taken branch leaves the registers alone -/
theorem Inv.regs_keep (hw : M.opOf (E.rom s.pc) ∈ M.noWrites) : ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) s.reg := by
  intro p hp
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  obtain ⟨d, e⟩ := file_state T hn p hp
  rw [e]
  refine (file_step (rd := 0) (w := 0) (T.one hn) (T.one I.pos) (I.regs p hp) (regGate_val T hn) (by norm_num) (fun k h1 h2 => ?_)
    (fun _ h => absurd rfl h)).congr fun r h1 _ => ite_eq_right (by rintro ⟨_, h⟩; omega)
  rw [show n + 1 - 1 = n from rfl, I.rows T L hop k h1 h2, B_true hw]
  by_cases h : M.rdOf (E.rom s.pc) = k
  · rw [B_true h]; exact ⟨by rw [sub_self]; exact Lit.zero, ⟨fun h => by norm_num at h, fun h => by omega⟩⟩
  · rw [B_false h]; exact ⟨⟨-1, by norm_num, by norm_num⟩, ⟨fun h => by norm_num at h, fun h => by omega⟩⟩

/-- the last token of a value or a jump writes register `rd` -/
theorem Inv.regs_set (hw : M.opOf (E.rom s.pc) ∉ M.noWrites) (hf : (tok (n + 1)).fam ∈ [1, 2, 3, 4]) {v : Word}
    (hv : ∀ i, i < 32 → ((regSrc i).map fun s => max (chv σ (n + 1) ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (v.toNat.testBit i = true)) :
    ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) (s.set (M.rdOf (E.rom s.pc)) v).reg := by
  intro p hp
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  obtain ⟨d, e⟩ := file_state T hn p hp
  rw [e]
  refine (file_step (rd := M.rdOf (E.rom s.pc)) (w := v) (T.one hn) (T.one I.pos) (I.regs p hp) (regGate_val T hn) (M.rdOf_lt _) (fun k h1 h2 => ?_)
    (fun _ _ => hv)).congr fun r h1 _ => ?_
  · rw [show n + 1 - 1 = n from rfl, I.rows T L hop k h1 h2, B_false hw, sub_zero, B_eq_one]
    exact ⟨Lit.b _, eq_comm⟩
  · show _ = if r = M.rdOf (E.rom s.pc) then v else s.reg r
    by_cases h : r = M.rdOf (E.rom s.pc)
    · rw [ite_eq_left ⟨hf, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hh => h hh.2), ite_eq_right h]

/-- the last token of a store writes the word at the address -/
theorem Inv.ram_set (ho : M.opOf (E.rom s.pc) ∈ [M.oSB, M.oSH, M.oSW]) (he : M.eaOf E s < 32768)
    (hf : (tok (n + 1)).fam = (if M.eaOf E s / 64 % 2 = 0 then 13 else 14) ∨ (tok (n + 1)).fam = if M.eaOf E s / 64 % 2 = 0 then 15 else 16) {m : Word}
    (hm : ∀ i, i < 32 → max (128 * ev (σ n) (dim (sdId i))) 0 +
      max (chv σ (n + 1) ⟨0, smul 128 (pieceF (isSS0 ++ isSS1) (wordPiece i).1), (wordPiece i).2⟩) 0 = 128 * B (m.toNat.testBit i = true)) :
    (∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x (n + 1)) r ((fun i => if i = M.eaOf E s / 4 then m else s.ram i) (ramIdx h x r))) ∧
    (∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x (n + 1)) r ((fun i => if i = M.eaOf E s / 4 then m else s.ram i) (ramIdx (16 + h) x r))) := by
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  have P := I.posIn T L hop
  have hEA : Bits (σ (n + 1 - 1)) EA 32 (M.eaOf E s) := P.addr (by
    have : ∀ u ∈ [M.oSB, M.oSH, M.oSW], u ∈ opsADDI := by decide
    exact this _ ho)
  have hst : ev (σ (n + 1 - 1)) storesF = B True := by rw [show n + 1 - 1 = n from rfl, stores_val (I.marks T L hop).1]; exact B_congr (by simp only [ho])
  have gate : ∀ x, x < 2 → ev (σ (n + 1)) (bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = B (x = M.eaOf E s / 64 % 2) := by
    intro x hx
    interval_cases x
    · rw [show (bif Nat.beq 0 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST0 ++ isSS0 from rfl, ramGate0_val T hn]
      apply B_congr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hf with h6 <;> omega
    · rw [show (bif Nat.beq 1 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST1 ++ isSS1 from rfl, ramGate1_val T hn]
      apply B_congr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs at hf with h6 <;> omega
  have place : ∀ (h x r : ℕ) (w : Word), h < 32 → x < 2 → r < 128 →
      (if x = M.eaOf E s / 64 % 2 ∧ True ∧ M.eaOf E s / 16384 % 2 * 16 + M.eaOf E s / 4 % 16 = h ∧ r = M.eaOf E s / 128 % 128 then w else s.ram (ramIdx h x r)) =
        (fun i => if i = M.eaOf E s / 4 then w else s.ram i) (ramIdx h x r) := by
    intro h x r w hh hx hr
    have key : (x = M.eaOf E s / 64 % 2 ∧ True ∧ M.eaOf E s / 16384 % 2 * 16 + M.eaOf E s / 4 % 16 = h ∧ r = M.eaOf E s / 128 % 128) ↔
        ramIdx h x r = M.eaOf E s / 4 := by
      unfold ramIdx
      generalize M.eaOf E s = e at he ⊢
      rw [show e / 64 = e / 4 / 16 by omega, show e / 16384 = e / 4 / 4096 by omega, show e / 128 = e / 4 / 32 by omega]
      have hq : e / 4 < 8192 := by omega
      generalize e / 4 = q at hq ⊢
      constructor
      · rintro ⟨a, _, b, c⟩
        have := idx_split q
        rw [Nat.mod_eq_of_lt hq] at this
        have h1 : h / 16 = q / 4096 % 2 := by omega
        have h2 : h % 16 = q % 16 := by omega
        rw [h1, h2, c, a]; exact this
      · intro a
        have h1 : q / 16 = 256 * (h / 16) + 2 * r + x := by omega
        have h2 : q / 32 = 128 * (h / 16) + r := by omega
        have h3 : q / 4096 = h / 16 := by omega
        refine ⟨by omega, trivial, by omega, by omega⟩
    simp only [key]
  refine ⟨fun h hh x hx r hr => ?_, fun h hh x hx r hr => ?_⟩
  · obtain ⟨d, e⟩ := ram_state1 T hn h x hh hx
    rw [e]
    have := ram_step (T.one hn) (T.one I.pos) hEA (h := h) (by omega) (dest := d) (x := x) (ram := fun r => s.ram (ramIdx h x r)) (I.ram1 h hh x hx)
      hst (gate x hx) (w := m) (fun _ _ => hm) r hr
    rwa [place h x r m (by omega) hx hr] at this
  · obtain ⟨d, e⟩ := ram_state2 T hn h x hh hx
    rw [e]
    have := ram_step (T.one hn) (T.one I.pos) hEA (h := 16 + h) (by omega) (dest := d) (x := x) (ram := fun r => s.ram (ramIdx (16 + h) x r)) (I.ram2 h hh x hx)
      hst (gate x hx) (w := m) (fun _ _ => hm) r hr
    rwa [place (16 + h) x r m (by omega) hx hr] at this

/-! ### the state after the last token -/

/-- the record of a value ends: register `rd` holds it -/
theorem Inv.value (h63 : s.n ≠ 63) (hw : M.opOf (E.rom s.pc) ∉ M.noValues) {v : Word}
    (h : (tok (n + 1)).fam = 1 ∨ ((tok (n + 1)).fam = 2 ∧ (tok n).fam = 0) ∨ ((tok (n + 1)).fam = 3 ∧ (tok n).fam = 0 ∧ (tok (n - 1)).fam = 0 ∧ 4 ≤ n))
    (hv : ∀ i, i < 32 → spelled (tok (n - 1)) (tok n) (tok (n + 1)) i = v.toNat.testBit i) :
    Inv E tok σ S (n + 1) (s.set (M.rdOf (E.rom s.pc)) v).next 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf : (tok (n + 1)).fam ∈ [M.fF0, M.fF1, M.fF2] := by
    simp only [M.fF0, M.fF1, M.fF2, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hb : ∀ f ∈ [M.fF0, M.fF1, M.fF2], f ∈ baseFams ∧ f ∈ [1, 2, 3, 4] ∧ f ∉ [13, 14, 15, 16] ∧
      f ∈ [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1] := by decide
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hf
  have nw : M.opOf (E.rom s.pc) ∉ M.noWrites ∧ ¬(M.opOf (E.rom s.pc) = M.oJAL ∨ M.opOf (E.rom s.pc) = M.oJALR) := by
    unfold M.noValues at hw
    simp only [List.mem_append, not_or, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; exact hw
  have lk := (I.marks T L hop).2.2
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by omega)) (next_last _ b4) I.anchor
    (by have := I.count; show s.n + 1 ≤ 63; omega) (I.regs_set T L hop nw.1 b2 fun i hi => ?_) ?_ ?_ I.rest
  · rw [spell_reg T hn (by simp only [show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega]; rcases h with h | h | h
                           · exact Or.inl h
                           · exact Or.inr (Or.inl ⟨h.1, h.2, p⟩)
                           · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩))
      (fun i h1 h2 => by rw [show n + 1 - 1 = n from rfl, lk i h1 h2, B_false (fun h => nw.2 h.1)]) i hi]
    rw [show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega, hv i hi]
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr

/-- a taken branch -/
theorem Inv.goto {w : ℕ} (h : tok (n + 1) = ⟨M.fJ, w⟩) (h16 : w < 65536) (hw : M.opOf (E.rom s.pc) ∈ M.noWrites) : Inv E tok σ S (n + 1) (s.jump w) 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf : (tok (n + 1)).fam = M.fJ := by rw [h]
  have hb : M.fJ ∈ baseFams ∧ M.fJ ∉ [13, 14, 15, 16] := by decide
  rw [← hf] at hb
  refine Inv.build T L hn hb.1 I.ctrl I.anchor (fun e => absurd e (by omega)) (j' := 0) (by rw [next_jump _ (by rw [hf]; decide), h]; rfl) h16
    (by show 0 ≤ 63; omega) (I.regs_keep T L hop hw) ?_ ?_ I.rest
  · intro k hk x hx r hr; rw [(ram_closed T hn hb.2 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn hb.2 k hk x hx).2]; exact I.ram2 k hk x hx r hr

/-- a jump that keeps the return address -/
theorem Inv.call {w : ℕ} (h : tok (n + 1) = ⟨M.fJ, w⟩) (h16 : w < 65536) (hw : M.opOf (E.rom s.pc) = M.oJAL ∨ M.opOf (E.rom s.pc) = M.oJALR) :
    Inv E tok σ S (n + 1) ((s.set (M.rdOf (E.rom s.pc)) (BitVec.ofNat 32 (M.linkOf s))).jump w) 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf : (tok (n + 1)).fam = M.fJ := by rw [h]
  have hb : M.fJ ∈ baseFams ∧ M.fJ ∈ [1, 2, 3, 4] ∧ M.fJ ∉ [13, 14, 15, 16] := by decide
  rw [← hf] at hb
  have nw : M.opOf (E.rom s.pc) ∉ M.noWrites := by rcases hw with hw | hw <;> rw [hw] <;> decide
  have lk := (I.marks T L hop).2.2
  have a := I.anchor
  have c := I.count
  have l20 : M.linkOf s < 2 ^ 20 := by unfold M.linkOf; norm_num; omega
  have lt : (BitVec.ofNat 32 (M.linkOf s)).toNat = M.linkOf s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans l20 (by norm_num))]
  refine Inv.build T L hn hb.1 I.ctrl I.anchor (fun e => absurd e (by omega)) (j' := 0) (by rw [next_jump _ (by rw [hf]; decide), h]; rfl) h16
    (by show 0 ≤ 63; omega) (I.regs_set T L hop nw hb.2.1 fun i hi => ?_) ?_ ?_ I.rest
  · rw [lt]
    exact spell_link T hn hf (fun i h1 h2 => by rw [show n + 1 - 1 = n from rfl, lk i h1 h2]; exact B_congr (by simp only [hw, true_and])) l20
      (by unfold M.linkOf; omega) i hi
  · intro k hk x hx r hr; rw [(ram_closed T hn hb.2.2 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn hb.2.2 k hk x hx).2]; exact I.ram2 k hk x hx r hr

/-- a word store -/
theorem Inv.word (hj : j = 0) (h63 : s.n ≠ 63) (ho : M.opOf (E.rom s.pc) = M.oSW) (he : M.eaOf E s < 32768)
    (hf : (tok (n + 1)).fam = if M.eaOf E s / 64 % 2 = 0 then 13 else 14) :
    Inv E tok σ S (n + 1) ({ s with ram := fun i => if i = M.eaOf E s / 4 then s.get (M.rdOf (E.rom s.pc)) else s.ram i } : M.State).next 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf' : (tok (n + 1)).fam ∈ [M.fST0, M.fST1] := by rw [hf]; split_ifs <;> decide
  have hb : ∀ f ∈ [M.fST0, M.fST1], f ∈ baseFams ∧ f ∉ [1, 2, 3, 4] ∧ (f = 13 ∨ f = 14) ∧
      f ∈ [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1] := by decide
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hf'
  have P := I.posIn T L hop
  have hV : ev (σ n) isV = B ((tok n).fam = 0) := T.fV p
  have nv : ¬(tok n).fam = 0 := I.piece0 hj
  obtain ⟨r1, r2⟩ := I.ram_set T L hop (by rw [ho]; decide) he (Or.inl hf) (m := s.get (M.rdOf (E.rom s.pc))) (fun i hi => by
    rw [spell_ram_none T hn b3 i hi, add_zero, ev_dim, sd_val (T.one p) P.e10 P.regC hV i hi, pos_or_zero]
    congr 1; exact B_congr (by simp [nv]))
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by omega)) (next_last _ b4) I.anchor
    (by have := I.count; show s.n + 1 ≤ 63; omega) ?_ r1 r2 I.rest
  intro q hq; rw [regs_closed T hn b2 q hq]; exact I.regs q hq

/-- a byte or halfword store: the three pieces before the last token spell the new word -/
theorem Inv.part (h63 : s.n ≠ 63) (ho : M.opOf (E.rom s.pc) = M.oSB ∨ M.opOf (E.rom s.pc) = M.oSH) (he : M.eaOf E s < 32768)
    (hf : (tok (n + 1)).fam = if M.eaOf E s / 64 % 2 = 0 then 15 else 16) (h5 : 5 ≤ n) {m : Word}
    (h1 : tok n = ⟨M.fV, m.toNat / 1073741824⟩) (h2 : tok (n - 1) = ⟨M.fV, m.toNat / 32768 % 32768⟩) (h3 : tok (n - 2) = ⟨M.fV, m.toNat % 32768⟩) :
    Inv E tok σ S (n + 1) ({ s with ram := fun i => if i = M.eaOf E s / 4 then m else s.ram i } : M.State).next 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf' : (tok (n + 1)).fam ∈ [M.fSS0, M.fSS1] := by rw [hf]; split_ifs <;> decide
  have hb : ∀ f ∈ [M.fSS0, M.fSS1], f ∈ baseFams ∧ f ∉ [1, 2, 3, 4] ∧ (f = 15 ∨ f = 16) ∧
      f ∈ [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1] := by decide
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hf'
  have P := I.posIn T L hop
  have hV : ev (σ n) isV = B ((tok n).fam = 0) := T.fV p
  have yv : (tok n).fam = 0 := by rw [h1]; rfl
  have mlt := m.isLt
  obtain ⟨r1, r2⟩ := I.ram_set T L hop (by rcases ho with ho | ho <;> rw [ho] <;> decide) he (Or.inr hf) (m := m) (fun i hi => by
    rw [spell_ram T hn b3 (by rw [show n + 1 - 1 = n from rfl]; exact yv) (by rw [show n + 1 - 2 = n - 1 by omega, h2]; rfl)
      (by rw [show n + 1 - 3 = n - 2 by omega, h3]; rfl) (by omega) i hi, ev_dim, sd_val (T.one p) P.e10 P.regC hV i hi, B_false (fun h => h.2 yv)]
    rw [show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega, h1, h2, h3]
    norm_num
    apply B_congr
    by_cases h15 : i < 15
    · simp only [h15, ite_true]
      rw [show (32768 : ℕ) = 2 ^ 15 from rfl, Nat.testBit_mod_two_pow]; simp [h15]
    · by_cases h30 : i < 30
      · simp only [h15, h30, ite_true, ite_false]
        rw [show (32768 : ℕ) = 2 ^ 15 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show i - 15 + 15 = i by omega]
        simp [show i - 15 < 15 by omega]
      · simp only [h15, h30, ite_false]
        rw [show (1073741824 : ℕ) = 2 ^ 30 from rfl, Nat.testBit_div_two_pow, show i - 30 + 30 = i by omega])
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by omega)) (next_last _ b4) I.anchor
    (by have := I.count; show s.n + 1 ≤ 63; omega) ?_ r1 r2 I.rest
  intro q hq; rw [regs_closed T hn b2 q hq]; exact I.regs q hq

end

end Chip
