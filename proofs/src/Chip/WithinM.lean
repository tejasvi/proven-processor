/-
Chip.WithinM: inside the record of a multiplication, a division or a shifted addition the states hold the machine state and the quotient digits said
so far; from this follows everything that the choice of the next token depends on.
-/
import Chip.Writes
import Chip.PosMTok

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the digit that a token announces: the one whose number a start token says, or the one behind a digit token; 8 for every other token -/
def nextDigit (t : Tok) : ℕ := if t.fam = M.fQS then t.pay else if t.fam = M.fQD then t.pay / 16 + 1 else 8

/-- After position `n` the states hold the machine state `s`; `j` tokens of the present record have been read, `v` of them behind the last quotient token,
and the tables of the quotient hold the digits `g`. -/
structure InvM (E : M.Env) (tok : ℕ → Tok) (σ : Vals) (S : States) (n : ℕ) (s : M.State) (j v : ℕ) (g : ℕ → ℕ) : Prop where
  pos : 3 ≤ n
  fam : (tok n).fam ∈ M.fQS :: M.fQD :: baseFams
  jump0 : Tok.jr (tok n) → s.n = 0
  begin0 : Tok.begins (tok n) → j = 0 ∧ v = 0
  quot0 : Tok.quot (tok n) → v = 0
  anchor : s.anchor < 65536
  count : s.n ≤ 63
  ctrl : Ctrl σ S n ⟨s.anchor, s.n, j, v, true⟩
  front : FrontVals (σ n) ⟨s.anchor, s.n, j, v, true⟩
  regs : ∀ p, p < 3 → RegRows (S 9 p 0 n) s.reg
  ram1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (s.ram (ramIdx h x r))
  ram2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (s.ram (ramIdx (16 + h) x r))
  dig : ∀ j, j < 8 → ∀ x, x < 2 → S 11 j x n = S 11 j x 2
  txt : ∀ x, x < 2 → S 19 0 x n = S 19 0 x 2
  g16 : ∀ d, g d < 16
  quo : QuoRows S n g

theorem famsM_ok : ∀ f ∈ M.fQS :: M.fQD :: baseFams, f ≠ 6 ∧ f ≠ 11 ∧ f ≠ 17 ∧ f ≠ 19 := by decide

/-- between two records the invariant of the base instructions holds, and the tables hold some digits -/
theorem Inv.toM {E : M.Env} {tok : ℕ → Tok} {σ : Vals} {S : States} {n : ℕ} {s : M.State} (I : Inv E tok σ S n s 0) : ∃ g, InvM E tok σ S n s 0 0 g := by
  obtain ⟨g, g16, hg⟩ := I.rest.quo
  obtain ⟨_, h9, h10, _⟩ := baseFams_ok _ I.fam
  exact ⟨g, I.pos, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ I.fam), I.jump0, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, I.anchor, I.count, I.ctrl, I.front,
    I.regs, I.ram1, I.ram2, I.rest.dig, I.rest.txt, g16, hg⟩

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ}

/-! ### the counters and the instruction word, for any counts -/

section
variable (hn : 3 ≤ n) {c : Ctl} (F : FrontVals (σ n) c)
include T hn F

theorem countM_n (jump0 : Tok.jr (tok n) → c.n = 0) : Count (σ n) xn isJR c.n := by
  by_cases h : Tok.jr (tok n)
  · exact Or.inl ⟨by rw [T.jr hn, B_true h], jump0 h⟩
  · have z : ev (σ n) isJR = 0 := by rw [T.jr hn, B_false h]
    exact Or.inr ⟨z, F.n z⟩
theorem countM_j (begin0 : Tok.begins (tok n) → c.j = 0) : Count (σ n) xj recStart c.j := by
  by_cases h : Tok.begins (tok n)
  · exact Or.inl ⟨by rw [T.recStart hn, B_true h], begin0 h⟩
  · have z : ev (σ n) recStart = 0 := by rw [T.recStart hn, B_false h]
    exact Or.inr ⟨z, F.j z⟩
theorem countM_v (begin0 : Tok.begins (tok n) ∨ Tok.quot (tok n) → c.v = 0) : Count (σ n) xv vReset c.v := by
  by_cases h : Tok.begins (tok n) ∨ Tok.quot (tok n)
  · exact Or.inl ⟨by rw [T.vReset hn, B_true h], begin0 h⟩
  · have z : ev (σ n) vReset = 0 := by rw [T.vReset hn, B_false h]
    exact Or.inr ⟨z, F.v z⟩

/-- the word index of the instruction -/
theorem wordM_index (jump0 : Tok.jr (tok n) → c.n = 0) (ha : c.anchor < 65536) (hc : c.n ≤ 63) : Bits (σ n) (d1 wId) 16 ((c.anchor + c.n) % 65536) := by
  have h0 := T.one hn
  have e : ev (σ n) nInt = (c.n : ℚ) := by rw [nInt_val h0 (T.ff n hn 2) (countM_n T hn F jump0), Nat.min_eq_left hc]
  exact w_bits h0 F.anchor (by simpa using ha) e hc (T.ff n hn 4)

include L in
/-- the four bytes of the instruction word -/
theorem wordM_bytes (jump0 : Tok.jr (tok n) → c.n = 0) (ha : c.anchor < 65536) (hc : c.n ≤ 63) : ∀ k, k < 4 →
    ev (σ n) (romB k) = (M.byte (E.rom ((c.anchor + c.n) % 65536)) k : ℚ) := fun k hk =>
  rom_bytes T L hn (wordM_index T hn F jump0 ha hc) (Nat.mod_lt _ (by norm_num)) k hk
end

/-! ### one position -/

variable {s : M.State} {j v : ℕ} {g : ℕ → ℕ}
include T L

theorem InvM.bytes (I : InvM E tok σ S n s j v g) : ∀ k, k < 4 → ev (σ n) (romB k) = (M.byte (E.rom s.pc) k : ℚ) :=
  wordM_bytes T L I.pos I.front I.jump0 I.anchor I.count

/-- the number that the digits so far make, as the quotient register shows it -/
def quoNow (g : ℕ → ℕ) (nd : ℕ) : ℕ := num (fun i => if i < nd then g (nd - 1 - i) else 0) 8

omit T L in
theorem quoNow_lt {g : ℕ → ℕ} (h : ∀ d, g d < 16) (nd : ℕ) : quoNow g nd < 2 ^ 32 := by
  have b : ∀ i, i < 8 → (if i < nd then g (nd - 1 - i) else 0) < 16 := fun i _ => by
    split_ifs
    · exact h _
    · norm_num
  have lt : ∀ k, k ≤ 8 → num (fun i => if i < nd then g (nd - 1 - i) else 0) k < 16 ^ k := by
    intro k
    induction k with
    | zero => intro _; simp [num_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Nat.mul_le_mul_right (16 ^ k) (show (if k < nd then g (nd - 1 - k) else 0) ≤ 15 by have := b k (by omega); omega)
      rw [num_succ, pow_succ]; omega
  have := lt 8 le_rfl
  unfold quoNow; norm_num at this ⊢; exact this

omit L in
/-- the digit that follows is the one that the token announces -/
theorem digit_of_tok (hn : 3 ≤ n) : Digit (σ n) (nextDigit (tok n)) := by
  intro k hk
  unfold kk; rw [ev_dim, T.feat n hn (124 + k) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(124 + k = 0) by omega, show ¬(124 + k ≤ 20) by omega, show ¬(124 + k < 36) by omega, show ¬(124 + k < 51) by omega,
    show ¬(124 + k < 66) by omega, show ¬(124 + k < 68) by omega, show ¬(124 + k < 84) by omega, show ¬(124 + k < 100) by omega,
    show ¬(124 + k < 109) by omega, show ¬(124 + k < 116) by omega, show ¬(124 + k < 124) by omega, show 124 + k < 132 by omega, ite_true, ite_false,
    show 124 + k - 124 = k by omega]
  apply B_congr
  unfold nextDigit
  by_cases h1 : (tok n).fam = M.fQS
  · rw [ite_eq_left h1]
    have h2 : ¬(tok n).fam = M.fQD := by rw [h1]; decide
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h.symm
      · exact absurd h h2
    · intro h; exact Or.inl ⟨h1, h.symm⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (tok n).fam = M.fQD
    · rw [ite_eq_left h2]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h h1
        · exact h.symm
      · intro h; exact Or.inr ⟨h2, h.symm⟩
    · rw [ite_eq_right h2]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd h h1
        · exact absurd h h2
      · intro h; omega

/-- Everything that the choice of the next token depends on, at a position inside the record of an operation of this file. -/
theorem InvM.posM (I : InvM E tok σ S n s j v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) (h66 : j ≤ 66) (h3 : v ≤ 3) (h8 : j - v - 1 ≤ 8) :
    PosM (σ n) E s j v (nextDigit (tok n)) (quoNow g (j - v - 1)) := by
  have hn := I.pos
  have h0 := T.one hn
  obtain ⟨h6, h11, h17, h19⟩ := famsM_ok _ I.fam
  have F := I.front
  have e2 : Eqns (σ n) nodes2 := T.ff n hn 2
  have e4 : Eqns (σ n) nodes4 := T.ff n hn 4
  have e8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have e10 : Eqns (σ n) nodes10 := T.ff n hn 10
  have e12 : Eqns (σ n) nodes12 := T.ff n hn 12
  have cj := countM_j T hn F fun h => (I.begin0 h).1
  have cv := countM_v T hn F fun h => h.elim (fun h => (I.begin0 h).2) I.quot0
  have hw := wordM_index T hn F I.jump0 I.anchor I.count
  have hb := I.bytes T L
  have ok := mOps_ok _ hop
  obtain ⟨pA, pB, pC⟩ := ports T hn hb I.regs
  have hm : Mark (σ n) (M.opOf (E.rom s.pc)) := mark_word h0 e8 hb ok.1 ok.2.1.symm
  have hI := imm_word h0 e8 hb
  have jv := jInt_val h0 e2 cj
  have vv := vInt_val h0 e2 cv
  simp only at jv vv
  rw [Nat.min_eq_left h66] at jv
  rw [Nat.min_eq_left h3] at vv
  have jb := jbin_bits h0 e4 jv h66
  have jbool : ∀ i, i < 7 → Bool01 (σ n) (dim (jbinId i)) := fun i hi => jb.bool hi
  have hR := (adder_others h0 e10 e12 pA pB hI hm ok.2.2.2.2.2.1).1
  have hEA := ea_bits hR (ea_others h0 e10 e12 pA jbool hm ok.2.2.1 ok.2.2.2.1)
  have hrs2 : ∀ k, k < 5 → Bool01 (σ n) (slotRs2 k) := (slot_bits h0 e8 hb 3 (by norm_num) (by norm_num)).bool'
  have hqr := qr_zero h0 e10 hm pB (spare_bits h0 e8 hb) hrs2 jv h66 (by
    have : ∀ u ∈ mOps, u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD] := by decide
    exact this _ hop)
  have nd := nd_val h0 e4 jv h66 vv h3
  have jt := jt_val h0 e2 cj
  exact
    { one := h0, e8 := e8, e10 := e10, e12 := e12, e14 := T.ff n hn 14, e16 := T.ff n hn 16, e18 := T.ff n hn 18, e20 := T.ff n hn 20
      own := by
        have := owner_val h0 e2 (r := True) (h := False) (t := False) (by rw [F.run]; simp) (by
          rw [show isHALT = dim (17 + 1) from rfl, T.fam hn 17 (by norm_num)]; exact B_congr (by simp [h17])) (by rw [T.tcc0 hn]; simp [B]) (by simp) (by simp)
        rw [this]; simp [B]
      full := by
        rw [cnt_val h0 e2 (countM_n T hn F I.jump0) 62 (by norm_num)]
        have := I.count
        exact B_congr (by simp only; omega)
      j := jt, v := vt_val h0 e2 cv, jbin := jbool, w := hw, rom := hb, op := hop, regA := pA, regB := pB, regC := pC
      mem1 := (mem_read T hn I.ram1 I.ram2 hEA).bool'
      data1 := fun k hk => ⟨_, byte_le _ _, drom_bytes T L hn hEA k hk⟩
      text1 := text_bool T L hn I.txt hEA
      quo := quo_num T hn I.quo h8 (fun d h1 h2 => by rw [nd d h1 h2]; exact B_congr (by omega)) (fun d _ => I.g16 d)
      quo_lt := quoNow_lt I.g16 _
      dig := fun p r b h1 h2 hr hb' => by
        rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
        · exact dig1_bool T hn jt (fun k hk x hx r hr => by rw [I.dig k (by omega) x hx]; exact L.dig k (by omega) x hx r hr) r b hr hb'
        · exact Or.inl (dig2_zero T hn hqr r b hr hb')
      digit := digit_of_tok T hn
      tok := by
        refine ⟨?_, ?_, T.tcc0 hn⟩
        · rw [show isBYTE = dim (6 + 1) from rfl, T.fam hn 6 (by norm_num), B_false h6]
        · rw [show isHALT = dim (17 + 1) from rfl, T.fam hn 17 (by norm_num), B_false h17]
      byte1 := fun i hi => by
        unfold Bool01 pBYTE; rw [ev_dim, T.feat n hn (100 + i) ⟨by omega, by omega, by omega⟩]; exact feat_bool _ _ (by omega) (by omega)
      carry1 := fun i h1 h2 => by
        unfold Bool01 pBD; rw [ev_dim, T.feat n hn (116 + i) ⟨by omega, by omega, by omega⟩]; exact feat_bool _ _ (by omega) (by omega) }

/-! ### the next position -/

omit T L in
theorem next_inner (c : Ctl) {t : Tok} (h : t.fam ∈ [M.fV, M.fQS, M.fQD]) :
    c.next t = ⟨c.anchor, c.n, c.j + 1, if t.fam = M.fV then c.v + 1 else 0, c.run⟩ := by
  simp only [M.fV, M.fQS, M.fQD, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;>
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h, M.fV, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1,
      M.fSS0, M.fSS1]

/-- a token inside the record: the counters go on, and a digit token writes its digit -/
theorem InvM.mid (I : InvM E tok σ S n s j v g) (h : (tok (n + 1)).fam ∈ [M.fV, M.fQS, M.fQD]) :
    InvM E tok σ S (n + 1) s (j + 1) (if (tok (n + 1)).fam = M.fV then v + 1 else 0) (digNext g (tok (n + 1)) (j + 1)) := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hb : ∀ f ∈ [M.fV, M.fQS, M.fQD], f ∈ M.fQS :: M.fQD :: baseFams ∧ f ∉ [1, 2, 3, 4] ∧ f ∉ [13, 14, 15, 16] ∧ f ≠ 11 ∧ f ≠ 4 ∧ f ≠ 5 ∧ f ≠ 18 ∧
      f ∉ [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17] := by decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb _ h
  obtain ⟨hC, hF⟩ := ctrl_step T hn I.ctrl (by simpa using I.anchor) (fun e => absurd e (by omega))
  rw [next_inner _ h] at hC hF
  have njr : ¬Tok.jr (tok (n + 1)) := by rintro (x | x); exacts [b5 x, b6 x]
  have nbg : ¬Tok.begins (tok (n + 1)) := by
    rintro (x | x)
    · exact b8 ((final_iff _).mp x)
    · exact b7 x
  have rg : ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) s.reg := fun p hp => by rw [regs_closed T hn b2 p hp]; exact I.regs p hp
  have hby := wordM_bytes T L hn hF (fun h => absurd h njr) I.anchor I.count
  have hBf := (ports T hn hby rg).2.1
  have jt := jt_val (T.one hn) (T.ff (n + 1) hn 2) (countM_j T hn hF fun h => absurd h nbg)
  have sd := seld_bool T hn hby hBf
  exact
    { pos := hn, fam := b1, jump0 := fun h => absurd h njr, begin0 := fun h => absurd h nbg
      quot0 := fun h => by
        rw [ite_eq_right]
        rintro x
        rcases h with h | h <;> rw [x] at h <;> exact absurd h (by decide)
      anchor := I.anchor, count := I.count, ctrl := hC, front := hF, regs := rg
      ram1 := fun k hk x hx r hr => by rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
      ram2 := fun k hk x hx r hr => by rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr
      dig := fun k hk x hx => by
        rw [dig_step T hn b4 (fun r hr => by have := (sd r hr).lit; rwa [ev_dim] at this) hk hx]; exact I.dig k hk x hx
      txt := fun x hx => by rw [text_step T hn hF.armed hx]; exact I.txt x hx
      g16 := digNext_lt I.g16 _ _
      quo := quo_step T hn I.quo jt }

/-- the marks of the instruction: its operation, its target register, and no return address -/
theorem InvM.marks (I : InvM E tok σ S n s j v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) : Mark (σ n) (M.opOf (E.rom s.pc)) ∧
    (∀ k, 1 ≤ k → k < 32 → ev (σ n) (dim (rdId k)) = B (M.rdOf (E.rom s.pc) = k)) ∧ ∀ i, 2 ≤ i → i < 20 → ev (σ n) (dim (linkId i)) = 0 := by
  have hn := I.pos
  have h0 := T.one hn
  have e8 : Eqns (σ n) nodes8 := T.ff n hn 8
  have hb := I.bytes T L
  have ok := mOps_ok _ hop
  refine ⟨mark_word h0 e8 hb ok.1 ok.2.1.symm, fun k h1 h2 => by rw [ev_dim]; exact rd_word h0 e8 hb k h1 (by omega), fun i h1 h2 => ?_⟩
  have e : ev (σ n) nInt = (s.n : ℚ) := by
    have := nInt_val h0 (T.ff n hn 2) (countM_n T hn I.front I.jump0)
    simp only at this
    rw [this, Nat.min_eq_left I.count]
  have hW := w1_bits h0 I.front.anchor (by simpa using I.anchor) e I.count (T.ff n hn 4)
  have := link_mark h0 e8 hb (fun k _ => byte_le _ k) ok.1 ok.2.1.symm hW (by have := I.anchor; have := I.count; simp only; omega) i h1 h2
  rw [ev_dim, this, B_false]
  rintro ⟨h, _⟩
  have lo := ok.2.2.2.2.2.2.2.2.2.2.2.1
  rcases h with h | h
  · rw [show uJAL = 37 from rfl] at h; omega
  · rw [show uJALR = 38 from rfl] at h; omega

/-- The record of a value ends: register `rd` holds it, and between the records the invariant of the base instructions holds again. -/
theorem InvM.value (I : InvM E tok σ S n s j v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) (h63 : s.n ≠ 63) {x : Word}
    (h : (tok (n + 1)).fam = 1 ∨ ((tok (n + 1)).fam = 2 ∧ (tok n).fam = 0) ∨ ((tok (n + 1)).fam = 3 ∧ (tok n).fam = 0 ∧ (tok (n - 1)).fam = 0 ∧ 4 ≤ n))
    (hv : ∀ i, i < 32 → spelled (tok (n - 1)) (tok n) (tok (n + 1)) i = x.toNat.testBit i) :
    Inv E tok σ S (n + 1) (s.set (M.rdOf (E.rom s.pc)) x).next 0 := by
  have p := I.pos
  have hn : 3 ≤ n + 1 := by omega
  have hf : (tok (n + 1)).fam ∈ [M.fF0, M.fF1, M.fF2] := by
    simp only [M.fF0, M.fF1, M.fF2, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hb : ∀ f ∈ [M.fF0, M.fF1, M.fF2], f ∈ baseFams ∧ f ∈ [1, 2, 3, 4] ∧ f ∉ [13, 14, 15, 16] ∧
      f ∈ [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1] := by decide
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hf
  obtain ⟨hm, hr, hl⟩ := I.marks T L hop
  have nw : M.opOf (E.rom s.pc) ∉ M.noWrites := by
    have : ∀ u ∈ mOps, u ∉ M.noWrites := by decide
    exact this _ hop
  have rows : ∀ k, 1 ≤ k → k < 32 → ev (σ n) (dim (rdId k) ++ smul (-1) noWrite) = B (M.rdOf (E.rom s.pc) = k) := fun k h1 h2 => by
    rw [ev_append, ev_smul, hr k h1 h2, noWrite_val hm, B_false nw]; push_cast; ring
  have sp : ∀ i, i < 32 → ((regSrc i).map fun s => max (chv σ (n + 1) ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (x.toNat.testBit i = true) := by
    intro i hi
    rw [spell_reg T hn (by simp only [show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega]; rcases h with h | h | h
                           · exact Or.inl h
                           · exact Or.inr (Or.inl ⟨h.1, h.2, p⟩)
                           · exact Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2.1, by omega⟩))
      (fun i h1 h2 => by rw [show n + 1 - 1 = n from rfl]; exact hl i h1 h2) i hi]
    rw [show n + 1 - 1 = n from rfl, show n + 1 - 2 = n - 1 by omega, hv i hi]
  have regs' : ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) (s.set (M.rdOf (E.rom s.pc)) x).reg := by
    intro q hq
    obtain ⟨d, e⟩ := file_state T hn q hq
    rw [e]
    refine (file_step (rd := M.rdOf (E.rom s.pc)) (w := x) (T.one hn) (T.one I.pos) (I.regs q hq) (regGate_val T hn) (M.rdOf_lt _) (fun k h1 h2 => ?_)
      (fun _ _ => sp)).congr fun r h1 _ => ?_
    · rw [show n + 1 - 1 = n from rfl, rows k h1 h2, B_eq_one]
      exact ⟨Lit.b _, eq_comm⟩
    · show _ = if r = M.rdOf (E.rom s.pc) then x else s.reg r
      by_cases h : r = M.rdOf (E.rom s.pc)
      · rw [ite_eq_left ⟨b2, h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun hh => h hh.2), ite_eq_right h]
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by omega)) (next_last _ b4) I.anchor
    (by have := I.count; show s.n + 1 ≤ 63; omega) regs' ?_ ?_ ⟨⟨g, I.g16, I.quo⟩, I.dig, I.txt⟩
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr

end

end Chip
