/-
Chip.Across: from one position to the next.  The states after a token hold the machine state after it.
-/
import Chip.Within

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the counters at the next token -/

theorem next_mid (c : Ctl) {t : Tok} (h : t.fam ∈ [M.fV, M.fFLT, M.fHEX]) : c.next t = ⟨c.anchor, c.n, c.j + 1, c.v + 1, c.run⟩ := by
  simp only [M.fV, M.fFLT, M.fHEX, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;>
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1,
      M.fSS0, M.fSS1]
theorem next_last (c : Ctl) {t : Tok} (h : t.fam ∈ [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]) : c.next t = ⟨c.anchor, c.n + 1, 0, 0, c.run⟩ := by
  simp only [M.fF0, M.fF1, M.fF2, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;>
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1,
      M.fSS0, M.fSS1]
theorem next_jump (c : Ctl) {t : Tok} (h : t.fam ∈ [M.fJ, M.fR]) : c.next t = ⟨t.pay, 0, 0, 0, c.run⟩ := by
  simp only [M.fJ, M.fR, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;>
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1,
      M.fSS0, M.fSS1]
theorem next_go (c : Ctl) {t : Tok} (h : t.fam = M.fGO) : c.next t = ⟨c.anchor, c.n, 0, 0, true⟩ := by
  simp only [M.fGO] at h
  simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h, M.fJ, M.fR, M.fGO, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1, M.fHALT]

/-! ### shut write gates -/

theorem RegRows.congr {S : St} {reg reg' : ℕ → Word} (h : RegRows S reg) (e : ∀ r, 1 ≤ r → r < 32 → reg r = reg' r) : RegRows S reg' :=
  fun r h1 h2 => by rw [← e r h1 h2]; exact h r h1 h2

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

theorem file_state (p : ℕ) (hp : p < 3) : ∃ dest, S 9 p 0 n =
    stepSt σ n (tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fileVH dest) (S 9 p 0 (n - 1)) := by
  interval_cases p
  · exact ⟨_, T.state n hn 9 0 0 _ rfl _ rfl⟩
  · exact ⟨_, T.state n hn 9 1 0 _ rfl _ rfl⟩
  · exact ⟨_, T.state n hn 9 2 0 _ rfl _ rfl⟩

theorem ram_state1 (h x : ℕ) (hh : h < 16) (hx : x < 2) : ∃ dest, S 13 h x n =
    stepSt σ n (tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) (ramVH dest x) (S 13 h x (n - 1)) := by
  refine ⟨fun i => 2922 + i, ?_⟩
  have := T.state n hn 13 h x _ (tab_get 16 (fun h => ramHead h fun i => 2922 + i) h hh) (ramVH (fun i => 2922 + i) x) (by
    interval_cases x <;> rfl)
  exact this
theorem ram_state2 (h x : ℕ) (hh : h < 16) (hx : x < 2) : ∃ dest, S 15 h x n =
    stepSt σ n (tab 128 fun r => pick r (andPre (ramSel (16 + h) r ++ [storesF])) [0, 1, 0, 0]) (ramVH dest x) (S 15 h x (n - 1)) := by
  refine ⟨fun i => 2689 + i, ?_⟩
  have := T.state n hn 15 h x _ (tab_get 16 (fun h => ramHead (16 + h) fun i => 2689 + i) h hh) (ramVH (fun i => 2689 + i) x) (by
    interval_cases x <;> rfl)
  exact this

theorem regGate_val : ev (σ n) regGate = B ((tok n).fam ∈ [1, 2, 3, 4]) := T.fams hn [1, 2, 3, 4] (by decide) (by decide) regGate rfl
theorem ramGate0_val : ev (σ n) (isST0 ++ isSS0) = B ((tok n).fam ∈ [13, 15]) := T.fams hn [13, 15] (by decide) (by decide) _ rfl
theorem ramGate1_val : ev (σ n) (isST1 ++ isSS1) = B ((tok n).fam ∈ [14, 16]) := T.fams hn [14, 16] (by decide) (by decide) _ rfl

/-- a token that ends no value and no jump leaves the registers alone -/
theorem regs_closed (h : (tok n).fam ∉ [1, 2, 3, 4]) : ∀ p, p < 3 → S 9 p 0 n = S 9 p 0 (n - 1) := by
  intro p hp
  obtain ⟨d, e⟩ := file_state T hn p hp
  rw [e]; exact stepSt_closed (T.one hn) _ _ (v := fileVH d) rfl rfl (by rw [regGate_val T hn, B_false h])

/-- a token that ends no store leaves the memory alone -/
theorem ram_closed (h : (tok n).fam ∉ [13, 14, 15, 16]) : ∀ k, k < 16 → ∀ x, x < 2 → S 13 k x n = S 13 k x (n - 1) ∧ S 15 k x n = S 15 k x (n - 1) := by
  intro k hk x hx
  have h' : (tok n).fam ∉ [13, 15] ∧ (tok n).fam ∉ [14, 16] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢; tauto
  obtain ⟨d, e⟩ := ram_state1 T hn k x hk hx
  obtain ⟨d', e'⟩ := ram_state2 T hn k x hk hx
  rw [e, e']
  interval_cases x
  · exact ⟨stepSt_closed (T.one hn) _ _ (v := ramVH d 0) rfl rfl (by rw [show (bif Nat.beq 0 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST0 ++ isSS0 from rfl, ramGate0_val T hn, B_false h'.1]),
      stepSt_closed (T.one hn) _ _ (v := ramVH d' 0) rfl rfl (by rw [show (bif Nat.beq 0 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST0 ++ isSS0 from rfl, ramGate0_val T hn, B_false h'.1])⟩
  · exact ⟨stepSt_closed (T.one hn) _ _ (v := ramVH d 1) rfl rfl (by rw [show (bif Nat.beq 1 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST1 ++ isSS1 from rfl, ramGate1_val T hn, B_false h'.2]),
      stepSt_closed (T.one hn) _ _ (v := ramVH d' 1) rfl rfl (by rw [show (bif Nat.beq 1 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = isST1 ++ isSS1 from rfl, ramGate1_val T hn, B_false h'.2])⟩

end

/-! ### the invariant at the next position from its parts -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include T L

theorem Inv.build {n : ℕ} (hn : 3 ≤ n) (hf : (tok n).fam ∈ baseFams) {c : Ctl} (hC : Ctrl σ S (n - 1) c) (h16 : c.anchor < 65536)
    (hrun : n = 3 → (tok n).fam = M.fGO) {s' : M.State} {j' : ℕ} (hc : c.next (tok n) = ⟨s'.anchor, s'.n, j', j', true⟩) (ha : s'.anchor < 65536)
    (hn' : s'.n ≤ 63) (h1 : ∀ p, p < 3 → RegRows (S 9 p 0 n) s'.reg)
    (h2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (s'.ram (ramIdx h x r)))
    (h3 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (s'.ram (ramIdx (16 + h) x r)))
    (hR : Rest S (n - 1)) : Inv E tok σ S n s' j' := by
  obtain ⟨hC', hF⟩ := ctrl_step T hn hC (by simpa using h16) hrun
  rw [hc] at hC' hF
  have jump0 : Tok.jr (tok n) → s'.n = 0 := by
    intro h
    have := congrArg Ctl.n hc
    simp only [Ctl.next, ite_eq_left h] at this; exact this.symm
  have begin0 : Tok.begins (tok n) → j' = 0 := by
    intro h
    have := congrArg Ctl.j hc
    simp only [Ctl.next, ite_eq_left h] at this; exact this.symm
  have piece0 : j' = 0 → (tok n).fam ≠ M.fV := by
    intro h hv
    have := congrArg Ctl.j hc
    rw [next_mid c (by rw [hv]; decide)] at this
    simp only at this; omega
  obtain ⟨h6, h9, h10, h11, h17, h19⟩ := baseFams_ok _ hf
  have hb := word_bytes T L hn hF jump0 ha hn'
  exact
    { pos := hn, fam := hf, jump0 := jump0, begin0 := begin0, piece0 := piece0, anchor := ha, count := hn', ctrl := hC', front := hF, regs := h1, ram1 := h2, ram2 := h3
      rest := rest_step T hn hR h9 h10 h11 (jt_val (T.one hn) (T.ff n hn 2) (count_j T hn hF begin0)) (seld_bool T hn hb (ports T hn hb h1).2.1) hF.armed }

/-- the start token: the states hold what was loaded -/
theorem Inv.start (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) : Inv E tok σ S 3 s0 0 := by
  have hg : (tok 3).fam = M.fGO := by rw [T.go]
  have nr : (tok 3).fam ∉ [1, 2, 3, 4] := by rw [hg]; decide
  have nm : (tok 3).fam ∉ [13, 14, 15, 16] := by rw [hg]; decide
  have hC : Ctrl σ S (3 - 1) ⟨s0.anchor, s0.n, 0, 0, true⟩ :=
    ⟨L.pc, L.cnt0, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), L.arm⟩
  refine Inv.build T L le_rfl (by rw [hg]; decide) hC ha (fun _ => hg) (next_go _ hg) ha hn ?_ ?_ ?_ (rest_start L)
  · intro p hp
    rw [regs_closed T le_rfl nr p hp]
    exact L.reg p hp
  · intro h hh x hx r hr
    rw [(ram_closed T le_rfl nm h hh x hx).1]
    exact L.ram1 h hh x hx r hr
  · intro h hh x hx r hr
    rw [(ram_closed T le_rfl nm h hh x hx).2]
    exact L.ram2 h hh x hx r hr

variable {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j)
include I

/-- a token inside a record changes only the place in the record -/
theorem Inv.mid (h : (tok (n + 1)).fam ∈ [M.fV, M.fFLT, M.fHEX]) : Inv E tok σ S (n + 1) s (j + 1) := by
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  have hb : ∀ f ∈ [M.fV, M.fFLT, M.fHEX], f ∈ baseFams ∧ f ∉ [1, 2, 3, 4] ∧ f ∉ [13, 14, 15, 16] := by decide
  obtain ⟨b1, b2, b3⟩ := hb _ h
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by have := I.pos; omega)) (next_mid _ h) I.anchor I.count ?_ ?_ ?_ I.rest
  · intro p hp; rw [regs_closed T hn b2 p hp]; exact I.regs p hp
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr

/-- a last token that leaves registers and memory alone -/
theorem Inv.quiet (h : (tok (n + 1)).fam = M.fNT) (h63 : s.n ≠ 63) : Inv E tok σ S (n + 1) s.next 0 := by
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  have hb : M.fNT ∈ baseFams ∧ M.fNT ∉ [1, 2, 3, 4] ∧ M.fNT ∉ [13, 14, 15, 16] := by decide
  rw [← h] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by have := I.pos; omega)) (next_last _ (by rw [h]; decide)) I.anchor
    (by have := I.count; show s.n + 1 ≤ 63; omega) ?_ ?_ ?_ I.rest
  · intro p hp; rw [regs_closed T hn b2 p hp]; exact I.regs p hp
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr

/-- the refresh of the counter -/
theorem Inv.refresh (h : tok (n + 1) = ⟨M.fR, s.pc⟩) : Inv E tok σ S (n + 1) (s.jump s.pc) 0 := by
  have hn : 3 ≤ n + 1 := by have := I.pos; omega
  have hb : M.fR ∈ baseFams ∧ M.fR ∉ [1, 2, 3, 4] ∧ M.fR ∉ [13, 14, 15, 16] := by decide
  have hf : (tok (n + 1)).fam = M.fR := by rw [h]
  have h16 : s.pc < 65536 := Nat.mod_lt _ (by norm_num)
  rw [← hf] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  refine Inv.build T L hn b1 I.ctrl I.anchor (fun e => absurd e (by have := I.pos; omega)) (j' := 0) (by rw [next_jump _ (by rw [hf]; decide), h]; rfl) h16
    (by show 0 ≤ 63; omega) ?_ ?_ ?_ I.rest
  · intro p hp; rw [regs_closed T hn b2 p hp]; exact I.regs p hp
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).1]; exact I.ram1 k hk x hx r hr
  · intro k hk x hx r hr; rw [(ram_closed T hn b3 k hk x hx).2]; exact I.ram2 k hk x hx r hr

end

end Chip
