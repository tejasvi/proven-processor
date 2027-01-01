/-
Chip.ChatPrint: the environment call that prints a character.  The theorems about a single run leave it out (`M.call`).  The machine writes one token, which carries the lowest nine bits of register a0; behind it stands the character itself, a token of the
text; and then the run goes on with the next instruction.
-/
import Chip.ChatIdle
import Chip.AgainRun
import Chip.RangeFront

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- **The next instruction prints the character `p`**: it is an environment call with the number 1 in register a7 (the first source of the instruction), and `p` is given by the lowest nine bits of register a0 (the second source). -/
structure Prints (E : M.Env) (s : M.State) (p : ℕ) : Prop where
  due : s.n ≠ 63
  op : M.opOf (E.rom s.pc) = M.oECALL
  call : s.get (M.rs1Of (E.rom s.pc)) = 1
  char : p = (s.get (M.rs2Of (E.rom s.pc))).toNat % 512

theorem Prints.lt {E : M.Env} {s : M.State} {p : ℕ} (h : Prints E s p) : p < 512 := by rw [h.char]; exact Nat.mod_lt _ (by norm_num)
theorem Prints.ops {E : M.Env} {s : M.State} {p : ℕ} (h : Prints E s p) : M.opOf (E.rom s.pc) ∈ baseOps := by rw [h.op]; decide

/-! ### the token -/

theorem Spot.print {σ : Val} (h : Spot σ uECALL 0 false false) (h1 : σ a7oneId = 1) (h2 : σ a7exitId = 0) {b : ℕ} (hb : Bits σ Bf 32 b) : Tells σ ⟨M.fBYTE, b % 512⟩ := by
  have K0 := (h.sees none none none none none no_fact no_fact no_fact no_fact no_fact).knows
  have hK : Knows σ litForms (fun i => if i = 38 then some true else if i = 39 then some false else Seen.K ⟨some (kindOf uECALL), 0, false, false, none, none, none, none, none⟩ i) := by
    intro i b hb
    beta_reduce at hb
    by_cases c1 : i = 38
    · subst c1; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
      show ev σ (dim a7oneId) = _; rw [ev_dim, h1]; simp [B]
    rw [ite_eq_right c1] at hb
    by_cases c2 : i = 39
    · subst c2; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
      show ev σ (dim a7exitId) = _; rw [ev_dim, h2]; simp [B]
    rw [ite_eq_right c2] at hb
    exact K0 i b hb
  refine tells_of h.one h.own h.reads hK 26 (by decide +kernel) (t := ⟨M.fBYTE, b % 512⟩) (pay := row Bf 0 9) rfl ?_
  have := pay_row hb 0 9 (by norm_num)
  rwa [pow_zero, Nat.div_one] at this

theorem PosIn.say_print {σ : Val} {E : M.Env} {s : M.State} (P : PosIn σ E s 0) {p : ℕ} (h : Prints E s p) : Tells σ ⟨M.fBYTE, p⟩ := by
  have hu : oper E s = uECALL := h.op
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have a1 : opA E s = 1 := h.call
  have ng : ¬Goes E s := fun h => by have := branch_op (goes_op h); rw [hu, show uECALL = 39 from rfl] at this; omega
  have c8 : c = 8 := by
    have no : ¬OddCall E s := fun x => x.2.1 (by rw [a1]; rfl)
    refine hF.none_of (by rw [hu]; decide) (by rw [hu]; decide) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) no
    · have := x.op; rw [hu, show uECALL = 39 from rfl] at this; omega
    · have := x.op; rw [hu, show uECALL = 39 from rfl] at this; omega
    · have := x.1.op; rw [hu, show uECALL = 39 from rfl] at this; omega
    · have := x.1.op; rw [hu, show uECALL = 39 from rfl] at this; omega
    · have := x.op goes_op; rw [hu, show uECALL = 39 from rfl] at this; omega
  subst c8
  have S := P.calm h.due hE h32 hF
  rw [hu] at S
  have r := S.print (by rw [a7one_val P.one P.e10 P.hA (opA E s).isLt, a1]; exact B_true (by decide)) (by rw [a7exit_val P.one P.e10 P.hA (opA E s).isLt, a1]; exact B_false (by decide)) P.hB
  rw [show (opB E s).toNat % 512 = p from h.char.symm] at r
  exact r

/-! ### the states behind it -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include T L

/-- The token that prints a character counts one instruction and changes no other table: the states behind it are loaded states for the next instruction. -/
theorem Inv.printed {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hh : (tok (n + 1)).fam = M.fBYTE) (h62 : s.n < 63)
    (clean : ∀ l j x, BitTable l j x → Clean (S l j x n)) : Loaded E s.next (shiftS (n + 1) S) := by
  have h3 : 3 ≤ n + 1 := by have := I.pos; omega
  have h0 := T.one h3
  have h6 : (tok (n + 1)).fam = 6 := hh
  obtain ⟨hC, hF⟩ := ctrl_step T h3 (c := ⟨s.anchor, s.n, j, j, true⟩) I.ctrl (by simpa using I.anchor) (fun h => by have := I.pos; omega)
  have hc : (⟨s.anchor, s.n, j, j, true⟩ : Ctl).next (tok (n + 1)) = ⟨s.anchor, s.n + 1, 0, 0, true⟩ := by
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h6, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  rw [hc] at hC hF
  -- the instruction word that is read here
  have njr : ¬Tok.jr (tok (n + 1)) := by unfold Tok.jr; rw [h6]; decide
  have z : ev (σ (n + 1)) isJR = 0 := by rw [T.jr h3, B_false njr]
  have e : ev (σ (n + 1)) nInt = ((s.n + 1 : ℕ) : ℚ) := by
    rw [nInt_val h0 (T.ff _ h3 2) (n := s.n + 1) (Or.inr ⟨z, hF.n z⟩), Nat.min_eq_left (by omega)]
  have hw : Bits (σ (n + 1)) (d1 wId) 16 s.next.pc := w_bits h0 hF.anchor (show s.anchor < 2 ^ 16 by simpa using I.anchor) e (show s.n + 1 ≤ 63 by omega) (T.ff _ h3 4)
  have hb : ∀ k, k < 4 → ev (σ (n + 1)) (romB k) = (M.byte (E.rom s.next.pc) k : ℚ) := fun k hk => rom_bytes T L h3 hw (Nat.mod_lt _ (by norm_num)) k hk
  have regs : ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) s.next.reg := fun p hp => by
    rw [regs_closed T h3 (by rw [h6]; decide) p hp]; exact I.regs p hp
  have sl := seld_bool T h3 hb (ports T h3 hb regs).2.1
  have bg : ev (σ (n + 1)) recStart = 1 := by
    rw [T.recStart h3, B_true]
    unfold Tok.begins; left
    simp [M.Tok.final, h6, M.fHALT, M.fF0, M.fF1, M.fF2, M.fJ, M.fR, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  have jt := jt_val h0 (T.ff _ h3 2) (j := 0) (Or.inl ⟨bg, rfl⟩)
  have R : Rest S (n + 1) := rest_next T h3 I.rest (by rw [h6]; decide) jt sl hF.armed
  have ram := fun h hh x hx => ram_closed T h3 (by rw [h6]; decide) h hh x hx
  refine Loaded.again T L h3 hC.pcRow hC.cntRow hC.armRow regs (fun h hh x hx r hr => by rw [(ram h hh x hx).1]; exact I.ram1 h hh x hx r hr)
    (fun h hh x hx r hr => by rw [(ram h hh x hx).2]; exact I.ram2 h hh x hx r hr) R fun l j x hb => ?_
  have prev := clean l j x hb
  rcases hb with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj, hx⟩ | ⟨hl, hj, hx⟩ | ⟨rfl, rfl, hx⟩
  · exact clean_one T h3 (Or.inl ⟨rfl, hj, rfl⟩) (fun h e1 v e2 ho c hc h2 => ((crisp1 T h3 h (List.mem_of_getElem? e1)).2.value v (List.mem_of_getElem? e2) ho c hc).2 h2) prev
  · rcases hj with ⟨hj, rfl⟩ | ⟨h3', h7, hx⟩
    · rw [regs_closed T h3 (by rw [h6]; decide) j hj]; exact prev
    · have hv : (quoHead (j - 3)).vh[x]? = some (quoVH (2 * (j - 3) + x)) := by rw [quoHead_eq]; interval_cases x <;> rfl
      have hg := heads9_get (d := 2 * (j - 3)) (by omega)
      rw [show 3 + 2 * (j - 3) / 2 = j by omega, show 2 * (j - 3) / 2 = j - 3 by omega] at hg
      have keep : S 9 j x (n + 1) = S 9 j x n := by
        rw [T.state (n + 1) h3 9 j x _ hg _ hv]
        apply stepSt_keep
        · refine shut_gateB h0 ?_
          have eq : ev (σ (n + 1)) isQD = B ((tok (n + 1)).fam = M.fQD) := T.fam h3 10 (by norm_num)
          rw [ev_append, ev_append, eq, B_false (by rw [h6]; decide), ev_jEq h0 jt (by omega), ev_cst _ h0, B_false (p := 0 = 2 * (j - 3) + x + 2) (by omega)]
          norm_num
        · exact ev_nil _
      rw [keep]; exact prev
  · rw [dig_step T h3 (by rw [h6]; decide) (fun r hr => by have := (sl r hr).lit; rwa [ev_dim] at this) hj hx]; exact prev
  · rcases hl with rfl | rfl
    · rw [(ram j hj x hx).1]; exact prev
    · rw [(ram j hj x hx).2]; exact prev
  · rw [text_step T h3 hF.armed hx]; exact prev

/-! ### the two tokens that leave the record: print token and end mark -/

omit T L in
/-- of the marks below 132 these two tokens have only their own and, a print token, its payload -/
theorem feat_last_zero {t : Tok} (ht : t.fam = M.fBYTE ∨ t.fam = M.fHALT) {v : ℕ} (h0 : 0 < v) (h1 : v < 132) (ha : apart v = false) : Chip.feat t v = 0 := by
  have f : t.fam = 6 ∨ t.fam = 17 := ht
  have n7 : v ≠ 7 := fun h => by subst h; revert ha; decide
  have n18 : v ≠ 18 := fun h => by subst h; revert ha; decide
  have n100 : ¬(100 ≤ v ∧ v < 109) := fun h => by
    have : apart v = true := by
      unfold apart
      have a : Nat.ble 100 v = true := by rw [Nat.ble_eq]; exact h.1
      have b : Nat.blt v 109 = true := by rw [Nat.blt_eq]; exact h.2
      simp only [a, b, Bool.and_self, Bool.or_true, Bool.true_or]
    rw [this] at ha; simp at ha
  have no : ∀ {k : ℕ} {p : Prop} [Decidable p], k ≠ 6 → k ≠ 17 → B (t.fam = k ∧ p) = 0 := fun h6 h17 => B_false fun h => by rcases f with f | f <;> rw [f] at h <;> [exact h6 h.1.symm; exact h17 h.1.symm]
  unfold Chip.feat
  rw [ite_eq_right (by omega)]
  by_cases a : v ≤ 20
  · rw [ite_eq_left a]; exact B_false (by rcases f with f | f <;> rw [f] <;> omega)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 36
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 51
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 66
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 68
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 84
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 100
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a, ite_eq_right (show ¬v < 109 by omega)]; clear a
  by_cases a : v < 116
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 124
  · rw [ite_eq_left a]; exact no (by decide) (by decide)
  rw [ite_eq_right a, ite_eq_left h1]
  exact B_false fun h => h.elim (fun h => by rcases f with f | f <;> rw [f] at h <;> exact absurd h.1 (by decide)) fun h => by rcases f with f | f <;> rw [f] at h <;> exact absurd h.1 (by decide)

/-- **Behind a print token and behind the end mark the machine rests** at the next instruction; the two counters of a record are just reset, and the run flag is on behind a print token and off behind the end mark. -/
theorem Inv.last {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hf : (tok (n + 1)).fam = M.fBYTE ∨ (tok (n + 1)).fam = M.fHALT) (h62 : s.n < 63) (clean : ∀ l j x, BitTable l j x → Clean (S l j x n)) :
    Resting E s.next σ S (n + 1) false ∧ ev (σ (n + 1)) running = B ((tok (n + 1)).fam = M.fBYTE) ∧ (∀ c, S 1 4 0 (n + 1) 0 c = bitRow 1 (if (tok (n + 1)).fam = M.fBYTE then 1 else 0) c) ∧
      S 1 2 0 (n + 1) = justReset ∧ S 1 3 0 (n + 1) = justReset := by
  have h3 : 3 ≤ n + 1 := by have := I.pos; omega
  have h0 := T.one h3
  have f : (tok (n + 1)).fam = 6 ∨ (tok (n + 1)).fam = 17 := hf
  obtain ⟨hC, hF⟩ := ctrl_step T h3 (c := ⟨s.anchor, s.n, j, j, true⟩) I.ctrl (by simpa using I.anchor) (fun h => by have := I.pos; omega)
  have hc : (⟨s.anchor, s.n, j, j, true⟩ : Ctl).next (tok (n + 1)) = ⟨s.anchor, s.n + 1, 0, 0, decide ((tok (n + 1)).fam = M.fBYTE)⟩ := by
    rcases f with f | f <;>
      simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, f, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  rw [hc] at hC hF
  have njr : ¬Tok.jr (tok (n + 1)) := by unfold Tok.jr; rcases f with f | f <;> rw [f] <;> decide
  have bg : Tok.begins (tok (n + 1)) := by
    unfold Tok.begins; left
    rcases f with f | f <;> simp [M.Tok.final, f, M.fHALT, M.fF0, M.fF1, M.fF2, M.fJ, M.fR, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  have z : ev (σ (n + 1)) isJR = 0 := by rw [T.jr h3, B_false njr]
  have r1 : ev (σ (n + 1)) recStart = 1 := by rw [T.recStart h3, B_true bg]
  have r2 : ev (σ (n + 1)) vReset = 1 := by rw [T.vReset h3, B_true (Or.inl bg)]
  have tx := T.text0 h3
  have loaded : Loaded E s.next (shiftS (n + 1) S) := by
    rcases hf with h | h
    · exact I.printed T L h h62 clean
    · exact I.halted T L h h62 clean
  refine ⟨{ here := T.here h3, loaded := loaded, anchor := I.anchor, count := by show s.n + 1 ≤ 63; omega, quiet := fun v h0' hv ha => ?_, bits := fun v hv => ?_, pc := fun i hi => ?_, cnt := ?_, place := fun m hm => ?_, place' := fun m hm => ?_ }, ?_, ?_, ?_, ?_⟩
  · have nv : fromTok v := ⟨by omega, by omega, by omega⟩
    rw [T.feat _ h3 v nv]; exact feat_last_zero hf h0' hv ha
  · rw [T.feat _ h3 v ⟨by omega, by omega, by omega⟩]; exact feat_bit _ (by omega)
  · have := hF.anchor i hi
    exact (ev_dim (σ (n + 1)) (286 + i)).symm.trans this
  · exact (ev_dim (σ (n + 1)) 302).symm.trans (hF.n z)
  · rw [show σ (n + 1) (368 + m) = _ from jt_val h0 (T.ff _ h3 2) (j := 0) (Or.inl ⟨r1, rfl⟩) m hm]; exact B_congr (by simp)
  · rw [show σ (n + 1) (434 + m) = _ from vt_val h0 (T.ff _ h3 2) (v := 0) (Or.inl ⟨r2, rfl⟩) m hm]; exact B_congr (by simp)
  · rw [hF.run]; exact B_congr (by simp)
  · intro c
    rw [hC.runRow h3 c]
    by_cases h : (tok (n + 1)).fam = M.fBYTE <;> simp [h]
  · rw [T.state (n + 1) h3 1 2 0 _ rfl _ rfl]
    exact cnt_justReset h0 r1 (by rw [ev_wait h0, r1, tx]; norm_num) _
  · rw [T.state (n + 1) h3 1 3 0 _ rfl _ rfl]
    exact cnt_justReset h0 r2 (by rw [ev_wait h0, r2, tx]; norm_num) _

/-- … and it says what follows: the printed character, or a new line -/
theorem Inv.last_says {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hf : (tok (n + 1)).fam = M.fBYTE ∨ (tok (n + 1)).fam = M.fHALT) (h62 : s.n < 63) (clean : ∀ l j x, BitTable l j x → Clean (S l j x n))
    (hop : M.opOf (E.rom s.next.pc) ∈ runOps) : ((tok (n + 1)).fam = M.fBYTE → (tok (n + 1)).pay < 512 → Tells (σ (n + 1)) ⟨20, (tok (n + 1)).pay⟩) ∧ ((tok (n + 1)).fam = M.fHALT → Tells (σ (n + 1)) ⟨20, 10⟩) := by
  have h3 : 3 ≤ n + 1 := by have := I.pos; omega
  have h0 := T.one h3
  obtain ⟨R, run, _, _, _⟩ := I.last T L hf h62 clean
  have reads := R.reads hop
  have e6 : ev (σ (n + 1)) isBYTE = B ((tok (n + 1)).fam = 6) := T.fam h3 6 (by norm_num)
  have e17 : ev (σ (n + 1)) isHALT = B ((tok (n + 1)).fam = 17) := T.fam h3 17 (by norm_num)
  have ec := T.tcc0 h3
  have own := owner_val h0 (T.ff _ h3 2) (r := (tok (n + 1)).fam = M.fBYTE) (h := (tok (n + 1)).fam = 17) (t := False) run e17 (by rw [ec]; simp [B])
    (by rintro ⟨a, b⟩; rw [b] at a; exact absurd a (by decide)) (by simp)
  constructor
  · intro f lt
    have f6 : (tok (n + 1)).fam = 6 := f
    refine tells_char h0 (by rw [own, B_true (Or.inl f)]) reads (by rw [e6, B_true f6]) (by rw [e17, B_false (by rw [f6]; decide)]) ec (fun i hi => ?_) lt
    unfold pBYTE
    rw [ev_dim, T.feat _ h3 (100 + i) ⟨by omega, by omega, by omega⟩]
    unfold Chip.feat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
    exact B_congr (by simp [f])
  · intro f
    have f17 : (tok (n + 1)).fam = 17 := f
    exact tells_newline h0 (by rw [own, B_true (Or.inr (Or.inl f17))]) reads (by rw [e6, B_false (by rw [f17]; decide)]) (by rw [e17, B_true f17]) ec

end

end Chip
