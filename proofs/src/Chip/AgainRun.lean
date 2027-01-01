/-
Chip.AgainRun: every token of a run keeps the tables of bits clean, and so, at any instruction that is reached and behind the end of a run, the states are loaded states.
-/
import Chip.Again
import Chip.CrispHeads
import Chip.Follow

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the channels of a value head: its two constants, then the columns from 2 on in order -/
def Shape (v : VH) : Prop := ∃ m ch, v.v = refCh (cst 1) ++ tab m ch ∧ ∀ i, i < m → (ch i).i = 2 + i

theorem tab_append (m k : ℕ) (f g : ℕ → Ch) : tab m f ++ tab k g = tab (m + k) fun i => if i < m then f i else g (i - m) := by
  rw [tab_eq, tab_eq, tab_eq, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro i hi; rw [ite_eq_left (List.mem_range.mp hi)]
  · apply List.map_congr_left; intro i _; simp only [Function.comp]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem shape_reg (m : ℕ) (f : ℕ → Form) (g : Form) (dest : ℕ → ℕ) : Shape (regVH m f g dest) := ⟨m, _, rfl, fun _ _ => rfl⟩
theorem shape_file (dest : ℕ → ℕ) : Shape (fileVH dest) :=
  ⟨rcN, fun j => bitCh (2 + j) (rc j).2.1 (rc j).2.2, by
    show refCh (cst 1) ++ numbered (fun c (s : RCol) => bitCh c s.2.1 s.2.2) 2 regCols = _
    rw [numbered_tab _ regCols rc0 2]; rfl, fun _ _ => rfl⟩
theorem shape_quo (d : ℕ) : Shape (quoVH d) := ⟨_, _, rfl, fun _ _ => rfl⟩
theorem shape_dig (p R : ℕ) : Shape (digVH p R) := ⟨_, _, rfl, fun _ _ => rfl⟩
theorem shape_text (x : ℕ) : Shape (textVH x) := ⟨_, _, rfl, fun _ _ => rfl⟩
theorem shape_ram (dest : ℕ → ℕ) (x : ℕ) : Shape (ramVH dest x) :=
  ⟨32 + 32, _, by unfold ramVH; simp only; rw [List.append_assoc, tab_append], fun i hi => by
    beta_reduce
    by_cases h : i < 32
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; show 34 + (i - 32) = 2 + i; omega⟩

/-- the head and the value head of every table of bits -/
theorem bit_heads {l j x : ℕ} (h : BitTable l j x) : ∃ hd v, (headsOf l)[j]? = some hd ∧ hd.vh[x]? = some v ∧ Shape v ∧ (v.a = [] ∨ v.a = smul 238 isTCO) := by
  rcases h with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj, hx⟩ | ⟨hl, hj, hx⟩ | ⟨rfl, rfl, hx⟩
  · rcases hj with rfl | rfl | rfl
    · exact ⟨_, regVH 16 (fun i => pJ i ++ pR i) isJR fun i => 286 + i, rfl, rfl, shape_reg _ _ _ _, Or.inl rfl⟩
    · exact ⟨_, regVH 1 (fun _ => isGO) (isGO ++ isHALT) fun _ => 437, rfl, rfl, shape_reg _ _ _ _, Or.inl rfl⟩
    · exact ⟨_, regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) fun _ => 438, rfl, rfl, shape_reg _ _ _ _, Or.inl rfl⟩
  · rcases hj with ⟨hj, rfl⟩ | ⟨h3, h7, hx⟩
    · interval_cases j
      · exact ⟨_, fileVH fun i => 761 + i, rfl, rfl, shape_file _, Or.inl rfl⟩
      · exact ⟨_, fileVH fun i => 793 + i, rfl, rfl, shape_file _, Or.inl rfl⟩
      · exact ⟨_, fileVH fun i => 825 + i, rfl, rfl, shape_file _, Or.inl rfl⟩
    · refine ⟨quoHead (j - 3), quoVH (2 * (j - 3) + x), ?_, ?_, shape_quo _, Or.inl rfl⟩
      · have := heads9_get (d := 2 * (j - 3)) (by omega)
        rwa [show 3 + 2 * (j - 3) / 2 = j by omega, show 2 * (j - 3) / 2 = j - 3 by omega] at this
      · rw [quoHead_eq]; interval_cases x <;> rfl
  · refine ⟨digHead (1 + j / 4) (j % 4), digVH (1 + j / 4) (2 * (j % 4) + x), heads11_get hj, ?_, shape_dig _ _, Or.inl rfl⟩
    rw [digHead_eq]; interval_cases x <;> rfl
  · rcases hl with rfl | rfl
    · exact ⟨ramHead j fun i => 2922 + i, ramVH (fun i => 2922 + i) x, tab_get 16 (fun h => ramHead h fun i => 2922 + i) j hj, by interval_cases x <;> rfl, shape_ram _ _, Or.inl rfl⟩
    · exact ⟨ramHead (16 + j) fun i => 2689 + i, ramVH (fun i => 2689 + i) x, tab_get 16 (fun h => ramHead (16 + h) fun i => 2689 + i) j hj, by interval_cases x <;> rfl, shape_ram _ _,
        Or.inl rfl⟩
  · exact ⟨textHead, textVH x, rfl, by rw [textHead_eq]; interval_cases x <;> rfl, shape_text _, Or.inr rfl⟩

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- one token keeps a table of bits clean, if the row that it writes holds whole multiples of 128, at most 128 -/
theorem clean_one {n : ℕ} (hn : 3 ≤ n) {l j x : ℕ} (hb : BitTable l j x) (val : ∀ h, (headsOf l)[j]? = some h → ∀ v, h.vh[x]? = some v → 0 < ev (σ n) v.b →
      ∀ c ∈ v.v, 2 ≤ c.i → ∃ z : ℤ, chv σ n c = 128 * z ∧ z ≤ 1) (prev : Clean (S l j x (n - 1))) : Clean (S l j x n) := by
  obtain ⟨h, v, e1, e2, ⟨m, ch, hv, hc⟩, ha⟩ := bit_heads hb
  rw [T.state n hn l j x h e1 v e2]
  refine clean_step prev ?_ hv hc (T.one hn) fun ho i hi => ?_
  · rcases ha with ha | ha <;> rw [ha]
    · exact ev_nil _
    · rw [ev_smul, T.tco0 hn, mul_zero]
  · refine val h e1 v e2 ho (ch i) ?_ (by rw [hc i hi]; omega)
    rw [hv]
    refine List.mem_append_right _ ?_
    rw [tab_eq]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

/-- inside a run the tables of bits stay clean -/
theorem clean_run (hC : ∀ l j x, BitTable l j x → Clean (S l j x 2)) (n : ℕ) (hn : 2 ≤ n) : (∀ m, 3 ≤ m → m ≤ n → Site (σ m) ∧ (tok m).fam ≠ M.fBD) →
    ∀ l j x, BitTable l j x → Clean (S l j x n) := by
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hC
  | succ n hn ih =>
    intro hS
    have h3 : 3 ≤ n + 1 := by omega
    intro l j x hb
    refine clean_one T h3 hb (fun h e1 v e2 ho c hc h2 => ?_) (ih (fun m h1 h2 => hS m h1 (by omega)) l j x hb)
    exact ((crisp_all T h3 (fun m h1 h2 => (hS m h1 h2).1) (hS _ h3 le_rfl).2 l h (List.mem_of_getElem? e1)).2.value v (List.mem_of_getElem? e2) ho c hc).2 h2

variable {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include L

/-- The end mark of a run closes the run flag, counts one instruction and changes no other table: the states behind it are loaded states for the next instruction. -/
theorem Inv.halted {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hh : (tok (n + 1)).fam = M.fHALT) (h62 : s.n < 63)
    (clean : ∀ l j x, BitTable l j x → Clean (S l j x n)) : Loaded E s.next (shiftS (n + 1) S) := by
  have h3 : 3 ≤ n + 1 := by have := I.pos; omega
  have h0 := T.one h3
  have h17 : (tok (n + 1)).fam = 17 := hh
  obtain ⟨hC, hF⟩ := ctrl_step T h3 (c := ⟨s.anchor, s.n, j, j, true⟩) I.ctrl (by simpa using I.anchor) (fun h => by have := I.pos; omega)
  have hc : (⟨s.anchor, s.n, j, j, true⟩ : Ctl).next (tok (n + 1)) = ⟨s.anchor, s.n + 1, 0, 0, false⟩ := by
    simp [Ctl.next, Tok.jr, Tok.begins, Tok.quot, M.Tok.final, h17, M.fJ, M.fR, M.fGO, M.fHALT, M.fQS, M.fQD, M.fF0, M.fF1, M.fF2, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  rw [hc] at hC hF
  -- the instruction word that is read here
  have njr : ¬Tok.jr (tok (n + 1)) := by unfold Tok.jr; rw [h17]; decide
  have z : ev (σ (n + 1)) isJR = 0 := by rw [T.jr h3, B_false njr]
  have e : ev (σ (n + 1)) nInt = ((s.n + 1 : ℕ) : ℚ) := by
    rw [nInt_val h0 (T.ff _ h3 2) (n := s.n + 1) (Or.inr ⟨z, hF.n z⟩), Nat.min_eq_left (by omega)]
  have hw : Bits (σ (n + 1)) (d1 wId) 16 s.next.pc := w_bits h0 hF.anchor (show s.anchor < 2 ^ 16 by simpa using I.anchor) e (show s.n + 1 ≤ 63 by omega) (T.ff _ h3 4)
  have hb : ∀ k, k < 4 → ev (σ (n + 1)) (romB k) = (M.byte (E.rom s.next.pc) k : ℚ) := fun k hk => rom_bytes T L h3 hw (Nat.mod_lt _ (by norm_num)) k hk
  have regs : ∀ p, p < 3 → RegRows (S 9 p 0 (n + 1)) s.next.reg := fun p hp => by
    rw [regs_closed T h3 (by rw [h17]; decide) p hp]; exact I.regs p hp
  have sl := seld_bool T h3 hb (ports T h3 hb regs).2.1
  have bg : ev (σ (n + 1)) recStart = 1 := by
    rw [T.recStart h3, B_true]
    unfold Tok.begins; left
    simp [M.Tok.final, h17, M.fHALT, M.fF0, M.fF1, M.fF2, M.fJ, M.fR, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  have jt := jt_val h0 (T.ff _ h3 2) (j := 0) (Or.inl ⟨bg, rfl⟩)
  have R : Rest S (n + 1) := rest_next T h3 I.rest (by rw [h17]; decide) jt sl hF.armed
  have ram := fun h hh x hx => ram_closed T h3 (by rw [h17]; decide) h hh x hx
  refine Loaded.again T L h3 hC.pcRow hC.cntRow hC.armRow regs (fun h hh x hx r hr => by rw [(ram h hh x hx).1]; exact I.ram1 h hh x hx r hr)
    (fun h hh x hx r hr => by rw [(ram h hh x hx).2]; exact I.ram2 h hh x hx r hr) R fun l j x hb => ?_
  have prev := clean l j x hb
  rcases hb with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj, hx⟩ | ⟨hl, hj, hx⟩ | ⟨rfl, rfl, hx⟩
  · exact clean_one T h3 (Or.inl ⟨rfl, hj, rfl⟩) (fun h e1 v e2 ho c hc h2 => ((crisp1 T h3 h (List.mem_of_getElem? e1)).2.value v (List.mem_of_getElem? e2) ho c hc).2 h2) prev
  · rcases hj with ⟨hj, rfl⟩ | ⟨h3', h7, hx⟩
    · rw [regs_closed T h3 (by rw [h17]; decide) j hj]; exact prev
    · have hv : (quoHead (j - 3)).vh[x]? = some (quoVH (2 * (j - 3) + x)) := by rw [quoHead_eq]; interval_cases x <;> rfl
      have hg := heads9_get (d := 2 * (j - 3)) (by omega)
      rw [show 3 + 2 * (j - 3) / 2 = j by omega, show 2 * (j - 3) / 2 = j - 3 by omega] at hg
      have keep : S 9 j x (n + 1) = S 9 j x n := by
        rw [T.state (n + 1) h3 9 j x _ hg _ hv]
        apply stepSt_keep
        · refine shut_gateB h0 ?_
          have eq : ev (σ (n + 1)) isQD = B ((tok (n + 1)).fam = M.fQD) := T.fam h3 10 (by norm_num)
          rw [ev_append, ev_append, eq, B_false (by rw [h17]; decide), ev_jEq h0 jt (by omega), ev_cst _ h0, B_false (p := 0 = 2 * (j - 3) + x + 2) (by omega)]
          norm_num
        · exact ev_nil _
      rw [keep]; exact prev
  · rw [dig_step T h3 (by rw [h17]; decide) (fun r hr => by have := (sl r hr).lit; rwa [ev_dim] at this) hj hx]; exact prev
  · rcases hl with rfl | rfl
    · rw [(ram j hj x hx).1]; exact prev
    · rw [(ram j hj x hx).2]; exact prev
  · rw [text_step T h3 hF.armed hx]; exact prev

omit T L in
/-- inside a record no token is a digit of a long number -/
theorem Inside.fam11 {n : ℕ} (h : Inside E tok σ S n) : (tok n).fam ≠ M.fBD := by
  rcases h with ⟨s, j, I, _⟩ | ⟨s, j, v, g, I, _⟩
  · exact (baseFams_ok _ I.fam).2.2.2.1
  · exact (famsM_ok _ I.fam).2.1

variable {N : ℕ} (G : Greedy tok σ N) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
  (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N)
include G ha hn h hop hr hN

/-- every table of bits is clean at every position before the last token of the record of the present instruction -/
theorem clean_there (n : ℕ) (h2 : 2 ≤ n) (h3 : n < 3 + (l ++ r.toks).length) : ∀ l j x, BitTable l j x → Clean (S l j x n) := by
  refine clean_run T L.clean n h2 fun m m1 m2 => ⟨site_of_next T L G L.cap ha hn h hop hr hN m m1 (by omega), ?_⟩
  rw [List.length_append] at h3 hN
  by_cases hlt : m < 3 + l.length
  · exact (inside_run T L G ha hn h (by omega) m m1 hlt).fam11
  · obtain ⟨d, rfl⟩ : ∃ d, m = 3 + l.length + d := ⟨m - (3 + l.length), by omega⟩
    exact ((run_right T L G ha hn h (by omega)).2.inside T L G hop hr (by omega) d (by omega)).fam11

/-- **At every instruction that a run reaches, the states are loaded states** for the machine state that has been reached.  So whatever is proven for a run from loaded states also holds for a run
that starts here. -/
theorem loaded_there : Loaded E s (shiftS (3 + l.length) S) := by
  have pos : 1 ≤ r.toks.length := by
    rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
    · have K := M.step_rec hb
      cases K <;> simp [M.faultRec]
      exact (valRec_len _).1
    · unfold M.finish; split_ifs <;> simp
      exact (valRec_len _).1
    · unfold M.finishDiv; split_ifs <;> simp [M.digitRec]
  have len : 3 + l.length < 3 + (l ++ r.toks).length := by rw [List.length_append]; omega
  exact (run_right T L G ha hn h (by omega)).2.loaded T L (clean_there T L G ha hn h hop hr hN _ (by omega) len)

/-- **Behind the end of a run the states are loaded states again**: for the same registers and the same memory, and for the instruction behind the one that ended the run. -/
theorem loaded_behind (stop : r.next = none) : Loaded E s.next (shiftS (3 + (l ++ r.toks).length) S) ∧ s.next.anchor < 65536 ∧ s.next.n ≤ 63 := by
  obtain ⟨K, I⟩ := run_right T L G ha hn h (by rw [List.length_append] at hN; omega)
  have h63 : s.n ≠ 63 := by
    intro e
    unfold M.stepM M.step at hr
    rw [ite_eq_left e, ite_eq_left e] at hr
    simp only [Option.some.injEq] at hr
    rw [← hr] at stop; simp at stop
  have hb : M.step E s = some r := by
    rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hb
    · rw [finish_next] at stop; simp at stop
    · rw [finishDiv_next] at stop; simp at stop
  have hop' : M.opOf (E.rom s.pc) ∈ baseOps := by
    rcases List.mem_append.mp hop with h1 | h1
    · exact h1
    · have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
      rw [M.step_none h63 (this _ h1)] at hb; simp at hb
  obtain ⟨c, rfl⟩ | rfl : (∃ c, r = ⟨M.faultRec c s.pc, none⟩) ∨ r = ⟨[⟨M.fHALT, 0⟩], none⟩ := by
    have K := M.step_rec hb
    cases K with
    | fault c _ => exact Or.inl ⟨c, rfl⟩
    | halt _ _ => exact Or.inr rfl
    | _ => simp at stop
  swap
  · -- the end mark alone
    simp only [List.length_append, List.length_singleton] at hN ⊢
    have last := (I.record T L G hop' hb (by simp only [List.length_singleton]; omega)).1 0 ⟨M.fHALT, 0⟩ rfl
    have c0 := clean_there T L G ha hn h hop hr (by simp only [List.length_append, List.length_singleton]; omega) (3 + l.length) (by omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
    have R := I.halted T L (by rw [show 3 + l.length + 1 = 3 + l.length + 1 + 0 by omega, last]) (by have := I.count; omega) c0
    exact ⟨by rw [show 3 + (l.length + 1) = 3 + l.length + 1 by omega]; exact R, I.anchor, by show s.n + 1 ≤ 63; have := I.count; omega⟩
  have flen : (M.faultRec c s.pc).length = 10 := by simp [M.faultRec]
  rw [List.length_append, flen] at hN ⊢
  have fam : ∀ i, i < 9 → ∃ t, (M.faultRec c s.pc)[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX] := by
    intro i hi; unfold M.faultRec; interval_cases i <;> exact ⟨_, rfl, by simp⟩
  obtain ⟨J, _⟩ := I.walk T L G hop' hb 9 (by omega) fam
  have last := (I.record T L G hop' hb (by rw [flen]; omega)).1 9 ⟨M.fHALT, 0⟩ (by unfold M.faultRec; rfl)
  have c9 := clean_there T L G ha hn h hop hr (by rw [List.length_append, flen]; omega) (3 + l.length + 9) (by omega) (by rw [List.length_append, flen]; omega)
  have R := J.halted T L (by rw [show 3 + l.length + 9 + 1 = 3 + l.length + 1 + 9 by omega, last]) (by have := I.count; omega) c9
  exact ⟨by rw [show 3 + (l.length + 10) = 3 + l.length + 9 + 1 by omega]; exact R, I.anchor, by show s.n + 1 ≤ 63; have := I.count; omega⟩

end

end Chip
