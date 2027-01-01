/-
Chip.ChatPartner: the partner of a token that is no ordinary token of the machine.  At a token of the text, at a printed character's print token and at the end mark of a run the circuit reads its tables as a start token right behind
it would read them.  So by `same_values` every value there, except those of `apart`, is the one at this start token, about which everything is known.  Before the first run of a conversation the two counters of a record were never
reset; there the partner stands 66 tokens behind the start token.
-/
import Chip.ChatValues
import Chip.ChatPatch

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### a run with any tokens from any states -/

/-- For any states and any tokens of the machine, a start token first, there is a run of the named circuit. -/
theorem run_with (f : ℕ → Tok) (kn : ∀ n, 3 ≤ n → Known (f n)) (go : f 3 = ⟨M.fGO, 0⟩) (S : States) : ∃ (τ : Vals) (T : States), Trace f τ T ∧ ∀ l j w, T l j w 2 = S l j w 2 := by
  have R0 : NetTo 2 (fun n => rowCol (fun _ => 0) ((fun _ => 0) n)) (fun _ _ _ => 0) S := ⟨fun n _ => Or.inl fun l s => rfl, fun n h3 h2 => by omega⟩
  obtain ⟨ids, x, T, N, old, new⟩ := run_on (rowCol fun _ => 0) (fun n _ => idOf (f n)) (N := 2) le_rfl R0
  have id3 : ∀ n, 3 ≤ n → ids n = idOf (f n) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact new m (by omega)
  have hrow : ∀ n, 3 ≤ n → RowBase (rowCol (fun _ => 0) (ids n)) := fun n hn => rowBase_vrow _ (by have := tokId_lt (kn n hn); rw [id3 n hn]; unfold idOf; omega)
  have hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (rowCol (fun _ => 0) (ids n)) ∧ Before fun v => if v = 0 then 1 else rowCol (fun _ => 0) (ids n) (T0.slot v) :=
    fun n hn hs => absurd (fun l s => by rw [(old n (by omega)).2.1]) hs
  exact ⟨sigN x, T, net_trace data_ok N hrow hbef go fun n hn v hv h0 => by rw [id3 n hn]; exact row_tok _ (kn n hn) (by omega) hv, fun l j w => (old 2 le_rfl).2.2 l j w⟩

/-! ### the tables behind a token that writes nothing -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

/-- a start token or a value piece changes no table from the fifth part on -/
theorem tables_stay (hf : (tok n).fam = M.fGO ∨ (tok n).fam = M.fV) {k : ℕ} (jt : ∀ m, m < 66 → σ n (jtId m) = B (m < k)) (sl : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r))) (ha : Bool01 (σ n) armed) :
    ∀ l, 5 ≤ l → ∀ j h, (headsOf l)[j]? = some h → ∀ x w, h.vh[x]? = some w → S l j x n = S l j x (n - 1) := by
  have h0 := T.one hn
  have f4 : (tok n).fam ∉ [1, 2, 3, 4] := by rcases hf with h | h <;> rw [h] <;> decide
  have fm : (tok n).fam ∉ [13, 14, 15, 16] := by rcases hf with h | h <;> rw [h] <;> decide
  have fb : (tok n).fam ≠ M.fBD := by rcases hf with h | h <;> rw [h] <;> decide
  have fq : (tok n).fam ≠ M.fQD := by rcases hf with h | h <;> rw [h] <;> decide
  have table : ∀ l (rw' : ℕ → List Form) (sel : ℕ → ℕ → ℕ → List Form) (dest : ℕ → ℕ) j, (headsOf l)[j]? = some (tableHead rw' sel dest) → ∀ x w, (tableHead rw' sel dest).vh[x]? = some w → S l j x n = S l j x (n - 1) := by
    intro l rw' sel dest j hh x w hw
    have hx : x < 2 := by
      have := (List.getElem?_eq_some_iff.mp hw).1
      have e : (tableHead rw' sel dest).vh.length = 2 := rfl
      omega
    rw [static_table T hh hx n (by omega), static_table T hh hx (n - 1) (by omega)]
  intro l h5 j h hh x w hw
  have hl : l = 5 ∨ l = 7 ∨ l = 9 ∨ l = 11 ∨ l = 13 ∨ l = 15 ∨ l = 17 ∨ l = 19 := by
    by_contra hc
    have : headsOf l = [] := by unfold headsOf; split <;> first | rfl | (exfalso; omega)
    rw [this] at hh; simp at hh
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨i, _, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from List.mem_of_getElem? hh)
    exact table 5 _ _ _ j hh x w hw
  · obtain ⟨i, _, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from List.mem_of_getElem? hh)
    exact table 7 _ _ _ j hh x w hw
  · have hj : j < 7 := (List.getElem?_eq_some_iff.mp hh).1
    by_cases h3 : j < 3
    · have hx : x = 0 := by
        have e : h.vh.length = 1 := by
          have : heads9[j]? = some h := hh
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rw [← Option.some.inj this] <;> rfl
        have := (List.getElem?_eq_some_iff.mp hw).1; omega
      subst hx; exact regs_closed T hn f4 j h3
    · have hg := heads9_get (d := 2 * (j - 3)) (by omega)
      rw [show 3 + 2 * (j - 3) / 2 = j by omega, show 2 * (j - 3) / 2 = j - 3 by omega] at hg
      have eh : quoHead (j - 3) = h := Option.some.inj (hg.symm.trans hh)
      subst eh
      have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hw).1; exact this
      have hv : (quoHead (j - 3)).vh[x]? = some (quoVH (2 * (j - 3) + x)) := by rw [quoHead_eq]; interval_cases x <;> rfl
      rw [T.state n hn 9 j x _ hg _ hv]
      apply stepSt_keep
      · refine shut_gateB h0 ?_
        have eq : ev (σ n) isQD = B ((tok n).fam = M.fQD) := T.fam hn 10 (by norm_num)
        rw [ev_append, ev_append, eq, B_false fq, ev_jEq h0 jt (by omega), ev_cst _ h0]
        have := B_le_one (k = 2 * (j - 3) + x + 2)
        push_cast; linarith
      · exact ev_nil _
  · have hj : j < 8 := (List.getElem?_eq_some_iff.mp hh).1
    have eh : digHead (1 + j / 4) (j % 4) = h := Option.some.inj ((heads11_get hj).symm.trans hh)
    subst eh
    have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hw).1; exact this
    exact dig_step T hn fb (fun r hr => by have := (sl r hr).lit; rwa [ev_dim] at this) hj hx
  · have hj : j < 16 := by have := (List.getElem?_eq_some_iff.mp hh).1; rwa [show (headsOf 13).length = 16 from rfl] at this
    obtain ⟨i, _, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => ramHead h fun i => 2922 + i) from List.mem_of_getElem? hh)
    have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hw).1; exact this
    exact (ram_closed T hn fm j hj x hx).1
  · have hj : j < 16 := by have := (List.getElem?_eq_some_iff.mp hh).1; rwa [show (headsOf 15).length = 16 from rfl] at this
    obtain ⟨i, _, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => ramHead (16 + h) fun i => 2689 + i) from List.mem_of_getElem? hh)
    have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hw).1; exact this
    exact (ram_closed T hn fm j hj x hx).2
  · obtain ⟨i, _, rfl⟩ := mem_tab (show h ∈ tab 16 dromHead from List.mem_of_getElem? hh)
    exact table 17 _ _ _ j hh x w hw
  · have hj : j = 0 := by have := (List.getElem?_eq_some_iff.mp hh).1; rw [show (headsOf 19).length = 1 from rfl] at this; omega
    subst hj
    have eh : textHead = h := Option.some.inj hh
    subst eh
    have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hw).1; exact this
    exact text_step T hn ha hx

end

/-! ### far behind the start of a record -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} {s : M.State} {v : ℕ} {g : ℕ → ℕ}
include T L

/-- Everything that the choice of the next token depends on, for a multiplication or division far behind the start of a record: at place 66 all marks of the two counters are 1, as at a token of the text before the first run. -/
theorem InvM.posM_far (I : InvM E tok σ S n s 66 v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) (h3 : 3 ≤ v) : PosM (σ n) E s 66 v (nextDigit (tok n)) (quoNow g 0) := by
  have h66 : 66 ≤ 66 := le_rfl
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
  rw [Nat.min_eq_right h3] at vv
  have jb := jbin_bits h0 e4 jv h66
  have jbool : ∀ i, i < 7 → Bool01 (σ n) (dim (jbinId i)) := fun i hi => jb.bool hi
  have hR := (adder_others h0 e10 e12 pA pB hI hm ok.2.2.2.2.2.1).1
  have hEA := ea_bits hR (ea_others h0 e10 e12 pA jbool hm ok.2.2.1 ok.2.2.2.1)
  have hrs2 : ∀ k, k < 5 → Bool01 (σ n) (slotRs2 k) := (slot_bits h0 e8 hb 3 (by norm_num) (by norm_num)).bool'
  have hqr := qr_zero h0 e10 hm pB (spare_bits h0 e8 hb) hrs2 jv h66 (by
    have : ∀ u ∈ mOps, u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD] := by decide
    exact this _ hop)
  have nd := nd_val h0 e4 jv h66 vv le_rfl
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
      quo := quo_num T hn I.quo (by norm_num) (fun d h1 h2 => by rw [nd d h1 h2]; exact B_congr (by omega)) (fun d _ => I.g16 d)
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

end

end Chip
