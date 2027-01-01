/-
Chip.ChatIdle: what the last layer says at a token that is no ordinary token of the machine: behind the token that prints a character, the character; behind the end mark of a run, a new line; behind the token that closes a tool call,
the start token; and at every other token of the text, outside a run, nothing.
-/
import Chip.ChatPartner
import Chip.ChatStretch

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- **A position with loaded states behind it**, whatever its token is, as long as no mark of an ordinary token of the machine is on.  The machine state `s` waits; `far` says that the two counters of a record were never reset (before
the first run of a conversation), and otherwise they stand at 0. -/
structure Resting (E : M.Env) (s : M.State) (σ : Vals) (S : States) (n : ℕ) (far : Bool) : Prop where
  here : Reading σ S n
  loaded : Loaded E s (shiftS n S)
  anchor : s.anchor < 65536
  count : s.n ≤ 63
  quiet : ∀ v, 0 < v → v < 132 → apart v = false → σ n v = 0
  bits : ∀ v, v = 7 ∨ v = 18 ∨ v = 157 ∨ (100 ≤ v ∧ v ≤ 108) → σ n v = 0 ∨ σ n v = 1
  pc : ∀ i, i < 16 → σ n (286 + i) = B (s.anchor.testBit i = true)
  cnt : σ n 302 = (1 / 2) ^ s.n
  place : ∀ m, m < 66 → σ n (368 + m) = B (far = true)
  place' : ∀ m, m < 3 → σ n (434 + m) = B (far = true)

/-! ### the partner -/

/-- the tokens of the partner's run: the start token, then value pieces -/
def goPieces (n : ℕ) : Tok := if n = 3 then ⟨M.fGO, 0⟩ else ⟨M.fV, 0⟩

theorem feat_piece_zero {v : ℕ} (h0 : 0 < v) (h1 : v < 132) (h : v ≠ 1) : feat ⟨M.fV, 0⟩ v = 0 := by
  unfold feat
  rw [ite_eq_right (by omega)]
  by_cases a : v ≤ 20
  · rw [ite_eq_left a]; exact B_false (show ¬0 = v - 1 by omega)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 36
  · rw [ite_eq_left a]; exact B_false fun h => by simp at h
  rw [ite_eq_right a]; clear a
  by_cases a : v < 51
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 66
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 68
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 84
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 100
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 109
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 116
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 124
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  rw [ite_eq_left h1]; exact B_false fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.1 (by decide)

section
variable {σ : Vals} {S : States} (T : Trace goPieces σ S) {E : M.Env} {s : M.State} (L : Loaded E s S)
include T L

/-- the partner's run: behind `k` value pieces it stands at place `k`, and no table from the fifth part on has changed -/
theorem pieces (ha : s.anchor < 65536) (hn : s.n ≤ 63) (k : ℕ) : Inv E goPieces σ S (3 + k) s k ∧ (∃ g, InvM E goPieces σ S (3 + k) s k k g) ∧
    ∀ l, 5 ≤ l → ∀ j h, (headsOf l)[j]? = some h → ∀ x w, h.vh[x]? = some w → S l j x (3 + k) = S l j x 2 := by
  have stay : ∀ k, Inv E goPieces σ S (3 + k) s k → ∀ l, 5 ≤ l → ∀ j h, (headsOf l)[j]? = some h → ∀ x w, h.vh[x]? = some w → S l j x (3 + k) = S l j x (3 + k - 1) := by
    intro k I
    have p := I.pos
    have hb := word_bytes T L p I.front I.jump0 I.anchor I.count
    refine tables_stay T p ?_ (jt_val (T.one p) (T.ff _ p 2) (count_j T p I.front I.begin0)) (seld_bool T p hb (ports T p hb I.regs).2.1) I.front.armed
    unfold goPieces; split_ifs
    · left; rfl
    · right; rfl
  induction k with
  | zero =>
    have I := Inv.start T L ha hn
    exact ⟨I, I.toM, stay 0 I⟩
  | succ k ih =>
    obtain ⟨I, ⟨g, J⟩, K⟩ := ih
    have f : (goPieces (3 + k + 1)).fam = M.fV := by unfold goPieces; rw [ite_eq_right (by omega)]
    have I' : Inv E goPieces σ S (3 + (k + 1)) s (k + 1) := I.mid T L (by show (goPieces (3 + k + 1)).fam ∈ _; rw [f]; decide)
    have J' := J.mid T L (by rw [f]; decide)
    rw [ite_eq_left f] at J'
    refine ⟨I', ⟨_, J'⟩, fun l h5 j h hh x w hw => ?_⟩
    rw [stay (k + 1) I' l h5 j h hh x w hw, show 3 + (k + 1) - 1 = 3 + k by omega]; exact K l h5 j h hh x w hw

end

/-- **Every such position has a partner**: a position of a run, from the same loaded states, with the same values except those of `apart`. -/
theorem Resting.partner {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far) : ∃ (τ : Vals) (T : States) (k : ℕ), (k = if far = true then 66 else 0) ∧
    Trace goPieces τ T ∧ Loaded E s T ∧ Inv E goPieces τ T (3 + k) s k ∧ (∃ g, InvM E goPieces τ T (3 + k) s k k g) ∧ ∀ v, v < 2954 → apart v = false → σ n v = τ (3 + k) v := by
  obtain ⟨τ, T, tr, two⟩ := run_with goPieces (fun m _ => by unfold goPieces; split_ifs <;> decide) (ite_eq_left rfl) (shiftS n S)
  have L : Loaded E s T := I.loaded.congr two
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = if far = true then 66 else 0 := ⟨_, rfl⟩
  obtain ⟨J, JM, K⟩ := pieces tr L I.anchor I.count k
  have p := J.pos
  refine ⟨τ, T, k, hk, tr, L, J, JM, same_values I.here (tr.here p) (fun v hv ha => ?_) (fun v h1 h2 => ?_) (fun v hv => ?_) fun l h5 j h hh x w hw => ?_⟩
  · have e : τ (3 + k) v = feat (goPieces (3 + k)) v := by
      have nv : ¬(132 ≤ v ∧ v < 153) ∧ v ≠ 155 := by
        unfold apart at ha
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at ha
        constructor
        · rintro ⟨a, b⟩
          have := ha.1.1.1.1.2
          rcases this with h | h
          · rw [Nat.ble_eq_true_of_le a] at h; simp at h
          · have : Nat.blt v 286 = true := by rw [Nat.blt_eq]; omega
            rw [this] at h; simp at h
        · rintro rfl; revert ha; decide
      exact tr.feat _ p v ⟨hv, nv⟩
    by_cases h0 : v = 0
    · subst h0; rw [I.here.one, tr.one p]
    · have hv' : v < 132 := by
        by_contra hc
        have : apart v = true := by
          unfold apart
          have a : Nat.ble 132 v = true := by rw [Nat.ble_eq]; omega
          have b : Nat.blt v 286 = true := by rw [Nat.blt_eq]; exact hv
          simp only [a, b, Bool.and_self, Bool.or_true, Bool.true_or]
        rw [this] at ha; simp at ha
      rw [I.quiet v (by omega) hv' ha, e]
      unfold goPieces
      split_ifs
      · exact (feat_go_zero (by omega) (Or.inl ⟨hv', fun h => by subst h; revert ha; decide⟩)).symm
      · exact (feat_piece_zero (by omega) hv' fun h => by subst h; revert ha; decide).symm
  · by_cases h3 : v = 302
    · subst h3
      have z : ev (τ (3 + k)) isJR = 0 := by rw [tr.jr p, B_false (by unfold goPieces Tok.jr; split_ifs <;> decide)]
      have := J.front.n z
      rw [I.cnt]; exact ((ev_dim (τ (3 + k)) 302).symm.trans this).symm
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 16 ∧ v = 286 + i := ⟨v - 286, by omega, by omega⟩
      have := J.front.anchor i hi
      rw [I.pc i hi]; exact ((ev_dim (τ (3 + k)) (286 + i)).symm.trans this).symm
  · unfold placeMark at hv
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hv
    have fk : ∀ m, m < 66 → B (m < k) = B (far = true) := fun m hm => B_congr (by rw [hk]; cases far <;> simp; omega)
    have cj := count_j tr p J.front J.begin0
    have q9 : (goPieces (3 + k)).fam ≠ 9 ∧ (goPieces (3 + k)).fam ≠ 10 := by unfold goPieces; split_ifs <;> decide
    have cv := count_v tr p J.front J.begin0 q9.1 q9.2
    by_cases h4 : v < 434
    · obtain ⟨m, hm, rfl⟩ : ∃ m, m < 66 ∧ v = 368 + m := ⟨v - 368, by omega, by omega⟩
      rw [I.place m hm, show τ (3 + k) (368 + m) = _ from jt_val (tr.one p) (tr.ff _ p 2) cj m hm, fk m hm]
    · obtain ⟨m, hm, rfl⟩ : ∃ m, m < 3 ∧ v = 434 + m := ⟨v - 434, by omega, by omega⟩
      rw [I.place' m hm, show τ (3 + k) (434 + m) = _ from vt_val (tr.one p) (tr.ff _ p 2) cv m hm, fk m (by omega)]
  · rw [K l h5 j h hh x w hw, two l j x, shiftS_two]

/-! ### what the last layer reads -/

/-- a form over values that the two positions share -/
def shared (f : Form) : Bool := f.all fun p => !apart p.1 && Nat.blt p.1 2954

theorem ev_shared {σ τ : Val} (h : ∀ v, v < 2954 → apart v = false → σ v = τ v) {f : Form} (hf : shared f = true) : ev σ f = ev τ f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    unfold shared at hf ih
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at hf
    rw [ev_cons, ev_cons, ih hf.2, h d (by simpa [Nat.blt_eq] using hf.1.2) (by simpa using hf.1.1)]

theorem shared_forms : (∀ v, v < 59 → shared (uf v) = true) ∧ shared rdAny = true ∧ shared anyFault = true ∧ (∀ b, b < 3 → shared (causeF b) = true) ∧ shared digitNext = true ∧ (∀ b, b < 3 → shared (digitNo b) = true) ∧
    (∀ b, b < 4 → shared (digitF b) = true) ∧ ∀ i, i < 18 → 2 ≤ i → shared (EA i) = true := by decide +kernel

theorem exitBit_lt {v : ℕ} (h : exitBit v = true) : v < 2954 := by
  by_contra hc
  simp only [exitBit, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, cntId, jtId, vtId, wId, s0Id, rbId, jbinId, ltnId, eqnId, ddigId, k0bId, btgtId, isdigId, bdCarId, mergeId, a7oneId, a7exitId, valId, fits15Id, takenId] at h
  omega

/-- the facts that the last layer needs go over from the partner -/
theorem reads_same {σ τ : Val} (h : ∀ v, v < 2954 → apart v = false → σ v = τ v) (bits : ∀ v, v = 7 ∨ v = 18 ∨ v = 157 ∨ (100 ≤ v ∧ v ≤ 108) → σ v = 0 ∨ σ v = 1) (R : ExitReads τ) : ExitReads σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := shared_forms
  have b01 : ∀ {f : Form}, shared f = true → Bool01 τ f → Bool01 σ f := fun hf hb => by unfold Bool01 at hb ⊢; rwa [ev_shared h hf]
  refine ⟨fun v hv => ?_, ?_, b01 f2 R.rd, b01 f3 R.fault, fun b hb => by rw [ev_shared h (f4 b hb)]; exact R.cause b hb, b01 f5 R.next, fun b hb => by rw [ev_shared h (f6 b hb)]; exact R.nextNo b hb,
    fun b hb => by rw [ev_shared h (f7 b hb)]; exact R.digit b hb, fun i h2 hi => b01 (f8 i hi h2) (R.ea i h2 hi)⟩
  · by_cases ha : apart v = true
    · refine bits v ?_
      have lt := exitBit_lt hv
      simp only [exitBit, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, cntId, jtId, vtId, wId, s0Id, rbId, jbinId, ltnId, eqnId, ddigId, k0bId, btgtId, isdigId, bdCarId, mergeId, a7oneId, a7exitId, valId, fits15Id, takenId] at hv
      simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at ha
      omega
    · rw [h v (exitBit_lt hv) (by simpa using ha)]; exact R.bit v hv
  · obtain ⟨u, hu⟩ := R.mark
    exact ⟨u, fun v hv => by rw [ev_shared h (f1 v hv)]; exact hu v hv⟩

theorem Resting.reads {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) : ExitReads (σ n) := by
  obtain ⟨τ, T, k, hk, tr, L, J, ⟨g, JM⟩, same⟩ := I.partner
  refine reads_same same I.bits ?_
  rcases List.mem_append.mp hop with h | h
  · exact (J.posIn tr L h).reads
  · by_cases f : far = true
    · rw [ite_eq_left f] at hk
      subst hk
      exact (JM.posM_far tr L h (by norm_num)).reads
    · rw [ite_eq_right f] at hk
      subst hk
      exact (JM.posM tr L h (by norm_num) (by norm_num) (by norm_num)).reads

/-! ### the three tokens that follow, and silence -/

/-- what is known of the token itself decides the case -/
def lastKnown (b h c : Bool) (i : ℕ) : Option Bool := if i = 51 then some false else if i = 52 then some b else if i = 53 then some h else if i = 54 then some c else none

theorem last_pick : chkPick caseIdx (lastKnown true false false) 58 = true ∧ chkPick caseIdx (lastKnown false true false) 59 = true ∧ chkPick caseIdx (lastKnown false false true) 60 = true ∧
    (allCases[58]?).map (fun s => (s.fam, s.pay)) = some (20, row pBYTE 0 9) ∧ (allCases[59]?).map (fun s => (s.fam, s.pay)) = some (20, [[], cst 1, [], cst 1]) ∧ (allCases[60]?).map (fun s => (s.fam, s.pay)) = some (18, []) ∧
    litForms.getD 51 [] = plain ∧ litForms.getD 52 [] = isBYTE ∧ litForms.getD 53 [] = isHALT ∧ litForms.getD 54 [] = isTCC :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem knows_last {σ : Val} (h0 : σ 0 = 1) {b h c : Bool} (hb : ev σ isBYTE = B (b = true)) (hh : ev σ isHALT = B (h = true)) (hc : ev σ isTCC = B (c = true)) (one : ev σ isBYTE + ev σ isHALT + ev σ isTCC = 1) :
    Knows σ litForms (lastKnown b h c) := by
  obtain ⟨_, _, _, _, _, _, l1, l2, l3, l4⟩ := last_pick
  intro i x hx
  unfold lastKnown at hx
  split_ifs at hx with c1 c2 c3 c4
  · subst c1; rw [l1]
    obtain rfl : false = x := Option.some.inj hx
    unfold plain
    rw [ev_append, ev_append, ev_append, ev_cst σ h0, ev_smul, ev_smul, ev_smul]
    simp only [B, Bool.false_eq_true, ite_false]; push_cast; linarith
  · subst c2; rw [l2]; obtain rfl : b = x := Option.some.inj hx; exact hb
  · subst c3; rw [l3]; obtain rfl : h = x := Option.some.inj hx; exact hh
  · subst c4; rw [l4]; obtain rfl : c = x := Option.some.inj hx; exact hc

section
variable {σ : Val} (h0 : σ 0 = 1) (own : σ ownerId = 1) (R : ExitReads σ)
include h0 own R

/-- behind the token that prints a character: the character -/
theorem tells_char (h1 : ev σ isBYTE = 1) (h2 : ev σ isHALT = 0) (h3 : ev σ isTCC = 0) {p : ℕ} (hp : Bits σ pBYTE 9 p) (lt : p < 512) : Tells σ ⟨20, p⟩ := by
  obtain ⟨c1, _, _, s1, _, _, _⟩ := last_pick
  refine tells_of h0 own R (knows_last h0 (b := true) (h := false) (c := false) (by rw [h1]; simp [B]) (by rw [h2]; simp [B]) (by rw [h3]; simp [B]) (by rw [h1, h2, h3]; norm_num)) 58 c1 s1 ?_
  have := pay_row hp 0 9 (by norm_num)
  rwa [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by norm_num; exact lt)] at this

/-- behind the end mark of a run: a new line -/
theorem tells_newline (h1 : ev σ isBYTE = 0) (h2 : ev σ isHALT = 1) (h3 : ev σ isTCC = 0) : Tells σ ⟨20, 10⟩ := by
  obtain ⟨_, c2, _, _, s2, _, _⟩ := last_pick
  refine tells_of h0 own R (knows_last h0 (b := false) (h := true) (c := false) (by rw [h1]; simp [B]) (by rw [h2]; simp [B]) (by rw [h3]; simp [B]) (by rw [h1, h2, h3]; norm_num)) 59 c2 s2 fun i hi => ?_
  have one : ev σ (cst 1) = 1 := by rw [ev_cst σ h0]; norm_num
  interval_cases i <;> simp [B, one] <;> decide

/-- behind the token that closes a tool call: the start token -/
theorem tells_start (h1 : ev σ isBYTE = 0) (h2 : ev σ isHALT = 0) (h3 : ev σ isTCC = 1) : Tells σ ⟨M.fGO, 0⟩ := by
  obtain ⟨_, _, c3, _, _, s3, _⟩ := last_pick
  exact tells_of h0 own R (knows_last h0 (b := false) (h := false) (c := true) (by rw [h1]; simp [B]) (by rw [h2]; simp [B]) (by rw [h3]; simp [B]) (by rw [h1, h2, h3]; norm_num)) 60 c3 s3 (zero_bits σ)

end

/-- where the machine does not write the next token, the code columns stay empty -/
theorem silent_code {σ : Val} (h0 : σ 0 = 1) (own : σ ownerId = 0) (R : ExitReads σ) : ∀ i, i < 21 → evS σ (exitU i) = 0 := exit_off h0 own (exit_lits h0 R)

end Chip
