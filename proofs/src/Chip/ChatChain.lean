/-
Chip.ChatChain: one stretch of a run inside the chat program, in exact arithmetic: from a start token, or from a printed character, to the next printed character or to the end of the run.
-/
import Chip.ChatRun
import Chip.ChatPrint
import Chip.Conversation

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### a token of any kind in the network -/

section
variable {txt : ℕ → ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (N : Net (fun n => rowCol txt (ids n)) x S) (lt : ∀ n, (n < 3 → ¬Silent x n) → ids n < 478644)
include N lt

omit N in
theorem net_rows : (∀ n, 3 ≤ n → RowBase (rowCol txt (ids n))) ∧ ∀ n, n < 3 → ¬Silent x n → RowBase (rowCol txt (ids n)) ∧ Before fun v => if v = 0 then 1 else rowCol txt (ids n) (T0.slot v) :=
  ⟨fun n hn => rowBase_vrow txt (lt n fun h => absurd h (by omega)), fun n _ hs => row_early txt (lt n fun _ => hs)⟩

theorem net_reading {n : ℕ} (hn : 3 ≤ n) : Reading (sigN x) S n := by
  obtain ⟨hrow, hbef⟩ := net_rows lt
  have z : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
  refine ⟨by rw [sigN_at N hrow hn]; simp [sig], fun l => ?_, fun l v hv => ?_, fun b hb => ?_, fun i hi => ?_⟩
  · by_cases h : 1 ≤ l ∧ l < 22 ∧ l % 2 = 0
    · rw [sigN_at N hrow hn]; exact tok_eqns data_ok (net_early N hn) (hrow n hn) l h.1 h.2.1 h.2.2
    · have : nodesOf l = [] := by
        unfold nodesOf; split <;> first | rfl | (exfalso; revert h; norm_num)
      rw [this]; intro d hd; simp at hd
  · obtain ⟨a, b, c, c', e, f, g, h⟩ := data_ok.dest l v hv
    rw [net_made data_ok N hrow hbef n hn a b c c' e f h, g, z, zero_add]
  · obtain ⟨a, b, c, d⟩ := data_ok.dest7 b hb
    rw [net_made data_ok N hrow hbef n hn (l := 7) (by norm_num) (by norm_num) (by omega) (by omega) a b d, c]
  · obtain ⟨a, b, c, d⟩ := data_ok.dest15 i hi
    rw [net_made data_ok N hrow hbef n hn (l := 15) (by norm_num) (by norm_num) (by omega) (by omega) a b d, c]

theorem net_feat {n : ℕ} (hn : 3 ≤ n) {v : ℕ} (h0 : 0 < v) (h1 : v < 286) : sigN x n v = rowFeat txt (ids n) v := by
  rw [sigN_at N (net_rows lt).1 hn, tok_row data_ok (net_early N hn) h1 (by omega), row_value txt (lt n fun h => absurd h (by omega)) h0 h1]

/-- behind the last layer the code columns hold what the units of the code give -/
theorem net_codes {n : ℕ} (hn : 3 ≤ n) : ∀ i, i < 21 → x n 23 (194 + i) = evS (sigN x n) (exitU i) / 2 ^ 21 := by
  have hrow := (net_rows (txt := txt) lt).1
  have E := net_early N hn
  have H := tok_holds data_ok E (hrow n hn) 22 (by norm_num) le_rfl
  rw [sigN_at N hrow hn]
  exact (exit_columns H (by simp [sig]) (E.ff 22 (by norm_num) (by norm_num) (by norm_num))).1

theorem net_start (n : ℕ) (hn : n < 3) : Before (sigN x n) := by
  obtain ⟨_, hbef⟩ := net_rows lt
  by_cases h : Silent x n
  · left; intro v _ _; unfold sigN; rw [ite_eq_left h]
  · obtain ⟨_, B⟩ := hbef n hn h
    have E : Early (rowCol txt (ids n)) (x n) := (N.before n hn).resolve_left h
    have e : sigN x n = sig T0 (x n) 1 := by unfold sigN; rw [ite_eq_right h]
    have d : ∀ v, 1 ≤ v → v < 132 → sigN x n v = (fun v => if v = 0 then 1 else rowCol txt (ids n) (T0.slot v)) v := by
      intro v h0 h1
      rw [e, tok_row data_ok E (by omega) (by omega)]; simp only [show ¬v = 0 by omega, ite_false]
    rcases B with B | ⟨t, B⟩
    · left; intro v h1 h2; rw [d v h1 h2]; exact B v h1 h2
    · right; exact ⟨t, fun v h1 h2 => by rw [d v h1 h2]; exact B v h1 h2⟩

/-- a printed character at position 3 and tokens of the machine behind it are a stretch -/
theorem net_stretch (h3 : ids 3 < 248320) (tag : ids 3 ≠ qOpen ∧ ids 3 ≠ qClose) {tok : ℕ → Tok} (h4 : ∀ n, 4 ≤ n → Known (tok n) ∧ ids n = idOf (tok n)) (run : ∀ c, S 1 4 0 2 0 c = bitRow 1 1 c) (shut : Closed S 2)
    (fresh : S 1 2 0 2 = justReset ∧ S 1 3 0 2 = justReset) : Stretch txt (ids 3) tok (sigN x) S where
  tag := tag
  start := net_start N lt
  one := (net_reading N lt le_rfl).one
  char v h0 h1 := by rw [net_feat N lt le_rfl h0 h1]; unfold rowFeat; rw [ite_eq_left h3]
  feat n hn v hv := by
    obtain ⟨k, e⟩ := h4 n hn
    by_cases h0 : v = 0
    · subst h0; rw [(net_reading N lt (by omega : 3 ≤ n)).one]; simp [Chip.feat]
    · have l := tokId_lt k
      rw [net_feat N lt (by omega) (by omega) hv, e]
      unfold rowFeat idOf
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, tokOf_tokId k]
  ff n hn := (net_reading N lt hn).ff
  state n hn l j w h hh v hv := net_state data_ok N (net_rows lt).1 (net_rows lt).2 hn hh hv
  made n hn := (net_reading N lt hn).made
  rom n hn := (net_reading N lt hn).rom
  ram n hn := (net_reading N lt hn).ram
  run := run
  shut := shut
  fresh := fresh

end

/-! ### the chat program in exact arithmetic -/

/-- **A run of the chat program in exact arithmetic.**  Every token goes through the eleven layers, and as far as position `N` the next token follows from the code columns as in `ChatRuns`.  Every token exists.  (The positions behind
`N` do not matter: any tokens may stand there.) -/
structure Chats (txt : ℕ → ℕ) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) : Prop where
  net : Net (fun n => rowCol txt (ids n)) x S
  exist : ∀ n, (n < 3 → ¬Silent x n) → ids n < 478644
  next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))

/-- the run seen from a later position: `p` is called position 2 now -/
theorem Chats.from {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {p : ℕ} (h2 : 2 ≤ p) :
    Chats txt (N - (p - 2)) (fun n => ids (n + (p - 2))) (fun n => x (n + (p - 2))) (shiftS p S) := by
  rw [shiftS_eq h2]
  refine ⟨⟨fun n hn => ?_, fun n h3 => (R.net.at' (n + (p - 2)) (by omega)).shift x (p - 2) h3⟩, fun n hs => R.exist _ fun h => hs (by omega), fun n h3 hn => ?_⟩
  · by_cases h : n + (p - 2) < 3
    · exact R.net.before _ h
    · exact Or.inr (R.net.at' (n + (p - 2)) (by omega)).early
  · have := R.next (n + (p - 2)) (by omega) (by omega)
    rwa [show n + (p - 2) + 1 = n + 1 + (p - 2) by omega] at this

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S)
include R

theorem Chats.textAt {n : ℕ} (hn : 3 ≤ n) (hq : ids n < 248320) : TextAt txt (sigN x) S n (ids n) :=
  net_textAt data_ok R.net (net_rows R.exist).1 (net_rows R.exist).2 hn hq

theorem Chats.reading {n : ℕ} (hn : 3 ≤ n) : Reading (sigN x) S n := net_reading R.net R.exist hn

theorem Chats.tells {n : ℕ} (hn : 3 ≤ n) {t : Tok} (h : Tells (sigN x n) t) : Codes (x n 23) t.fam t.pay := fun i hi => by rw [net_codes R.net R.exist hn i hi]; exact h i hi

end

/-- **Where a stretch of a run begins**, at position 3: with a start token, or with a character that the machine has just printed.  Before a character the run flag is on, no tool call is open, and the two counters of a record were
just reset. -/
def Begins (ids : ℕ → ℕ) (S : States) : Prop :=
  ids 3 = idOf ⟨M.fGO, 0⟩ ∨ (ids 3 < 248320 ∧ (ids 3 ≠ qOpen ∧ ids 3 ≠ qClose) ∧ (∀ c, S 1 4 0 2 0 c = bitRow 1 1 c) ∧ Closed S 2 ∧ S 1 2 0 2 = justReset ∧ S 1 3 0 2 = justReset)

/-- An endless run of the named circuit whose front, up to position `p`, is a stretch of a chat: the tokens behind position 3, the values and the states are the same, except at position 3 itself.  It says every token that is told,
and the token `d` where none is told. -/
structure Continued (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) (E : M.Env) (s0 : M.State) (p : ℕ) (d : Tok) (tok : ℕ → Tok) (σ : Vals) (T : States) : Prop where
  trace : Trace tok σ T
  loaded : Loaded E s0 T
  greedy : ∀ M, Greedy tok σ M
  known : ∀ n, 3 ≤ n → Known (tok n)
  toks : ∀ n, 4 ≤ n → n ≤ p → ids n = idOf (tok n)
  states : ∀ n, n ≤ p → n ≠ 3 → ∀ l j w, T l j w n = S l j w n
  vals : ∀ n, n ≤ p → n ≠ 3 → σ n = sigN x n
  first : (ids 3 = idOf ⟨M.fGO, 0⟩ ∧ σ 3 = sigN x 3) ∨ (ids 3 < 248320 ∧ σ 3 = asGo (sigN x 3))
  codes : ∀ n, 3 ≤ n → n ≤ p → ∀ t, Tells (σ n) t → Codes (x n 23) t.fam t.pay
  told : (Known (tok (p + 1)) ∧ Tells (σ p) (tok (p + 1))) ∨ tok (p + 1) = d

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (B : Begins ids S)
include R L B

/-- A stretch whose tokens up to position `p` belong to the machine is the front of an endless run of the named circuit. -/
theorem stretch_endless {p : ℕ} (h3 : 3 ≤ p) (hp : p ≤ N) (hk : ∀ n, 4 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) (d : Tok) (hd : Known d) :
    ∃ (tok : ℕ → Tok) (σ : Vals) (T : States), Continued ids x S E s0 p d tok σ T := by
  classical
  let pick : ℕ → (ℕ → Col) → ℕ := fun _ y => if h : ∃ u, Known u ∧ Tells (sig T0 y 1) u then idOf h.choose else idOf d
  obtain ⟨ids', x', S', N', old, new⟩ := run_on (rowCol txt) pick (N := p) (by omega) ⟨R.net.before, fun n h _ => R.net.at' n h⟩
  have hk' : ∀ n, 4 ≤ n → ∃ t, Known t ∧ ids' n = idOf t := by
    intro n hn
    by_cases h : n ≤ p
    · rw [(old n h).1]; exact hk n hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [new m (by omega)]
      show ∃ t, Known t ∧ (if h : ∃ u, Known u ∧ Tells (sig T0 (x' m) 1) u then idOf h.choose else idOf d) = idOf t
      split_ifs with hh
      · exact ⟨_, hh.choose_spec.1, rfl⟩
      · exact ⟨d, hd, rfl⟩
  have lt : ∀ n, (n < 3 → ¬Silent x' n) → ids' n < 478644 := by
    intro n hs
    by_cases h4 : 4 ≤ n
    · obtain ⟨t, k, e⟩ := hk' n h4
      have := tokId_lt k; rw [e]; unfold idOf; omega
    · rw [(old n (by omega)).1]
      exact R.exist n fun h h' => hs h fun l s => by rw [(old n (by omega)).2.1]; exact h' l s
  let tok : ℕ → Tok := fun n => if n = 3 then ⟨M.fGO, 0⟩ else tokOf (ids' n - 248320)
  have tk : ∀ n, 4 ≤ n → Known (tok n) ∧ ids' n = idOf (tok n) := by
    intro n hn
    obtain ⟨t, h1, h2⟩ := hk' n hn
    have : tok n = t := by
      show (if n = 3 then _ else tokOf (ids' n - 248320)) = t
      rw [ite_eq_right (by omega), h2]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId h1]
    rw [this]; exact ⟨h1, h2⟩
  obtain ⟨hrow, hbef⟩ := net_rows lt
  have sg : ∀ n, 3 ≤ n → sigN x' n = sig T0 (x' n) 1 := fun n hn => sigN_at N' hrow hn
  have L' : Loaded E s0 S' := L.congr fun l j w => (old 2 (by omega)).2.2 l j w
  -- the run of the named circuit, and what it has in common with the network
  have v3 : sigN x' 3 = sigN x 3 := by unfold sigN Silent; rw [(old 3 h3).2.1]
  obtain ⟨σ, T, tr, tl, st, vl, v1⟩ : ∃ (σ : Vals) (T : States), Trace tok σ T ∧ (∀ n, 3 ≤ n → ∀ t, Tells (σ n) t ↔ Tells (sigN x' n) t) ∧ (∀ n, n ≠ 3 → ∀ l j w, T l j w n = S' l j w n) ∧ (∀ n, n ≠ 3 → σ n = sigN x' n) ∧
      ((ids 3 = idOf ⟨M.fGO, 0⟩ ∧ σ 3 = sigN x 3) ∨ (ids 3 < 248320 ∧ σ 3 = asGo (sigN x 3))) := by
    rcases B with go | ⟨ch, tag, run, shut, fresh⟩
    · refine ⟨sigN x', S', net_trace data_ok N' hrow hbef (ite_eq_left rfl) fun n hn v hv h0 => ?_, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, Or.inl ⟨go, v3⟩⟩
      by_cases h : n = 3
      · subst h
        rw [(old 3 h3).1, go, show tok 3 = ⟨M.fGO, 0⟩ from ite_eq_left rfl]; exact row_tok txt (by decide) (by omega) hv
      · rw [(tk n (by omega)).2]; exact row_tok txt (tk n (by omega)).1 (by omega) hv
    · have i3 := (old 3 h3).1
      have s2 := (old 2 (by omega)).2.2
      have H := net_stretch N' lt (by rw [i3]; exact ch) (by rw [i3]; exact tag) (tok := tok) tk (fun c => by rw [s2]; exact run c) (by unfold Closed; simp only [s2]; exact shut) (by rw [s2, s2]; exact fresh)
      refine ⟨goAt (sigN x'), resetAt S', ?_, fun n hn t => ?_, fun n hn l j w => resetAt_ne fun h => hn h.2, fun n hn => goAt_ne hn, Or.inr ⟨ch, by rw [goAt_three, v3]⟩⟩
      · have := H.trace
        rwa [show (fun n => if n = 3 then goTok else tok n) = tok from funext fun n => by
          by_cases h : n = 3
          · subst h; rw [ite_eq_left rfl]; rfl
          · rw [ite_eq_right h]] at this
      · by_cases h : n = 3
        · subst h; rw [goAt_three]; exact tells_off
        · rw [goAt_ne h]
  have codes : ∀ n, 3 ≤ n → ∀ t, Tells (σ n) t → Codes (x' n 23) t.fam t.pay := fun n hn t ht i hi => by
    rw [net_codes N' lt hn i hi]; exact (tl n hn t).mp ht i hi
  have G : ∀ M, Greedy tok σ M := by
    intro M n hn _ t ht hT
    have goal : ids' (n + 1) = idOf t := by
      by_cases h : n < p
      · have c := codes n hn t hT
        rw [(old n (by omega)).2.1] at c
        rw [(old (n + 1) (by omega)).1]; exact (R.next n hn (by omega)).machine c ht
      · rw [new n (by omega)]
        show (if h : ∃ u, Known u ∧ Tells (sig T0 (x' n) 1) u then idOf h.choose else idOf d) = idOf t
        have hT' : Tells (sig T0 (x' n) 1) t := by rw [← sg n hn]; exact (tl n hn t).mp hT
        have ex : ∃ u, Known u ∧ Tells (sig T0 (x' n) 1) u := ⟨t, ht, hT'⟩
        rw [dite_eq_left ex, tells_unique ex.choose_spec.2 hT' ex.choose_spec.1 ht]
    show (if n + 1 = 3 then _ else tokOf (ids' (n + 1) - 248320)) = t
    rw [ite_eq_right (by omega), goal]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId ht]
  refine ⟨tok, σ, T, ⟨tr, L'.congr fun l j w => st 2 (by norm_num) l j w, G, fun n hn => ?_, fun n hn h => by rw [← (old n h).1]; exact (tk n hn).2, fun n hn h l j w => by rw [st n h]; exact (old n hn).2.2 l j w,
    fun n h hn => by rw [vl n hn]; unfold sigN Silent; rw [(old n h).2.1], v1, fun n hn h t ht => by rw [← (old n h).2.1]; exact codes n hn t ht, ?_⟩⟩
  · by_cases h : n = 3
    · subst h; rw [show tok 3 = ⟨M.fGO, 0⟩ from ite_eq_left rfl]; decide
    · exact (tk n (by omega)).1
  · have e : ids' (p + 1) = if h : ∃ u, Known u ∧ Tells (sig T0 (x' p) 1) u then idOf h.choose else idOf d := new p le_rfl
    have tp : tok (p + 1) = tokOf (ids' (p + 1) - 248320) := ite_eq_right (by omega)
    by_cases ex : ∃ u, Known u ∧ Tells (sig T0 (x' p) 1) u
    · left
      rw [dite_eq_left ex] at e
      have : tok (p + 1) = ex.choose := by rw [tp, e]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId ex.choose_spec.1]
      rw [this]; exact ⟨ex.choose_spec.1, (tl p h3 _).mpr (by rw [sg p h3]; exact ex.choose_spec.2)⟩
    · right
      rw [dite_eq_right ex] at e
      rw [tp, e]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId hd]

/-- If every endless run from the loaded states says the tokens `w`, then the stretch says them, one after the other, as far as it goes. -/
theorem stretch_forced {w : List Tok} (hw : ∀ (tok : ℕ → Tok) (σ : Vals) (S' : States), Trace tok σ S' → Loaded E s0 S' → (∀ M, Greedy tok σ M) → ∀ i t, w[i]? = some t → tok (4 + i) = t) (p : ℕ) (h3 : 3 ≤ p) :
    p ≤ N → p ≤ 3 + w.length → (∀ n, 4 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) ∧ ∀ i t, w[i]? = some t → 4 + i ≤ p → ids (4 + i) = idOf t := by
  induction p, h3 using Nat.le_induction with
  | base => exact fun _ _ => ⟨fun n h1 h2 => by omega, fun i t _ h => absurd h (by omega)⟩
  | succ p h3 ih =>
    intro hN hl
    obtain ⟨hk, ht⟩ := ih (by omega) (by omega)
    have hi : p - 3 < w.length := by omega
    set t := w[p - 3] with htdef
    have hget : w[p - 3]? = some t := List.getElem?_eq_getElem hi
    obtain ⟨d, hd, hne⟩ : ∃ d : Tok, Known d ∧ d ≠ t := by
      by_cases h : t = ⟨M.fNT, 0⟩
      · exact ⟨⟨M.fHALT, 0⟩, by decide, by rw [h]; decide⟩
      · exact ⟨⟨M.fNT, 0⟩, by decide, fun h' => h h'.symm⟩
    obtain ⟨tok, σ, S', C⟩ := stretch_endless R L B h3 (by omega) hk d hd
    have e := hw tok σ S' C.trace C.loaded C.greedy (p - 3) t hget
    rw [show 4 + (p - 3) = p + 1 by omega] at e
    have told := C.told
    rw [e] at told
    rcases told with ⟨k, tl⟩ | h
    · have nx : ids (p + 1) = idOf t := (R.next p h3 (by omega)).machine (C.codes p h3 le_rfl t tl) k
      refine ⟨fun n h1 h2 => ?_, fun i u hu hi' => ?_⟩
      · by_cases h : n ≤ p
        · exact hk n h1 h
        · obtain rfl : n = p + 1 := by omega
          exact ⟨t, k, nx⟩
      · by_cases h : 4 + i ≤ p
        · exact ht i u hu h
        · obtain rfl : i = p - 3 := by omega
          rw [hget] at hu
          simp only [Option.some.injEq] at hu
          rw [show 4 + (p - 3) = p + 1 by omega, nx, hu]
    · exact absurd h.symm hne

end

end Chip
