/-
Chip.ChatFloat: the chat program with rounding, over a whole conversation: number by number the run in the machine's arithmetic is the exact run with the same tokens.  The proof for one position is taken as a statement here (`StepExact`);
this file has the induction over the positions.
-/
import Chip.ChatDialog
import Chip.LongPart

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- **One position with rounding.**  If the rounded stream, rows and states agree with the exact ones before position `n`, whatever its token is, then they agree at position `n` too.  Of what the convolutions remember of the positions 0 to 2,
the last tokens of the prompt, nothing is known; but at the positions 3 to 5, which could see it, stands a token of the text or the start token.  In a long call the row of the count of caught tokens is empty in the exact state and holds a small
number in the machine's (`KeptP`, `KeptL`). -/
def StepExact (A : Arith) (txt : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (ids : ℕ → ℕ) (X : ℕ → ℕ → Col) (S : States), Chats txt N ids X S → (∀ m, m < 3 → Silent X m) → ∀ n, 3 ≤ n → Standing ids X S n → (n < 6 → ids n < 248320 ∨ ids n = idOf ⟨M.fGO, 0⟩) →
    ∀ (x : ℕ → ℕ → Col) (c : Cache) (F : States), FAt A (rowCol txt (ids n)) x c F n → (∀ m, 3 ≤ m → m < n → ∀ l, l < 22 → l % 2 = 1 → RowsOk X c m l) → (∀ l, l < 22 → l % 2 = 1 → ∀ j w, KeptP (sigN X n) l j w (S l j w (n - 1)) (F l j w (n - 1))) → GoodL x c F X S n

/-! ### small facts -/

/-- the next token depends on the 21 code columns only -/
theorem ChatNext.congr {y z : Col} (h : ∀ i, i < 21 → z (194 + i) = y (194 + i)) {i j : ℕ} (hn : ChatNext y i j) : ChatNext z i j := by
  have s1 : signs z 194 5 = signs y 194 5 := Finset.sum_congr rfl fun i hi => by rw [h i (by have := Finset.mem_range.mp hi; omega)]
  have s2 : signs z 199 16 = signs y 199 16 := Finset.sum_congr rfl fun i hi => by
    have := h (5 + i) (by have := Finset.mem_range.mp hi; omega)
    rw [show 194 + (5 + i) = 199 + i by omega] at this; rw [this]
  have e : readCode z = readCode y := by
    unfold readCode
    rw [s1, s2]
    by_cases h0 : ∀ i, i < 21 → y (194 + i) = 0
    · rw [ite_eq_left h0, ite_eq_left fun i hi => by rw [h i hi]; exact h0 i hi]
    · rw [ite_eq_right h0, ite_eq_right fun h1 => h0 fun i hi => by rw [← h i hi]; exact h1 i hi]
  unfold ChatNext at hn ⊢; rw [e]; exact hn

/-- the next token exists -/
theorem ChatNext.exists_ {y : Col} {i j : ℕ} (hn : ChatNext y i j) : j < 478644 := by
  unfold ChatNext at hn
  split at hn
  · rename_i f p _
    unfold codeTok at hn
    have sizes : ∀ f, f < 20 → famBase f + famSize f ≤ 230324 := by decide
    split_ifs at hn with h1 h2 h3 h4 h5
    · simp only [Option.some.injEq] at hn; have := sizes f (by omega); omega
    · simp only [Option.some.injEq] at hn
      have := sizes f h3
      have one : ∀ f, f < 20 → 1 ≤ famSize f := by decide
      have := one f h3; omega
    · simp only [Option.some.injEq] at hn; have := (echo_charTok h5).2.1; omega
  · omega

theorem CodeCovered.mono {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {N : ℕ} {ids ids' : ℕ → ℕ} (h : CodeCovered txt E s0 c0 N ids) {p : ℕ} (hp : p ≤ N) (e : ∀ n, n ≤ N → ids' n = ids n) : CodeCovered txt E s0 c0 p ids' :=
  fun w t d len same => h w t d (by omega) fun i hi => by rw [same i hi, e (i + 3) (by omega)]

theorem ShortCalls.mono {ids ids' : ℕ → ℕ} {a N : ℕ} (h : ShortCalls ids a N) {p : ℕ} (hp : p ≤ N) (e : ∀ n, n ≤ N → ids' n = ids n) : ShortCalls ids' a p := fun b n h1 h2 h3 h4 h5 =>
  h b n h1 h2 (by omega) (by rw [← e b (by omega)]; exact h4) fun i h6 h7 => by rw [← e i (by omega)]; exact h5 i h6 h7

theorem Waits.congr {E : M.Env} {s : M.State} {c : Caught} {S S' : States} {n : ℕ} (h : ∀ l j w, S' l j w n = S l j w n) (W : Waits E s c S n) : Waits E s c S' n where
  loaded := W.loaded.congr fun l j w => by rw [shiftS_two, shiftS_two]; exact h l j w
  caught := ⟨by simp only [h]; exact W.caught.flag, fun on => by rw [h]; exact W.caught.count on, W.caught.small, W.caught.edge⟩
  anchor := W.anchor
  count := W.count
  off := by simp only [h]; exact W.off
  still := by
    obtain ⟨far, Z⟩ := W.still
    exact ⟨far, fun j hj i => by rw [h]; exact Z j hj i⟩

/-! ### the whole conversation -/

/-- **Where a piece of a conversation begins**: behind position 2 the machine waits in the state `s0`, by the exact states `S0`, and the running states `F` stand for these, number by number, up to the small error that a counter may have.  If a
tool call is open there, more than 80 tokens of it were caught: then the row of the count is empty in the exact states, holds a small number in the running ones, and the next token, `q`, is caught too. -/
structure Begun (E : M.Env) (s0 : M.State) (c0 : Caught) (S0 F : States) (q : ℕ) : Prop where
  waits : Waits E s0 c0 S0 2
  empty : c0.on = true → ∀ i, S0 3 0 0 2 0 i = 0
  kept : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S0 l j w 2) (F l j w 2) ∨ (l = 3 ∧ j = 0 ∧ w = 0) ∧ KeptB (2049 / 2 ^ 84) (S0 l j w 2) (F l j w 2) ∧ c0.on = true ∧ q ≠ qOpen ∧ q ≠ qClose

/-- the mark of a caught token -/
theorem caught_mark {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {X : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids X S) {E : M.Env} {s : M.State} {c : Caught} (W : Waits E s c S 2) (on : c.on = true) (z : ∀ i, S 3 0 0 2 0 i = 0)
    (hop : M.opOf (E.rom s.pc) ∈ runOps) (first : ids 3 < 248320) (n1 : ids 3 ≠ qOpen) (n2 : ids 3 ≠ qClose) : ev (sigN X 3) (dim capwId) = 1 := by
  have H := R.textAt (n := 3) (by norm_num) first
  have W3 := (W.word R le_rfl hop first fun _ => Or.inr ⟨n1, z⟩).1
  have hb := H.armed_of W3.caught.flag
  have hon : (c.add txt (ids 3)).on = true := by unfold Caught.add; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left on]
  rw [ev_dim, H.caught hb, B_true ⟨hon, n1⟩]

/-- **The rounded chat is the exact chat.**  Let the chat program run in the machine's arithmetic as far as position `N`, from states `F` in which the machine waits (`Begun`), and let its first token be one of the text, but not the one that
closes a tool call.  No call that begins here has more than 80 tokens.  Then there is an exact
run with the same tokens, from the same states, and at every position every number of the stream, of the rows and of the states is the exact one, as `GoodL` says. -/
theorem chat_good {A : Arith} {txt : ℕ → ℕ} (H1 : StepExact A txt) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (layers : ∀ n, 3 ≤ n → n ≤ N → FAt A (rowCol txt (ids n)) x c F n)
    (next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))) (first : ids 3 < 248320) (open3 : ids 3 ≠ qClose) (h3 : 3 ≤ N) {E : M.Env} {s0 : M.State} {c0 : Caught} {S0 : States} (B0 : Begun E s0 c0 S0 F (ids 3))
    (code : CodeCovered txt E s0 c0 N ids) (calls : ShortCalls ids 2 N) :
    ∃ (ids' : ℕ → ℕ) (X : ℕ → ℕ → Col) (S : States), (∀ n, n ≤ N → ids' n = ids n) ∧ Chats txt N ids' X S ∧ Waits E s0 c0 S 2 ∧ (c0.on = true → ∀ i, S 3 0 0 2 0 i = 0) ∧ ∀ n, 3 ≤ n → n ≤ N → GoodL x c F X S n := by
  obtain ⟨ids', hi⟩ : ∃ ids' : ℕ → ℕ, ids' = fun n => if n ≤ N then ids n else 0 := ⟨_, rfl⟩
  have i' : ∀ n, n ≤ N → ids' n = ids n := fun n hn => by rw [hi]; exact ite_eq_left hn
  -- the exact network with these tokens
  obtain ⟨ids1, X, S, Net1, old, new⟩ := run_on (rowCol txt) (fun n _ => ids' n) le_rfl (N := 2) (ids := ids') (x := fun _ _ _ => 0) (S := S0) ⟨fun _ _ => Or.inl fun _ _ => rfl, fun n h1 h2 => absurd h2 (by omega)⟩
  have eid : ∀ n, ids1 n = ids' n := by
    intro n
    by_cases h : n ≤ 2
    · exact (old n h).1
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact new m (by omega)
  have Net' : Net (fun n => rowCol txt (ids' n)) X S := by
    have : (fun n => rowCol txt (ids1 n)) = fun n => rowCol txt (ids' n) := funext fun n => by rw [eid]
    rwa [this] at Net1
  have xo : ∀ n, n < 3 → Silent X n := fun n h l s => by rw [(old n (by omega)).2.1]
  have so : ∀ l j w, S l j w 2 = S0 l j w 2 := (old 2 le_rfl).2.2
  have W' : Waits E s0 c0 S 2 := B0.waits.congr so
  have on' : c0.on = true → ∀ i, S 3 0 0 2 0 i = 0 := fun h i => by rw [so]; exact B0.empty h i
  have exist : ∀ n, (n < 3 → ¬Silent X n) → ids' n < 478644 := by
    intro n hs
    by_cases hN : n ≤ N
    · rw [i' n hN]
      by_cases h : n < 3
      · exact absurd (xo n h) (hs h)
      · by_cases e : n = 3
        · subst e; omega
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          exact (next m (by omega) (by omega)).exists_
    · rw [hi]; show (if n ≤ N then ids n else 0) < _; rw [ite_eq_right hN]; norm_num
  have first' : ids' 3 < 248320 := by rw [i' 3 h3]; exact first
  have q3 : ids' 3 ≠ qClose := by rw [i' 3 h3]; exact open3
  -- one position
  have one : ∀ p, 3 ≤ p → p ≤ N → Chats txt p ids' X S → (∀ n, 3 ≤ n → n < p → GoodL x c F X S n) → GoodL x c F X S p := by
    intro p h3 hp Rp good
    have St := Rp.standing (code.mono hp i') W' on' first' (calls.mono hp i') h3
    refine H1 p ids' X S Rp xo p h3 St (fun h => Rp.first_three (code.mono hp i') W' on' first' (calls.mono hp i') h3 h q3) x c F (by rw [i' p hp]; exact layers p h3 hp) (fun m hm3 hm l h1 h2 => (good m hm3 hm).rows l h1 h2) fun l h1 h2 j v => ?_
    · by_cases hp3 : p = 3
      · subst hp3
        show KeptP (sigN X 3) l j v (S l j v 2) (F l j v 2)
        rw [so]
        rcases B0.kept l h1 h2 j v with h | ⟨e, hB, on, n1, n2⟩
        · exact Or.inl h
        · refine Or.inr ⟨e, _, hB, Or.inr ⟨le_rfl, ?_⟩⟩
          exact caught_mark Rp W' on (on' on) ((code.mono hp i').at (e := 2) .begin rfl (fun i h => absurd h (by omega)) (by omega)) first' (by rw [i' 3 hp]; exact n1) q3
      · exact ((good (p - 1) (by omega) (by omega)).states l h1 h2 j v).before _
  have claim : ∀ p, 3 ≤ p → p ≤ N → Chats txt p ids' X S ∧ ∀ n, 3 ≤ n → n < p → GoodL x c F X S n := by
    intro p h3
    induction p, h3 using Nat.le_induction with
    | base => exact fun _ => ⟨⟨Net', exist, fun n h1 h2 => absurd h2 (by omega)⟩, fun n h1 h2 => absurd h2 (by omega)⟩
    | succ p h3 ih =>
      intro hp
      obtain ⟨Rp, good⟩ := ih (by omega)
      have g := one p h3 (by omega) Rp good
      refine ⟨⟨Net', exist, fun n h1 h2 => ?_⟩, fun n h1 h2 => ?_⟩
      · by_cases h : n < p
        · exact Rp.next n h1 h
        · obtain rfl : n = p := by omega
          rw [i' n (by omega), i' (n + 1) hp]
          exact (next n h1 (by omega)).congr fun i hi => (g.stream 23 (by norm_num) le_rfl (194 + i) (by omega) (by omega)).symm
      · by_cases h : n < p
        · exact good n h1 h
        · obtain rfl : n = p := by omega
          exact g
  obtain ⟨RN, good⟩ := claim N h3 le_rfl
  refine ⟨ids', X, S, i', RN, W', on', fun n h1 h2 => ?_⟩
  by_cases h : n < N
  · exact good n h1 h
  · obtain rfl : n = N := by omega
    exact one n h1 le_rfl RN good

/-- a piece of a conversation in the machine's arithmetic is a chat with the machine … -/
theorem chat_says {A : Arith} {txt : ℕ → ℕ} (H1 : StepExact A txt) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (layers : ∀ n, 3 ≤ n → n ≤ N → FAt A (rowCol txt (ids n)) x c F n)
    (next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))) (first : ids 3 < 248320) (open3 : ids 3 ≠ qClose) (h3 : 3 ≤ N) {E : M.Env} {s0 : M.State} {c0 : Caught} {S0 : States} (B0 : Begun E s0 c0 S0 F (ids 3))
    (code : CodeCovered txt E s0 c0 N ids) (calls : ShortCalls ids 2 N) :
    ∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q := by
  obtain ⟨ids', X, S, i', RN, W', on', _⟩ := chat_good H1 layers next first open3 h3 B0 code calls
  obtain ⟨w, t, d, len, same, behind⟩ := chats_dialog RN (code.mono le_rfl i') W' on' (by rw [i' 3 h3]; exact first) (calls.mono le_rfl i') (by omega)
  exact ⟨w, t, d, len, fun i hi => by rw [same i hi, i' (i + 3) hi], behind⟩

/-- … and it goes on: at the last position `N` there is a next token, as long as every character that the program prints has a token. -/
theorem chat_goes_on {A : Arith} {txt : ℕ → ℕ} (H1 : StepExact A txt) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (layers : ∀ n, 3 ≤ n → n ≤ N → FAt A (rowCol txt (ids n)) x c F n)
    (next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))) (first : ids 3 < 248320) (open3 : ids 3 ≠ qClose) (h3 : 3 ≤ N) {E : M.Env} {s0 : M.State} {c0 : Caught} {S0 : States} (B0 : Begun E s0 c0 S0 F (ids 3))
    (code : CodeCovered txt E s0 c0 N ids) (calls : ShortCalls ids 2 N)
    (chars : ∀ w s c q, Dialog txt E s0 c0 w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260) : ∃ j, ChatNext (x N 23) (ids N) j := by
  obtain ⟨ids', X, S, i', RN, W', on', good⟩ := chat_good H1 layers next first open3 h3 B0 code calls
  obtain ⟨j, hj⟩ := RN.goes_on (code.mono le_rfl i') W' on' (by rw [i' 3 h3]; exact first) (calls.mono le_rfl i') h3 fun w s c q d len same => chars w s c q d len fun i hi => by rw [same i hi, i' (i + 3) (by omega)]
  rw [i' N le_rfl] at hj
  exact ⟨j, hj.congr fun i hi => (good N h3 le_rfl).stream 23 (by norm_num) le_rfl (194 + i) (by omega) (by omega)⟩

end Chip
