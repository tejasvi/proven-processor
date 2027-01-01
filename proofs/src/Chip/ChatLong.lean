/-
Chip.ChatLong: a whole conversation with rounding, whatever the length of its tool calls is.  The conversation is cut into pieces: a new one begins at the 81st token of a tool call.  There the exact run is begun anew, with an empty row of the
count of caught tokens, while the machine's run goes on; the machine's count is a small number there, and nothing in the eleven layers can tell it from 0.  In each piece the machine's run is the exact run, and the exact runs say the same
chat, one after the other.
-/
import Chip.ChatStep

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### one chat behind another -/

/-- a chat goes on from the turn of the language model -/
theorem Dialog.trans {txt : ℕ → ℕ} {E : M.Env} {s0 s : M.State} {c0 c : Caught} {w : List ℕ} (h : Dialog txt E s0 c0 w (.model s c)) {w' : List ℕ} {t : Turn} (h' : Dialog txt E s c w' t) : Dialog txt E s0 c0 (w ++ w') t := by
  induction h' with
  | begin => rwa [List.append_nil]
  | word _ text other ih => rw [← List.append_assoc]; exact ih.word text other
  | close _ ih => rw [← List.append_assoc]; exact ih.close
  | start _ ih => rw [← List.append_assoc]; exact ih.start
  | step _ hr hn ih => rw [← List.append_assoc]; exact ih.step hr hn
  | print _ hp ih => rw [← List.append_assoc]; exact ih.print hp
  | char _ hq ih => rw [← List.append_assoc]; exact ih.char hq
  | stop _ hr hn ih => rw [← List.append_assoc]; exact ih.stop hr hn
  | line _ ih => rw [← List.append_assoc]; exact ih.line

/-- **Behind a token that opens a tool call, and before the one that closes it, the language model writes**, and every token is counted. -/
theorem Dialog.open_call {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (h : Dialog txt E s0 c0 w t) : ∀ i, w[i]? = some qOpen → (∀ j q, i < j → w[j]? = some q → q ≠ qOpen ∧ q ≠ qClose) →
    ∃ s c, t = .model s c ∧ c.on = true ∧ c.count + i + 1 = w.length := by
  have before : ∀ {w v : List ℕ} {i : ℕ}, (∀ j q, i < j → (w ++ v)[j]? = some q → q ≠ qOpen ∧ q ≠ qClose) → ∀ j q, i < j → w[j]? = some q → q ≠ qOpen ∧ q ≠ qClose := fun {w v i} no j q h1 h2 =>
    no j q h1 (by rw [List.getElem?_append_left (by by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2)]; exact h2)
  have snoc : ∀ {w : List ℕ} {q i : ℕ}, (w ++ [q])[i]? = some qOpen → i < w.length ∧ w[i]? = some qOpen ∨ i = w.length ∧ q = qOpen := by
    intro w q i hi
    by_cases h : i < w.length
    · left; rw [List.getElem?_append_left h] at hi; exact ⟨h, hi⟩
    · right
      rw [List.getElem?_append_right (by omega)] at hi
      have e : i - w.length = 0 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at hi; simp at hi
      rw [e] at hi
      exact ⟨by omega, by simpa using hi⟩
  have toks : ∀ {w : List ℕ} {r : List Tok} {i : ℕ}, (w ++ r.map idOf)[i]? = some qOpen → w[i]? = some qOpen := by
    intro w r i hi
    by_cases h : i < w.length
    · rwa [List.getElem?_append_left h] at hi
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hi
      cases h3 : r[i - w.length]? with
      | none => rw [h3] at hi; simp at hi
      | some t => rw [h3] at hi; simp only [Option.map_some, Option.some.injEq] at hi; unfold idOf qOpen at hi; omega
  have big : ∀ t : Tok, idOf t ≠ qOpen := fun t => by unfold idOf qOpen; omega
  induction h with
  | begin => intro i hi; simp at hi
  | @word w s c q _ text other ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s', c', e, on, len⟩ := ih i hi (before no)
      cases e
      have l := no w.length q lt (by simp)
      refine ⟨s, _, rfl, ?_, ?_⟩ <;> unfold Caught.add <;> rw [ite_eq_right l.1, ite_eq_right l.2, ite_eq_left on]
      show c.count + 1 + i + 1 = _; rw [List.length_append, List.length_singleton]; omega
    · refine ⟨s, _, rfl, ?_, ?_⟩ <;> unfold Caught.add <;> rw [ite_eq_left rfl]
      show 0 + w.length + 1 = _; rw [List.length_append, List.length_singleton]; omega
  | @close w s c _ ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨_, h⟩
    · exact absurd rfl (no w.length qClose lt (by simp)).2
    · exact absurd h (by decide)
  | start _ ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨_, h⟩
    · obtain ⟨_, _, e, _⟩ := ih i hi (before no); simp at e
    · exact absurd h (big _)
  | step _ _ _ ih => intro i hi no; obtain ⟨_, _, e, _⟩ := ih i (toks hi) (before no); simp at e
  | print _ _ ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨_, h⟩
    · obtain ⟨_, _, e, _⟩ := ih i hi (before no); simp at e
    · exact absurd h (big _)
  | char _ hq ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨_, h⟩
    · obtain ⟨_, _, e, _⟩ := ih i hi (before no); simp at e
    · exact absurd h (echo_charTok hq).2.2.1
  | stop _ _ _ ih => intro i hi no; obtain ⟨_, _, e, _⟩ := ih i (toks hi) (before no); simp at e
  | line _ ih =>
    intro i hi no
    rcases snoc hi with ⟨lt, hi⟩ | ⟨_, h⟩
    · obtain ⟨_, _, e, _⟩ := ih i hi (before no); simp at e
    · exact absurd h (echo_charTok (p := 10) (by norm_num)).2.2.1

/-! ### the states where a new piece begins -/

/-- loaded states with an empty row of the count -/
theorem Loaded.recap {E : M.Env} {s : M.State} {S S' : States} (h : ∀ l j w, ¬(l = 3 ∧ j = 0 ∧ w = 0) → S' l j w 2 = S l j w 2) (z : ∀ i, S' 3 0 0 2 0 i = 0) (L : Loaded E s S) : Loaded E s S' where
  arm := by rw [h 1 5 0 (by norm_num)]; exact L.arm
  cap := Or.inl z
  dig j hj x hx r hr := by rw [h 11 j x (by norm_num)]; exact L.dig j hj x hx r hr
  text x hx r h1 h2 := by rw [h 19 0 x (by norm_num)]; exact L.text x hx r h1 h2
  text0 := L.text0
  pc := by rw [h 1 0 0 (by norm_num)]; exact L.pc
  cnt0 := by rw [h 1 1 0 (by norm_num)]; exact L.cnt0
  cnt1 := by rw [h 1 1 0 (by norm_num)]; exact L.cnt1
  rom k hk x hx r hr c := by rw [h 5 k x (by norm_num), h 7 (k - 16) x (by norm_num)]; exact L.rom k hk x hx r hr c
  reg p hp := by rw [h 9 p 0 (by norm_num)]; exact L.reg p hp
  quo := by
    obtain ⟨g, a, b⟩ := L.quo
    exact ⟨g, a, fun d hd c => by rw [h 9 _ _ (by norm_num)]; exact b d hd c⟩
  drom k hk x hx r hr c := by rw [h 17 k x (by norm_num)]; exact L.drom k hk x hx r hr c
  ram1 k hk x hx r hr := by rw [h 13 k x (by norm_num)]; exact L.ram1 k hk x hx r hr
  ram2 k hk x hx r hr := by rw [h 15 k x (by norm_num)]; exact L.ram2 k hk x hx r hr
  clean l j x hb := by rw [h l j x (by rintro ⟨rfl, _, _⟩; unfold BitTable at hb; omega)]; exact L.clean l j x hb

/-- the states seen from a later position, with an empty row of the count -/
def emptyS (d : ℕ) (S : States) : States := fun l j w m => if l = 3 ∧ j = 0 ∧ w = 0 then fun r i => if r = 0 then 0 else S 3 0 0 (m + d) r i else S l j w (m + d)

theorem emptyS_other (d : ℕ) (S : States) {l j w : ℕ} (h : ¬(l = 3 ∧ j = 0 ∧ w = 0)) (m : ℕ) : emptyS d S l j w m = S l j w (m + d) := by unfold emptyS; exact ite_eq_right h

theorem live300 : Live 3 0 0 := by
  obtain ⟨rs, hrs⟩ : ∃ rs, hd 3 = [rs] := List.length_eq_one_iff.mp hd3_len
  obtain ⟨r, b, k10, _⟩ := out3B_sound (List.all_eq_true.mp hd3_out rs (by rw [hrs]; simp))
  exact ⟨by norm_num, rs, by rw [hrs]; rfl, by rw [show 10 + 0 = 10 from rfl, k10]; simp⟩

/-- **A new piece of the conversation can begin behind the 80th token of a tool call.** -/
theorem Waits.again {E : M.Env} {s : M.State} {c : Caught} {S F : States} {d : ℕ} (W : Waits E s c S (2 + d)) (on : c.on = true) (h80 : c.count = 80) (K : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, KeptL l j w (S l j w (2 + d)) (F l j w (2 + d))) {q : ℕ}
    (n1 : q ≠ qOpen) (n2 : q ≠ qClose) : Begun E s c (emptyS d S) (fun l j w m => F l j w (m + d)) q := by
  have z : ∀ i, emptyS d S 3 0 0 2 0 i = 0 := fun i => by unfold emptyS; simp
  have o : ∀ {l j w : ℕ}, ¬(l = 3 ∧ j = 0 ∧ w = 0) → emptyS d S l j w 2 = S l j w (2 + d) := fun h => emptyS_other d S h 2
  refine ⟨⟨?_, ⟨?_, fun _ => Or.inr ⟨h80.ge, z⟩, W.caught.small, W.caught.edge⟩, W.anchor, W.count, ?_, ?_⟩, fun _ => z, fun l h1 h2 j w => ?_⟩
  · exact W.loaded.recap (fun l j w h => by rw [shiftS_two, shiftS_two]; exact o h) fun i => by rw [shiftS_two]; exact z i
  · rw [o (l := 1) (by norm_num)]; exact W.caught.flag
  · rw [o (l := 1) (by norm_num)]; exact W.off
  · obtain ⟨far, Z⟩ := W.still
    exact ⟨far, fun j hj i => by rw [o (l := 1) (by norm_num)]; exact Z j hj i⟩
  · by_cases h : l = 3 ∧ j = 0 ∧ w = 0
    · refine Or.inr ⟨h, ?_, on, n1, n2⟩
      obtain ⟨rfl, rfl, rfl⟩ := h
      have row1 : ∀ i, emptyS d S 3 0 0 2 1 i = S 3 0 0 (2 + d) 1 i := fun i => by unfold emptyS; simp
      have cnt := W.caught.count on
      rw [h80] at cnt
      rcases K 3 h1 h2 0 0 with k | ⟨_, k⟩
      · have k := k live300
        rw [ite_eq_left (show cntHead 3 0 = true from rfl)] at k
        rcases cnt with cnt | ⟨_, zero⟩
        · exact k.emptied cnt z row1
        · rcases k.row0 with ⟨_, t0⟩ | ⟨m, _, cm, _⟩
          · exact ⟨z, fun c hc _ => t0 c hc, by rw [show F 3 0 0 (2 + d) 0 2 = 0 from t0 2 (by norm_num)]; norm_num, by simp only [row1]; exact k.row1⟩
          · have := cm 2; rw [zero 2, ite_eq_left rfl] at this; exact absurd this.symm (by positivity)
      · have k := k.mono (β' := 2049 / 2 ^ 84) (by norm_num)
        exact ⟨z, k.rest, k.tiny, by simp only [row1]; exact k.row1⟩
    · left; rw [o h]
      exact (K l h1 h2 j w).resolve_right fun h' => h h'.1

/-! ### the machine's run seen from a later position -/

theorem FAt.shift {A : Arith} {row : Col} {x : ℕ → ℕ → Col} {c : Cache} {T : States} {n d : ℕ} (hn : 3 ≤ n) (h : FAt A row x c T (n + d)) : FAt A row (fun m => x (m + d)) (fun m => c (m + d)) (fun l j w m => T l j w (m + d)) n where
  emb := h.emb
  ff := h.ff
  att l h1 h2 := by
    have := h.att l h1 h2
    rw [show n + d - 1 = n - 1 + d by omega] at this
    exact this.recent fun k hk => by show c (n - k + d) l = c (n + d - k) l; rw [show n - k + d = n + d - k by omega]

/-! ### the whole conversation -/

/-- **A whole conversation in the machine's arithmetic**, whatever the length of its tool calls is: its tokens are a chat with the machine; and it goes on, as long as every character that the program prints has a token. -/
theorem chat_pieces {A : Arith} {txt : ℕ → ℕ} (H1 : StepExact A txt) {E : M.Env} (N : ℕ) : ∀ {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} {s0 : M.State} {c0 : Caught} {S0 : States},
    (∀ n, 3 ≤ n → n ≤ N → FAt A (rowCol txt (ids n)) x c F n) → (∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))) → ids 3 < 248320 → ids 3 ≠ qClose → 3 ≤ N → Begun E s0 c0 S0 F (ids 3) → CodeCovered txt E s0 c0 N ids →
    (∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q) ∧
      ((∀ w s c q, Dialog txt E s0 c0 w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260) → ∃ j, ChatNext (x N 23) (ids N) j) := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro ids x c F s0 c0 S0 layers next first open3 h3 B0 code
    by_cases calls : ShortCalls ids 2 N
    · exact ⟨chat_says H1 layers next first open3 h3 B0 code calls, chat_goes_on H1 layers next first open3 h3 B0 code calls⟩
    -- the first token that is the 81st of a call
    classical
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.find (p := fun m => ¬ShortCalls ids 2 m) ⟨N, calls⟩ := ⟨_, rfl⟩
    have m1 : ¬ShortCalls ids 2 m := by rw [hm]; exact Nat.find_spec (p := fun m => ¬ShortCalls ids 2 m) ⟨N, calls⟩
    have m2 : m ≤ N := by rw [hm]; exact Nat.find_min' _ calls
    have m3 : ∀ k, k < m → ShortCalls ids 2 k := fun k hk => by
      by_contra hc; rw [hm] at hk; exact Nat.find_min (p := fun m => ¬ShortCalls ids 2 m) ⟨N, calls⟩ hk hc
    obtain ⟨a, a2, am, aq, ano, rfl⟩ : ∃ a, 2 < a ∧ a < m ∧ ids a = qOpen ∧ (∀ i, a < i → i ≤ m → ids i ≠ qOpen ∧ ids i ≠ qClose) ∧ m = a + 81 := by
      unfold ShortCalls at m1
      simp only [not_forall] at m1
      obtain ⟨a, n, h1, h2, h3, h4, h5, h6⟩ := m1
      have e1 : n = m := by
        by_contra hc
        have := m3 n (by omega) a n h1 h2 le_rfl h4 h5; omega
      subst e1
      refine ⟨a, h1, h2, h4, h5, ?_⟩
      by_contra hc
      have := m3 (n - 1) (by omega) a (n - 1) h1 (by omega) le_rfl h4 fun i h7 h8 => h5 i h7 (by omega); omega
    -- the piece before it
    have calls1 := m3 (a + 80) (by omega)
    have hN1 : a + 80 ≤ N := by omega
    obtain ⟨ids', X, S, i', RN, W', on', good⟩ := chat_good H1 (fun n h1 h2 => layers n h1 (by omega)) (fun n h1 h2 => next n h1 (by omega)) first open3 (by omega : 3 ≤ a + 80) B0 (code.mono hN1 fun _ _ => rfl) calls1
    have code' : CodeCovered txt E s0 c0 (a + 80) ids' := (code.mono hN1 fun _ _ => rfl).mono le_rfl i'
    obtain ⟨e, w1, t1, he2, he, D, hlast⟩ := RN.last code' W' on' (by rw [i' 3 (by omega)]; exact first) (calls1.mono le_rfl i') (by omega)
    obtain ⟨dlg, len, same, hold, _, spoken⟩ := D
    -- the call is open behind it
    have at' : a ≤ e → ∃ s c, t1 = .model s c ∧ c.on = true ∧ c.count + (a - 3) + 1 = w1.length := fun hae => by
      refine dlg.open_call (a - 3) (by rw [same (a - 3) (by omega), show a - 3 + 3 = a by omega, i' a (by omega), aq]) fun j q h1 h2 => ?_
      have hj : j < w1.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
      rw [same j (by omega), Option.some.injEq, i' _ (by omega)] at h2
      rw [← h2]; exact ano _ (by omega) (by omega)
    have eN : e = a + 80 := by
      rcases hlast with h | ⟨s, c, r, rfl, hr, far⟩
      · exact h
      exfalso
      by_cases hae : a ≤ e
      · obtain ⟨_, _, h, _⟩ := at' hae; simp at h
      · -- the token that opens the call would be one of the machine's
        have hop := code'.at dlg len same he
        obtain ⟨p, s1, l, p2, Rd, _, _, Sd, rfl⟩ := hold
        have recs := record_tokens RN p2 Rd Sd hop hr (m := a) (by omega) (by omega) (by omega)
        have lt : a - (p + 1 + l.length + 1) < r.toks.length := by omega
        have := recs (a - (p + 1 + l.length + 1)) _ (List.getElem?_eq_getElem lt) (by omega)
        rw [show p + 1 + l.length + 1 + (a - (p + 1 + l.length + 1)) = a by omega, i' a (by omega), aq] at this
        unfold idOf qOpen at this; omega
    subst eN
    obtain ⟨s, c1, rfl, on, cnt⟩ := at' (by omega)
    have h80 : c1.count = 80 := by omega
    obtain ⟨W1, _, _⟩ := hold
    obtain ⟨_, silent⟩ := spoken (by omega)
    have gN := good (a + 80) (by omega) le_rfl
    -- the 81st token is one of the text, and no tag
    have q81 : ids (a + 81) < 248320 := by
      have h := (next (a + 80) (by omega) (by omega)).congr (z := X (a + 80) 23) fun i hi => (gN.stream 23 (by norm_num) le_rfl (194 + i) (by omega) (by omega)).symm
      exact (h.silent fun i hi => by rw [net_codes RN.net RN.exist (by omega) i hi, silent i hi]; norm_num).2
    obtain ⟨t1, t2⟩ := ano (a + 81) (by omega) le_rfl
    -- the piece from there on
    have dN : a + 80 = 2 + (a + 78) := by omega
    have B1 : Begun E s c1 (emptyS (a + 78) S) (fun l j w m => F l j w (m + (a + 78))) (ids (a + 81)) := by
      rw [dN] at W1 gN
      exact W1.again on h80 gN.states t1 t2
    have e3 : 3 + (a + 78) = a + 81 := by omega
    have code2 : CodeCovered txt E s c1 (N - (a + 78)) (fun n => ids (n + (a + 78))) := by
      intro w t d hw hs
      have := code (w1 ++ w) t (dlg.trans d) (by rw [List.length_append]; omega) fun i hi => ?_
      · exact this
      · rw [List.length_append] at hi
        by_cases h : i < w1.length
        · rw [List.getElem?_append_left h, same i (by omega), i' _ (by omega)]
        · rw [List.getElem?_append_right (by omega), hs _ (by omega)]
          show some (ids (i - w1.length + 3 + (a + 78))) = _
          congr 2; omega
    obtain ⟨⟨w, t, d, l2, s2, b2⟩, go⟩ := IH (N - (a + 78)) (by omega) (ids := fun n => ids (n + (a + 78))) (x := fun n => x (n + (a + 78))) (c := fun n => c (n + (a + 78))) (F := fun l j w m => F l j w (m + (a + 78)))
      (fun n h1 h2 => (layers (n + (a + 78)) (by omega) (by omega)).shift h1) (fun n h1 h2 => by have := next (n + (a + 78)) (by omega) (by omega); rwa [show n + (a + 78) + 1 = n + 1 + (a + 78) by omega] at this)
      (by rw [e3]; exact q81) (by rw [e3]; exact t2) (by omega) (by rw [e3]; exact B1) code2
    refine ⟨⟨w1 ++ w, t, dlg.trans d, by rw [List.length_append]; omega, fun i hi => ?_, fun i q h1 h2 => ?_⟩, fun chars => ?_⟩
    · by_cases h : i < w1.length
      · rw [List.getElem?_append_left h, same i (by omega), i' _ (by omega)]
      · rw [List.getElem?_append_right (by omega), s2 _ (by omega)]
        show some (ids (i - w1.length + 3 + (a + 78))) = _
        congr 2; omega
    · rw [List.getElem?_append_right (by omega)] at h2
      exact b2 _ q (by omega) h2
    · obtain ⟨j, hj⟩ := go fun w s' c' q d hw hs => chars (w1 ++ w) s' c' q (dlg.trans d) (by rw [List.length_append]; omega) fun i hi => by
        rw [List.length_append] at hi
        by_cases h : i < w1.length
        · rw [List.getElem?_append_left h, same i (by omega), i' _ (by omega)]
        · rw [List.getElem?_append_right (by omega), hs _ (by omega)]
          show some (ids (i - w1.length + 3 + (a + 78))) = _
          congr 2; omega
      refine ⟨j, ?_⟩
      have e : N - (a + 78) + (a + 78) = N := by omega
      simp only [e] at hj; exact hj

end Chip
