/-
ChatOnce: one tool call, from its first token to the last character of the answer.  For every library and every call that the language model may write there is a run of the chat program in which the user reads the call and the whole reply of
the program that adds; and it meets all conditions of the closing theorems.
-/
import ChatSum

namespace Chip

open M (Word Tok)
open Link (OState)

/-- where the language model is next because no tool call was closed yet, the code columns are 0 -/
theorem ChatRuns.quiet {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (R : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught}
    (start : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) (code : CodeCovered txt E s0 c0 N ids) (calls : ShortCalls ids 2 N) (none : ∀ n, 3 ≤ n → n ≤ N → ids n ≠ qClose) : Quiet (x N 23) := by
  obtain ⟨S0, B0⟩ := start.begun shut (ids 3)
  obtain ⟨ids', X, S, i', RN, W', on', good⟩ := chat_good (step_exact L.arith txt) R.rule R.next R.first open3 h3 B0 code calls
  obtain ⟨e, w, t, he2, he, D, h⟩ := RN.last (code.mono le_rfl i') W' on' (by rw [i' 3 h3]; exact R.first) (calls.mono le_rfl i') (by omega)
  -- without a closed call the language model is next
  have model : ∀ {w : List ℕ} {t : Turn}, Dialog txt E s0 c0 w t → qClose ∉ w → ∃ s c, t = .model s c := by
    intro w t D
    induction D with
    | begin => exact fun _ => ⟨_, _, rfl⟩
    | word _ _ _ _ => exact fun _ => ⟨_, _, rfl⟩
    | close _ _ => intro h; exact absurd (by simp) h
    | start _ ih => intro h; obtain ⟨_, _, e⟩ := ih fun k => h (List.mem_append_left _ k); simp at e
    | step _ _ _ ih => intro h; obtain ⟨_, _, e⟩ := ih fun k => h (List.mem_append_left _ k); simp at e
    | print _ _ ih => intro h; obtain ⟨_, _, e⟩ := ih fun k => h (List.mem_append_left _ k); simp at e
    | char _ _ ih => intro h; obtain ⟨_, _, e⟩ := ih fun k => h (List.mem_append_left _ k); simp at e
    | stop _ _ _ ih => intro h; obtain ⟨_, _, e⟩ := ih fun k => h (List.mem_append_left _ k); simp at e
    | line _ _ => exact fun _ => ⟨_, _, rfl⟩
  have nc : qClose ∉ w := fun hq => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have l := D.len
    have := D.same i (by omega)
    rw [hi] at this; simp only [Option.some.injEq] at this
    exact none (i + 3) (by omega) (by omega) (by rw [← i' (i + 3) (by omega), ← this])
  obtain ⟨s, c1, rfl⟩ := model D.dialog nc
  rcases h with rfl | ⟨_, _, _, h, _⟩
  · intro i hi
    have a := (D.spoken h3).2 i hi
    have b := net_codes RN.net RN.exist h3 i hi
    rw [a, zero_div] at b
    rw [(good e h3 le_rfl).stream 23 (by norm_num) le_rfl (194 + i) (by omega) (by omega), b]
  · simp at h

/-- the next token is named by the code columns: a token of the machine or a character; or they are 0 -/
theorem ChatNext.named {y : Col} {i j : ℕ} (h : ChatNext y i j) : Quiet y ∨ (j ≠ qOpen ∧ j ≠ qClose) := by
  by_cases q : ∀ i, i < 21 → y (194 + i) = 0
  · exact Or.inl q
  right
  unfold ChatNext readCode at h
  rw [ite_eq_right q] at h
  simp only at h
  unfold codeTok at h
  split_ifs at h with h1 h2 h3 h4 h5
  · simp only [Option.some.injEq] at h; unfold qOpen qClose; omega
  · simp only [Option.some.injEq] at h; unfold qOpen qClose; omega
  · simp only [Option.some.injEq] at h; rw [← h]; exact (echo_charTok h5).2.2

/-! ### one call -/

/-- what the language model says: a call with the tokens `qs`, and then only new lines -/
def sayOnce (qs : List ℕ) (n : ℕ) : ℕ := if n = 3 then qOpen else if n < 4 + qs.length then qs.getD (n - 4) 0 else if n = 4 + qs.length then qClose else charTok 10

theorem sayOnce_facts {qs : List ℕ} (words : ∀ q ∈ qs, q < 248320 ∧ q ≠ qOpen ∧ q ≠ qClose) (n : ℕ) :
    sayOnce qs n < 248320 ∧ (n ≠ 3 → sayOnce qs n ≠ qOpen) ∧ (n ≠ 4 + qs.length → sayOnce qs n ≠ qClose) := by
  have ten := (echo_charTok (p := 10) (by norm_num)).2
  unfold sayOnce
  split_ifs with h1 h2 h3
  · exact ⟨by decide, fun h => absurd h1 h, fun _ => by decide⟩
  · have m : qs.getD (n - 4) 0 = 0 ∨ qs.getD (n - 4) 0 ∈ qs := by
      by_cases lt : n - 4 < qs.length
      · right; rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
      · left; exact List.getD_eq_default _ _ (by omega)
    rcases m with m | m
    · rw [m]; exact ⟨by norm_num, fun _ => by decide, fun _ => by decide⟩
    · obtain ⟨a, b, c⟩ := words _ m; exact ⟨a, fun _ => b, fun _ => c⟩
  · exact ⟨by decide, fun _ => by decide, fun h => absurd h3 h⟩
  · exact ⟨ten.1, fun _ => ten.2.1, fun _ => ten.2.2⟩

/-- a count that grows by at most one at each step takes every value on its way -/
theorem takes_value (f : ℕ → ℕ) (step : ∀ n, f (n + 1) ≤ f n + 1) (v : ℕ) (h0 : f 0 ≤ v) : ∀ m, v ≤ f m → ∃ n, n ≤ m ∧ f n = v := by
  intro m
  induction m with
  | zero => intro h; exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    intro h
    by_cases k : v ≤ f m
    · obtain ⟨n, a, b⟩ := ih k; exact ⟨n, by omega, b⟩
    · exact ⟨m + 1, le_rfl, by have := step m; omega⟩

/-- **One tool call, from its first token to the last character of the answer.**  For every library, every vocabulary (`own`: its numbers in the original columns) and every tokens `qs` of a call, at most 80, there is a run of the chat program
in which the user reads the call and behind it the whole reply of the program that adds.  All conditions of `chat_serves_faultless` and of `sum_serves` hold for it. -/
theorem sum_once (L : Lib) (txt : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (qs : List ℕ) (words : ∀ q ∈ qs, q < 248320 ∧ q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) :
    ∃ (o0 : OState) (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States) (N : ℕ), ChatRuns L txt N ids x c F ∧ WithVocabulary L txt own ids x c F ∧ ids 3 ≠ qClose ∧ ChatStarts E s0 Caught.nothing F ∧ 3 ≤ N ∧
      (Shows E s0 o0 ∧ pcOf o0 = codeAddr 2 ∧ HoldsCode Adder.program o0 ∧ PlainCode o0 ∧ LastEmpty o0) ∧ (∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n)) ∧
      visible ids N = [qOpen] ++ qs ++ [qClose] ++ replyTo (qs.flatMap (tokenChars txt)) := by
  have w : Adder.Waiting (startState Adder.program 2) := ⟨_, _, rfl, fun i hi => startState_load Adder.program 2 (by omega)⟩
  have facts := sayOnce_facts words
  obtain ⟨o0, E, s0, ids, x, c, F, ⟨sh, pc, code, pl, la⟩, St, first, V, K⟩ := sum_answers.exists sum_plain (by rw [sum_length]; norm_num) (by norm_num) w L txt (sayOnce qs) own small (fun n => (facts n).1) ((facts 3).2.2 (by omega))
  have open3 : ids 3 ≠ qClose := by rw [first]; exact (facts 3).2.2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = qs.length := ⟨_, rfl⟩
  rw [← hk] at short
  have last : sayOnce qs (4 + k) = qClose := by unfold sayOnce; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by rw [hk])]
  -- up to the closing token the language model says what it wants to say
  have call : ∀ n, 3 ≤ n → n ≤ 4 + k → ∀ m, 3 ≤ m → m ≤ n → ids m = sayOnce qs m := by
    intro n h3
    induction n, h3 using Nat.le_induction with
    | base =>
      intro _ m h1 h2
      obtain rfl : m = 3 := by omega
      exact first
    | succ n h3 ih =>
      intro hn m h1 h2
      have old := ih (by omega)
      by_cases e : m ≤ n
      · exact old m h1 e
      obtain rfl : m = n + 1 := by omega
      have sc : ShortCalls ids 2 n := fun a b h1 h2 h3' h4 _ => by
        by_contra far
        by_cases a3 : a = 3
        · omega
        · rw [old a (by omega) (by omega)] at h4; exact (facts a).2.1 a3 h4
      have q := (K n h3).1.quiet open3 St rfl h3 (.of_words fun i hi => Or.inr (pl.stored sh i hi)) sc fun m a b => by
        rw [old m a b]; exact (facts m).2.2 (by omega)
      exact (K (n + 1) (by omega)).2.1 n h3 (by omega) q
  have call := call (4 + k) (by omega) le_rfl
  -- and behind it no token opens or closes a call
  have behind : ∀ N, 4 + k ≤ N → ∀ m, 4 + k < m → m ≤ N → ids m ≠ qOpen ∧ ids m ≠ qClose := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro m h1 h2; omega
    | succ N hN ih =>
      intro m h1 h2
      by_cases e : m ≤ N
      · exact ih m h1 e
      obtain rfl : m = N + 1 := by omega
      obtain ⟨R, wd, _⟩ := K (N + 1) (by omega)
      rcases (R.next N (by omega) (by omega)).named with q | h
      · rw [wd N (by omega) (by omega) q]; exact ⟨(facts _).2.1 (by omega), (facts _).2.2 (by omega)⟩
      · exact h
  -- the tokens
  obtain ⟨tail, ht⟩ : ∃ tail : ℕ → List ℕ, tail = fun m => (List.range m).map fun i => ids (4 + k + 1 + i) := ⟨_, rfl⟩
  have tokens : ∀ m, (List.range (4 + k + m - 2)).map (fun i => ids (i + 3)) = ([qOpen] ++ qs) ++ qClose :: tail m := by
    intro m
    have front : (List.range (k + 2)).map (fun i => ids (i + 3)) = [qOpen] ++ qs ++ [qClose] := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      by_cases h : i < k + 2
      · rw [List.getElem?_range h, Option.map_some, call (i + 3) (by omega) (by omega)]
        unfold sayOnce
        by_cases i0 : i = 0
        · subst i0; rfl
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [ite_eq_right (by omega), show [qOpen] ++ qs ++ [qClose] = qOpen :: (qs ++ [qClose]) by simp, List.getElem?_cons_succ]
        by_cases jk : j < k
        · rw [ite_eq_left (by omega), List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), show j + 1 + 3 - 4 = j by omega, List.getD_eq_getElem _ _ (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_append_right (by omega), show j - qs.length = 0 by omega]; rfl
      · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by simp; omega)]; rfl
    rw [show 4 + k + m - 2 = (k + 2) + m by omega, List.range_add, List.map_append, front, List.map_map, ht]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    congr 4
    funext i
    show ids (k + 2 + i + 3) = ids (4 + k + 1 + i)
    congr 1; omega
  have clean : ∀ m, ∀ q ∈ tail m, q ≠ qClose := fun m q hq => by
    rw [ht] at hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact (behind _ (by omega) (4 + k + 1 + i) (by omega) le_rfl).2
  have isw : ([qOpen] ++ qs).filter isWord = [qOpen] ++ qs := List.filter_eq_self.mpr fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · rw [List.mem_singleton.mp h]; decide
    · exact Nat.blt_eq.mpr (words q h).1
  have vis : ∀ m, visible ids (4 + k + m) = [qOpen] ++ qs ++ [qClose] ++ (tail m).filter isWord := fun m => by
    unfold visible
    rw [tokens, List.filter_append, isw, List.filter_cons_of_pos (by decide)]; simp
  have free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose := fun q hq => (words q hq).2
  -- far enough behind the call the whole reply stands there
  obtain ⟨r, hr⟩ : ∃ r, r = replyTo (qs.flatMap (tokenChars txt)) := ⟨_, rfl⟩
  have more : ∀ m d, tail (m + d) = tail m ++ (List.range d).map fun i => ids (4 + k + 1 + (m + i)) := fun m d => by
    rw [ht]; show List.map _ (List.range (m + d)) = List.map _ (List.range m) ++ _
    rw [List.range_add, List.map_append, List.map_map]; rfl
  obtain ⟨B, hB⟩ : ∃ B, B = 3100 + 126 * (qs.flatMap (tokenChars txt)).length := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = B + r.length + 1 := ⟨_, rfl⟩
  have far : r <+: (tail M).filter isWord := by
    rcases sum_serves (v := []) (K (4 + k + M) (by omega)).1 open3 St rfl (by omega) sh pc code (by rw [vis]; rfl) free (by omega) with h | ⟨h, bound⟩
    · rw [← hr] at h; exact h
    · -- the processor has written at most `B` tokens, and the user reads at most the reply: these are fewer than `M`
      exfalso
      rw [← hr] at h
      rw [tokens, count_tail _ _ (clean M)] at bound
      have all := List.length_eq_countP_add_countP isWord (l := tail M)
      rw [List.countP_eq_length_filter] at all
      have own : (tail M).countP (fun q => decide ¬isWord q = true) = (tail M).countP fun q => !isWord q := List.countP_congr fun q _ => by simp
      have len : (tail M).length = M := by rw [ht]; show (List.map _ (List.range M)).length = M; rw [List.length_map, List.length_range]
      have := h.length_le
      omega
  obtain ⟨m, _, hm⟩ := takes_value (fun m => ((tail m).filter isWord).length) (fun m => by
      have : tail (m + 1) = tail m ++ [ids (4 + k + 1 + m)] := by rw [ht]; show List.map _ (List.range (m + 1)) = _; rw [List.range_succ, List.map_append]; rfl
      show ((tail (m + 1)).filter isWord).length ≤ _
      rw [this, List.filter_append, List.length_append]
      have := List.length_filter_le isWord [ids (4 + k + 1 + m)]
      simp only [List.length_singleton] at this; omega) r.length (by rw [ht]; exact Nat.zero_le _) _ far.length_le
  rename_i le
  have pre : (tail m).filter isWord <+: (tail M).filter isWord := by
    refine List.IsPrefix.filter _ ?_
    obtain ⟨d, rfl⟩ : ∃ d, M = m + d := ⟨M - m, by omega⟩
    rw [more]; exact List.prefix_append _ _
  have eq : (tail m).filter isWord = r := (List.prefix_of_prefix_length_le pre far hm.le).eq_of_length hm
  obtain ⟨R, _, nf, _⟩ := K (4 + k + m) (by omega)
  exact ⟨o0, E, s0, ids, x, c, F, 4 + k + m, R, V, open3, St, by omega, ⟨sh, pc, code, pl, la⟩, nf, by rw [vis, eq, hr]⟩

end Chip

#print axioms Chip.sum_once
