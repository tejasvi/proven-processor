/-
ChatExist: runs of the chat program exist.  For every library and every vocabulary, whatever the language model wants to say, and from every start whose states are finite 32-bit numbers, there is an endless run of the eleven layers in which
every next token is the one that the chat program takes, as long as the code columns name a token that exists.
-/
import Chip.LibSeq
import Chip.ChatRun

namespace Chip

/-- the code columns are all 0: the language model chooses -/
def Quiet (y : Col) : Prop := ∀ i, i < 21 → y (194 + i) = 0

theorem ChatNext.of_quiet {y : Col} (h : Quiet y) {i j : ℕ} (hi : i < 248320) (hj : j < 248320) : ChatNext y i j := by
  have e : readCode y = none := by unfold readCode; exact ite_eq_left h
  unfold ChatNext; rw [e]; exact ⟨hi, hj⟩

/-- **The chat program can always go on, as long as it meets no error.**  `say n`: the token that the language model would write at position `n`; `own`: the numbers of the vocabulary in the original columns.  Whatever stands before position 3 (tokens `ids0`, streams `x0`, remembered numbers `c0`), from
states `T0` of finite 32-bit numbers, for every library there is an endless sequence of positions that begins with the first word of the language model.  Each goes through the eleven layers; where the chat program has a next token, this is
the next one, and it is the word of the language model where the code columns are 0. -/
theorem chatSeq_exists (L : Lib) (txt say : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (hsay : ∀ n, say n < 248320) (ids0 : ℕ → ℕ) (x0 : ℕ → ℕ → Col) (c0 : Cache) (T0 : States)
    (hT : ∀ n, n < 3 → ∀ l j w r c, r < 128 → c < 128 → Finite32 (T0 l j w n r c)) :
    ∃ (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States), WithVocabulary L txt own ids x c T ∧
      (∀ n, 3 ≤ n → (∃ j, ChatNext (x n 23) (ids n) j) → ChatNext (x n 23) (ids n) (ids (n + 1)) ∧ (Quiet (x n 23) → ids (n + 1) = say (n + 1))) ∧ ids 3 = say 3 ∧
      ∀ n, n < 3 → ids n = ids0 n ∧ x n = x0 n ∧ c n = c0 n ∧ ∀ l j w, T l j w n = T0 l j w n := by
  -- the relation between a position and the three before it
  let R : ℕ → Place → Place → Place → Place → Prop := fun n p q r t => StateBits r.T →
    (StateBits t.T ∧ LibHere L (rowCol txt t.id) (fun _ => own t.id) t.X (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) t.C r.T t.T) ∧
      if n = 3 then t.id = say 3 else (∃ j, ChatNext (r.X 23) r.id j) → ChatNext (r.X 23) r.id t.id ∧ (Quiet (r.X 23) → t.id = say n)
  have hR : ∀ n p q r, ∃ t, R n p q r t := by
    intro n p q r
    by_cases hb : StateBits r.T
    · obtain ⟨i, hi⟩ : ∃ i, if n = 3 then i = say 3 else (∃ j, ChatNext (r.X 23) r.id j) → ChatNext (r.X 23) r.id i ∧ (Quiet (r.X 23) → i = say n) := by
        by_cases h : n = 3
        · exact ⟨say 3, by rw [ite_eq_left h]⟩
        · by_cases e : ∃ j, ChatNext (r.X 23) r.id j
          · obtain ⟨j, hj⟩ := e
            by_cases s : Quiet (r.X 23)
            · exact ⟨say n, by rw [ite_eq_right h]; exact fun _ => ⟨.of_quiet s (ChatNext.silent s hj).1 (hsay n), fun _ => rfl⟩⟩
            · exact ⟨j, by rw [ite_eq_right h]; exact fun _ => ⟨hj, fun q => absurd q s⟩⟩
          · exact ⟨0, by rw [ite_eq_right h]; exact fun h => absurd h e⟩
      obtain ⟨X, C, T', h⟩ := libHere_exists L (rowCol txt i) (fun _ => own i) (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) r.T hb
      exact ⟨⟨i, X, C, T'⟩, fun _ => ⟨h, hi⟩⟩
    · exact ⟨p, fun h => absurd h hb⟩
  let P0 : ℕ → Place := fun n => ⟨ids0 n, x0 n, c0 n, fun l j w => T0 l j w n⟩
  obtain ⟨f, f0, f1, f2, hf⟩ := exists_seq R hR (P0 0) (P0 1) (P0 2)
  have bits : ∀ n, StateBits (f (n + 2)).T := by
    intro n
    induction n with
    | zero => rw [f2]; exact fun l j w r c => hT 2 (by norm_num) l j w r c
    | succ n ih => exact (hf n ih).1.1
  refine ⟨fun n => (f n).id, fun n => (f n).X, fun n => (f n).C, fun l j w n => (f n).T l j w, fun n hn => ?_, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨⟨_, h⟩, _⟩ := hf m (bits m)
    refine ⟨h.emb, fun l h1 _ h2 => h.ff l h1 h2, fun l _ h2 => ?_⟩
    refine h.att l h2 (fun k => (f (m + 3 - k)).C l) ⟨rfl, fun k k1 k2 => ?_⟩
    interval_cases k <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := (hf (m + 1) (bits (m + 1))).2
    rw [ite_eq_right (by omega)] at h
    exact h
  · have h := (hf 0 (bits 0)).2
    rwa [ite_eq_left (by omega)] at h
  · have e : f n = P0 n := by interval_cases n <;> assumption
    show (f n).id = ids0 n ∧ (f n).X = x0 n ∧ (f n).C = c0 n ∧ ∀ l j w, (f n).T l j w = T0 l j w n
    rw [e]; exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-- **From "it can go on" to a run of any length.**  If at the end of every run from this sequence the chat program has a next token, then the sequence is a run as far as any position. -/
theorem chat_runs_on {L : Lib} {txt : ℕ → ℕ} {own : ℕ → ℕ → ℚ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {T : States} (first : ids 3 < 248320) (V : WithVocabulary L txt own ids x c T) (small : ∀ i k, |own i k| ≤ 2 ^ 16)
    (next : ∀ n, 3 ≤ n → (∃ j, ChatNext (x n 23) (ids n) j) → ChatNext (x n 23) (ids n) (ids (n + 1))) (on : ∀ N, 3 ≤ N → ChatRuns L txt N ids x c T → ∃ j, ChatNext (x N 23) (ids N) j) : ∀ N, ChatRuns L txt N ids x c T := by
  intro N
  induction N with
  | zero => exact ⟨first, fun n h _ => V.layers small n h, fun n _ h => absurd h (by omega)⟩
  | succ N ih =>
    refine ⟨first, fun n h _ => V.layers small n h, fun n h1 h2 => ?_⟩
    by_cases h : n < N
    · exact ih.next n h1 h
    · obtain rfl : n = N := by omega
      exact next n h1 (on n h1 ih)

end Chip

#print axioms Chip.chatSeq_exists
#print axioms Chip.chat_runs_on
