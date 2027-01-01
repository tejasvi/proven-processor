/-
ChatServes: the closing theorems for the chat program that comes with the model, as a library computes it.
-/
import ChatOnly
import ChatExist
import Chip.ChatProgram

namespace Chip

open M (Word Tok)
open Link (OState)

section
variable {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose)
  {E : M.Env} {s0 : M.State} {c0 : Caught} (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true)
  (code : PlainCode o0) (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: visible ids N → Keeps o)
include run open3 loaded shut h3 start inside code keeps

/-- **The chat program that comes with the model serves as the official RISC-V model does**, for one answer of the language model.

*The language model* and the processor in it are the published file as a library computes it, token by token, with the loop of the published chat program around it (`ChatRuns`): every token goes through the eleven layers; where the code
columns behind them name a token, this is the next one; elsewhere the language model writes any token of its text.  At the beginning the processor waits (`ChatStarts`): the states hold a program, memories and registers, and no tool call is
open.  The official state `o0` has the same program, memories and registers (`Shows`), with the program counter in the code memory.

*What is asked:* the first token that the language model writes does not close a tool call.  Of the prompt, and of the length of the calls, nothing is asked.  (Of a call with more than 80 tokens the program sees the first 79 and the last
one, see `OfficialChat`.)  No word of the code memory, executed or not, is one that is
left out (`PlainCode`).  And no run of this chat loads from the empty 2 KB behind the text buffer or comes to the last word of the code memory; this is asked of every instruction that the official model reaches before the next
token of the text, also of those behind position `N`.

*Then* the text that the chat program shows, as far as any position `N`, is the text of a chat with the official RISC-V model (`OfficialChat`): the same words of the language model; at every closed tool call the run of the official model, from
where it last stopped, with the text of the call in the text buffer; every character that it prints; and a new line behind each run.  And every token is accounted for (`KeepsPace`): when
the language model is next, the machine is silent; while a run is going, the machine has written, since the last token of the text, at most 13 tokens for each instruction that the official model has executed since then, and at most 14 more. -/
theorem chat_serves_riscv : ∃ side, OfficialChat txt o0 c0 (visible ids N) side ∧ side.KeepsPace ids N := by
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  exact chat_serves h3 (run.dialog (step_exact L.arith txt) open3 loaded shut h3 (.of_words fun i hi => Or.inr (code.stored start i hi))) (τ := E.text) start b.1 b.2 inside code keeps

/-- **And it can show nothing else.**  Any chat with the official model that starts in the same state has the same text, as far as both go, or it differs first in a word of the language model. -/
theorem chat_serves_only {v : List ℕ} {side : Side} (h : OfficialChat txt o0 c0 v side) :
    visible ids N <+: v ∨ v <+: visible ids N ∨ ∃ v' o c q q', OfficialChat txt o0 c0 v' (.model o c) ∧ q ≠ q' ∧ v' ++ [q] <+: visible ids N ∧ v' ++ [q'] <+: v := by
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  obtain ⟨_, O, _⟩ := chat_serves_riscv run open3 loaded shut h3 start inside code keeps
  exact chat_only O start b.1 b.2 inside code keeps h

end

/-! ### nothing of this is empty -/

/-- what is asked of the characters that a program prints: each has a token -/
def Printable (o : OState) : Prop := PrintCall o → (Link.xval o 10).toNat % 512 < 260

theorem visible_upto (ids : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : visible ids n <+: visible ids m := by
  obtain ⟨d, e⟩ : ∃ d, m - 2 = n - 2 + d := ⟨m - 2 - (n - 2), by omega⟩
  unfold visible
  rw [e, List.range_add, List.map_append, List.filter_append]; exact List.prefix_append _ _

/-- what a program prints in a chat with the machine has tokens, if it has in the chats with the official model that have the same text -/
theorem chars_of {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {o0 : OState} (start : Shows E s0 o0) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) {ids : ℕ → ℕ} {N : ℕ}
    (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: visible ids N → Keeps o ∧ Printable o) {w : List ℕ} {s : M.State} {c : Caught} {q : ℕ} (D : Dialog txt E s0 c0 w (.char s c q)) (len : w.length + 2 ≤ N)
    (same : ∀ i, i < w.length → w[i]? = some (ids (i + 3))) : q < 260 := by
  have vis : w.filter isWord <+: visible ids N := by
    have := visible_of (N := w.length + 2) (fun i hi => same i (by omega)) fun i q h1 h2 => by rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
    rw [this]; exact visible_upto ids len
  obtain ⟨side, O, B, inn, sc⟩ := D.official (τ := E.text) start ha hn inside code fun v o c k h hv => (keeps v o c k h (hv.trans vis)).1
  cases side with
  | model o c' => exact B.elim
  | run o c' k =>
    obtain ⟨rfl, s1, _, ⟨b1, b2⟩, pr, sh, _⟩ := B
    have hc := sh.within b1 b2 inn
    have k := keeps _ _ _ _ O vis
    obtain ⟨p, rfl⟩ := sh.prints hc (code.covered sc sh hc k.1) pr
    exact k.2 p

/-- **For every program and everything that the language model wants to say there is such a chat.**  Take any program with any memories, any registers and any first address in the code memory (`σ`), any library, any numbers of the vocabulary in
the original columns (`own`, none larger than `2 ^ 16` in size), and any words (`say n` for position `n`; the first one does not close a tool call).  The official model starts up, and the program is written into its state.  Then there are the states that the loader of the chat program writes for the same program, and an endless
sequence of tokens that begins with the first word.  If no word of the code memory is left out, then this sequence is a run of the chat program, in which the language model says its words wherever it is its turn, as far as any position `N` up
to which no run of the program does what the theorem leaves out, and it prints only characters that have a token. -/
theorem chat_run_exists (L : Lib) (txt say : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (hsay : ∀ n, say n < 248320) (say3 : say 3 ≠ qClose) (σ : Step32.State) (pc : goodTarget σ.pc = true) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧
      ∃ (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States), Shows E s0 (Link.load σ o0) ∧ Step32.isCode (pcOf (Link.load σ o0)) = true ∧ ChatStarts E s0 Caught.nothing F ∧ ids 3 = say 3 ∧
        WithVocabulary L txt own ids x c F ∧ (PlainCode (Link.load σ o0) → ∀ N, (∀ v o c k, OfficialChat txt (Link.load σ o0) Caught.nothing v (.run o c k) → v <+: visible ids N → Keeps o ∧ Printable o) →
          ChatRuns L txt N ids x c F ∧ ∀ n, 3 ≤ n → n < N → Quiet (x n 23) → ids (n + 1) = say (n + 1)) := by
  obtain ⟨o0, e, h⟩ := shows_start σ pc full out
  obtain ⟨_, a, n⟩ := same_host pc
  have Ld := chatLoaded_exists (hostEnv σ) (hostState σ)
  obtain ⟨ids, x, c, F, V, next, first, old⟩ := chatSeq_exists L txt say own hsay (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0) (loadS (Caught.nothing.env (hostEnv σ)) (hostState σ))
    fun n _ l j w r c _ _ => loadS_finite _ _ l j w n r c
  have St : ChatStarts (hostEnv σ) (hostState σ) Caught.nothing F := Ld.starts a n fun l j w r i _ _ => by rw [(old 2 (by norm_num)).2.2.2 l j w]
  have i0 : Step32.isCode (pcOf (Link.load σ o0)) = true := by
    have : pcOf (Link.load σ o0) = σ.pc := by unfold pcOf Link.load; exact Link.val_wr_same _ _ _
    rw [this]; unfold goodTarget at pc; simp only [Bool.and_eq_true] at pc; exact pc.2
  refine ⟨o0, e, _, _, ids, x, c, F, h, i0, St, first, V, fun code N keeps => ?_⟩
  have run : ∀ M, M ≤ N → ChatRuns L txt M ids x c F := by
    intro M
    induction M with
    | zero => intro _; exact ⟨by rw [first]; exact hsay 3, fun n h _ => V.layers small n h, fun n _ h => absurd h (by omega)⟩
    | succ M ih =>
      intro hM
      have R := ih (by omega)
      refine ⟨by rw [first]; exact hsay 3, fun n h _ => V.layers small n h, fun n h1 h2 => ?_⟩
      by_cases hn : n < M
      · exact R.next n h1 hn
      · obtain rfl : n = M := by omega
        have on := R.goes_on (step_exact L.arith txt) (by rw [first]; exact say3) St rfl h1 (.of_words fun i hi => Or.inr (code.stored h i hi))
          fun w s c q D len same => chars_of h a ‹_› i0 code keeps D (by omega) same
        exact (next n h1 on).1
  exact ⟨run N le_rfl, fun m h1 h2 q => (next m h1 ⟨_, (run N le_rfl).next m h1 h2⟩).2 q⟩

end Chip

#print axioms Chip.chat_serves_riscv
#print axioms Chip.chat_serves_only
#print axioms Chip.chat_run_exists
