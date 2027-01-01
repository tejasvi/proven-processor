/-
Chip.ChatBegin: the beginning of a chat.  The loader writes the program, its data, the registers and the program counter into the states; it writes no text and sets no flag.  So the machine waits, and no tool call is open.
-/
import Chip.ChatLong
import Chip.FloatStart

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- no call is open, and the text buffer is empty -/
def Caught.nothing : Caught := ⟨false, 0, fun _ => 0⟩

theorem Caught.nothing_text (i : ℕ) : Caught.nothing.text i = 0 := by
  show BitVec.ofNat 32 (0 / 2 ^ (32 * (i % 4))) = 0
  rw [Nat.zero_div]; rfl

/-- **What the loader of the chat program writes**: program, data, registers and program counter as in `Written`, with an empty text buffer.  The two counters of a record stand at 0.  The flag of a run and the flag of an open tool call are not
written. -/
structure ChatLoaded (E : M.Env) (s : M.State) (S : States) : Prop where
  written : Written (Caught.nothing.env E) s S
  place : ∀ j, j = 2 ∨ j = 3 → ∀ i, S 1 j 0 2 0 i = if i = 2 then 128 else 0
  run : ∀ i, S 1 4 0 2 0 i = 0
  call : ∀ i, S 1 5 0 2 0 i = 0

theorem shiftS_self (S : States) : shiftS 2 S = S := by funext l j w m; unfold shiftS; rw [Nat.add_sub_cancel]

/-- **Behind the loader the machine waits.** -/
theorem ChatLoaded.waits {E : M.Env} {s : M.State} {S : States} (h : ChatLoaded E s S) (ha : s.anchor < 65536) (hn : s.n ≤ 63) : Waits E s Caught.nothing S 2 where
  loaded := by rw [shiftS_self]; exact h.written.loaded
  caught := ⟨Or.inl ⟨rfl, h.call⟩, fun h => by simp [Caught.nothing] at h, fun r => by show 0 < 2 ^ 128; norm_num, fun r _ => rfl⟩
  anchor := ha
  count := hn
  off := Or.inl h.run
  still := ⟨false, fun j hj i => by rw [h.place j hj i]; simp⟩

/-- such states can be written, for every program, every memory and all registers -/
theorem chatLoaded_exists (E : M.Env) (s : M.State) : ChatLoaded E s (loadS (Caught.nothing.env E) s) where
  written := written_exists _ _ fun i _ _ => Caught.nothing_text i
  place j hj i := by rcases hj with rfl | rfl <;> simp [loadS]
  run i := by simp [loadS]
  call i := by simp [loadS]

/-- **The states of the running model at the beginning of a chat** stand for states in which the machine waits in the state `s0`: they are these, number by number, up to the small error that a counter may have (`Kept`). -/
def ChatStarts (E : M.Env) (s0 : M.State) (c0 : Caught) (F : States) : Prop :=
  ∃ S0 : States, Waits E s0 c0 S0 2 ∧ ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S0 l j w 2) (F l j w 2)

/-- the loader's states are such states -/
theorem ChatLoaded.starts {E : M.Env} {s : M.State} {S F : States} (h : ChatLoaded E s S) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (same : ∀ l j w r i, r < 128 → i < 128 → F l j w 2 r i = S l j w 2 r i) : ChatStarts E s Caught.nothing F :=
  ⟨S, h.waits ha hn, h.written.loaded.kept h.written.start hn same⟩

/-- a conversation begins with no open tool call -/
theorem ChatStarts.begun {E : M.Env} {s0 : M.State} {c0 : Caught} {F : States} (h : ChatStarts E s0 c0 F) (shut : c0.on = false) (q : ℕ) : ∃ S0, Begun E s0 c0 S0 F q := by
  obtain ⟨S0, W, K⟩ := h
  exact ⟨S0, W, fun h => by rw [shut] at h; simp at h, fun l h1 h2 j w => Or.inl (K l h1 h2 j w)⟩

/-- **The chat program, as a library computes it, is a chat with the machine.**  `ChatRuns`: every token goes through the eleven layers as the library computes them, line by line, with additions in 32 bits in any order, and the next token is the
one that the code columns name, or the language model's own.  At the beginning the machine waits in the state `s0`, and the first token that the language model writes does not close a tool call.
Of the prompt nothing is asked: what the convolutions remember of its last tokens does not matter.  Every instruction that the machine executes, and the one where it waits, is a covered operation.  A tool call may have any number of tokens;
what the program sees of it says `Caught.add`: the first 79 tokens and the last one.  Then the tokens up to position `N` are the first tokens of a chat with the machine (`Dialog`); if this chat is longer, the run stands inside a record, and
the further tokens are tokens of the machine. -/
theorem ChatRuns.dialog {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (H1 : StepExact L.arith txt) (R : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose)
    {E : M.Env} {s0 : M.State} {c0 : Caught} (start : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) (code : CodeCovered txt E s0 c0 N ids) :
    ∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q := by
  obtain ⟨S0, B0⟩ := start.begun shut (ids 3)
  exact (chat_pieces H1 N R.rule R.next R.first open3 h3 B0 code).1

/-- … **and it goes on**: at the end of every such run there is a next token, as long as every character that the program prints has a token -/
theorem ChatRuns.goes_on {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (H1 : StepExact L.arith txt) (R : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose)
    {E : M.Env} {s0 : M.State} {c0 : Caught} (start : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) (code : CodeCovered txt E s0 c0 N ids)
    (chars : ∀ w s c q, Dialog txt E s0 c0 w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260) : ∃ j, ChatNext (x N 23) (ids N) j := by
  obtain ⟨S0, B0⟩ := start.begun shut (ids 3)
  exact (chat_pieces H1 N R.rule R.next R.first open3 h3 B0 code).2 chars

end Chip
