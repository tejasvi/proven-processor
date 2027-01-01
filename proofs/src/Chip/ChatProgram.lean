/-
Chip.ChatProgram: the theorem on the chat program that comes with the model, as a library computes it.
-/
import Chip.ChatBegin
import Chip.ChatStep

namespace Chip

section
variable {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (R : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught} (start : ChatStarts E s0 c0 F)
  (shut : c0.on = false) (h3 : 3 ≤ N) (code : CodeCovered txt E s0 c0 N ids)
include R open3 start shut h3 code

/-- **The chat program, as a library computes it, is a chat with the machine.**  `ChatRuns`: every token goes through the eleven layers as the library computes them, line by line, with additions in 32 bits in any order, and the next token is the
one that the code columns name, or the language model's own.  At the beginning the machine waits in the state `s0`, and the first token that the language model writes does not close a tool call.  Of the prompt nothing is asked: what the
convolutions remember of its last tokens does not matter.  Every instruction that the machine executes, and the one where it waits, is a covered operation.  A tool call may have any number of tokens.  The text buffer has 80 rows, and the
program sees the first 16 bytes of a token in each: of the first 79 tokens in the rows 1 to 79, and in row 80 of the last token that was caught, if there are 80 or more (`Caught.add`).  Then the tokens up to position `N` are the first tokens of
a chat with the machine (`Dialog`); if this chat is longer, the run stands inside a record, and the further tokens are tokens of the machine. -/
theorem chat_program_dialog : ∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q :=
  R.dialog (step_exact L.arith txt) open3 start shut h3 code

/-- … **and it goes on**: at the end of every such run there is a next token, as long as every character that the program prints has a token. -/
theorem chat_program_goes_on (chars : ∀ w s c q, Dialog txt E s0 c0 w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260) : ∃ j, ChatNext (x N 23) (ids N) j :=
  R.goes_on (step_exact L.arith txt) open3 start shut h3 code chars

end

end Chip
