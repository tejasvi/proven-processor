/-
ChatCalc: the chat program with a calculator of plain RISC-V instructions, and the closing theorem for it.  What the theorems ask of a program's code is checked here word by word.  What is left to ask is that
no fault stands among the tokens; this can be read from the list of tokens, not from the text that the user sees.
-/
import ChatClean
import Calc.Program

namespace Chip

open M (Word Tok)
open Link (OState)

/-- **The code memory holds the calculator**: its 2,734 words from address 0x40000 on, and zeros behind them. -/
def HoldsCalculator (o : OState) : Prop := ∀ i, i < 65536 → WordAt o (262144 + 4 * i) (Calc.program.getD i 0)

/-- no word of the calculator is one that the theorems leave out; the kernel looks at every word -/
theorem calculator_words : (Calc.program.all fun w => decide (¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32)) = true := by decide +kernel
theorem calculator_length : Calc.program.length = 2734 := by decide +kernel

section
variable {o : OState} (H : HoldsCalculator o) (rel : Link.Rel (plainOf o) o)
include H rel

theorem HoldsCalculator.word {i : ℕ} (hi : i < 65536) {w : Word} (a : WordAt o (262144 + 4 * i) w) : w = Calc.program.getD i 0 := by
  have b := H i hi
  rw [wordAt_load rel.mem (fun j hj => mem_code hi hj) (by omega)] at a b
  rw [← a, ← b]

theorem HoldsCalculator.plain : PlainCode o := fun i hi w a => by
  rw [H.word rel hi a]
  by_cases h : i < Calc.program.length
  · exact of_decide_eq_true (List.all_eq_true.mp calculator_words (Calc.program.getD i 0) (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem HoldsCalculator.last : LastEmpty o := fun w a => by
  rw [H.word rel (i := 65535) (by norm_num) a, List.getD_eq_default _ _ (by rw [calculator_length]; norm_num)]; decide

end

/-- **The calculator in the chat runs as RISC-V says.**

*Given:* a run of the chat program as a library computes it, with tokens `ids` at the positions 3 to `N`, in which the code memory holds the calculator.  At the beginning the processor in the language model waits, and the official RISC-V model
is in the same state, with the same registers and the same data, whatever they are.

*What is asked:* the first token that the language model writes does not close a tool call, and as far as position `N` no fault stands among the tokens.  This can be read from the list of tokens, not from the text that the user sees
(`FaultTok`).  `calculator_call_exists` shows such a chat with a real call.

*Then* the text that the chat program shows, as far as position `N`, is the text of a chat with the official RISC-V model: behind every tool call stands what the official model prints when it runs the calculator on the text of that call. -/
theorem calculator_serves_riscv {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught}
    (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true) (image : HoldsCalculator o0)
    (faultless : ∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n)) : ∃ side, OfficialChat txt o0 c0 (visible ids N) side ∧ side.KeepsPace ids N :=
  chat_serves_faultless run open3 loaded shut h3 start inside (image.plain start.mid.1) (image.last start.mid.1) faultless

end Chip

#print axioms Chip.calculator_serves_riscv
