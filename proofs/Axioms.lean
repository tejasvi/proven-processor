import LibRiscv
import NotEmpty
import ChatServes
import ChatClean
import ChatHello
import ChatCalc
import ChatSum
import ChatTotal
import ChatOnce
import ChatCalcCall
import ShaModel
import SameWord
import Chip.Sharp
import Chip.FloatMemory
import Chip.TenAll
import Chip.LibUnit16

/-! The axioms behind the main theorems. -/

-- the chat program that comes with the model, as a library computes it: what the user reads is a chat with the official RISC-V model, and nothing else fits; the calculator; such chats exist, with a real call through the calculator
#print axioms Chip.chat_serves_riscv
#print axioms Chip.chat_serves_only
#print axioms Chip.chat_run_exists
#print axioms Chip.chat_serves_faultless
#print axioms Chip.calculator_serves_riscv
#print axioms Chip.calculator_call_serves
#print axioms Chip.calculator_call_exists
#print axioms Chip.calculator_call_tokens
-- a program that adds: the user reads the right sum behind every call that holds one; how long it takes; no fault; and such chats exist
#print axioms Chip.sum_serves
#print axioms Chip.sum_total
#print axioms Chip.sum_no_fault
#print axioms Chip.sum_chat
#print axioms Chip.sum_once
#print axioms Chip.reply_two
#print axioms Chip.reply_right
-- an example of eight instructions with nothing left to ask
#print axioms Chip.hi_chat
-- the published model as a library computes it, operation by operation, in 32 and 16 bits with the limits of both formats, against the official RISC-V model
#print axioms Chip.library_runs_riscv
#print axioms Chip.library_ends_riscv
#print axioms Chip.library_serves_riscv
-- SHA-256 on the published model, as a library computes it
#print axioms Chip.library_hashes
-- nothing of this is empty: a run, a library, a sampler
#print axioms Chip.library_run_exists
#print axioms Chip.library_hash_exists
#print axioms Chip.lib_exists
#print axioms Chip.libSampler_exists
-- what the operations of a library do follows the rules that the next group of theorems assumes: sums, writes to and reads from a state, norms, the choice of the token, a whole run
#print axioms Chip.LibRow.rule
#print axioms Chip.LibStep.state
#print axioms Chip.LibStep.read
#print axioms Chip.LibNorm.rule
#print axioms Chip.LibNormG.rule
#print axioms Chip.LibNormIn.rule
#print axioms Chip.LibSampler.rules
#print axioms Chip.LibRuns.rule
-- a row that the matrix unit of a graphics card computes, by its published model, is a row as the theorems assume it
#print axioms Chip.unitRow_row
-- the published model with the rounding of its arithmetic by stated rules, against the official RISC-V model
#print axioms Chip.published_model_runs_riscv
#print axioms Chip.published_model_ends_riscv
#print axioms Chip.published_model_serves_riscv
#print axioms Chip.published_run_exists
#print axioms Chip.HoldsRun.bits
#print axioms Chip.HoldsRun.count
-- SHA-256, for every message of at most 55 bytes: the published model, the official RISC-V model, and that the hypotheses can hold
#print axioms Chip.published_model_hashes
#print axioms Chip.official_hashes
#print axioms Chip.hash_run_exists
-- the same in exact arithmetic, and later calls in one conversation
#print axioms Chip.model_runs_riscv
#print axioms Chip.model_ends_riscv
#print axioms Chip.model_serves_riscv
#print axioms Chip.riscv_run_exists
#print axioms Chip.call_runs_riscv
#print axioms Chip.call_ends_riscv
#print axioms Chip.call_serves_riscv
#print axioms Chip.call_run_exists
-- every head is sharp at every position; the original recurrent layers keep their states while a program runs
#print axioms Chip.model_sharp
#print axioms Chip.Remembers.kept
-- ten instructions through the feed-forward parts of six layers
#print axioms Chip.ten_instructions
-- the word that the host stores; the official model against the plain specification
#print axioms same_word
#print axioms Link.decode_official
#print axioms Link.official_step
#print axioms Link.official_run_ticks
#print axioms Link.official_from_start
