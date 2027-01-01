# Fourth check: the theorems about later calls and about the exit call (`call_runs_riscv`, `call_ends_riscv`, `model_serves_riscv`, `call_serves_riscv`)

Versions: later calls `Riscv.lean` c9d049b7 + `Official.lean` 2e445f39 (00:05 UTC, 255 modules); with the exit call the files of 00:25 (256 modules). Both compiled by me. Data in `data/theorem/`, programs in `code/theorem/`.
"The published model" means, for whole runs in this report, its eleven added layers, its last norm and its output rows in the public implementation, one token at a time. The 32 original layers are left out
there. At the processor's tokens they add exactly 0: that is a theorem, and the report on rounding has two runs through all 43 layers.

## Verdict: PASS, with the limits below. No statement is wrong, every hypothesis is met by recorded conversations

| check | result |
|---|---|
| axioms, my own walk over the export | the three standard ones for all eight theorems |
| kernels, version of 00:05 | nanoda accepts all 33,238 declarations (rc 0, 243 s); Lean's own kernel accepts the whole export (rc 0, 1,278 s) |
| kernels, version with the exit call | nanoda accepts all 33,392 declarations (rc 0, 209 s); Lean's own kernel accepts the whole export (rc 0, 1,258 s) |
| the three older theorems in the newest version | same meaning as in the version of report 3, constant by constant, but for the machine's step, which now has a rule for the environment call (`code/same_meaning.py`) |
| real conversations on the published model: 24, with 81 runs, text and a tool call of 0 to 80 tokens between them, nothing written by the host after the start | every run goes on behind the instruction that ended the run before, with the same registers and memory: 3,081 machine tokens as my emulator says, 0 different (`talk.txt`) |
| the same 5,624 positions, text tokens included, through my evaluator of `Net` | 87,104,512 numbers, 0 different; all keys, queries and gates sharp |
| `Waiting` (states loaded, no tool call open) evaluated in Lean between two calls | 17 states, 15 clauses each, 0 wrong rows; one with the counter at 63 (`waiting.txt`) |
| exit and other calls on the published model: 96 programs; a7 = 93, all numbers that differ from 93 or from 1 in one bit, random ones; 8 with a refresh in front | 96 as `served` says |
| the official model at `ecall`: 80 programs | cause 11, `mepc` the address of the instruction, program counter outside the code memory (`official_calls.txt`); registers and memory behind this step I did not compare, `Raised` proves them unchanged |
| planted errors (80 tokens made 81, the flag of an open call, the closing tag's number, the address of resuming, the first position) | all five stop the build (`planted_calls.txt`) |

## What the statements say less than their names
1. "Any call in a conversation" means: the host has written the states **once, at the beginning**, and later calls go on with the same program behind the instruction that ended the run before (`resume`: program counter
   plus 4). A conversation in which the host loads a new program for each call is covered by `model_runs_riscv` alone, with positions counted from the new loading.
2. A tool call may have at most **80 tokens** (`ShortCalls`). Real tool calls are often longer. In the published model longer ones do no harm (12 conversations with 81 to 300 tokens, 0 different), but the theorem does not say so.
3. That the model itself writes the start token behind the closing tag is a hypothesis (`go`), not a result. It did so in all 85 later calls that I ran.
4. `Closed S q` is asked of the states. It would be plainer to ask it of the tokens: the last opening tag has its closing tag.
5. What the model says between the calls (the text) is free: any tokens. So nothing is claimed about the answers in words.
6. `model_serves_riscv`: the official model raises the exception of an environment call (cause 11); that the language model then writes the end mark for 93 and fault 7 for every other number is the machine's own rule
   (`served`), not one of the official model. The number 1 (print) is left out. The exit code is not part of what is said; it stays in a0, and only `Holding` of the run before speaks of a0.
7. `call_serves_riscv` needs a host that returns to `mepc + 4` with the same registers and memory (`Returned`).

## Sentences that the paper must not say
- "Any number of tool calls", without: one loading, the same program, tool calls of at most 80 tokens, start tokens given.
- "Environment calls are proven": exit and the unknown numbers are, against the machine's own rule; printing is not.
- "The conversation is proven": the runs in it are.
