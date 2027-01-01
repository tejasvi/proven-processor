# Second check: the definitions of the run theorem

Programs in `code/run/`, results in `data/run/`. I tested the definitions, not the proofs. Sources tested: `Machine.lean` 5635d548, `MachineM.lean`
50323fde, `Trace.lean` 1e1f3867, `Net.lean` 96d664b4, `Runs.lean` 4f21e5ef (first eight digits of the sha256; state of 22:10 UTC).
"The published model" means, for whole runs in this report, its eleven added layers, its last norm and its output rows in the public implementation, one token at a time. The 32 original layers are left out
there. At the processor's tokens they add exactly 0: that is a theorem, and the report on rounding has two runs through all 43 layers.

## Verdict
- **The first version (21:43 UTC): FAIL.** `Loaded` was false for every run that has been tested: it asked for two rows (`arm`, `cap`) that the loader leaves empty. And `Greedy` could
  never be met; its author found that, I had read over it.
- **The present version: PASS**, with the five restrictions below named in the paper. Every hypothesis is met by a recorded run of the published model.

## 1. `M.step` and `M.stepM` against the model: 0 differences
| tokens compared | with | result |
|---|---|---|
| 114,129 (913 own programs of 13 kinds) | my emulator, written from the manual | 0 different |
| 115,159 (the same programs, also behind the end of the code memory) | the published layers on the GPU | 0 different |
| 176,200 (95,145 records in 673 stored runs of the comparison with the exact circuit) | the tokens the model said there | 0 different |

- At the end of 879 of my runs I read the model's states: the registers in all three register heads and all 8,192 words of the memory are those of `M` (`data/own_runs.txt`,
  `data/stored_runs.txt`).
- The programs aim at the edges: every fault; accesses at both ends of each memory; the refresh of the counter with faults, jumps and stores beside it, and starts with the counter at 1, 30, 61, 62 and 63;
  jumps to and from the last words of the code; targets that are odd, outside or no multiple of four; register 0 everywhere; stores and loads of the same word; endless loops; every M and Zba
  operation on 99 pairs of edge values, among them divisor 0 and the overflow case of DIV and REM.
- **I found no program for which `M` and the model part ways.** My predecoded words equal those of the harness and of the author's decoder (200,000 random instructions).

## 2. `Loaded` against the loaders
- The harness writes what the author's code writes: 5,767,168 numbers of one machine state, 0 different.
- I evaluated every field with Lean's own definitions on 11 states: 3 from the harness, 4 from the author's code (counter 0, 5, 62, 63), 3 from the model itself after a real tool call (no text, 8 and 90
  tokens of text), and the witness run of section 3. Rows never written are included (up to 8,192). In the present version **all rows are as `Loaded` says** (`data/loaded_check.txt`).
- What `Loaded` leaves open in these states: the rows of two counters in layer 0 and the counter of caught text. The start token resets the first two.

## 3. Not asked, but the theorem rests on it: is `Net` the model?
- **Data:** the stored attention rows in Lean equal my own reading of the file: 43,411 rows, 416,461 numbers, 0 different, none left over (`data/read_heads.txt`). Not in the data but built into
  the definitions: `A_log` = 0, `dt_bias` = -110, norm weights in the heads = 1. They have these values in all 11 layers.
- **Vocabulary rows:** `feat` gives the rows of all 230,324 machine tokens (324 million numbers, 0 different). All 248,320 text rows meet `Before`; the 12 rows behind them are zeros.
- **Arithmetic:** I put the real streams of a 67-token run through Lean's definitions (`rawU`, `chan`, `onR`, `newR`, `fade`, `readCol`). All 22 parts, all 1,408 columns: 2,090,880 numbers and
  3,211,264 state numbers, **0 different** (`data/net_test.txt`). The run has stores, loads from all three memories, a multiplication, two divisions, a refresh, jumps and a fault.
- This run is the witness: `Loaded` holds, `Net` holds, and at all 66 positions the code columns hold +-2^-20 and spell the next token. GPU and processor kernels give the same streams, bit for bit.

## 4. Restrictions, as a hostile reader sees them
1. **Only the first run after loading.** A run leaves states that are not `Loaded`: written registers can stand in other columns, quotient rows hold digits, words written by SB and SH stand in the second block
   (checked on the witness run). The author's software does start again from such states: a second tool call in one conversation is not covered. A start from the invariant instead of `Loaded` would cover it.
2. **`M` is not RISC-V at the border.** Behind the last code word it goes on at the first one, like the model (63 of my runs, 1,030 tokens behind the end, 0 different). The theorem says so truthfully, but it does not make this right.
3. **The program is a table of predecoded words.** That they mean the instructions is the host's work and a separate theorem.
4. **It begins behind the start token.** That the model says this token after a tool call is tested (every run here), not part of the statement.
5. **The end:** no environment calls, counter registers or own instructions. Even the refresh in front of such an instruction is outside, because `Said` asks for a covered instruction there too.

Not done: replay by a kernel and a walk for axioms on these modules. Do it on the final version.

## Sentences that the paper must not say
- "For every program" without: RV32I, M and Zba, no environment calls or counter registers, words decoded by the host, from freshly loaded states, behind the start token.
- "For every tool call" or "for a whole conversation": only the first run after loading (restriction 1).
- "It behaves like RISC-V as long as it runs": only while the program counter stays inside the code memory.
- "The text buffer can hold anything": 80 rows of 16 bytes; the other words read 0.
- "Proven for the model on a GPU": the theorem is about exact arithmetic; the step to the real layers is tested.
