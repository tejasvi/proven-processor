# Third check: attack on the theorem "the language model runs RISC-V programs as the official RISC-V model does"

Version checked: `Riscv.lean` (sha256 4316e391...), `Official.lean` (ada8ad51...) and all they import; 298 sources listed in `data/final_sources.sha256`, compiled by me. Theorems: `model_runs_riscv`,
`model_ends_riscv`, `riscv_run_exists`. Programs in `code/theorem/`, results in `data/theorem/`; the first version (affc7a91...) is in `data/theorem/first_version/`. The newer theorems about later calls are not part of this verdict.
"The published model" means, for whole runs in this report, its eleven added layers, its last norm and its output rows in the public implementation, one token at a time. The 32 original layers are left out
there. At the processor's tokens they add exactly 0: that is a theorem, and the report on rounding has two runs through all 43 layers.

## Verdict: PASS, with the limits of section 3
The three theorems are true as they stand, nothing is assumed but the three standard axioms, and a recorded run of the published model meets every hypothesis over its whole length. My three objections to the first
version (records not step by step, a length condition that no real run met, a cause number tied to nothing) are repaired in this one.
**One defect on the way:** the compiled files of this version, as its author had built them, were a mixture of two official models (five files were stale). They showed the three axioms, and both kernels rejected them.
Compiled from nothing they are accepted. So no list of axioms counts without a kernel's replay of the same files.

## 1. Kernels and axioms (`data/kernels.txt`)
| what | result |
|---|---|
| axioms, by my own walk over 32,678 exported declarations (not read from the compiled files) | propext, Classical.choice, Quot.sound; no `sorry`, nothing unsafe or partial (`data/final_walk.txt`) |
| nanoda 0.4.17 from an empty environment, all three theorems with all they rest on | accepts, rc 0, 228 s |
| Lean's own kernel from an empty environment | accepts, rc 0, 1,351 s, 27 GB (the mixture was rejected after 5 seconds) |
| the two runs cut off by the preemption (export of `Main.lean`) | repeated: both accept (225 s, 1,446 s) |
| the first version, whole export | Lean's own kernel accepts (1,664 s); nanoda accepts all but three large helpers of the start-up, which are written anew since |

## 2. Is each hypothesis of `model_runs_riscv` and `model_ends_riscv` met by something real?
W is a recorded run of the published model inside the official domain: 160 instructions, 272 tokens at positions 3 to 274, ended by an illegal word.
| hypothesis | met by |
|---|---|
| `greedy`, the layers (`NetTo`) | W put through Lean's own `Net`: 8,425,472 stream numbers and 25,690,112 state numbers, 0 different (`data/net3.txt`). The same rules in my own program on all 601 kept runs of part (a): 196,022 positions, 3,035,988,736 numbers, 0 different (`data/own_net.txt`); it does notice planted signs (`data/own_net_planted.txt`) |
| `greedy`, the next token (`Picks`) | behind the last part the stream spells the next token at 271 of 271 positions of W; that its row then wins is a theorem |
| `W : Tail txt` | the file, own reader: 32 original layers and 673,947,648 patterns of the vocabulary table, 0 violations (`data/tail_file.txt`) |
| `go`, `ha`, `hn` | W: the start token, word index 32,700, counter 0 |
| `loaded` | evaluated in Lean on the real states: 20 of them (3 loaded, 15 behind records, 2 behind the end mark), 14 clauses each, 0 wrong rows (`data/loaded_again.txt`) |
| `start` (`Shows`) | a theorem for every program (`shows_start`); for W also executed |
| `steps`, `inside`, `plain`, `last`, `out` | the official model itself, executed: start-up, load, `try_step`, clock ticks. W; my 913 programs whose tokens the published model has printed (80,412 instructions); 360 programs with `fence.i` in all encodings, ended by random words (21,691): registers, program counter and memory equal after every instruction, 0 different. 1,089 last steps: cause and address as `EndsWith` says (`data/official_runs.txt`) |
| all at once | `riscv_run_exists`, for every program, memory and register content |

The conclusion holds in W: its tokens are those of my emulator and of `M.stepM`; `Holding` evaluated in Lean at 10 ends of records, 0 wrong rows (`data/hold.txt`, `hold3.txt`).

## 3. Where a definition says less than its name
1. `Shows` asks more than "same registers, memory, program counter": machine mode, interrupts off, the machine's memory map, direct trap mode, and the trap vector **outside the code memory** (the official start-up
   leaves this vector open). It asks less for the code: words of `Own` may differ.
2. `NoPriv` excludes `mret` and `wfi` only; other privileged words are illegal there and end the claim by a trap. The end theorem leaves out more: `ecall`, `Own`, loads from the text buffer, running past the last word.
3. "The official RISC-V model" is the Lean text generated from release 0.14.1 with a chosen list of modules and one configuration. I generated it again from the release archive: 128 files, 65,954 lines, all equal.
4. `Loaded` says what the states hold, not how they got there. The start token is given.
5. `Greedily` is exact arithmetic with ideal functions: SiLU is max(x, 0), gates are 0 or 1, the decay is 1, 1/2 or 0, norms see only the constant columns. The short rules of `Net` are the layer's own only if keys, queries
   and gates are sharp. `model_sharp` (`Sharp.lean`, compiled by me, three axioms, accepted by nanoda) proves this for the runs of the theorem, with two gaps: it stops **before** the last position 3 + |l|, where the
   last token writes and of which `Holding` speaks; and it does not say that the two constants of a row that is read are equal (`Clean` and `static_table` have it for each table, no theorem joins it).
   In all 196,022 kept positions and 121,812 tokens of my own programs everything is sharp, the last positions included.
6. `EndsWith` names the machine's own cause numbers and the plain specification's fault beside `mcause` and `mepc`.
7. These say what their names say: `Records` (and there is only one), `Same`, `Holding` (all registers, all 8,192 words, program counter), `OfficialStep`, `faultToks`, `romWord` (a million words against the author's host
   code: 911,850 inside the claim, 0 different, `data/romword.txt`).

## 4. Attempts to break it
- **Planted errors** (`data/planted.txt`): 19 changes, one at a time, all stop the build; the unchanged control builds. Six in the published numbers (gate, up, down, a unit left out, two in heads), six in the rules (fade, read,
  write, order of the convolution, norm, SiLU), the rest in the tables, the machine, the host's word, `Muted`, `Loaded`. (Sources of 23:07.)
- **Nine more on the sources of this version** (`data/planted2.txt`): the number and the address in `EndsWith`, the program counter in `Shows`, order and refresh in `Records`, three places of `Loaded`, the code of `fence.i`:
  all stop the build; the unchanged control builds.
- `M.stepM` against the published model: 115,159 tokens of own programs, 176,200 of stored runs, 10,761 of programs with random words, 0 different.
- My reader finds 1,046,109 non-zero numbers in the 11 layers; 1,760 of them are constants of the decay and the head norm, which `Net` has built in; all others are the data in Lean.

## 5. What I could not check
- That the published numbers are the ones in Lean is a comparison by programs (three readers, checksums), not a theorem.
- The step from the official Sail text to Lean is the official tool's. I repeated it, I did not verify it. Two functions of the page walk are opaque in it; the theorem holds whatever they do.
- I read the statements and every definition under them, not the proofs; those rest on the kernels.
- Nothing here is about rounding, several sequences side by side, reading a prompt in one piece, or the text of a conversation.

## Sentences that the paper must not say
- "The language model runs every RISC-V program correctly", without: in exact arithmetic; RV32I, M, Zba and `fence.i`; no environment calls; from loaded states, behind the start token.
- "Exact arithmetic, no idealisation" (so says a comment in `Sharp.lean`): SiLU(-128) and the closed gates are 0 only in the ideal functions.
- "It faults exactly as the official model does": past the last word of the code memory the official model faults and the machine goes on at the first word; the cause numbers are the machine's own.
- "Verified against the official specification", without the release, the modules and the configuration.
- "All 43 layers are proven": of the 32 original layers only this is used, that they add nothing at a machine token.
- "Printed output", "environment calls", "a conversation" as covered by these three theorems. "Lean read the file". "Nothing is assumed".
