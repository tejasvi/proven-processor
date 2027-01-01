# First check: ten instructions in Lean

Programs in `code/ten/`, results in `data/ten/`. The project's reader, generator and interpreter were not used. One thing
was taken from its harness: the function that writes the machine's starting states (`rvhost.initial_states`).

## 1. Data: HOLDS
- The eight weight files have the checksums of the plan (`data/model_sha256.txt`); I did not fetch the publisher's own checksums again.
- My reader takes the file header and the raw 16-bit words, nothing else. Lean's `ff 10, 12, ..., 20` was dumped by evaluation. Unit by unit, with
  multiplicity, for the matrices of layers 4 to 9: 37,185 units, 490,800 numbers, **0 differences** (layers 0 to 3 and 10: also 0; `data/compare_units.txt`).
  All columns are at or above 2,560; nothing stands below; no biases; the norm weights in front are all 0 (the layer adds 1, so the gain is 1); no infinities, no stored zeros.
- Evaluation could differ from what the kernel sees, so I also wrote my numbers as Lean data in my own packing: the **kernel** proves `ff l` = my numbers for
  l = 10, 12, ..., 20 (`code/gen_mine.py`, `data/own_build.log`).
- `ival` is the value of the 16-bit format for all 65,280 finite patterns (`data/check_ival.txt`).

## 2. Statement: HOLDS WITH TWO RESTRICTIONS THAT THE PAPER MUST NAME
Read down to Mathlib: 27 definitions and the data tables; no hidden hypothesis, no redefined operation, no notation tricks (`data/statement_base.txt`,
`data/statements.txt`). Exact arithmetic is as in the plan: division by 2^37 (62 columns of 2^40 at width 3,968 give exactly that), max(x, 0), exact sums.
Of the 1,408 columns in front of the feed-forward part of layer 4, the theorem asks:

| columns | asked | true of real streams? |
|---|---|---|
| 62 constants | 2^40 | yes, of every stream: in all 230,324 machine rows of the embedding, and no layer before writes them |
| 618 "empty" | exactly 0 | yes, of every stream: 597 are never written before; 21 (the token's code) are set back to 0 by layer 0 for any value, in exact arithmetic |
| 64 operands, 59 marks | a, b, one mark | see 3 |
| 191 others | 0 or 1 | see 3 |
| 414 others | nothing at all | (stronger than the plan) |

- **Restriction 1:** "whatever the other columns hold within their ranges" means: 618 columns are 0 and 191 are 0 or 1. Both are needed: made-up streams that
  break either one gave wrong results in 200 of 200 cases.
- **Restriction 2:** "whatever the memory reads write" means: any bits (RAM, text buffer) and any bytes n/256 (read-only data). The digit reads are free. Reads
  outside these ranges gave wrong results in 200 of 200 made-up cases, so this is needed too.
- "Attention parts touch only their own columns" is a hypothesis in Lean. It is true of every stream: the rows of `out_proj` with a non-zero number are exactly
  the columns that the table allows, in all 11 layers (`data/attn_columns.txt`, `data/empty_columns.txt`, `data/code_clear.txt`).
- The hypotheses can be met: `run_exists` for all a, b, and real streams (3).
- `result` is the RISC-V meaning. I proved in Lean that the official model's `execute_RTYPE` (the project's translation) reads rs1 and rs2 and
  writes `Chip.result` of them, for all ten operations (`code/Official.lean`), and that `Step32.alu` is the same function (`code/Plain.lean`). I did not check the translation itself.
- Columns in the file: a 2,912-2,943; b 2,944-2,975; result 2,644-2,657, 2,667-2,672, 2,677-2,678, 2,690-2,699. Layer 10 reads the result columns.

## 3. Real runs: HOLDS
- My own programs, my own emulator, the published layers on the GPU, one token at a time: 1,981 positions, every one of the ten instructions at 112 or
  more, with random RAM, read-only data, digits and text buffer. All tokens as expected. **0 violations** of any hypothesis; a and b are the emulator's registers rs1 and
  rs2; the result columns are right at all positions (`data/check_run1.txt`, `check_run2.txt`).
- The six real feed-forward parts against exact integers with my weights: 16,735,488 numbers, 0 differences.
- The stored runs of the comparison with the exact circuit that were ready (111,155 positions, programs of other kinds): the mark of one of the ten stands at 7,648 positions; 0 violations, 0 wrong
  results (`data/check_stored.txt`; 16 of the 191 columns, and the RAM and data reads, cannot be seen there).
- An attempt to break it: 20,000 made-up streams, free columns filled with garbage, exact integers: 0 wrong. With one output weight of the wrong sign the same
  test finds errors (17 of 200), so it can fail (`data/attack_summary.txt`).

## 4. Trust: HOLDS
- My own walk over the exported terms: each of the twelve statements rests on propext, Classical.choice, Quot.sound and no other axiom; 12,351 declarations; no sorry,
  native_decide, ofReduceBool, unsafe or partial (`data/walk.txt`); none of these words, and no `implemented_by` or `skipKernelTC`, in the 80 sources.
- From an **empty environment, library included**, Lean's kernel accepts all of them (687 s), and so does a second, independent kernel, nanoda 0.4.17, with only
  the three axioms allowed (312 s; `data/kernels.log`). lean4lean cannot read export files in this version: not run.
- The clean build comes from the sources that lie in `lean/src` now (83 of 83 checksums). `data_to_lean/records/`: leanchecker rc 0 for 80 of 80. I rebuilt the 80 modules from the sources
  as they lie there now: all 80 compiled files are byte for byte those of the clean build (`data/rebuild.log`).
- Names that promise too much: the comment on `ten_instructions` ("The published weights compute the ten instructions correctly") leaves out exact arithmetic, and that it is only
  the feed-forward parts of six layers; the comment on `result` ("in the RISC-V specification") names a definition of our own until `Official.lean` is part of the material.

## 5. What a hostile referee would say
1. "It is the arithmetic unit, not the instructions." True: 490,800 of the 1,046,109 numbers. Fetch, decode, register read (so also x0), write-back, program counter and
   the choice of the token are not in the statement; nor are the immediate forms.
2. "The model does not compute with exact numbers." True: norm and SiLU are replaced by ideal ones, and nothing is rounded. The step to the real layers is tested (0 differences), not
   proven. The 2,560 text columns are not in the Lean model at all; the weights do not read them, they enter only the norm, and at machine tokens they are 0.
   *Correction of 2026-12-31:* this line first said "up to 0.097 at machine tokens". That was wrong. All 230,324 machine rows of the embedding are exactly 0 there (own read,
   `code/text_columns.py`). The 0.097 is the largest text column of the newline token (row 198: 0.09716796875), which the machine says after its end token; the shorter programs of my
   batch went on past their end while the longest one was still running. These steps lie outside the 1,981 checked positions.
3. "The hypotheses about the stream are assumed." The one mark, the operands, the 191 bits and the memory reads are, so far, only tested. The constants, the empty
   columns and the attention columns are facts of the file (checked here with my reader); the paper can state them as data checks instead of assumptions.
4. "Lean never saw the file." True: the link is two reader programs and the checksums.
5. "The specification is your own." Answered by `Official.lean`; the paper should include it.

## Sentences that the paper must not say
- "The ten instructions are proven from the real weights" without: in exact arithmetic, from operands and mark in the stream to the result in the stream, feed-forward parts of layers 4 to 9.
- "The model (or: the processor) computes ADD ... correctly for every program", or "in 16-bit arithmetic", or "on a GPU": tested, not proven.
- "Whatever the other columns hold" or "whatever the memory returns" without the ranges (0; 0 or 1; bits; bytes).
- "Lean checked the weight file", or "all weights of these layers are proven right": all units are accounted for, only ten operations have a theorem about their result.
- "Arithmetic and logic instructions are proven": the immediate forms, LUI, AUIPC, M and Zba are not among the ten.
- "Proven against the official specification" as long as `Official.lean` (or the like) is not part of the material.

**PASS** against the bar that was fixed before, with restrictions 1 and 2 named in the text.
