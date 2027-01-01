# Report: search for errors over all values (part (c) of the test)

**Result.** The published layers, in exact arithmetic, give no wrong result for any valid program of RV32I, M and Zba, for any value of the registers,
immediates, addresses, memory words and program counter, and for runs of any length. One difference of class 2 (missing fault): a program that runs
past the last word of the code memory goes on at its first word. No row of `TABLE.md` is undecided. The bar of plan section 3c is met: the one
difference was shown on the published model by part (a).

## Numbers, with their files

| what | result | file |
|---|---|---|
| the named circuit is the file | 1,046,109 non-zero numbers used exactly once; 103 heads, 45,070 units; 478,656 embedding rows equal their definition | `named/check_named.log` |
| instructions from the decoded word to the token code, all operands free | 52 of 52 kinds: no difference, at 1,625 positions of their records | `results/logic/*.json` |
| multiplication and division, cut at digits, columns, carries, 15 comparisons | all 38 steps hold | `results/out_muldiv.json` |
| reads, writes, counters, program counter, decoder of the 4 bytes | all 20 steps hold | `results/out_tables.json` |
| runs of any length | invariant closed: 570 places between records, 661,989 steps, 1,521 reachable positions, each checked above | `results/out_invariant.json` |
| the host's public pre-decoder, all 2^32 words | equal on RV32I, M, Zba; 4,358,144 words of the machine's own instructions and 1,024 register reads differ, as documented | `results/dec_full.json` |
| second solver | 55 of 55 formulas unsatisfiable, 55 proofs checked by drat-trim | `results/proofs.tsv` |
| range of every value and every stored row, for the arithmetic step | 2,954 values, at most 8 significant bits; 147,651 of 148,126 rows meet the exact-sum rule, the rest are the counter marks, the columns they write, and one row that is exact for another reason | `RANGES.tsv`, `ROWS.tsv` |

Samples, only as a cross-check with a separate exact evaluator: 1,077,120 pairs of border values and 766,545 random instructions, 0 differences
(`results/logs/`, `notes.json`).

## The difference

`programs/past_the_end.txt`: 0x7FFFC holds `addi x5,x0,1`, 0x40000 holds `addi x10,x0,77`. After F0(1) the machine prints F0(77), where a fault record is due.
Reason: the word index of the program counter has 16 bits. If the refresh falls on that place, it prints R(0) and the program counter really is 0x40000 from
then on (`programs/past_the_end_refresh.txt`). A valid program never does this.

## What did not go well

- **A gap in my own argument, found by the negative controls.** The first version did not compare the address bits that select the memory row, nor
  the store data and the link. A changed adder passed for loads. After the repair (and one more round, because loads were still left out) all
  instructions were run again; no verdict changed.
- **Controls.** 533 decided: 140 "difference" (131 confirmed by running the solver's example; the other 9 concern a value that need not change
  a token), 389 "no difference", none contradicted by 400 states each. 234 more were given up after 40 seconds, so the controls hardly cover the
  decoder's units; those are checked by complete tables instead (all 256 values of each byte, `tables.py`).
- I first reported "1.9 million random instructions"; the runs ended early at faults, the true number of that batch is 511,851.

## What rests on argument, not on a program of this folder

1. The induction over tokens. By now also proven in Lean, by others of this project: `run_right`, `run_next` (proofs/src/Chip/Runs.lean).
2. The algebra that joins the cuts of multiplication and division. By now also proven in Lean: `word_MUL` .. `word_MULHU` (MulRight.lean),
   `division_by_digits`, `digit_step`, `word_DIV`, `word_REM` (DivAll.lean).
3. That the start state written by the public host code satisfies the invariant: tested on six random states only.

The first two are written out in `README.md`. I read the Lean statements, not the proofs. The rules of exact arithmetic themselves are part (a)
and the arithmetic step.

## For the arithmetic step

`RANGES.tsv` gives every value's range; `CORR.tsv` and `CORR.md` give the short list of facts between values with which plain intervals bound every stored row:
236 facts in four families and one pair, 158 of them needed, all computed from the stored units for all inputs. 0 of 44,642 units, 0 of 32,718 attention rows and 0 of
3,803 output rows fail. Outside remain 424 units of counter marks and 4 units that take a counter's old value away (`SPECIAL.tsv`).

## Notes for the paper

- The text buffer holds data only at 0x8010 to 0x850F; the other addresses of its 2 KB read 0 without a fault. The plan's words "any content" need this limit.
- A jump to a bad target stops at the jump, with the jump's address in the record; the manual would report a fetch outside memory at the target.
- The capture counter of the text bridge must hold a power of two or nothing at the start (value 440), or its marks are not exact.
- Outside the claim: `ecall` with a7 = 1 and (a0 mod 512) from 260 to 511 prints a token whose echo has a code that no token carries.
