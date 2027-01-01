# Two readings against bars that were fixed before: the circuit is the model; the search over all values

Read: the reports, programs and results in `runs/`, `circuit/` (part a) and `search/` (part c). I also repeated what could be repeated with code of my own.
"The published model" means, for whole runs in this report, its eleven added layers, its last norm and its output rows in the public implementation, one token at a time. The 32 original layers are left out
there. At the processor's tokens they add exactly 0: that is a theorem, and the report on rounding has two runs through all 43 layers.

## Part (a), the circuit is the model: the bar is met
| what the plan asks | what I found |
|---|---|
| every non-zero number of layers 0 to 10 read, each with one place, nothing left | my own reader counts the same 1,046,109 numbers, 45,070 units and 196 value heads with a way out; none in the text columns |
| own exact interpreter, no floating point in what is compared | read (`exact.c`, `exact.py`, `compare.py`): integers and powers of two; it stops where a value leaves its range; the comparison is bit pattern against bit pattern, and nothing of the model's answer flows back into the circuit |
| the real model, bf16, NVIDIA, one token at a time | read (`run_real.py`); 28 of its programs drawn at random and run again with my own harness: 7,656 positions, 118,576,128 numbers and all tokens equal the kept ones (`data/same_streams.txt`) |
| at least 100,000 positions, all 1,408 columns behind each layer, the next token, 0 differences | a second evaluator, written by me from the rules of the Lean file with my own reader, on all kept runs: 196,022 positions, 3,035,988,736 numbers, 194,818 next tokens, **0 different**; the run with all 43 layers too (8,726 positions). Of nine planted signs it notices five in 48 programs and all nine in the 394 programs (`data/own_net.txt`, `own_net_planted.txt`) |
| every head writes and reads, every unit open once, or a reason | my evaluator finds the same 42,804 open units, 100 written and 196 read value heads. None of the 2,266 units that "never open" opened, in these runs or in my own 913 programs (122,725 positions) |

To correct or to say:
- The 2,266 units that never open are not proven never to open: that is shown by a program, not a theorem.
- 196,022 counts the text token before each run and the forced text; 195,419 positions belong to the machine. Both are above the bar.
- One GPU model, one torch version. The result for prefill depends on the kernel: flash-linear-attention 0.6.2 gives 6,013,665 different numbers in 12,983 positions. This must stand beside every sentence about "the model".

## Part (c), search for errors over all values: the bar is met
| what the plan asks | what I found |
|---|---|
| a row for every instruction of RV32I, M, Zba, none undecided | 52 rows (40 of RV32I, the illegal word, 8, 3), all "no difference"; 19 rows of edge rules, all that the plan names, one "difference"; the counters with a closed invariant (570 places, 661,989 steps) |
| the solver's answer kept | the 55 formulas solved again with another copy of a solver: 55 unsatisfiable. Without its last clause ("some goal fails") each is satisfiable, so none is empty (`data/cnf_check.txt`) |
| every difference shown on the published model and classed | the 20 border programs run by me on the published model: 18 as my own emulator says, the two that run past the last code word go on at the first one. Class 2, no class 1 (`data/borders.txt`) |

To correct or to say:
- For all rows except `ECALL`, the text buffer and the end of the code memory the Lean theorem now says the same, checked by kernels. The paper should rest on the theorem and call the search an independent second way.
- "For runs of any length" rests on an induction written in words; the Lean theorem has replaced it. "The start state satisfies the invariant" was tested on six states only; `Written.loaded` proves it for what a loader writes.
- 234 of 767 controls were given up after 40 seconds: the search is not shown to notice every error in the decoder's units; complete tables cover those.
- The formulas are made by the author's program from the circuit; I checked their answers, not their making.
