# The tests behind the proof

Here are the runs on the published model file and on real machines, the searches and the comparisons. Nothing of it is part of the proof. Each folder has a README or a report of its own, and its results beside the programs.

| folder | question | answer |
|---|---|---|
| `machine/` | Does your own machine violate Table 1 of the paper? | `python3 check_machine.py` tries seven of its nine lines in about a minute |
| `chips/` | Do nine kinds of chips do it? The makers' documents and our tests; every function of the table at every input it speaks about (on three chips); rows whose result a 32-bit sum could not give; the author's chat program beside the exact interpreter (`CHAT_TEST.md`). | yes, as far as the chips go (`CHIPS.md`); on one of them some versions of PyTorch store partial sums in 16 bits |
| `lines/` | Do the lines of the definition in Lean, done one after the other, give what the library's own functions give? | bit for bit on a graphics card and an x86 processor: the recurrent step, both norms; the choice of the token on the card |
| `rules/` | Seven consequences of Table 1, from which the proof goes on, tested directly in the shapes of the model. | they hold on eight kinds of chips; on one the sum fails (`RULES.md`); the two findings: `FINDING_ROWS_ARM.md`, `FINDING_PREFILL.md` |
| `circuit/` | Which numbers of the file make up the processor? An interpreter that computes them exactly (it follows the rounding only for the marks of counters, where the proof needs it). | 1,046,109 numbers, 0 left over |
| `runs/` | Does the running model compute the exact numbers? 601 programs on a graphics card beside the interpreter. | 3,035,988,736 numbers, 0 different (`REPORT.md`) |
| `search/` | Is there any input for which the processor gives a wrong result? A solver over all values. | no wrong result, one missing fault (`REPORT.md`, `TABLE.md`) |
| `loader/` | Are the states that the public software writes those that the theorem asks for? What happens after a longer tool call? | 870 states of the public software and 1,665 of ours, no difference; behind a call of more than 80 tokens one row differs, the count of its tokens (`LOADER.md`); 68 conversations with calls of 79 to 400 tokens, no wrong number (`LONGCALLS.md`) |
| `data_to_lean/` | How do the numbers of the file get into Lean, and do they arrive unchanged? | the data by a reader of its own; 3,520,374,176 more numbers that the proof relies on, 0 different (`records/`) |
| `official_model/` | Is the Lean text the official RISC-V model, and does the processor read instruction words as the official decoder does? | 130,000 random programs on the official emulator, 30,000 of them at the ends of the text buffer, 16,755,010 steps, no difference; all 2^32 words decoded, the differences are the classes that the theorem leaves out |
| `calculator/` | The calculator of the published chat, compiled from the author's source without the six instructions that RISC-V does not have. Does it print the same? | 13,323 calls, all equal (`CALC.md`) |
| `sums/` | Does the published model, in the author's chat program, give the right sums with the program of Theorem 3? | yes: twenty questions, 24 calls, every token and every sum right (`README.md`) |
| `vocabulary/` | The theorems speak of tokens, and a user sees characters. Does the file hold the characters that the tokenizer shows, what is lost of long tokens, and which other tokens look like the tags of a call? | the first 16 bytes of all 248,070 tokens with a text, no difference; no digit is lost; one token loses plus signs, and two special tokens lose a sign `>` (`README.md`) |
| `sha256/` | Does the published model write the right hash with the program of the paper? | yes: three messages, 33,267 tokens, every token as the emulator's and every hash right (`REALRUN.md`) |
| `checker/` | The work of a separate AI agent that had not written the proof: own reader, own emulator, own evaluator, every operation of two runs computed again with exact numbers, attempts to break the statements. | its reports, with names and folders taken out and a few lines brought up to date |

`fetch_model.sh DIR` fetches the model file (18.7 GB) from its author's page and compares its checksums. Python 3.12 with numpy and a C compiler is enough for the reader and the interpreter in `circuit/`; `search/` also needs python-sat and g++ (`search/README.md`), some scripts of `data_to_lean/` torch and the author's code. The folders that run the model or its layers need torch 2.9.1 and transformers 5.27.1, `runs/` also a graphics card (12 GB for the eleven layers, 24 GB for all 43).

A first look without the model file:

    python3 circuit/reasons.py circuit/data/UNITS.tsv /tmp/never_open.tsv runs/results/compare/main1/compare.coverage.npz runs/results/compare/main2/compare.coverage.npz

names the 2,266 units that can never open, with a reason for each, and checks them against the units that were open in the runs.
