# The computer inside a language model, proven correct

This is the whole proof, one Lean 4 project. A published language model has a processor in its weights. The closing theorems speak of this model as its file is and as a library computes it.

**The chat** (`src/ChatServes.lean`). What the user reads in the chat program that comes with the model is determined: the words of the language model, and between them, character by character, what the official RISC-V model prints when it runs
the program on the text of each tool call. The theorem speaks of one answer of the language model; for every question the chat program starts the processor again from the same state. What is asked of the program stands above the theorem.
`src/ChatCalc.lean` says it for a calculator of 2,734 instructions, as long as no fault stands among the tokens of the processor; `src/ChatCalcCall.lean`
follows one real call through it: behind 17 + 25 the user reads 42.

**A program that adds** (`src/ChatSum.lean`; the program is `adder_program/sum.elf`, its listing `adder_program/sum.lst`, and step 4 in the README beside this folder runs it in the chat program). For these 107 instructions the theorems go as far as the screen: every complete answer to a tool call of at most 80 tokens is the sum, if the call
holds a plain sum, and otherwise "error"; no fault occurs, and the answer is complete after at most 3,100 + 126 n tokens of the processor, if it keeps n bytes of the call. `src/ChatHello.lean` is a smaller example of eight instructions.

**The processor** (`src/LibRiscv.lean`). The model runs every program of the 32-bit RISC-V instruction set RV32IM + Zba exactly as the official RISC-V model does, instruction by instruction, for any number of steps, exceptions included.

What is assumed of the library and the chip is short: a row of a matrix is a sum of products in 32 bits, added in any order and rounded to 16 bits (`LibRow`); any other addition, product or division gives the
nearest 32-bit number, as the standard IEEE 754 says (`Ieee32`); the activations, the inverse root, the softplus and the exponentials have the right values at the places that the structures `Lib` and `LibSampler` name, which can be tested for
every number; a token with probability 0 is never drawn (`CanTake` in `src/Chip/Sampler.lean`); and the numbers that the proof never uses are finite. That every other number stays inside the range of the formats, or is so small that the
result does not change, is proven.

Left out are programs that run past the end of the code memory, load from the empty 2 KB behind the text buffer, or use instructions outside this set. One of the theorems is about SHA-256: with the program in
`sha_program/` the last eight values that the running model writes are the SHA-256 hash of the message, for every message of up to 55 bytes that stands in the memory with its padding.

The published layer code stands in Lean line by line. The rules about whole sums, norms, writes to a state, reads from it and the choice of the token, on which the proof of the run rests, are proven from the single operations above.

`READING_ORDER.md` is a guide of one page through the definitions that the statements rest on: what a reader has to read, and in which order. `OPERATIONS.md` lists every operation of the published layer code with the line that stands for it.

## Check it

You need Linux, git, Python 3 (nothing beyond its standard library) and [elan](https://github.com/leanprover/elan), which fetches the right Lean by itself; about 15 GB of disk; memory and time: see below.

```
bash check.sh 8
```

`8` is the number of files that are compiled at the same time; take fewer if you have less memory.  The whole check takes about an hour and 25 minutes (16 to build, then 68 for
Lean's own kernel on the finished theorems; the second kernel, beside it, takes 16) and about 95 GB of memory for the two kernels together; for smaller machines there is a short form, see below.  The command

0. fetches what is missing: the compiled files of Mathlib, and the runtime library of the Sail compiler (github.com/rems-project/lean-sail, v10);
1. compares the text of the official RISC-V model with its checksum, empties the build folders and builds everything;
2. exports the finished theorems with everything they rest on, and lets two kernels check them side by side, each from an empty environment: nanoda and Lean's own (both come with Lean);
3. prints the axioms of the theorems.

It writes one line for each part with the time, and ends with

```
'Chip.library_runs_riscv' depends on axioms: [propext, Classical.choice, Quot.sound]
...
ALL OK
```

The line of nanoda says "1 pretty printer errors: Unable to print axioms": that is about printing only. Which axioms are allowed is part of the run's settings, and nanoda stops at any other.

If something is wrong the command stops with `FAILED:` and the reason.  The details are in the folder `log/`.  `MODULES=1 bash check.sh 8` also replays every single file, beside the two kernels; `KEEP=1` takes over what is built already.

## How long it takes, and how much memory

Measured on a virtual machine with 60 threads of an AMD EPYC 9B14 and 472 GB of memory, with other work beside it (1 GB: 2^30 bytes):

| part | time | memory |
|---|---|---|
| fetching Lean, Mathlib and the library (fast connection) | 2 minutes | 11 GB of disk in all |
| build, 8 files at the same time | 16 minutes (930 s) | all together 88 GB, the largest single file 33 GB |
| build, 24 files at the same time | 9 minutes (566 s) | all together 142 GB |
| build, one file at a time | an hour and 35 minutes (5,713 s) | 33 GB |
| second kernel (nanoda) on the finished theorems, 8 threads | 16 minutes (953 s) | 64 GB |
| Lean's own kernel on the finished theorems, beside it | an hour and 8 minutes (4,069 s) | 27 GB |
| `MODULES=1`: every single file again, 4 at the same time, beside both | 33 minutes (1,999 s) | the largest 32 GB |

**What your machine needs.** The full check, `bash check.sh 8`, needs a machine with 128 GB of memory, because of the two kernels. With less, take

```
SMALL=1 bash check.sh 1
```

It builds everything and prints the axioms, and leaves out the second run of the two kernels on the finished theorems. Lean's own kernel has checked every theorem while building; what you miss is the second, independent kernel, and the check of the
finished result from an empty start. One file at a time it never needs more than 33 GB. With `2` it is faster, but two of the large files can meet, and then it needs twice as much; only eleven of the 436 files need more than 16 GB.

(`python3 measure.py . 8 run.log` runs `check.sh` and writes such numbers. The logs are in `RECORD.txt`, also that of a run with this folder in an empty home folder on a second machine, where nothing was installed but git, curl and Python.)

## Compare the numbers with the published file

That the numbers in `src/Chip/Data/` are those of the published model is not a theorem. After `check.sh` you can compare them yourself (the model is a download of 18.7 GB, `bash ../tests/fetch_model.sh DIR`; then it takes half a minute and needs numpy):

```
lake env lean tools/PrintData.lean
python3 tools/compare_data.py DIR
```

Lean prints the numbers that it holds, and a separate reader compares them with the bytes of the weight files. Last line: `THE SAME NUMBERS: the eleven layers that the theorems are about are those of this file`. The rows of the vocabulary and the
processor's columns of the 32 original layers are compared by another program, `../tests/data_to_lean/output_side/check_output.py`.

## What is where

| folder | content |
|---|---|
| `src/Chip/Data/`, `src/Chip/Check/` | the numbers of the model's machine layers as they stand in its file, and the kernel's check that they are the circuits below |
| `src/Chip/` | the circuits and what they compute; the attention states as memories; runs of any length; the rules of the rounded arithmetic and the proof that they change nothing |
| `src/Chip/Lib*.lean` | what a library computes, line by line of the published layer code, and the proof that the rules follow: one operation (`Lib32`), the step of a recurrent layer (`LibStep`), the norms (`LibNorm`), the whole run (`LibRun`), the choice of the token (`LibSampler`); and that the published matrix unit of a graphics card does such sums (`LibUnit16`) |
| `src/Step32.lean` | a plain specification of the instruction set, 328 lines, to read beside the RISC-V manual |
| `src/Link/` | this specification against the official RISC-V model: the decoder for all 2^32 instruction words, execution, memory, exceptions, start-up |
| `src/RomWord.lean`, `src/SameWord.lean` | the packed form in which the machine's host stores an instruction |
| `src/Chat*.lean`, `src/Chip/Chat*.lean`, `src/Chip/Long*.lean`, `src/Calc/` | the chat program line by line, and a chat with the official model; the proof that they have the same text, for tool calls of any length; the calculator's instruction words |
| `src/Adder/`, `adder_program/` | the program that adds: what a plain sum is, the 107 instruction words, the proof that they compute it; its source with comments |
| `src/Official.lean`, `src/LibRiscv.lean`, `src/RiscvFloat.lean`, `src/Riscv.lean` | the two sides joined; the closing theorems: for a library, from the rules alone, and in exact arithmetic |
| `src/Sha/`, `src/ShaModel.lean` | SHA-256 as the standard defines it, a program of 136 instructions, the proof that it computes it, and what follows for the official model and for the language model; `sha_program/` holds the program's source and the small assembler |
| `official/` | the official RISC-V model (github.com/riscv/sail-riscv, release 0.14.1, commit e4b243f, BSD-2-Clause) as the released Sail compiler translates it into Lean 4, for a processor with four memory regions (listed in `src/Link/State.lean`); its text is not changed. `regenerate.sh` makes the same bytes again from the official source (about 5 minutes, needs the Sail compiler 0.20.3) |
| `Axioms.lean` | the list of the main theorems |
| `tools/Under.lean` | lists the definitions that the statements of the main theorems rest on, read from the compiled files; in the built tree: `lake env lean tools/Under.lean` (a minute) |
| `tools/PrintData.lean`, `tools/compare_data.py` | the comparison of the stored numbers with the published file, see above |
| `definitions.txt` | the names of all definitions that the statements rest on, group by group, as `tools/Under.lean` printed them |
| `axioms.txt` | the axioms of the 58 main theorems, as Lean printed them in the record build |
| `RECORD.txt` | the output of the run from which the numbers above are taken |

## What is not in here

That the numbers in `src/Chip/Data/` are those of the published file is a comparison of files, not a theorem. What is assumed of a chip and its software stands in five short places: one operation and the functions of a library
(`src/Chip/Lib32.lean`), the exponential of the softmax (`LibSampler` in `src/Chip/LibSampler.lean`), the drawing of the token (`CanTake` in `src/Chip/Sampler.lean`: one with probability 0 is never drawn), and that numbers which the proof never uses are finite (`LibStep`, `LibGoes.finite`), or, for the words of the vocabulary in the chat, not larger than 2^16 (`ChatRuns`; the largest in the file is 0.19). It was tested on processors and graphics cards and compared
with what their makers write; it is not proven. That the calculator never makes a fault is not proven either: it is a condition on the
list of tokens of a chat (the user does not see a fault; the run ends with a new line, as always). That the Sail compiler translates the official model faithfully is not proven by anybody; the translation was run against the official emulator (`../tests/official_model/`).
Lean 4.35.0-rc3, Mathlib c55e6e78; `lake-manifest.json` pins every library.  No `sorry`, no `native_decide`, no `bv_decide`.
