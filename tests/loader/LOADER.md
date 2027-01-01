# What the host writes, and what the theorem asks for

The theorem about runs starts from states of the 11 layers that hold a program, a memory and registers (`Loaded`, `proofs/src/Chip/Trace.lean`). `Written`
(`proofs/src/Chip/Written.lean`) says the same as a loader would: which number stands in which row and column. `Written.loaded` proves in Lean that such states are
loaded. This page compares `Written` with states that were really written.

## Result

Each state was looked at row by row: 24,579 rows, and the condition that the text buffer has no word outside its 80 rows.

| states | number | rows that are not as `Written` says |
|---|---|---|
| public host code, machines with random content | 400 | 0 |
| public host code, 65 compiled programs, each after two random numbers of steps | 130 | 0 |
| public host code, then text without a tool call passes through the layers | 72 | 0 |
| public host code, then one or two tool calls, the last with at most 80 tokens | 268 | 0 |
| public host code, then one or two tool calls, the last with more than 80 tokens | 60 | 60 (one row each, the counter of caught text; see below) |
| all programs of part (a), among them the 601 that ran on the published model | 1,665 | 0 |

"Public host code" is what the project's own chat program calls: `core.snapshot`, then `hf.inject` into the layers' recurrent states. The states were full of
other numbers before, in 32-bit or in bfloat16 format (chosen at random), and were read back from there.

**Does the comparison notice errors?** In every state three single numbers were changed, one after the other, in random rows: 7,785 changes, all noticed.

## Tool calls of more than 80 tokens

The layers count the tokens of a tool call as 2^-k and go on counting behind 80 (seen with 81, 100 and 112 tokens). `Written` and `Loaded` ask for k at most 80, and the
theorem about text between two runs says so openly: no tool call has more than 80 tokens. Everything else is still as `Written` says; row 80 of the text buffer then holds
the last token, the ones before it from the 80th on are lost. How near this is in practice: a call of the calculator with an expression of 41 characters has 63 tokens, with
90 digits it has 112.

## What is compared with what

| field of `Written` | rows in a state | the rows |
|---|---|---|
| `pc`, `cnt0`, `cnt1` | 3 | program counter, counter of instructions and its constants |
| `run`, `arm`, `cap` | 3 | run flag, flag of an open tool call, counter of caught text: never written, or any allowed value |
| `rom` | 8,192 | the code, 4 bytes a word |
| `drom` | 4,096 | the read-only data |
| `ram1`, `ram2` | 8,192 | the data memory, 32 bits a word; a row of a zero word may be empty |
| `reg` | 93 | registers 1 to 31, three copies, each bit in the first of its columns |
| `quo` | 8 | the digit 0 in the tables of the quotient |
| `dig` | 2,048 | the long-number registers, any digits |
| `text` | 160 | the text buffer; a row of zero words may be empty |
| `others` | 1,784 | every other row of the tables of bits is empty |

`Written` leaves these places free, because nothing the theorem needs is read there: rows 2 to 127 of the counter of instructions, rows 1 to 127 of the counter of caught text, the
two counters that the start token resets, and the 156 value heads without output weights, which the host leaves alone.

## Is the script the Lean definition?

- *Rows.* `code/loader_rows.py` is a second writing of the Lean definitions. `code/loader_lean.py` lets Lean itself compute the states `loadS` (proven to be `Written`) for
  12 machines and compares 72,000 random cells, 29,808 of them not 0: none differs, apart from 361 in rows that are free: `loadS` has the constants in all rows of the counter of instructions, the host in
  row 1 only.
- *Words of the code.* The host stores a decoded word in place of each instruction. The table above takes these words from the host (`ref.rom_word`). That they are the words of the
  theorem (`romWord`, `proofs/src/Chip/Host.lean`) was checked for all 2^32 instruction words: they are equal, except for the classes of words that the theorem
  leaves out (`../official_model/DECODER.md`).

## Not compared

- The chat program has a second way to run, with its own kernels and its own copy of the states. Only the way through the layers of the model class was looked at.
- States that a run leaves behind are `Loaded`, not `Written` (a register bit may stand in another of its columns). That they are is proven in Lean, not compared here.

## Repeat it

On a cloud machine, never on a machine with private data: the scripts run the public project's code. Needed: that code (`GEN` = its folder `experimental/riscv`), the model folder (`MODEL`),
compiled programs (`ELF`), and `../circuit`, `../runs` of this project.

    python code/loader_check.py host host.json 5 GEN MODEL ELF 400
    python code/loader_check.py call call.json 5 GEN MODEL ELF 400 ../circuit ../circuit/data/circuit.npz
    python code/loader_check.py runs runs.json 5 ../runs PROGRAMS.jsonl ...
    python code/loader_lean.py make CELLS.lean 11 12 6000;  lean CELLS.lean > CELLS.out;  python code/loader_lean.py compare 11 12 6000 < CELLS.out

4 to 5 minutes each with 5 processes; Lean needs 5 seconds. Results: `results/loader/`.
