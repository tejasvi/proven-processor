# Sixth check: attack on the statement about a library that computes in 32 bits

Versions: I read, built and attacked the tree with the list of checksums fde7f638... (373 Lean files). The tree with the list 0c55d303... differs in comments of 8 files and in three files about a matrix unit that nothing imports; I
compared them and built it too. Theorems: `library_runs_riscv`, `library_ends_riscv`, `library_serves_riscv`, `library_hashes`, `library_run_exists`, `lib_exists`. An earlier form of the proof, the one of report 6, assumed seven
rules about the arithmetic; here they are proven from what a library does. Programs in `code/operations/`, results in `data/operations/`. My own list of operations was written before I opened these files
(`data/operations/my_operations.md`).

## Verdict: PASS
Every operation of the published code that computes something is in the definition of a run, in the order of the code, with its number format and its roundings. Recorded runs meet every line, number by number, on three chips. I know of no
chip on which these assumptions fail and the seven rules hold. Nothing is assumed twice. Three things have to be named beside the table: the drawing of a token (section 3), numbers that the proof never uses are finite, and PyTorch
runs its own code, operator by operator.

## Kernels and axioms (`kernels.txt`)
| what | result | list |
|---|---|---|
| build from nothing with my own script, the official model with its four regions too (11 minutes) | 373 of 373 files, no error | fde7f638 |
| the newer tree, built on top of it | 376 of 376 files, no error | 0c55d303 |
| export of 42 theorems (the 39 of `Axioms.lean` and three more) from both trees | the same bytes (d1ae9416...) | both |
| axioms, by my own walk over the export | propext, Classical.choice, Quot.sound in all of them, nothing else | both |
| nanoda 0.4.17 from an empty environment, these theorems and `Sum32.block` | accepts 39,131 declarations (rc 0, 1,056 s, 88 GB) | fde7f638 |
| Lean's own kernel from an empty environment, the same | accepts the same file (rc 0, 3,929 s, 28 GB) | fde7f638 |
| the theorems on the matrix unit (`unitRow_row` and five more) | both kernels accept the four general theorems; Lean's own also the two numeric examples `card_block` and `card_row`, which nanoda does not finish (stopped at 139 GB) | 0c55d303 |
| 37 planted errors: the bound and the exactness of a sum, an addition without a rule, ties to any side, the limits of the format, rounding to 16 bits, the values of the functions, 10 lines of the step, 4 of the norms, 2 of the sampler, 6 of the run, the text region, the empty half page | 36 stop the build where the line is used; the unchanged control builds (`planted.txt`) | fde7f638 |

The 37th: with infinite reads allowed (`finite` in `LibGoes`) everything still builds. No proof uses this field; it tells the reader what rational numbers cannot express. Good to know, no mistake.

## 1. Is every line there?
I traced what PyTorch really runs for one token (`trace_ops.py`, `trace_cpu.txt`, `trace_l4.txt`): **86 operators in a machine layer.** 19 of them copy, count, change a sign or widen a number to 32 bits; they change no value. Each of the other 67 stands in
a line of `LibRun`, `LibStep` or `LibNorm`, in the same order, on the same inputs, with the same formats. No line is without an operator. Places where I had expected a mistake, all right:
- On a card a division by a fixed number is a product with its rounded inverse: mean (`OneOver`), root of 128 (`L.root`), temperature (`Over32`). Both ways occur, and both are allowed.
- Epsilon is the 32-bit number next to 10^-6. The sum with the stream is rounded twice, to 32 and to 16 bits. The gate's SiLU gives 32 bits, all others 16. The write rounds product and sum; a fused product is allowed too.

## 2. Are the assumptions true of real chips and libraries?
- **Sums** (`Sum32`, `Op32`). Nearest, cut off, rounding to odd, fused products, two or eight products at once, and adders with more bits all fit; partial sums in 16 bits do not, as it should be. The makers' texts that I know say the same as
  the project's list of chips. Which instruction the library takes was observed on the L4, the EPYC and the Neoverse-V2; for the others it is inferred.
- **Single operations** (`Ieee32`): on every result of two runs, on three chips, exact. A 64-bit result rounded to 32 bits is the same number, so wider registers do no harm. PyTorch's compiler may fuse operations; then the lines need not hold.
- **The last step to 16 bits** to the nearest number is tested, not promised: the manual of oneDNN promises one of the two neighbours.
- **`Lib`**: the fields are used at few arguments. In run W the inverse root is asked at 7 numbers, the exponential at 0, -0.693 and -128. Every function gave one result for one argument through the whole run, and one number `root` was enough.

## 3. Assumed twice, or hidden?
- **The drawing.** `CanTake` contains the assumption that a token with probability 0 is never drawn. On an ordinary processor this is not strictly true (PyTorch 2.9.1, chance 5.3 x 10^-11 a token; I made it happen: `draw_zero.py`). The comment
  says it now.
- **Finite numbers**: two fields (`finite` in `LibGoes`, first line of `LibStep`). In 1.9 billion numbers through all 43 layers none was infinite.
- Products with a stored 0, heads without an output row and the original columns are left out of the sums. That is right if the other factor is finite; say it once.
- `Bits24 (exp x)` in the field `bits` is not used. No field follows from another.
- Inside SiLU, sigmoid and softmax infinite numbers and -0 occur. They stay inside functions that are assumed by their values, so rational numbers are enough.

## 4. Does a recorded run meet `LibRuns`? Every operator, every result, computed again exactly (`lines32.py`, `all43.py`)
| run | chips | results | against their line |
|---|---|---|---|
| W, 160 instructions, 272 tokens | Intel Xeon; AMD EPYC with 16-bit dot products; the same without them (AVX2); L4; L4 with PyTorch's default setting for sums | 8,415,628,320 on each | 0 wrong |
| six more programs, three of them behind tool calls of 60, 70 and 80 tokens; 1,721 tokens | AMD EPYC with 16-bit dot products | 53,247,413,010 | 0 wrong |
| a second program with loads from the text buffer, 311 tokens | Intel Xeon; AMD EPYC with 16-bit dot products; L4 | 9,622,280,910 on each | 0 wrong |
| W behind a tool call of 80 tokens, first 60 tokens | Intel Xeon; AMD EPYC with 16-bit dot products; L4 | 1,856,388,600 on each | 0 wrong; 120 squares of very small counters became 0, as `Lim` allows |
| all 43 layers, last norm, scores, choice at seven temperatures, 24 tokens | L4 | 1,887,505,680 | 0 wrong, also in the heads that the definition leaves open |
For single operations the result is the nearest number, ties to even. For every sum I show an order and roundings that give exactly the machine's result: the exact sum rounded once to 32 bits (norms, step); for rows the exact sum
itself, or rounded once, or the terms from left to right; for 1,319 of the 22,272 means inside the heads of the original layers (about which the definition says nothing) lanes that are joined from left to right or as a tree. All results that are not
0 lie between 2^-117 and 2^80, the products in rows between 2^-87 and 2^74.

## 5. What the paper may say, and what not
May: "The theorem assumes that the library adds in 32 bits, in any order, that single operations are rounded as IEEE 754 asks, that the last step to 16 bits goes to the nearest number, and a few values of four functions, each tested for every
input. Everything else about rounding is proven."
Must not: "one assumption about sums": the write needs nearest and even (planted error `ties_to_any_side`); "proven for PyTorch" or "for every chip"; "each of the 86 operations is one line" (67 are); "tested for every input"
without the chips.

## 6. The fourth memory region
The official text differs from the one of the earlier reports, which had three regions, in this region only (I compared all 128 files). I executed the official model with its four regions on 1,713 programs, 115,892 steps with 15,643 loads from the text buffer, at its first and last word,
in every width, aligned or not, against my emulator, whose tokens the published layers print: 0 different (`official_text.txt`). Stores and jumps into the region are faults on both sides. A load from the empty half of the page succeeds
in the official model and is a fault in the processor; `NoPriv` leaves it out. The existence theorem asks that the rows 0 and 81 to 127 of the buffer are 0 (`RowsEmpty`).

## 7. Tool calls longer than 80 tokens: one counter goes below the range
Measured on the published layers (`counters.txt`): three of the four counters stand still at ordinary text. The count of caught tokens halves at every token inside an open tool call. In the state it is below 2^-126 from the 134th token on and 0 from
the 157th; behind the norm it is 2^-37 smaller. Then the bound of `KeptC`, which is relative, is false. With 80 tokens this cannot happen; a theorem about longer tool calls needs an absolute bound.
