# A search for errors over all values

Object: the RISC-V machine in layers 0 to 10 of the published file `Qwen3.5-4B-Qwenputer` (weight files pinned by checksum in the plan).
Question: is there any value of the registers, the immediate, the addresses, the memory words, the program counter or the counters for which
the published weights, in exact arithmetic, print another token than the RISC-V manual requires? Instructions: RV32I, M, Zba.

**Answer.** No wrong result for a valid program, for any value and for runs of any length. One missing fault: a program that runs past the
last word of the code memory goes on at its first word (`programs/past_the_end.txt`). Every row: `TABLE.md`.

## What is checked, and how

"Exact arithmetic": sums and products are exact, the activation is max(x, 0), a write gate is 0 or 1, a decay is 1, 1/2 or 0, a read is
divided by its constant part. That the real model behaves like this is part (a) of the test, not of this folder.

1. **The circuit is the file.** `read_file.py` (numpy only) reads the weights; `export_named.py` runs the public generator only to get names;
   `check_named.py` (without the generator) shows that all 1,046,109 non-zero numbers of the 11 layers are used exactly once by the named
   circuit, and that all 478,656 embedding rows equal their definition. Format: `named/FORMAT.md`.
2. **Formulas without interpretation.** `sym.py` never assumes that a unit "is an AND gate". A unit adds coef * a * max(b, 0). All units of a
   value whose b reads the same integer sum s are taken together; their total is tabulated for every integer s that the sum can take, and
   turned into a decision graph over the partial sums (`aig.py`). If a value is a sum of several terms, the solver must prove that it is 0
   or 1 for all inputs before one literal takes its place. These side conditions are kept as goals beside the main question.
3. **Every instruction** (`logic.py`). Free: the instruction's fields (rd, rs1, rs2, immediate), the three register values that the ports
   deliver, the word index w (16 bits), the memory words of the three data memories, the token before (its kind and payload), the quotient
   register and the digit registers. The bytes of the decoded word go through the decoder's units. Compared: the 21 bits of the predicted
   token's code with the record that `spec.py` requires, at every position of the record, with and without a refresh due; and what the
   heads take from the instruction: address, store data, link.
   `spec.py` is written from the manual. `isa.h` is a second writing (C++); `spec_check.py`: 78,000 records, 0 different.
4. **Multiplication and division** (`muldiv.py`), cut where the circuit is cut. See below.
5. **State** (`tables.py`): for all 65,536 code words, 8,192 memory words, 32,768 read-only words, 128 text rows, 31 registers: which cells reach
   which outputs, and which row a token writes with what; the counters for every count below 100; the program counter for all 65,536 x 64
   pairs; the decoder for all 256 values of each byte.
6. **Runs of any length** (`invariant.py`). The invariant is written at the top of the file. Which tokens can open which write gate (103 heads x
   18 kinds of token), the graph of positions (570 nodes between records, 661,989 steps: n <= 63, j <= 11, v <= 9), and that each of the
   1,521 reachable positions was checked in step 3.
7. **Ranges** (`rows.py`): `RANGES.tsv` has lowest, highest, step and significant bits of all 2,918 circuit values (and of 36 half sums), `ROWS.tsv` the
   same for the results of all 148,126 stored rows, with the sum of |weight| * largest |input|; `PRODUCTS.tsv` for gate * up; `STATE.tsv` for the
   numbers in the state rows. They hold at every position of a run and at text tokens in front of the start. (`ranges.py` is a first, smaller version.)
   `corr.py` (`CORR.md`, `CORR.tsv`) adds the few facts between values that plain interval arithmetic needs to bound every stored row.
8. **The host's pre-decoder** (`decoder.py`): the public function `ref.rom_word` against `isa.h` for all 2^32 instruction words, each at one scattered
   program counter; all branch offsets at all program counters, all jump offsets at 256, all upper immediates at all 64 upper parts. They
   differ only on the machine's own instructions (opcodes 0x0B and 0x2B, 4,358,144 words) and on 1,024 reads of counter and misa registers.
9. **Kept answers** (`proofs.sh`): each instruction's goals as one CNF file; CaDiCaL answers "unsatisfiable", its DRAT proof is checked by
   drat-trim (`results/proofs.tsv`: 55 of 55; formulas in `results/cnf.tar.xz`, proofs in `results/proofs/`).
10. **What the host writes** (`loader_check.py`, `LOADER.md`): the states that the public host code and the real runs start from, row by row against the
   hypothesis of the Lean theorem (`proofs/src/Chip/Written.lean`): 2,595 states, no difference, except for tool calls of more than 80 tokens, which the theorem leaves out.
   `LONGCALLS.md` (`longcalls.py`) tests such calls on the published model: up to 400 tokens nothing goes wrong, only text is lost.

## The argument that joins the parts (not checked by a program)

**One step.** Let the state satisfy the invariant behind a token. By 5 the heads deliver x[rs1], x[rs2], x[rd slot], the memory word at the address,
the decoded word at w and the digits so far. By 3 and 4 the next token is the one of the reference's record. By 5 and 6 this token changes
exactly the rows that the reference changes (at the record's last token) and the counters, so the invariant holds again. The start state
satisfies it. Hence, by induction, the printed tokens are the reference's records for ever, as long as w = anchor + n stays below 65,536.

**Multiplication.** With a_i, b_j the hex digits, p_ij = a_i b_j = lo_ij + 16 hi_ij. The columns S_k are read from the file as linear forms; with weights
16^k their sum is, coefficient by coefficient, sum p_ij 16^(i+j) + 2^32 (sum (ca_j + cb_j) 16^j + plus1) = A B + 2^32 (a31 (2^32 - B) + b31 (2^32 - A)),
that is A' B' mod 2^64 for the signed or unsigned readings A', B' of the operands. Each column is c_k = floor(S_k / 16) and a digit; digit plus lower
carry lies in 0..30; the last addition is right for all such sixteen numbers (solver). So the 64 result bits are A' B' mod 2^64.

**Division.** |b| = b' + s_b with b' = b or its complement. Behind the digits q_k0 .. q_(k-1) let Q be the number they spell, N = |a| >> 4 (7 - k). For b != 0
the invariant is Q = floor(floor(|a| / 16^(8-k)) / |b|): it holds at k = k0 (Q = 0) because |a| < 16^(8-k0) |b| (all pairs of sizes checked). Then
D = N - 16 Q |b| lies in [0, 16 |b|), and the next digit is floor(D / |b|) = number of m in 1..15 with D - m |b| >= 0. The ten columns with weights 16^i give
D - m |b| mod 2^40 (forms from the file, offsets add up to 0 mod 2^40); since |D - m |b|| < 2^39 bit 39 is the sign; the solver shows that the circuit's
bit is bit 39 of the sum for all digit sums. For b = 0 all fifteen comparisons hold, so every digit is 15. Sign, signed quotient and
a - (+-Q) b mod 2^32 are solver and form steps. In instructions that do not divide, the fifteen signs are still computed; they form a sequence
with at most one change (15 steps of |b| <= 2^32 are shorter than 2^39), and `logic.py` uses only that.

## Can the check fail? (`controls.py`)

One unit is changed on purpose (constant, coefficient, a literal dropped or negated), `logic.py` judges the changed circuit, and the exact evaluator
(`run_exact.cpp`, plain arithmetic on all 42,114 units, no solver) runs it. 533 controls were decided: 140 "difference", 131 of them confirmed by
running the solver's own example, the other 9 concern a value that feeds a head or a free cut value and need not change a token;
389 "no difference", and in none of them did 400 border and random states each show one. 234 further controls were given up after 40 seconds.
An earlier round found a gap in this check itself: the address bits that select the memory row were not compared. They are now.

## Repeat it

```
python3 -I read_file.py MODEL_DIR file.npz ; python3 export_named.py GENERATOR_DIR MODEL_DIR named ; python3 -I check_named.py file.npz named
python logic.py named out1                 # 52 instructions, about 2 minutes on one core; out1/OP.json, out1/OP.cnf
python muldiv.py named out_muldiv.json     # 10 seconds
python tables.py named out_tables.json     # 2 minutes
python invariant.py named out1 out_invariant.json GENERATOR_DIR
RANGES=seen1.txt ./run_exact circuit.txt fuzz 21000 40 3000     # lowest and highest values seen, for the last two columns
python rows.py named layers.npz OUT 12 seen*.txt   # RANGES.tsv, ROWS.tsv, PRODUCTS.tsv, STATE.tsv: 90 seconds on 12 cores
bash proofs.sh BIN proofs out1/*.cnf out_muldiv.mul_sum.cnf out_muldiv.div_sign.cnf out_tables.pc.cnf
python compile_circuit.py named circuit.txt
g++ -O2 -march=native -frounding-math -fno-fast-math -ffp-contract=off -o run_exact run_exact.cpp
./run_exact circuit.txt prog programs/past_the_end.txt v ; ./run_exact circuit.txt edge 0 1 ; ./run_exact circuit.txt fuzz 1 60 4000
python corr.py named layers.npz RANGES.tsv OUT     # CORR.tsv, SPECIAL.tsv: 3 minutes, no solver needed
python spec_check.py circuit.txt ./run_exact work 1500 ; python controls.py named circuit.txt ./run_exact work 1 60
g++ -O2 -shared -fPIC -o predecode.so predecode_lib.cpp ; python decoder.py GENERATOR_DIR ./predecode.so dec.json 24
```

Program files for `run_exact prog`: lines `pc HEX`, `n N` (instructions since the last jump), `reg R HEX`, `code ADDRESS WORD`, `ram`, `rodata`, `text`.

Tools: Python 3.12.3, numpy 2.6.0, python-sat 1.9.dev28 (its CaDiCaL 1.9.5 answers inside `logic.py`), CaDiCaL 3.1.1 (source archive sha256
dad0837f6b49d6ede0f4f50fa91df4dee3b7a217ba069a23f16304916f99cdee) and drat-trim (archive cbd042e18768af77045edf55bd0f03ed062ec51be3230266fa049a770b7a5ba1) for the
kept proofs, g++ 13. Installed but not used: z3 5.5.0, bitwuzla 0.11.1, Kissat 4.0.5. Generator: commit 0cab5703 of the public repository.

## Limits

- Exact arithmetic only, one sequence at a time.
- The step "the start state satisfies the invariant" is tested on six random machine states written by the public host code, not proved.
- Environment calls, counter registers, reserved encodings of opcode 0x0F, the machine's own long-number instructions and the text bridge are outside.
- Seen on the way, outside the claim: `ecall` with a7 = 1 and (a0 mod 512) from 260 to 511 prints a BYTE token whose echo is a code that no token has.
