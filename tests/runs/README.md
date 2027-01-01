# The circuit against the real model

Programs of our own run on the published model; the exact circuit (`../circuit`) runs on the same tokens; every number is compared.

| file | what it does |
|---|---|
| `rvhost.py` | the host's side, written from the format description: instruction decoder, pre-decoded words of the code memory, initial recurrent states, token table, and an RV32IM + Zba emulator that writes the expected token records |
| `run_common.py` | the program file format |
| `gen.py` | random programs (kinds below), written while the emulator executes them |
| `ordinary.py` | ordinary programs with a small assembler: recursion, sorting, CRC-32, sieve, strings, gcd and square root, matrices, long numbers, SHA-256 |
| `gen_edge.py`, `gen_thin.py` | programs that run past the end of the code memory; one short first program |
| `run_real.py` | runs programs on the published model (GPU) and keeps the residual stream |
| `compare.py` | runs the exact circuit on the same tokens and compares |
| `explore.py`, `never.py`, `choose.py` | the circuit alone on the emulator's records: which units do programs reach; a greedy choice of programs |
| `text_bytes.py` | the first 16 bytes of every text token, from the tokenizer file |
| `summary.py`, `control.py` | one table over several runs; a test that the comparison notices planted errors |
| `check_host.py` | compares `rvhost.py` with the original project's reference code (530,007 instruction words, token table, register layout): a cross-check only |
| `show.py` | prints a run's tokens in words beside the emulator's |

## Repeat it

    python text_bytes.py MODEL_DIR/tokenizer.json text_bytes.npy
    python gen.py mix 0 8 400 progs.jsonl div 0 4 400 fault 0 26 60      # KIND FIRST_SEED COUNT TOKENS OUT [KIND ...]
    python run_real.py MODEL_DIR progs.jsonl RUN_DIR                     # one sequence at a time, first 11 layers
    python run_real.py MODEL_DIR progs.jsonl RUN_FULL --full             # all 43 layers and the output head
    python compare.py CIRCUIT_DIR MODEL_DIR progs.jsonl RUN_DIR

`CIRCUIT_DIR` holds `circuit.npz` from `../circuit/extract.py`. Needed: torch 2.9.1, transformers 5.27.1, numpy; an NVIDIA GPU with 12 GB (24 GB for
`--full`). The programs that were run are kept as files (`results/programs/`), so the generator need not be repeated.

## How a run works

1. The model is the stock `Qwen3_5ForCausalLM`, bfloat16, with its own cache and the library's own kernels (no flash-linear-attention, no
   causal-conv1d installed). `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction` is set to False, as the original project does;
   PyTorch's default (True) is run beside it.
2. A text token (the closing tag of a tool call) goes through the layers; then the host writes the machine's states into the cache: code, read-only
   data, RAM, registers, program counter, digits. From here on nothing is fed: every token is the model's own greedy choice, starting with the
   machine's start token and ending with its halt token. (Programs of the kind `text` get a tool call as text first.)
3. After each of the 11 layers the 1,408 machine columns are kept as bit patterns. The 2,560 text columns are checked on the spot: the 11 layers must
   leave them unchanged.
4. Without `--full`, the next token is the row of the embedding table whose code equals the signs of the 21 code columns after layer 11; afterwards
   the kept residuals go through the published final norm and output head, and the winner over all 478,656 tokens must be the same. With `--full`
   all 43 layers run on every token and the winner over the vocabulary is the next token.
5. `compare.py` starts the exact circuit from the same states, feeds it the model's tokens, and compares bit patterns (a minus zero counts as zero; none
   occurred). It also compares the circuit's own prediction with the next token, with the winner of the output head, and the whole token
   sequence with the emulator's records.

## Kinds of programs

`alu` arithmetic and logic; `mem` loads and stores of all widths at all lanes, all three memories; `div` division and remainder; `jump` branches, jumps, calls
and loops across the whole code memory; `digits` the long-number instructions; `mix` everything; `long` more than 63 instructions without a jump;
`cross` straight code across multiples of 128 to 32,768 words; `fault` every kind of fault; `last` a jump (or a printed digit) in the last word of the code
memory; `corner` branch targets with long carries, results that fit into few bits; `text` a tool call whose text the program reads; `scan` digit scans
from any address; `words` read-only data with small and special values; `stale` long-number instructions after a division; `hexdigits`, `hexmax` digits
above 9 in the long-number registers, which only the host can write (the emulator does not define them: only circuit and model are compared);
`pairs` operands that searches in `../circuit` chose for rarely used units.

## Where the real layers round, and why the result is exact all the same

The machine counts with powers of two: a state row holds 2^-n, where n is for example the number of instructions since the last jump. For every m a pair of
units turns 2^-n into the mark "n > m". With d = n - m their gates are 128 (7 - 2^(3-d)) and 128 (6 - 2^(3-d)), and the mark is the difference of the two units,
each divided by 128.

| d = n - m | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | ... |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| first gate, exact | 384 | 640 | 768 | 832 | 864 | 880 | 888 | 892 | 894 | 895 | 895.5 | below 896 |
| first gate, stored | 384 | 640 | 768 | 832 | 864 | 880 | 888 | 892 | **896** | **896** | **896** | **896** |
| second gate, exact | 256 | 512 | 640 | 704 | 736 | 752 | 760 | 764 | 766 | 767 | 767.5 | below 768 |
| second gate, stored | 256 | 512 | 640 | 704 | 736 | 752 | 760 | 764 | **768** | **768** | **768** | **768** |

Between 512 and 1,024 the 16-bit numbers are 4 apart. 894 lies half-way between 892 and 896, 766 half-way between 764 and 768; both ties go to the even neighbour,
896 = 224 * 4 and 768 = 192 * 4. From d = 9 on both gates are rounded up. The rounded gates differ by 896 - 768 = 128, just as the exact ones do, so the mark is 1. For
n <= m both gates are negative (-128 and -256 at n = m), the activation gives 0, and the mark is 0.

Four columns first hold a counter and then one of these marks. There a unit takes the old number away while the pair writes the new one, and the sum rounds as well:

| column | takes away | writes | example | what happens |
|---|---|---|---|---|
| 3188 | 2^-n | n > 42 | n = 44 | 7 - 6 - 2^-44 becomes 1; 2^-44 + 1 becomes 1 |
| 3189 | 2^-j (place in the record) | n > 43 | j = 9 | 1 - 2^-9 = 511/512 is a tie, becomes 1; 2^-9 + 1 = 513/512 is a tie, becomes 1 |
| 3190 | 2^-v (tokens since the last quotient digit) | n > 44 | v = 9 | the same |
| 3280 | 2^-k (captured text tokens) | k > 78 | k = 80 | 7 - 6 - 2^-80 becomes 1; 2^-80 + 1 becomes 1 |

The exact circuit gives 1 in all these cases, and so does the model. The interpreter in `../circuit` follows both computations and stops if a column ever differs. In
the main runs 382 units had such a rounded gate, at 4,230,760 places altogether. All other 16-bit numbers of the eleven layers are exact, with two harmless
exceptions: gates far below 0, which the activation turns into 0, and the numbers between a read and its norm, which carry the rounded factor 1/sqrt(128) until the
norm divides it out.

## Results (31 December 2026)

NVIDIA L4, driver 580.196.07, torch 2.9.1 (CUDA 12.9), transformers 5.27.1. "Numbers" are the 1,408 machine columns after each of the 11 layers;
"different" counts bit patterns that differ from the exact circuit. In every row the circuit's own prediction equals the model's next token.

| run (`results/compare/...`) | how the model ran | programs | positions | numbers | different |
|---|---|---|---|---|---|
| `main1`, `main2` | **one sequence, one token at a time** | 601 | 196,022 | 3,035,988,736 | **0** |
| `full1` | all 43 layers and the output head, one token at a time | 29 | 8,726 | 135,148,288 | 0 |
| `main1_chunk` | prefill: all tokens in one call, the library's own kernel | 394 | 150,957 | 2,338,022,016 | 0 |
| `t1_b8` | eight sequences side by side | 56 | 12,983 | 201,080,704 | 0 |
| `s9_default` | PyTorch's default sum setting, one token at a time | 9 | 2,516 | 38,967,808 | 0 |
| `t1_b8_default`, `t1_chunk_default` | the same, eight side by side; the same, prefill | 56, 56 | 12,983 each | 201,080,704 each | 0 |
| `t1_fla062_decode` | flash-linear-attention 0.6.2, one token at a time | 56 | 12,983 | 201,080,704 | 0 |
| `t1_fla052_prefill`, `s9_fla052_decode` | release 0.5.2, prefill; one token at a time | 56, 9 | 12,983, 2,516 | 201,080,704, 38,967,808 | 0 |
| `t1_fla062_prefill` | **flash-linear-attention 0.6.2, prefill** | 56 | 12,983 | 201,080,704 | **6,013,665** |
| `t1_fla062_one_line_prefill` | the same with one line of the kernel changed back | 56 | 12,983 | 201,080,704 | 0 |

- *Winners.* At all 195,419 positions of the main runs that belong to the machine, the published final norm and output head pick the circuit's token
  among all 478,656; in `full1` the winner after all 43 layers is the circuit's token at all 8,554 such positions.
- *Traces.* 589 of the 601 token sequences equal the records of our emulator (90,944 instructions). The other 12 are expected: ten programs run past the last
  word of the code memory, where the model goes on at the first word instead of stopping (`results/end_of_memory/`), and two start with digits above
  9 in the long-number registers.
- *Coverage* (`results/SUMMARY.json`, `UNITS_OPEN.tsv`, `HEADS_USED.tsv`, `NEVER_OPEN.tsv`). 42,804 of the 45,070 units are open at least once in the main
  runs. The other 2,266 can never open: 1,975 have a threshold outside the range of their sum, 230 belong to a carry that never arises, 61 have
  conditions that exclude each other. All 196 value heads are read; 100 are written; the 96 of the code and of the read-only data have no keys.
- *Ranges.* Every open gate is at least 128, every closed non-zero gate at most -128. The absolute values of a sum add up to at most 135,423 times the
  common power of two of its terms (the limit is 16,777,216); only the units that read a counter 2^-k (layers 0 and 1) go higher, to 14,680,065,
  or leave the exact range, where the two rules for counters apply. The squares outside the constant columns stay below 7 * 10^-11 of the limit.
- *The comparison notices errors* (`results/planted_errors.txt`): of 19 sign changes of single weights 15 were caught in one short run (4 weights play no
  part in it); one changed bit in the kept numbers gives exactly one difference.

*The one difference.* In flash-linear-attention 0.6.2 the prefill kernel multiplies the part of a read that was written in the same 64-token chunk by
the scale 1/sqrt(128) rounded to bfloat16, the older part by the scale in 32 bits (`results/kernel_one_line_change.txt`). A bit that was 1 before the chunk
and is overwritten with 0 inside it then reads as 0.000106 instead of 0. The smallest case is `minimal2`: x5 = 1 in the state, then x5 = 2 and
x6 = x5 in one call. In 4,660 of the 12,983 positions the output head then picks another token. Decoding one token at a time is not touched.

`results/runs/*.tar.zst` keep all tokens and all residual streams of `main1`, `main2` and `full1` (56 MB instead of 6.3 GB).

*Not covered.* One GPU model and one torch version. Every program is one run from the start token to the halt token; going on after a halt (a second tool
call) was not run. Printing a value from 260 to 511 is outside: no token carries such an echo, and the output head then picks the character of the
low eight bits (tried with 260, 300 and 511 on all 43 layers).
