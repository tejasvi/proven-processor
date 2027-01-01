# The seven rules of the arithmetic, and the processors on which they hold

**In short.** The theorem of the paper assumes only what Table 1 says: 32-bit sums in any order, single operations to the nearest number, and a few values of five functions (`../chips/CHIPS.md`). From this the proof derives the
seven rules below, and then goes on with the rules alone. So the rules are not assumed; they are lemmas. But they can be tested directly, in the shapes of the model and with its stored numbers, and this was done on nine kinds of
chips. A machine on which one of them fails does not do what Table 1 says. Where this text says "the theorem holds on every machine that keeps these rules", it speaks about that second half of the proof.

The theorem about the computed model holds on every machine that keeps these rules. Each rule speaks about one operation of the published layer code (transformers 5.27.1, one token at a time; list of all
operations: `OPERATIONS.md`) on the inputs that occur there. To test your own machine with one command: `../machine/`. Test program: `tests/rules.py` (184 tests in one run); results:
`results/*.json`; all tables: `results/TABLES.md`. Every result is judged with whole numbers (`tests/rowcheck.c`) or against bounds that are far coarser than 64-bit arithmetic.

**Result.** On 8 of 9 kinds of processors all seven rules hold in every test. On the ninth, ARM Neoverse-V2 with PyTorch 2.9.1, the rule for sums fails, and the published model computes 15 x 15 = 226
there; with any of three changes of the software all rules hold on it, and the model is right (`FINDING_ROWS_ARM.md`).

## 1. The rules

Lean: folder `src/Chip` of the proofs. "Judged": results judged in one run of the test program on a graphics card (on a processor a little less); none of them breaks the rule on the eight processors.

| rule | in words | in Lean | tested with | judged |
|---|---|---|---|---|
| **rounding to 16 bits** | A number with at most 8 significant bits stays as it is. Order is kept. A number within one part in 600 of such a number becomes it. 894 becomes 896, 766 becomes 768, 511/512 and 513/512 become 1. | `Arith.rb_short`, `rb_mono`, `rb_near`, `rb_tie` | all 65,280 finite numbers of the format; both ends, the middle and points between every pair of neighbours; all numbers z 2^e with z up to 256, e from -120 to 100, and both ends of their intervals; the four ties in tensors of 1 to 64 numbers; random 32-bit numbers | 19,724,603 |
| **activation and gate** | SiLU of a 16-bit number y: y if y >= 128, 0 if y <= -128 or y = 0 (result in 16 or in 32 bits). Sigmoid: 1 if y >= 128, 0 if y <= -128. | `Arith.silu_id`, `silu_zero`, `sigm_one`, `sigm_zero` | all finite 16-bit numbers, both result formats, tensors of 1 to 9,216 numbers, inside the convolution call | 10,833,824 |
| **sum** | The result of a row, of the convolution, of a single product or of the sum with the stream is a 32-bit sum of its products, rounded. The sum is exact if all products are multiples of one power of two and their sizes add up to at most 2^24 times it. Otherwise it is off by at most n 2^-23 times the sum of the sizes, for n products that are not 0. | `RowRule`, `Exact24` | every matrix shape of the model, output head included (478,656 rows); the stored weights with the inputs of 108 positions of recorded runs and with made-up streams; rows made to break it: large products that cancel, sizes that add up to exactly 2^24, sums half-way between two results, counter marks, sizes from 2^-87 to 2^97, 3 to 12 products that nearly cancel; products and sums of two numbers for all pairs of leading bits | 78,659,197 |
| **norm** | One factor f for the whole vector, f^2 times (mean square + 10^-6) within 1/4096 of 1; every result is the rounded value of a number within 1/4096 of x f, or x f (1 + gain). | `NormRule`, `NormRuleG` | the norms of the layers (3,968 numbers), inside a head (128) and the last one with the stored gains; streams of recorded runs, made-up streams with the 62 constants 2^40, random vectors, zeros | 11,438,464 |
| **write to the state** | Key 128 in one place: a row that is not chosen keeps its number (decay number 0), half of it up to 2^-21 (110) or 0 (238). The chosen row takes the new number exactly, if this is 0, or if it is 128 or 2^24 and the old one lies between 0 and it. Closed write gate or no key: no row is chosen. | `StateRule` | 259 old numbers (0, 128, 2^24, both halved up to 100 times, with errors) against each new number and decay; random states; closed gates with any key and value; 220 whole steps of recorded runs with their states | 251,901,708 |
| **read from the state** | No chosen row: 0. One: its numbers times one factor k, k^2 128 within 2^-20 of 1, up to 2^-20, rounded. Two rows without negative numbers: a sixteenth of their sum up to 2^-20, rounded. | `ReadRule` | the same steps | 1,307,706 |
| **choice of the token** | The arguments (score - largest score) / T: 0 for the largest score, never above 0, right up to 2^-20 of the two sizes over T. The exponential: 1 at 0, between 0 and 1 below, exactly 0 from -128 down. The normalisation keeps an exact 0. A token with probability 0 is never drawn. | `SamplerRules` (S1 to S7), `CanTake` | the library's own steps (temperature, top-k, top-p, softmax, `torch.multinomial`), temperatures from 2^-16 to 60; **all** 1,015,021,568 numbers of 32 bits from -128 down and all 1,124,073,472 from 0 to -128 as arguments inside the softmax; 39,000 draws on a graphics card, each over 478,656 tokens | 4,430,681,119 |

Two remarks. (a) *Exact sums.* In one run on a graphics card 16,639,323 rows fulfil the condition of the sum rule (on a processor 15,255,819); all of them came out as the rounded true sum, on all eight processors. (b) *Range.* The rules name no limits for
the size of a product. The machine needs none: by the range tables of the search over all values (`ROWS.tsv` of the search) the products of its rows lie between 2^-87 and 2^89, and normed numbers that
are not 0 are at least 2^-117, far inside the range of 32-bit numbers (2^-126 to 2^128), so nothing is flushed to 0 and nothing overflows.
(c) *The draw on a processor.* "A token with probability 0 is never drawn" was tested on a graphics card, where PyTorch keeps its random numbers away from 0. On a processor it does not: a random number is exactly 0 with a chance of 2^-53,
and then a token with probability 0 can be drawn, about once in 20 billion tokens with this vocabulary (`../checker/code/theorem/draw_zero.py`, `../checker/data/theorem/draw_zero.txt`; PyTorch 2.9.1, `aten/src/ATen/native/Distributions.cpp`, lines 615 to 619, says so itself).

## 2. The processors

Software everywhere: transformers 5.27.1. "Tests" and "results judged" count all runs of the row together; every full run has 184 tests of all seven rules. "The machine": recorded programs on the published layers, one token at a time (on the
graphics cards with the recurrent step of the library itself and the setting for 16-bit sums off), all 1,408 machine columns after each of the 11 layers
compared with the exact circuit, and every next token with an independent emulator.

| processor | kind | PyTorch | ways of running that were tested | tests | results judged | rules that hold | the machine: positions | numbers compared | differences |
|---|---|---|---|---|---|---|---|---|---|
| NVIDIA L4 | graphics card, 2023 | 2.9.1 | library's own recurrent step; flash-linear-attention 0.6.2 and 0.5.2; setting for 16-bit sums off and at PyTorch's default, on | 736 | 19,431,919,092 | 7 of 7 | 196,022 | 3,035,988,736 | 0 |
| NVIDIA A100 | graphics card, 2020 | 2.9.1 | the same four | 736 | 19,431,919,092 | 7 of 7 | 12,983 | 201,080,704 | 0 |
| NVIDIA T4 | graphics card, 2018, without units for bfloat16 | 2.9.1 | the same four | 736 | 19,431,919,092 | 7 of 7 | 12,983 | 201,080,704 | 0 |
| Intel Sapphire Rapids | processor with 16-bit matrix unit (AMX) | 2.9.1 | default | 184 | 4,855,042,847 | 7 of 7 | 3,011 | 46,634,368 | 0 |
| Intel Cascade Lake | processor, AVX-512 | 2.9.1 | default | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| Intel Haswell | processor, AVX2 only | 2.9.1 | default | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| AMD EPYC Genoa | processor, AVX-512 with 16-bit dot products | 2.9.1 | default | 184 | 4,855,042,847 | 7 of 7 | 5,024 | 77,811,712 | 0 |
| ARM Neoverse-N1 | processor without 16-bit instructions | 2.9.1 | default | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| ARM Neoverse-V2 | processor with 16-bit instructions | 2.9.1 | default | 184 | 4,855,042,847 | **6 of 7; sum fails** (217,438 wrong results) | 356 | 5,513,728 | **8,088; 7 of 8 programs go wrong** |
| ARM Neoverse-V2 |  | 2.9.1 | oneDNN off | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| ARM Neoverse-V2 |  | 2.9.1 | matrix products in 32 bits, results rounded to 16 | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| ARM Neoverse-V2 |  | 2.16.0 | default | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| ARM Neoverse-V2 |  | 2.12.0 | default | 184 | 4,855,042,847 | 7 of 7 | 488 | 7,558,144 | 0 |
| ARM Neoverse-V2 |  | 2.11.0 | default | 184 | 4,855,042,847 | **6 of 7; sum fails** (205,333 wrong results) | not run |  |  |
| ARM Neoverse-V2 |  | 2.6.0, 2.7.1, 2.8.0, 2.10.0 | default | 428 | 307,376,428 | **sum fails**; of the other rules only the activation inside the convolution was tested, it holds | not run |  |  |

The program that gives 226 on Neoverse-V2 in the default setting gives 225 on the eight other processors (`results/machine/fifteen.tsv`).

## 3. What was not tested

- Graphics cards of other makers, newer NVIDIA cards (H100 and later), TPUs, Apple processors, other ARM processors with 16-bit instructions.
- On the graphics cards: other versions of PyTorch, `torch.compile`, the kernel package causal_conv1d. Other programs that run the model (vLLM, llama.cpp, ...), other number formats, quantised weights.
- *Several tokens or programs in one call* lie outside the claim. We looked at the rule for sums there (28 kinds of call, 2 to 512 tokens or 2 to 64 programs): it holds on all eight processors with
  `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`. With PyTorch's default, True, it fails on the L4 (all four shapes with 512 tokens, 32 rows already with 64) and on the A100 (9,216 rows
  with 2 tokens or 2 programs, 3,968 rows of 9,216 from 64 on). One kernel for many tokens at once breaks the machine for another reason: `FINDING_PREFILL.md`.

## 4. How to repeat

`python tests/rules.py OUT.json --circuit ../circuit/data/circuit.npz --inputs data/recorded_inputs.npz --model MODEL_DIR` (`--device cpu`, `--default-sum`, `--no-onednn`, `--wide`; flash-linear-attention is
used if it is installed); 2 to 16 minutes. MODEL_DIR, the folder of the published weights, is needed for the stored output head only. `tests/capture.py` made the recorded inputs, `tests/table.py results` the tables;
`tests/prefill_min.py` and `tests/fifteen.py` are the two small cases, `tests/sampled.py` is the library's own sampling (4,889 tokens drawn at temperature 60 and 2,469 at temperature 1, all right:
`results/machine/sampled_a100.txt`). Two planted faults (sums of two 16-bit halves, one result one step too large) are noticed at the start of every run.
