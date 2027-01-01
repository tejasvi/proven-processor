# A processor on which the rule for sums does not hold: 15 x 15 = 226

**Where.** ARM Neoverse-V2 (64-bit Linux, 8 cores), PyTorch 2.9.1 in its official build for ARM processors (oneDNN 3.7.1, matrix kernel `gemm:acl`), transformers 5.27.1, default settings.

**What is different.** `torch.nn.functional.linear` with 16-bit weights and inputs adds the products of a row in blocks of columns: a row of C numbers is cut into n = ceil(C / 680) blocks of
ceil(C / n) columns, rounded up to a multiple of 4 (3,968 columns: blocks of 664; 4,096: 588; 9,216: 660). Behind every block the running sum is stored as a 16-bit number, with 8 significant bits.
The rule for sums asks for a running sum with 24. One token and many tokens in one call behave alike. An imitation of this (`tests/blockwise.py`; for whole programs `--blocks 680` in `run_real.py`)
agrees with the processor wherever both were run: in the eight programs below all 356 tokens are the same, and so are the 8,088 numbers that differ from the exact circuit, counted layer by layer; with
recorded inputs the same 806 units give wrong numbers, each equally often (counted for errors above 1/200: 3,869 cases on the processor and in the imitation).

**Smallest case.** 8 rows of 681 columns, all inputs 1, weights 256, 1 and -256 in columns 0, 340 and 680: the result is 0, the sum is 1. With 680 columns it is right.

**In the model.** With the inputs of 108 positions of recorded runs, 61,019 of 10,948,608 gate rows of the eleven machine layers come out wrong on the processor (rows of all other matrices: 0). The
imitation has the same 61,019 and shows what follows: 3,871 units give a wrong number, 3,781 of them open with another number, 47 open that should stay closed, 43 stay closed that should open. Example,
read on the processor: second layer (number 1 counted from 0), gate row 737: 384 instead of 256.

**Smallest program.** From address 0x40000, all registers 0:

| address | instruction | word | right token | token of the model on this processor |
|---|---|---|---|---|
| 0x40000 | `addi x5, x0, 15` | 00f00293 | 15 | 15 |
| 0x40004 | `mul x7, x5, x5` | 025283b3 | 225 | **226** |

This is the published model with all 43 layers, greedy, one token at a time, in the default setting. With oneDNN switched off, and with PyTorch 2.16.0, the same model with all 43 layers gives 225.
A program of 17 instructions that prints the product as decimal digits prints `226` in the default setting (`tests/fifteen.py`).
*The first wrong number that matters:* eighth layer, feed-forward part, gate rows 21, 22 and 201 (bits 0 and 1 of the lowest hexadecimal digit of the product). Their sum is
128 (-33 - 224 + 32 + 225) = 0, where 225 is 15 x 15 and 224 is 16 times its upper digit. Behind the fifth block the running sum is -257 x 128, which needs 9 significant bits and is stored as
-256 x 128. So the result is 128, the three units open, and the digit 1 becomes 2. (The products and the result 128 were read from the running model on the processor,
`results/machine/neoverse_v2/where15.json`; the running sum inside the library follows from the block length.) In the imitation 16 of the 4,096 products of two numbers below 64 are wrong, and no sum or difference of such numbers.

**Whole programs** (eight of the recorded programs, first 61 positions each, 11 machine layers, last norm and output head; the next token is the winner over the whole vocabulary). First wrong token of
each program, where the start token is number 1:

| program | default setting | oneDNN off | matrix products in 32 bits | PyTorch 2.16.0 |
|---|---|---|---|---|
| random arithmetic | 2 | none | none | none |
| random memory use | 6 | none | none | none |
| random divisions | 12 | none | none | none |
| random mixture | 2 | none | none | none |
| random jumps | 3 | none | none | none |
| long numbers | 2 | none | none | none |
| greatest common divisor | none | none | none | none |
| long straight code | 2 | none | none | none |
| positions run | 356 | 488 | 488 | 488 |
| numbers that differ from the exact circuit | 8,088 of 5,513,728 | 0 of 7,558,144 | 0 of 7,558,144 | 0 of 7,558,144 |

In the imitation, with the right tokens in front, 569 of the 601 recorded programs get at least one wrong token; the other 32 are short.

**What avoids it, and what does not.**

| setting | smallest case | all rule tests | the model |
|---|---|---|---|
| `torch.backends.mkldnn.enabled = False` | right | pass | right |
| matrix products in 32 bits, results rounded to 16 (`--wide`) | right | pass | right |
| PyTorch 2.12.0 and later, one token at a time (tried: 2.12.0, 2.12.1, 2.14.1, 2.16.0; 2.12.0 takes another kernel, `gemm:jit:bf16`) | right | pass (2.12.0, 2.16.0) | right (2.12.0, 2.16.0: 488 positions each) |
| PyTorch 2.6.0, 2.7.1, 2.8.0, 2.10.0, 2.11.0 | wrong | the rule for sums fails; with the recorded inputs 61,019 gate rows are wrong in each of them, as many as with 2.9.1 | not run |
| `ONEDNN_DEFAULT_FPMATH_MODE=STRICT`, `BF16` or `ANY` | wrong | the rule for sums fails (STRICT) | not run |
| `ONEDNN_MAX_CPU_ISA=ASIMD`, `SVE_128` or `SVE_256` | wrong | the rule for sums fails (ASIMD) | not run |

All other rules hold on this processor in every full test (default setting, oneDNN off, 32-bit products, PyTorch 2.11.0, 2.12.0 and 2.16.0). An older ARM processor without 16-bit instructions (Neoverse-N1) keeps all rules with PyTorch 2.9.1, and the model is right there.

**Found later: with PyTorch 2.12 and 2.13 the fault comes back when a call has two rows of input or more; from 2.14 on it is repaired.** Measured on a Neoverse-V2 with the official builds, the smallest case and 1,843,200 random rows for each of seven versions (`../chips/CHIPS.md`, results in `../chips/results/arm/`):

| PyTorch | one row of input | two rows and more |
|---|---|---|
| 2.9.1, 2.11.0 | wrong | wrong |
| 2.12.0, 2.12.1, 2.13.0 | right | wrong |
| 2.14.0, 2.14.1, 2.15.0, 2.16.0 | right | right |
| oneDNN switched off | right in each of these versions | right |

The cause lies in the Arm Compute Library, which oneDNN calls. Up to version 52.6 it cut such products into blocks without a 32-bit buffer for the partial sums; version 53 repairs this, and PyTorch has it from 2.14.0 on.

**Not tested:** other ARM processors with 16-bit instructions (Neoverse-V1, N2, Apple, ...), builds of PyTorch other than the official ones, other libraries for running the model.

**How to repeat:** `python ../machine/check_machine.py --device cpu` (one minute); `python tests/fifteen.py P.jsonl`, then `run_real.py MODEL_DIR P.jsonl OUT --full --device cpu` (19 GB of memory).
`python tests/blockwise.py compare` shows where the blocks end.
Files: `results/neoverse_v2.*.json` (rules), `results/machine/RUNS.tsv` and `results/machine/neoverse_v2/` (programs, wrong units), `results/machine/fifteen.tsv`, `results/machine/neoverse_v2.imitation_*`.
The smallest case, the block lengths and the names of the kernels were copied from the printed output, because the machine was rented and is gone: `results/machine/PRINTED.md`.
