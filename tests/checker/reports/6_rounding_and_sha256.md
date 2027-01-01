# Fifth check: attack on the theorem with rounding ("the published model, as it runs, runs RISC-V programs as the official model does")

Version: an earlier state of the proof, in which seven rules about the arithmetic were assumed (list of checksums ffc00b14..., `RiscvFloat.lean` 56a091a9...). Theorems: `published_model_runs_riscv`, `published_model_ends_riscv`, `published_model_serves_riscv`,
`published_run_exists`, and `published_model_hashes` (section 6). Programs in `code/theorem/`, results in `data/theorem/round/`.

## Verdict: PASS
The theorems are true as they stand. They assume the three standard axioms and, as hypotheses, rules for the arithmetic. Every operation of the published layer code is in their definition of a run, in the
order of the code and with its roundings. Recorded runs of the eleven added layers, and of the 32 original ones at 24 tokens, keep every rule; two whole runs through all 43 layers write the right tokens. One statement had said more than was proven (`HoldsRun` left out the counter of instructions, while the text
said "program counter, bit for bit"); it is repaired in this version. The paper's table of rules had left things out (section 4); they stand in it now.

## 1. Kernels and axioms (`data/round/kernels.txt`)
| what | result |
|---|---|
| build from nothing, by me: the 345 modules of an earlier state; the 356 under the frozen theorems; then the whole archive of that state, all 363 files and the official model (`build_and_check.sh`, 10 minutes) | no error; from the archive the same export of the frozen theorems, byte for byte |
| axioms, by my own walk over the export | propext, Classical.choice, Quot.sound for all theorems; no `sorry`, nothing unsafe or partial |
| nanoda 0.4.17 from an empty environment | the state before the repair of `HoldsRun`: accepts 37,612 declarations; that state: accepts 38,154 declarations (rc 0, 945 s, 84 GB); **its whole archive, 24 theorems and three more: accepts 38,401 declarations (rc 0, 864 s, 86 GB)** |
| Lean's own kernel from an empty environment | that state: accepts the whole export (rc 0, 3,679 s, 28 GB); **its whole archive, the same 27 theorems: accepts the whole export (rc 0, 3,743 s, 28 GB)** |
| eleven planted changes, one rule each (bound and exactness of sums, a tie, tail of SiLU, factor of the norm, epsilon of the last norm, write, halving, read of two rows, temperature 70, memory before the start) | all stop the build; the unchanged control builds (`planted.txt`). So every rule is used |

## 2. Is every operation there?
I read `modeling_qwen3_5.py` of transformers 5.27.1 first and wrote my own list, one token at a time: embedding; norm (square, mean, epsilon, inverse root, product, gain, rounding); four projections; convolution with its
memory; SiLU; sigmoid of the write gate; decay from softplus and exponential; norms of query and key and the division by the root of 128; decay, write, read in 32 bits; rounding of the read; norm of the head; **rounding
before the gate**; gate; rounding; output rows; sum with the stream; second norm; two rows, SiLU, product, down rows, sum; the 32 original layers; last norm with gains; scores; sampler. `FAt`, `AttRun`, `HeadRun`, `FFRun`, `Goes`,
`ScoresF` and `CanTake` have all of them in this order. Then I compared with the project's own list of 25 operations: the same. Simplifications, all harmless here:
- One function `silu` stands for two in the code (16-bit result, 32-bit result). They differ only between -128 and 128, where no gate of a run stands.
- `Runs` has 0 in the 2,560 original columns at every position, so N must end at the last machine token. The first token of a conversation takes another path in the code (the kernel for blocks); it lies before the start token.

## 3. Is each hypothesis met by the published model? Recorded runs, every number, exact arithmetic
The run has 160 instructions, 272 tokens. A second program, 311 tokens, also loads from the text buffer. Both go through the eleven layers; the 32 original layers and the scores have a line of their own. The recorder keeps every 16-bit number of the eleven layers and checks the 32-bit states on the spot; another program, with its own reader of the file, checks each rule with whole numbers.
| hypothesis | checked in run W | processor (AVX512) | graphics card (L4); in brackets the second program |
|---|---|---|---|
| sums (`RowRule`): rows, convolutions, single products, sums with the stream | 199,143,104 | 0 violations; 27,230 gate rows were not exact in 32 bits and stayed inside the bound | 0 (227,604,992: 0) |
| norms (`NormRule`) | 6,006 streams, 53,508 heads | 0 | 0 (0) |
| write to the state (`StateRule`) | 867,742,048 entries | 0; no case outside the rule | 0, no case outside (991,892,259: 0) |
| read (`ReadRule`) | 6,823,936 numbers | 0; no case outside the rule | 0, no case outside (7,802,368: 0) |
| SiLU, sigmoid (`Arith`) | 64,486,400 and 95,744 | 0; none between -128 and 128 except 0 | 0 (0) |
| `Before3` | the text token before the start and the two empty places | exact and short; by computation also at 6,464 text positions, 138,607,552 rows, all short; of 2,473,338 looked at, all exact in 32 bits | exact and short |
| `StartsFrom`, `HoldsRun` | 20 states for the tables (`loaded_again.txt`), 16 states behind records for the counters | 0 wrong rows; 64 counter rows, all exactly 128 / 2^n | same states |
| the 32 original layers, last norm, scores (`Goes`, `ScoresF`) | 10 machine tokens behind 5 text tokens; 4,786,560 scores | 0; largest gate -1,020, nothing infinite; the best token leads by at least 16,384 | 24 machine tokens, 11,487,744 scores: the same, 0 |
| the whole model, all 43 layers, greedy over all 478,656 rows (`real43.py`) | behind 18 text tokens: a mixed program of 151 words, 325 tokens; a SHA-256 message of 55 bytes, 11,385 tokens | not run | all tokens as my emulator says, the right one leads by at least 16,384; at the end the registers (three copies) and all 8,192 words of memory are right; the states of the 24 original recurrent layers (12,582,912 numbers) are unchanged, bit for bit (`l4_43_layers.txt`) |
| sampler (`SamplerRules`, `CanTake`) | softmax in 32 bits at temperatures 2^-16, 0.01, 1, 10, 60 | the right token has probability 1, all others exactly 0 | behind each of the 24 tokens: the same |
| all at once | `published_run_exists`, for every program (with true rounding and a made-up sampler) | theorem | |

**The rules by themselves** (`prims.py`): on the L4, SiLU and sigmoid at all 65,280 finite 16-bit numbers; rounding of all 4,278,190,080 finite 32-bit numbers; sums and products of all
4,194,893,824 pairs of 16-bit numbers below 2^126; key and query with one or two places of 128; decay for 0, 110, 238; the write with 200,000 old numbers: 0 violations; samples of the same on the processor: 0.
(A first version of this test gave false alarms: `torch.ldexp` is not exact on the card. It uses whole numbers now.) By hand: the bound for sums holds for any order of adding in 32 bits with a factor of 2 to spare; the bound of the norm (1/4,096) is only just above the worst case of adding 3,968
squares one after the other (1/4,229), so it must not be made smaller; the write needs 128 times the computed inverse root of 16,384 to be exactly 1.

## 4. What is assumed beside the table of rules (the paper names it now)
1. Norm: the epsilon 10^-6 (it matters in the last norm) and the stored gains. Write: a key of zeros chooses no row; which decay number keeps, halves, clears. Read: nothing chosen gives 0; no negative numbers.
2. The sum rule is false in general if a library may round partial sums to 16 bits. PyTorch allows that on CUDA unless a switch is set. On the L4 run W keeps every rule with the default as well, one token at a time (199,143,104 sums: 0 violations); the project's own tests found the rule broken there with many tokens or several programs in one call.
3. `Before3` and "what the original layers read is finite" are hypotheses.
4. Facts of the file that programs check and Lean does not: norm weights 0 and head norm weights 1 in the eleven layers, `A_log` 0, `dt_bias` -110, no number in the original columns; and that the numbers in Lean are those of the file.
5. Nothing is said about several sequences at once, a prompt read in one call, or later calls of a conversation with rounding (those are proven in exact arithmetic only).

## 5. What I could not check
Other graphics cards and processors (the project tested the rules on nine kinds, I on two); the inside of the matrix library (I see its results, not its order of adding); the proofs themselves, which rest on the kernels.

## 6. The SHA-256 theorem
`published_model_hashes`: for every message of at most 55 bytes the last eight numbers that the running model writes are its digest. **PASS.**
- `Spec.lean` is FIPS 180-4, read line by line; the constants are the roots of the primes (computed again); evaluated in Lean on 724 messages of 0 to 1,180 bytes against hashlib: 0 different.
- The 136 words in Lean are what my own assembler makes of the program's text. On my own emulator, 460 messages (every length from 0 to 55, all other memory and registers random): digest right, always 4,733 instructions, the last
  eight numbers read from the tokens are the digest, 10,828 to 11,468 tokens (the theorem allows 61,540).
- `Starts` asks for the program, the constants, the padded message and the program counter, nothing else. `hash_run_exists` shows that all conditions can hold at once. On the published file (L4, my own host code, registers and other memory random): one message of 55 bytes through all 43 layers, 11,385 tokens; seven more of 0, 3, 54 and 55 bytes through the eleven added layers and the output rows alone, one by itself, six side by side: all tokens as my emulator says, all eight digests right (`l4_43_layers.txt`, `sha_model.txt`).
- To say with it: one block only, so at most 55 bytes; the message is padded before the program starts; "writes" means tokens of the trace, not printed text.

## 7. One assumption that is not strictly true on a processor
`CanTake` says that a token with probability 0 is never drawn. PyTorch's `torch.multinomial` divides the probabilities by random numbers and takes the greatest quotient. On a processor such a number is exactly 0 with a chance of 2^-53
(PyTorch 2.9.1, `aten/src/ATen/native/Distributions.cpp`, lines 615 to 619, says so); then 0/0 is no number, and that token is drawn. `draw_zero.py` sets the state of the random generator so that this happens: with 478,656 tokens
token 5 was drawn, whose probability is 0 (`data/theorem/draw_zero.txt`). That is about one token in 20 billion. Graphics cards keep the numbers away from 0, and taking the greatest score draws nothing. The theorem is not touched; the
paper names it in its limits.

## Sentences that the paper must not say
- "Whatever the hardware": only on a machine that keeps the rules, one token at a time, one sequence.
- "The theorem holds for PyTorch's default setting" as a general sentence. "Every sampler": only temperature up to 60, top-k and top-p; penalties change the scores and are outside.
- "The model computes SHA-256", without the length, the padding and the trace.
