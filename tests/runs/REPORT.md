# Part (a): the circuit is the model

**Result.** The circuit read from the published weights, run in exact arithmetic, equals the published layers on 196,022 positions: 3,035,988,736 numbers compared,
0 different. The predicted next token and the winner of the output head agree at every position. The bar of the plan (100,000 positions, 0 differences) is met.

**What was compared.** The 1,408 machine columns of the residual stream after each of the 11 machine layers, bit pattern by bit pattern. The model: stock
`Qwen3_5ForCausalLM` of transformers 5.27.1 in bfloat16 on an NVIDIA L4 (torch 2.9.1), one sequence and one token at a time, each token the model's own greedy choice.
The circuit: our own reader and interpreter (`../circuit`), started from the same states and fed the same tokens.

**Weights.** Layers 0 to 10 hold 1,046,109 non-zero numbers. 1,045,825 have a place in the circuit, 284 are constants of heads that nothing uses, 0 are left over
(`results/COUNTS.tsv`).

**Programs.** 601 of our own, 90,944 instructions: arithmetic, memory, division, jumps, faults of every kind, code across the whole 256 KB, the long-number instructions, tool-call
text, nine ordinary programs (SHA-256, sorting, a sieve, CRC-32 and others), and operands chosen for rarely used units. 589 token sequences equal the records of our own
RV32IM + Zba emulator. The other 12 differ from it for known reasons: ten programs run past the last word of the code memory, where the machine goes on at the first word instead
of stopping, and two start with digits above 9 in the long-number registers.

**Coverage.** 42,804 of the 45,070 units are open at least once. The other 2,266 can never be open; `results/NEVER_OPEN.tsv` gives each one's reason:

| units | reason |
|---|---|
| 1,975 | a threshold outside the range of the sum it tests |
| 230 | they pass on a carry that never arises |
| 61 | their conditions exclude each other (29 of these: or no text token has the bytes they ask for) |

The reasons come from upper bounds computed by `circuit/reasons.py`; one case needed a complete enumeration of 2.7 billion operand pairs. No unit called "never open" was open in any run. All 196
value heads are read and 100 are written; the other 96 hold code and read-only data and have no keys.

**Other ways to run the model.**

| way | positions | different numbers |
|---|---|---|
| all 43 layers and the output head | 8,755 | 0 |
| prefill with transformers' own kernel | 150,957 | 0 |
| eight sequences side by side | 12,983 | 0 |
| PyTorch's default setting for sums (three ways of running) | 2,516 + 12,983 + 12,983 | 0 |
| flash-linear-attention 0.6.2, one token at a time | 12,983 | 0 |
| flash-linear-attention 0.6.2, prefill | 12,983 | 6,013,665 (`../rules/FINDING_PREFILL.md`) |

**Does the comparison notice errors?** Of 19 sign changes of single weights, 15 were noticed in one short run; the other 4 weights play no part in it. One changed bit in the kept
numbers gives one difference.

**Restrictions.** One GPU model and one torch version. Each program is one run from the start token to the halt token. Printing a value from 260 to 511 has no matching echo token and is
outside the claim. The reasons for the 2,266 units are arguments of a program, not theorems.

**Repeat it:** `README.md` in this folder and in `../circuit`. A clean repeat with 34 new programs (3,225 positions) gave 0 differences.
