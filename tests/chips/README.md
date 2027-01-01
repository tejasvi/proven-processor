# Tests: what the chips do

`CHIPS.md` is the result for the chips, `CHAT_TEST.md` the one for whole conversations; `CUT_OFF.md` has the short proof that a matrix unit's block addition fits the assumption on sums. The programs need PyTorch and numpy, two also transformers 5.27.1, the two in C a compiler;
only the chat tests need the model.

| program | what it asks | time |
|---|---|---|
| `functions.py OUT.json [--device cpu]` | every function in `Chip/Lib32.lean`, for every input that the file speaks about | 2 minutes on a card, 6 on 30 cores |
| `sums.py OUT.json [--device cpu] [--sum16 on]` | can every result of a 16-bit matrix product, and of a sum of 32-bit numbers, come from additions in 32 bits in some order? With known weaker adders as a control | 2 minutes |
| `ties.py OUT.json [--device cpu]` | single operations where the rounding in the middle decides: the write to the state for every 32-bit number, also through the library's own step; quotients | 1 minute |
| `quotients.py OUT.txt` | division by a temperature and the last step of a mean: one rounding or two? | 1 minute |
| `dot_x86.c` | the 16-bit dot product and the conversion to 16 bits of an x86 processor with AVX512_BF16, asked directly | 1 minute on 30 cores |
| `block_chain.c` | one block addition of NVIDIA's matrix units as a chain of 32-bit additions, each step checked with whole numbers | 5 minutes on 30 cores |
| `chat_test.py AUTHOR MODEL FIRMWARE CIRCUIT OUT [--slow]` | the author's chat program, unchanged, beside the exact interpreter, at every position of 25 conversations (`CHAT_TEST.md`) | a card with 20 GB; 30 minutes, 60 with `--slow` |
| `chat_table.py DIR` | the sums over the conversations of a folder | seconds |
| `chat_small.py AUTHOR MODEL FIRMWARE CIRCUIT DIR OUT.json 14 15` | does it matter what a chip makes of numbers below 2^-126? Without a card | 10 minutes |
| `smallest_case.py` | the smallest case of a library that stores partial sums in 16 bits, with 1 to 64 input rows | 1 minute |

`interpreter/` is the exact interpreter of `../../circuit/` with one addition: it can go on where a number falls below 2^-126 (`ex_low` in `exact.c`). The chat tests take it as CIRCUIT, with `circuit.npz` and `stfile.py` of that folder beside it.

The proofs that belong to this folder are in `proofs/src/Chip/`: `LibBlock.lean` (the published matrix unit as a definition, and that its result is a sum as the theorem assumes it), `LibBlockRange.lean` (the same with the limits of the format), `LibUnit16.lean` (a whole row, `unitRow_row`).

`results/`: the output on an NVIDIA L4 (`l4_*`), an AMD EPYC 9B14 (`epyc_*`) and an Intel Cascade Lake (`cascade_lake_*`); `arm/`: the smallest case and random rows on a Neoverse-V2 with nine versions of PyTorch (`smallest_case.txt`, `random_rows.txt`, `arm_*.json`); `chat/` and `chat_plain/`: one file per conversation, and `TOTALS.txt`; `epyc_functions_avx2_path.json` and `..._plain_path.json` are the library's two other code paths on the
EPYC (`ATEN_CPU_CAPABILITY`); `l4_sums_on.json` is the run with PyTorch's default setting for 16-bit sums.
