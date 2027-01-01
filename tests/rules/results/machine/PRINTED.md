# Output that was copied from the screen

These lines were printed by the test programs and copied from the screen afterwards. The machines were rented and no longer exist, and no file written by the program itself was kept. Everything else in
this folder was written by the programs. What other files say about the same question stands beside each part.

## 1. The smallest case on ARM Neoverse-V2

Eight rows of C numbers, weights 256, 1 and -256 in columns 0, C/2 and C-1, all inputs 1. The true sum is 1. Repeat it with `python tests/blockwise.py smallest` (`off`: oneDNN off).

    2.9.1+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN off {} true sum 1: {680: [1.0], 681: [1.0], 2048: [1.0], 3968: [1.0], 4096: [1.0], 9216: [1.0]} 1024 rows: [1.0]
    2.9.1+cpu oneDNN on {'ONEDNN_DEFAULT_FPMATH_MODE': 'STRICT'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN on {'ONEDNN_DEFAULT_FPMATH_MODE': 'BF16'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN on {'ONEDNN_DEFAULT_FPMATH_MODE': 'ANY'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN on {'ONEDNN_MAX_CPU_ISA': 'ASIMD'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN on {'ONEDNN_MAX_CPU_ISA': 'SVE_128'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.9.1+cpu oneDNN on {'ONEDNN_MAX_CPU_ISA': 'SVE_256'} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.6.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.7.1+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.8.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.10.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.11.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [0.0], 2048: [0.0], 3968: [0.0], 4096: [0.0], 9216: [0.0]} 1024 rows: [0.0]
    2.12.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [1.0], 2048: [1.0], 3968: [1.0], 4096: [1.0], 9216: [1.0]} 1024 rows: [1.0]
    2.12.1+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [1.0], 2048: [1.0], 3968: [1.0], 4096: [1.0], 9216: [1.0]} 1024 rows: [1.0]
    2.14.1+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [1.0], 2048: [1.0], 3968: [1.0], 4096: [1.0], 9216: [1.0]} 1024 rows: [1.0]
    2.16.0+cpu oneDNN on {} true sum 1: {680: [1.0], 681: [1.0], 2048: [1.0], 3968: [1.0], 4096: [1.0], 9216: [1.0]} 1024 rows: [1.0]

With oneDNN off the versions 2.6.0, 2.7.1, 2.8.0, 2.10.0, 2.12.1, 2.14.1 and 2.16.0 printed 1.0 in every place as well.

*Written by the program itself:* the tests of the rule for sums with 2.6.0, 2.7.1, 2.8.0, 2.10.0 and 2.11.0, with `STRICT` and with `ASIMD` (it fails in all seven), and with 2.12.0 and 2.16.0 (it holds):
`../neoverse_v2.cpu.*.json`. For 2.12.1, 2.14.1, `BF16`, `ANY`, `SVE_128` and `SVE_256` there are only the lines above.

## 2. Where the blocks end on ARM Neoverse-V2

A 1 between 256 in the first column and -256 in the last one is lost when a block ends behind it. Then the stored weights times recorded inputs (every ninth position): number of rows, rows that differ
from the imitation, rows that differ from the plain sum. Repeat it with `python tests/blockwise.py compare`.

    3968 the 1 is lost up to place 3319  block size by the formula 664 last block starts at 3320
    4096 the 1 is lost up to place 3527  block size by the formula 588 last block starts at 3528
    9216 the 1 is lost up to place 8579  block size by the formula 660 last block starts at 8580
    rows, rows that differ from the block-wise sum, rows that differ from the plain sum: {'qkv': [1081344, 0, 0], 'z': [540672, 0, 0], 'a': [4224, 0, 0], 'b': [4224, 0, 0], 'gate': [1216512, 0, 10055], 'up': [1216512, 0, 0], 'out': [523776, 0, 0], 'down': [523776, 0, 0]}

*Written by the programs themselves:* `neoverse_v2/units_wrong.json`, the units that give a wrong number on the processor, and `neoverse_v2.imitation_units.txt`, the same by the imitation (equal unit by
unit); `neoverse_v2/v2_default`, the runs of eight programs on the processor, and `neoverse_v2.imitation_eight_programs.txt`, the same by the imitation (all 356 tokens equal).

## 3. The matrix kernel, as oneDNN names it on ARM Neoverse-V2 (`ONEDNN_VERBOSE=1`, 3,968 inputs, 8,192 rows)

    PyTorch 2.9.1    oneDNN v3.7.1 (commit 8d263e693366ef8db40acc569cc7d8edf644556d)    matmul,gemm:acl
    PyTorch 2.11.0   oneDNN v3.10.2 (commit f1d471933dc852f956fd05389f9313c7148783d5)   matmul,gemm:acl
    PyTorch 2.12.0   oneDNN v3.11.2 (commit 03c022d3ffdcee958cfacbe720048e725fdf644c)   matmul,gemm:jit:bf16

(Version, commit and kernel name taken out of the longer lines.)

## 4. The two programs with 15 x 15 on five processors

Printed by the comparison with the emulator, the same two lines on NVIDIA A100, NVIDIA T4, Intel Sapphire Rapids, Intel Haswell and ARM Neoverse-N1:

    square15 6 equal | head differs at 0
    print15 32 equal | head differs at 0

"Equal" means that all tokens were those of the emulator, 225 among them. The token files of these five runs were not kept. Those of the L4, Cascade Lake, EPYC Genoa and Neoverse-V2 are in this folder.

## 5. An earlier form of the check program on ARM Neoverse-V2 (the present one: `../../../machine/`)

Default setting (48 s, exit code 1), then `--no-onednn` (66 s, exit code 0), then PyTorch 2.16.0 (40 s, exit code 0):

    ARM / Neoverse-V2; PyTorch 2.9.1+cpu, transformers 5.27.1; oneDNN on, 8 threads; recurrent step: transformers' own

    rule                      results judged    failures
    rounding to 16 bits            4,118,887           0
    activation and gate            2,723,717           0
    sum                           19,126,481     157,888
    norm                          11,406,720           0
    write to the state           141,931,279           0
    read from the state              661,962           0
    choice of the token          289,063,145           0
    (what follows from them)      18,992,896           0

    BREAKS RULE sum: 157,888 of 19,126,481 results, first in "machine layers, stored weights, qkv: made-up streams"; the theorem says nothing about this machine; what helps: PyTorch 2.12 or later, or torch.backends.mkldnn.enabled = False (try --no-onednn), or matrix products in 32 bits

    KEEPS THE RULES: this machine passed all seven rules (488,025,087 results judged, 0 failures; ARM / Neoverse-V2, PyTorch 2.9.1+cpu, oneDNN off, 8 threads)

    KEEPS THE RULES: this machine passed all seven rules (488,025,087 results judged, 0 failures; ARM / Neoverse-V2, PyTorch 2.16.0+cpu, oneDNN on, 8 threads)

*Written by the program itself:* the large test of the same rules with the same three settings, `../neoverse_v2.cpu.json`, `../neoverse_v2.cpu.no_onednn.json` and `../neoverse_v2.cpu.torch2.16.0.json`, with
the same answers.
