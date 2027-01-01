# Result files of the rule tests

`PROCESSOR.WAY.json` is the output of one run of `tests/rules.py`: the machine and its software, the checksums of the test program, and for every single test the rule, the number of results judged, the
failures, the largest share of the allowed error that was used, and a note. All tables made from them (`tests/table.py`): `TABLES.md`.

| way | meaning |
|---|---|
| `own` | graphics card, the recurrent step of the transformers library itself, setting for 16-bit sums off |
| `own.default_sum` | the same with PyTorch's default for 16-bit sums, on |
| `fla062`, `fla052` | the recurrent step by flash-linear-attention 0.6.2 or 0.5.2, setting off |
| `cpu` | processor, PyTorch 2.9.1 as it is |
| `cpu.no_onednn` | oneDNN switched off |
| `cpu.wide` | matrix products in 32 bits, results rounded to 16 bits |
| `cpu.torchX` | PyTorch X; for 2.6.0 to 2.10.0 only the tests of the rule for sums with matrices and the convolution |
| `cpu.fpmath_strict`, `cpu.isa_asimd` | with the environment variable `ONEDNN_DEFAULT_FPMATH_MODE=STRICT` or `ONEDNN_MAX_CPU_ISA=ASIMD`, the same selection of tests |
| `... .more_tokens` | several tokens or programs in one call, outside the claim |


`machine/`: whole programs on the published layers.

| file or folder | what it is |
|---|---|
| `RUNS.tsv` | one line for every run: positions, numbers compared, differences |
| `l4/`, `a100/`, `epyc_genoa/`, `sapphire_rapids/`, `cascade_lake/`, `neoverse_v2/` | settings, tokens and comparisons of these runs, as far as they were kept (the large L4 runs: folder of the real runs). Of the runs on the T4, Haswell and Neoverse-N1 only the line in `RUNS.tsv` was kept, written on those machines by a program from the comparison itself |
| `fifteen.tsv` | 15 x 15 on every processor, with the source of each line |
| `sampled_a100.txt` | tokens drawn by the library's own generate at temperatures 60 and 1 |
| `neoverse_v2/units_wrong.json` | read on the processor: layer, unit, how often its gate comes out clearly wrong (by more than 1/200) and changes what the unit gives, and the first case: recorded position, right gate, gate |
| `neoverse_v2/where15.json` | read on the processor while `square15` ran: every wrong row: position, layer, matrix, row, true sum, result, terms (column, weight, input) |
| `neoverse_v2.imitation_units.txt`, `..._eight_programs.txt`, `imitation/` | the imitation of that processor: the wrong units, and eight whole programs, compared with the processor's own |
| `neoverse_v2.imitation_all_programs.tsv`, `..._products_below_64.txt` | the imitation on all recorded programs, and on small sums, differences and products |
| `PRINTED.md` | results that exist only as printed output, copied from the screen |
