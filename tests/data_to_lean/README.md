# How the numbers of the file get into Lean

Two things had to reach Lean unchanged: the stored numbers of the eleven added layers, which stand there as data, and facts about the rest of the file on which the proof relies.

## The eleven layers as data

| program | what it does |
|---|---|
| `dump_raw.py`, `dump_heads.py` | read the weights of the eleven layers from the model file, by its own header, and keep every number that is not 0: unit by unit (`named/raw_ff.json`) and head by head (`named/raw_heads.json`) |
| `named.py` | runs the public generator of the author and compares what it emits with the published file bit for bit (`named/compare.tsv`); keeps its names for values, units and heads. Needs torch, safetensors and the author's code |
| `gen_data.py`, `gen_heads.py`, `gen_all.py` | write the numbers as Lean data: the files in `proofs/src/Chip/Data/` |
| `gen_ranges.py` | writes the ranges of all values as Lean data, from the table of the search (`../search/RANGES.tsv`); the proof checks them |

Whether the data in Lean are those of the file is checked without these programs: `proofs/tools/PrintData.lean` prints what Lean holds, and `proofs/tools/compare_data.py`, a reader of its own, compares it with the file.

## Facts about the rest of the file

`output_side/check_output.py MODEL_DIR ROWS_DIR` compares the file with each fact outside that data that the proof uses. Its output is `records/output_side.txt`:

| fact | numbers | different |
|---|---|---|
| 1: the 32 original layers in the 1,408 columns of the processor (gates, first norm, feed-forward rows) | 1,015,021,600 | 0 |
| 2a: the last norm in these columns | 1,408 | 0 |
| 2b: all 478,656 rows of the vocabulary in these columns, as Lean printed them (`DumpRows.lean`) | 673,947,648 | 0 |
| 3a: the rows of the processor's own tokens are 0 in the 2,560 original columns | 589,660,160 | 0 |
| 3b, 3c: the eleven layers neither write nor read an original column | 1,241,743,360 | 0 |
| together | 3,520,374,176 | 0 |

`records/output_side_control.txt` is the same program on copies in which one bit was turned at eight places; it finds all eight. `check_reads.py` counts what the original layers read from the processor's columns beside their gates. `check_reads3.py` gives the range of two stored numbers of the original recurrent layers, from which their decay is exactly 1 at the processor's tokens.
`check_memory.py` runs the whole model (it needs torch, transformers and a graphics card) and compares the states of the original recurrent layers before and after a program (`check_memory.log`: none changed).
