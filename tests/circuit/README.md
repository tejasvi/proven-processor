# The circuit: read from the published weights, run in exact arithmetic

The published checkpoint (Qwen3.5-4B-Qwenputer) keeps a RISC-V processor in its first 11 layers. This folder reads those layers from the
weight files and runs them in exact arithmetic. Nothing here uses the original project's evaluator or any tensor library.

| file | what it does |
|---|---|
| `stfile.py` | a small safetensors reader (header plus raw bytes); bfloat16 numbers as bit patterns and as exact pairs m * 2^e |
| `extract.py` | reads every non-zero of layers 0 to 10, the embedding table and the final norm; gives each one its place; writes `circuit.npz`, `COUNTS.tsv`, `HEADS.tsv` |
| `exact.c`, `exact.py` | the exact interpreter |
| `names.py` | names of units, heads and columns from the original project's compiler, and a check that its output equals the published layers number by number (names only, no claim rests on it) |
| `reasons.py` | why 2,266 of the 45,070 units can never open: an upper bound of each gate from simple facts; it checks itself against every run |
| `remenum.c` | complete enumeration (2.7 * 10^9 cases) of the one case that `reasons.py` needs beyond its bounds |
| `probe.py`, `emb_rows.py`, `chains.py`, `columns.py`, `remsearch.c` | searches for operands that open rarely used units (help for choosing programs, no part of the comparison) |

## Repeat it

    python extract.py MODEL_DIR data              # 15 seconds, 4 GB of address space
    python names.py ORIGINAL_CODE/experimental/riscv MODEL_DIR data/circuit.npz data      # optional: UNITS.tsv, COLUMNS.tsv, HEADNAMES.tsv

    python reasons.py data/UNITS.tsv NEVER_OPEN.tsv COVERAGE.npz [COVERAGE.npz ...]       # coverage files of ../runs/compare.py

`exact.py` compiles `exact.c` with gcc on first use. Python 3.12 and numpy are enough. The interpreter needs about 3.5 ms a position on one core.

Counts in the published file: layers 0 to 10 hold 1,046,109 non-zero numbers; 1,045,825 have a place in the circuit, 284 are constants of heads
that nothing uses, 0 are left over. 45,070 units and 196 value heads (in 103 key heads) are live; 42,114 of the units compute, the other 2,956 clear a
column or hand it over to its next value. The text columns 0 to 2,559 hold no non-zero number in these layers.

## What the circuit is

Layers 0 to 10 are ordinary layers of the model class: a Gated DeltaNet part (projections, a convolution over the last four tokens, 16 key
heads with 2 value heads each, states of 128 x 128 numbers) and a SwiGLU part with 9,216 units. Almost all weights are zero. `COUNTS.tsv`
lists every tensor: shape, non-zeros, how many have a place in the circuit, how many belong to heads that are not used, how many are left over (0).
A non-zero has a place when it lies on a way from the residual stream to the residual stream (the rules stand at the top of `extract.py`).

## What "exact" means

Numbers are integers times powers of two; sums and products are exact. The other operations are taken in their ideal form:

- the root-mean-square norm divides by the size of the 62 constant columns alone (a factor 2^-37);
- silu(x) is max(x, 0); the write gate sigmoid(x) is 0 or 1; the decay is 1, 1/2 or 0;
- a write to a state replaces one row; a read gives the row (or the sum of two rows), divided by the size of its two constant columns.

The interpreter stops with an error when a value leaves the range in which the ideal form is the correctly rounded result of the real operation:

| operation | what is checked at every use |
|---|---|
| norm of the residual stream | the 62 constant columns hold exactly 2^40 (or the whole row is 0); the squares of all other columns together stay below 2^56, half a unit in the last place of one constant square, so every order of adding gives the same sum |
| linear maps, convolution | the sum of the absolute values of the terms is at most 2^24 times their common power of two: then every partial sum in every order is exact in 32-bit floating point; and the result is a bfloat16 number |
| silu | its argument is 0, at least 18 or at most -104 (the result is then the exact argument or 0, in 32-bit and in 16-bit arithmetic) |
| sigmoid of the write gate | at least 18 or at most -104 |
| decay exp(-softplus(a + bias)) | a + bias is at most -104, exactly 0, or at least 104; A_log is 0 |
| key | one entry, a power of two of at least 8, or none |
| write | the difference to the old value has at most 24 bits |
| query | one entry or two equal ones, a power of two of at least 8, or none |
| read | both constant columns hold the same power of two R >= 2^10; the squares of the data stay below 2^-25 R^2; with one entry the data are powers of two (the factor 2^-3.5 of the query is not exact, but the same for all), with two entries they have at most 8 bits |
| every sum into the residual stream | the result is a bfloat16 number |

Before the first run it is also checked, from the weights alone, that no row of any linear map can reach 2^127 for any input inside the first
line's range (the largest possible sum of absolute values is 2^117), so no infinity can appear beside a closed gate.

Two kinds of values are not exact in the real layers, and the interpreter follows them:

- *Closed gates.* A gate far below 0 may be a sum that 32-bit arithmetic cannot hold exactly. It is accepted when it is at most -104 for every
  order of adding (error bound n * 2^-23 * sum of absolute values).
- *Roundings that cancel.* The counters hold 2^-k. The pairs of units that turn them into flags have open gates 128 * (7 - 2^-j) and
  128 * (6 - 2^-j), which are not bfloat16 numbers; and where such a counter column is handed over to another value, the column's sum is rounded too.
  The interpreter finds the correctly rounded values (they must not depend on the order of adding), carries them to the residual stream, and stops
  unless the rounded and the exact computation agree there in every column.

`stats()` returns how often each unit was open, each state was written and read, and how close the values came to the limits of the table.
