# The named circuit: file format

Everything here is a renaming of the numbers in layers 0 to 10 of the published weight file. `check_named.py` proves this without the
generator: every non-zero number of the file is used by exactly one entry below, with exactly this value.

**Sublayers.** Layer L (0 to 10) has two sublayers: attention = 2L+1, feed-forward = 2L+2. Sublayer 0 is the embedding.

**Values** (`values.tsv`): one row per circuit value. `id`; `name`; `kind` (token = set by the embedding row, ffn, head);
`born` = the sublayer that writes it (0 for token values); `column` = its column of the 3,968 of the residual stream;
`end` = the feed-forward sublayer that takes it out again, or `kept`. A sublayer s sees the value if born < s <= end. Values with
disjoint lifetimes share a column. Id 0 is the constant 1 (columns 2,560 to 2,621, which hold 2^40).
Token values named `x.rs1[3]`, `mem[7]`, `rom.b[0]`, `quo[5]`, `drom.b[1]`, `tmem[9]`, `bn1.r0[2]` start at 0; heads add onto them.

**Forms** are written `id:coefficient id:coefficient ...`; coefficients are exact (integers or fractions with a power of 2 below).

**Units** (`units.tsv`), in file order: `layer`, `unit` (row of gate_proj / up_proj, column of down_proj), `node` (the value's name),
`role`, `out` (id), `coef`, `a`, `b`. The unit adds coef * a * max(b, 0) to the column of `out`.
- role def: together with the other units of the same `out` it defines the value; add: it adds to a value that is there already;
  handover: takes the column's old value away while the new one is written; clear: takes a value away; ballast: takes the constant away
  (`out` = minus the number of the constant column).
- In the file: gate row = 128 * b, up row = a / 128, down entry = coef; a value's weight carries 2^37, the constant's weights add up to
  the constant divided by 8.

**Heads** (`heads.jsonl`), one JSON object per key head: `layer`, `key_head`, `name`, `rows` (what its state rows hold: bit, byte or
decay), `q` and `k`: {row number: [form, taps]}, `value_heads`: a list of one or two, each with `v` {column: [form, taps]}, `a`, `beta`
(null = always 1), `z` {column: form}, `out` [[column, id, weight], ...], `adds` (true: the outputs add onto existing values).
- Taps t0 t1 t2 t3: the channel is max(0, t0 x(t) + t1 x(t-1) + t2 x(t-2) + t3 x(t-3)) with x = the form's value; it is a query / key
  entry if positive.
- a = 0 keeps the state, 110 halves it, 238 clears it (before the write of the same token).
- The row with a positive key is overwritten with v if beta is 1 and left alone if beta <= 0. The read comes after the write.
- Columns 0 and 1 hold 2^24 in every row that carries a constant; a set bit is 2^7. The read divides by 2^24 / 8 = 2^21, so a set bit
  comes out as 2^-14, times max(z, 0) = 2^7, times the output weight 2^7, = 1. In byte tables (rom, drom) a byte n comes out as n / 256
  (the query opens the two rows p and p + 64 at the same time, the constant is there twice).

`layout.json`: sizes, the ids that survive layer 10 (the 21 bits of the predicted token's code, tau, mu), token numbers.
`layers.npz`: the raw non-zero 16-bit patterns with their places, as read from the file.
