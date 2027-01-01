# The facts that make plain interval arithmetic enough for every stored row

`CORR.tsv` lists 236 facts of the form lowest <= sum of coefficient * value <= highest, in four families and one single fact:

| family | values | statement | needed |
|---|---|---|---|
| exclusive | 566..624 (operation marks); 1..20 (kinds of token) | at most one of them is 1 | both |
| digit | x = 1401+8i+j, h = 1482+8i+j (i, j < 8); x = 1860+16a+2b, h = x+1 (a < 7, b < 8) | 0 <= x - 16 h <= 15 | 63 of 64; the 41 of 56 with a + b <= 8 |
| multiple | d = sum of 2^k * (1775+4b+k), k < 4, plus 1547 if b = 0; h = 1973+8(m-2)+b for m = 2..15, h = 1972 for m = 1, b = 0 | 0 <= m d - 16 h <= 15 | 51 of 113 |
| pair | 1473, 1489 | 1473 + 1489 <= 15 | yes, for column digit 8 of the multiplier only |

Each fact speaks about single nodes and holds whenever their input bits are 0 or 1, at every position, inside or outside a run: h is x / 16 or m d / 16 rounded down.
The last one: 1473 = b31 (15 - a0) for MULH, else 0; 1489 = high digit of a0 b7, which is at most a0.

**The check as a program.** For a row sum w_v v:
1. `exclusive`: of the values of one group that stand in the row, count only min(0, smallest w) and max(0, largest w);
2. `digit`, `multiple`, `pair`: if all values of the fact stand in the row with one factor c (w_v = c a_v), take them out and count c * lowest, c * highest;
3. everything left counts with its own range (`RANGES.tsv`).
Then `unitB` as in FloatFF.lean, with the highest value from here. (`code/corr.py`; the order of the facts does not matter, none overlaps in a row.)

**Result.** All 44,642 units without a counter in their rows pass (with the ranges alone 1,859 + 634 + 6,210 + 900 fail in parts 10, 14, 16, 18). All 32,718 rows of the
attention parts (query, key, value with their convolutions, output gate, decay, write gate) pass; only the decay rows of the heads count, j and vcnt need a fact
(kinds of token). All 322 + 3,481 output rows without counter marks pass by the ranges of the new and the old value. 0 failing. Column "in the smallest list": 158 facts, of which none can be dropped.

**Not covered by any interval check, and why** (`SPECIAL.tsv`)
- 424 units: the marks of the four counters, in 212 pairs (`markB`).
- 4 units that take a counter's old value y away (part 2: units 128, 131, 134; part 4: unit 236). Their product y is exact, but the sum of the column is
  "new mark - y", with the terms a/32, -b/32 (the mark's two units) and -y. All reachable cases, computed in `code/removal_cases.py` with the rules of Arith.lean:

| column | new - old | cases | what plain rules do not settle |
|---|---|---|---|
| 628 | 347 (n > 42) - 302 (2^-n) | 65 | 20: for n = 44..63 the sum is not exact, its terms add up to as much as 13, and 13 / 4096 lets the result be 255/256 instead of 1 |
| 629 | 348 (n > 43) - 303 (2^-j) | 768 | sum exact, but 1 - 2^-9 = 511/512 (j = 9) is a tie, and 1 + 2^-9 = 513/512 must become 1 |
| 630 | 349 (n > 44) - 304 (2^-v) | 640 | the same with v = 9 |
| 720 | 519 (k > 78) - 440 (2^-k) | 82 | 1: k = 80, as in column 628 |

  With the row rule at 1/8192 instead of 1/4096, and 511/512 -> 1 and 513/512 -> 1, every case gives the mark. A rule that is true for any 32-bit sum is better still: at most
  (number of products that are not 0) * 2^-23 * (sum of absolute values); here that is three products.
- The 62 units that take the constant away (part 22) pass with steps j = 211 to 219; `unitB` stops at 200.
