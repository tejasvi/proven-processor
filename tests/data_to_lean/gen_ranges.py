"""Write the ranges of all values as Lean data.  usage: gen_ranges.py RANGES.tsv OUT.lean
A value v is a whole number between lo and hi, divided by 2^k; k = 200 marks the four counters that hold a power of one half."""
import sys
from fractions import Fraction as F
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])][1:]
COUNTERS = {302, 303, 304, 440}
x, n, big = 0, 0, []
for r in rows:
    v, lo, hi, step = int(r[0]), F(r[2]), F(r[3]), r[4]
    assert v == n, (v, n)
    e = int(step.split('^')[1])
    if v in COUNTERS:
        lo, hi, k = 0, 1, 200
    elif v == 155:                      # the marker of a token that belongs to the machine
        lo, hi, k = -1, 0, 0
    else:
        k = max(0, -e)
        lo, hi = lo * 2**k, hi * 2**k
        assert lo.denominator == hi.denominator == 1, r
        assert k <= 16 and abs(lo) <= 256 and abs(hi) <= 256, r
    x |= (int(lo) + 512 | int(hi) + 512 << 12 | k << 24) << (32 * n)
    n += 1
def lit(x, name, doc):
    h = f"{x:x}"
    parts = []
    while h:
        parts.append(h[-1024:]); h = h[:-1024]
    return f"/-- {doc} -/\ndef {name} : ℕ :=\n" + " +\n".join(f"  0x{p.lstrip('0') or '0'}" + (f" * 2 ^ {4096 * i}" if i else "") for i, p in enumerate(parts)) + "\n"
with open(sys.argv[2], "w") as f:
    f.write("/-\nChip.Data.Ranges: the range of every value (generated from the table of the search for errors; the ranges are proven in Lean, not assumed).\n-/\nimport Mathlib.Data.Nat.Notation\n\nnamespace Chip.Data\n\n")
    f.write(lit(x, "rangeT", f"{n} values, 32 bits each: lowest number plus 512 (12 bits), highest plus 512 (12 bits), exponent of the denominator (8 bits)"))
    f.write(f"\ndef rangeN : ℕ := {n}\n\nend Chip.Data\n")
print(n, "values")
